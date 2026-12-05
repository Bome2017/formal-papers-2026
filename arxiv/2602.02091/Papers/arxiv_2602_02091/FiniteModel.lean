module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dudenhefner, "Mechanized
   Undecidability of Higher-order beta-Matching (Extended Version)", arXiv:2602.02091,
   https://arxiv.org/abs/2602.02091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2602_02091.SemanticConstraints
import Papers.arxiv_2602_02091.TermCoding

/-!
# Full Finite-Model Semantics and Shape Soundness (`rem:G`, `prop:uniform` (4))

This module defines the full finite type hierarchy `FullModel D : STy → Type` over a finite base
set `D`, the typed denotational semantics `Denotes D ρ M τ v`, partial finite function tables
`PartialFiniteFun` and their $\lambda$-definability `PartialLambdaDefinable`, the concrete finite
functions from Remark `rem:G` and Definition `def:H` over `Fin (maxSymbol R + 5)`, and the
syntactic shape soundness lemma `semH_inR` under the `inputH R` entry.

## Main definitions

* `Papers.arxiv_2602_02091.FullModel`, `SemEnv`, `Denotes`: full finite-model denotational
  semantics for simply typed $\lambda$-terms.
* `Papers.arxiv_2602_02091.SigmaModelInput`, `PartialFiniteFun`, `PartialLambdaDefinable`:
  partial finite function tables and $\lambda$-definability.
* `Papers.arxiv_2602_02091.semDelta`, `semHR`, `semH0`, `semHStar`, `semGR`, `semG0`, `semGStar`,
  `inputH`, `inputG`, `uniformFiniteFun`: finite-model functions from Remark `rem:G` and `def:H`.

## Main results

* `Papers.arxiv_2602_02091.denotes_betaSteps`: $\beta$-invariance of finite-model denotation.
* `Papers.arxiv_2602_02091.denotes_unique_of_normal`: determinacy of normal-form denotations.
* `Papers.arxiv_2602_02091.semH_inR`: syntactic shape soundness under `inputH R`.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

/-! ### Full Finite Type Hierarchy and Typed Denotational Semantics -/

/-- Full finite type hierarchy over a base set `D`: `⟦ι⟧_D = D` and `⟦σ → τ⟧_D = ⟦σ⟧_D → ⟦τ⟧_D`. -/
@[expose] def FullModel (D : Type) : STy → Type
  | .base _ => D
  | .arrow σ τ => FullModel D σ → FullModel D τ

/-- Semantic valuation environment assigning typed elements of `FullModel D` to free variables. -/
abbrev SemEnv (D : Type) := ℕ → Option (Σ σ : STy, FullModel D σ)

/-- Typed denotational semantics of simply typed $\lambda$-terms in `FullModel D`. -/
inductive Denotes (D : Type) : SemEnv D → LTerm → ∀ (τ : STy), FullModel D τ → Prop where
  | fvar {ρ : SemEnv D} {x : ℕ} {τ : STy} {v : FullModel D τ} :
      ρ x = some ⟨τ, v⟩ → Denotes D ρ (fvar x) τ v
  | abs (L : Finset ℕ) {ρ : SemEnv D} {M : LTerm} {σ τ : STy}
      {f : FullModel D σ → FullModel D τ} :
      (∀ x ∉ L, ∀ a : FullModel D σ,
        Denotes D (Function.update ρ x (some ⟨σ, a⟩)) (M ^ fvar x) τ (f a)) →
      Denotes D ρ (Term.abs M) (σ ⤳ τ) f
  | app {ρ : SemEnv D} {M N : LTerm} {σ τ : STy}
      {f : FullModel D σ → FullModel D τ} {a : FullModel D σ} :
      Denotes D ρ M (σ ⤳ τ) f →
      Denotes D ρ N σ a →
      Denotes D ρ (.app M N) τ (f a)

private lemma fv_openRec_subset (k : ℕ) (M N : LTerm) :
    (M⟦k ↝ N⟧).fv ⊆ M.fv ∪ N.fv := by
  induction M generalizing k with
  | bvar j =>
    simp only [openRec_bvar]; split_ifs <;> simp [fv]
  | fvar _ => simp [openRec_fvar, fv]
  | abs _ ih => simpa [openRec_abs, fv] using ih (k + 1)
  | app _ _ ihl ihr =>
    intro z hz
    simp only [openRec_app, fv, Finset.mem_union] at hz ⊢
    rcases hz with hl | hr
    · rcases Finset.mem_union.mp (ihl k hl) with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases Finset.mem_union.mp (ihr k hr) with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

private lemma subst_openRec_fvar (k x z : ℕ) (hzx : z ≠ x) {N : LTerm} (hN : N.LC) (M : LTerm) :
    (M⟦k ↝ fvar z⟧)[x := N] = (M[x := N])⟦k ↝ fvar z⟧ := by
  induction M generalizing k with
  | bvar j =>
    simp only [openRec_bvar, subst_bvar]
    split_ifs <;> simp [subst_fvar, subst_bvar, hzx.symm]
  | fvar y =>
    simp only [openRec_fvar, subst_fvar]
    split_ifs with hy
    · exact (open_lc k (fvar z) N hN).symm
    · rfl
  | abs b ih => simp only [openRec_abs, subst_abs, ih]
  | app l r ihl ihr => simp only [openRec_app, subst_app, ihl, ihr]

private lemma denotes_env_agree {D : Type} {ρ₁ ρ₂ : SemEnv D} {M : LTerm} {τ : STy}
    {v : FullModel D τ} (h : Denotes D ρ₁ M τ v) (hagree : ∀ x ∈ M.fv, ρ₁ x = ρ₂ x) :
    Denotes D ρ₂ M τ v := by
  induction h generalizing ρ₂ with
  | @fvar ρ₁ x τ v hlu =>
    exact Denotes.fvar (by rw [← hagree x (by simp [fv]), hlu])
  | @abs L ρ₁ M σ τ f hf ih =>
    refine Denotes.abs (L ∪ M.fv) fun x hx a ↦ ?_
    have hxL : x ∉ L := fun hc ↦ hx (Finset.mem_union_left _ hc)
    refine ih x hxL a fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]
      have hyM : y ∈ M.fv := by
        have hsub := fv_openRec_subset 0 M (fvar x) hy
        simp only [fv, Finset.mem_union, Finset.mem_singleton] at hsub
        exact hsub.resolve_right hyx
      exact hagree y hyM
  | app _ _ ihM ihN =>
    exact Denotes.app
      (ihM fun x hx ↦ hagree x (Finset.mem_union_left _ hx))
      (ihN fun x hx ↦ hagree x (Finset.mem_union_right _ hx))

private lemma denotes_subst {D : Type} {ρ : SemEnv D} {x : ℕ} {σ τ : STy}
    {a : FullModel D σ} {M N : LTerm} {v : FullModel D τ}
    (hM : Denotes D (Function.update ρ x (some ⟨σ, a⟩)) M τ v)
    (hN : Denotes D ρ N σ a) (hN_lc : N.LC) :
    Denotes D ρ (M[x := N]) τ v := by
  generalize heq : Function.update ρ x (some ⟨σ, a⟩) = ρ' at hM
  induction hM generalizing ρ with
  | @fvar ρ' y τ v hlu =>
    subst heq
    by_cases hyx : y = x
    · subst hyx
      simp only [Function.update_self, Option.some.injEq] at hlu
      cases hlu
      simpa [subst_fvar] using hN
    · simp only [Function.update_of_ne hyx] at hlu
      simp only [subst_fvar, Ne.symm hyx, ↓reduceIte]
      exact Denotes.fvar hlu
  | @abs L ρ' M₀ σ₀ τ₀ f hf ih =>
    subst heq
    rw [subst_abs]
    refine Denotes.abs (L ∪ {x} ∪ N.fv) fun z hz b ↦ ?_
    have hzL : z ∉ L := fun hc ↦ hz (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
    have hzx : z ≠ x := fun hc ↦
      hz (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hc])))
    have hzN : z ∉ N.fv := fun hc ↦ hz (Finset.mem_union_right _ hc)
    have hopen : (M₀ ^ fvar z)[x := N] = (M₀[x := N]) ^ fvar z :=
      subst_openRec_fvar 0 x z hzx hN_lc M₀
    rw [← hopen]
    have hcomm : Function.update (Function.update ρ z (some ⟨σ₀, b⟩)) x (some ⟨σ, a⟩) =
        Function.update (Function.update ρ x (some ⟨σ, a⟩)) z (some ⟨σ₀, b⟩) :=
      Function.update_comm hzx _ _ ρ
    have hN' : Denotes D (Function.update ρ z (some ⟨σ₀, b⟩)) N σ a :=
      denotes_env_agree hN fun w hw ↦
        (Function.update_of_ne (fun h : w = z ↦ hzN (h ▸ hw)) _ ρ).symm
    exact ih z hzL b hN' hcomm
  | app _ _ ihM ihN =>
    rw [subst_app]
    exact Denotes.app (ihM hN heq) (ihN hN heq)

private lemma denotes_rename {D : Type} {ρ : SemEnv D} {M : LTerm} {x y : ℕ} {σ τ : STy}
    {a : FullModel D σ} {v : FullModel D τ}
    (hx : x ∉ M.fv) (hy : y ∉ M.fv)
    (h : Denotes D (Function.update ρ x (some ⟨σ, a⟩)) (M ^ fvar x) τ v) :
    Denotes D (Function.update ρ y (some ⟨σ, a⟩)) (M ^ fvar y) τ v := by
  by_cases hxy : x = y
  · subst hxy; exact h
  · rw [subst_intro x (fvar y) M hx]
    have h1 : Denotes D (Function.update (Function.update ρ y (some ⟨σ, a⟩)) x (some ⟨σ, a⟩))
        (M ^ fvar x) τ v := by
      refine denotes_env_agree h fun w hw ↦ ?_
      by_cases hwx : w = x
      · subst hwx; simp
      · have hwM : w ∈ M.fv := by
          have hsub := fv_openRec_subset 0 M (fvar x) hw
          simp only [fv, Finset.mem_union, Finset.mem_singleton] at hsub
          exact hsub.resolve_right hwx
        have hwy : w ≠ y := fun c ↦ hy (c ▸ hwM)
        simp [Function.update_of_ne hwx, Function.update_of_ne hwy]
    exact denotes_subst h1 (Denotes.fvar (by simp)) (LC.fvar y)

/-- Opening a denoting abstraction at a fresh variable evaluates its denotation at any argument. -/
theorem denotes_abs_open_fresh {D : Type} {ρ : SemEnv D} {M : LTerm} {σ τ : STy}
    {f : FullModel D σ → FullModel D τ} {x : ℕ}
    (h : Denotes D ρ (Term.abs M) (σ ⤳ τ) f) (hx : x ∉ M.fv) (a : FullModel D σ) :
    Denotes D (Function.update ρ x (some ⟨σ, a⟩)) (M ^ fvar x) τ (f a) := by
  cases h with
  | abs L hf =>
    obtain ⟨z, hz⟩ := HasFresh.fresh_exists (L ∪ M.fv)
    exact denotes_rename
      (fun hc ↦ hz (Finset.mem_union_right _ hc)) hx
      (hf z (fun hc ↦ hz (Finset.mem_union_left _ hc)) a)

private lemma denotes_betaStep {D : Type} {ρ : SemEnv D} {M M' : LTerm} {τ : STy}
    {v : FullModel D τ} (hstep : BetaStep M M') (h : Denotes D ρ M τ v) :
    Denotes D ρ M' τ v := by
  induction hstep generalizing ρ τ v with
  | base hb =>
    cases hb with
    | @beta M₀ N _ hN_lc =>
      cases h with
      | app hAbs hN =>
        cases hAbs with
        | abs L hf =>
          obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ M₀.fv)
          have hxL : x ∉ L := fun hc ↦ hx (Finset.mem_union_left _ hc)
          have hxM : x ∉ M₀.fv := fun hc ↦ hx (Finset.mem_union_right _ hc)
          rw [subst_intro x N M₀ hxM]
          exact denotes_subst (hf x hxL _) hN hN_lc
  | abs L _ ih =>
    cases h with
    | abs L' hf =>
      refine Denotes.abs (L ∪ L') fun x hx a ↦ ?_
      exact ih x (fun hc ↦ hx (Finset.mem_union_left _ hc))
        (hf x (fun hc ↦ hx (Finset.mem_union_right _ hc)) a)
  | appL _ _ ih =>
    cases h with
    | app hM hN => exact Denotes.app hM (ih hN)
  | appR _ _ ih =>
    cases h with
    | app hM hN => exact Denotes.app (ih hM) hN

/-- $\beta$-reduction preserves denotations in the full finite model `FullModel D`. -/
theorem denotes_betaSteps {D : Type} {ρ : SemEnv D} {M M' : LTerm} {τ : STy}
    {v : FullModel D τ} (hsteps : BetaSteps M M') (h : Denotes D ρ M τ v) :
    Denotes D ρ M' τ v := by
  induction hsteps with
  | refl => exact h
  | tail _ step ih => exact denotes_betaStep step ih

/-- Environment compatibility: every binding in `Γ` is present with matching type in `ρ`. -/
@[expose] def EnvMatchesCtx (D : Type) (Γ : Ctx) (ρ : SemEnv D) : Prop :=
  ∀ p ∈ Γ, ∃ v : FullModel D p.2, ρ p.1 = some ⟨p.2, v⟩

/-- Every well-typed term denotes an element of `FullModel D` in any compatible environment. -/
theorem hasType_exists_denotes {D : Type} {Γ : Ctx} {M : LTerm} {τ : STy}
    (hty : HasType Γ M τ) {ρ : SemEnv D} (hρ : EnvMatchesCtx D Γ ρ) :
    ∃ v : FullModel D τ, Denotes D ρ M τ v := by
  induction hty generalizing ρ with
  | @var Γ x τ _ hmem =>
    obtain ⟨v, hv⟩ := hρ ⟨x, τ⟩ hmem
    exact ⟨v, Denotes.fvar hv⟩
  | @abs σ Γ M τ L _ ih =>
    obtain ⟨x₀, hx₀⟩ := HasFresh.fresh_exists (L ∪ M.fv ∪ Context.dom Γ)
    have hx₀L : x₀ ∉ L := fun hc ↦ hx₀ (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
    have hx₀M : x₀ ∉ M.fv := fun hc ↦ hx₀ (Finset.mem_union_left _ (Finset.mem_union_right _ hc))
    have hx₀Γ : x₀ ∉ Context.dom Γ := fun hc ↦ hx₀ (Finset.mem_union_right _ hc)
    have hex : ∀ a : FullModel D σ,
        ∃ v : FullModel D τ,
          Denotes D (Function.update ρ x₀ (some ⟨σ, a⟩)) (M ^ fvar x₀) τ v := by
      intro a
      refine ih x₀ hx₀L fun p hp ↦ ?_
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ⟨a, by simp⟩
      · have hne : p.1 ≠ x₀ := fun c ↦
          hx₀Γ (List.mem_toFinset.mpr (List.mem_keys.mpr ⟨p.2, c ▸ hp'⟩))
        obtain ⟨v, hv⟩ := hρ p hp'
        exact ⟨v, by simp [Function.update_of_ne hne, hv]⟩
    refine ⟨fun a ↦ Classical.choose (hex a), Denotes.abs M.fv fun y hy a ↦ ?_⟩
    exact denotes_rename hx₀M hy (Classical.choose_spec (hex a))
  | app _ _ ihM ihN =>
    obtain ⟨f, hf⟩ := ihM hρ
    obtain ⟨a, ha⟩ := ihN hρ
    exact ⟨f a, Denotes.app hf ha⟩

private inductive IsNeutral : LTerm → Prop
  | fvar (x : ℕ) : IsNeutral (fvar x)
  | app {M N : LTerm} : IsNeutral M → IsNeutral (.app M N)

private lemma isNeutral_multiApp_fvar (x : ℕ) (args : List LTerm) :
    IsNeutral ((fvar x).multiApp args) := by
  induction args using List.reverseRecOn with
  | nil => exact IsNeutral.fvar x
  | append_singleton args a ih => rw [multiApp_tail]; exact IsNeutral.app ih

private lemma denotes_unique_aux {D : Type} :
    ∀ (n : ℕ) (M : LTerm), termSize M ≤ n → M.LC → IsNormal M →
      (∀ ρ τ v₁ v₂, Denotes D ρ M τ v₁ → Denotes D ρ M τ v₂ → v₁ = v₂) ∧
      (IsNeutral M → ∀ ρ τ₁ τ₂ v₁ v₂, Denotes D ρ M τ₁ v₁ → Denotes D ρ M τ₂ v₂ →
        (⟨τ₁, v₁⟩ : Σ s, FullModel D s) = ⟨τ₂, v₂⟩) := by
  intro n
  induction n with
  | zero => intro M hsz; have := termSize_pos M; omega
  | succ n ih =>
    intro M hsz hLC hnorm
    have hneut : IsNeutral M → ∀ ρ τ₁ τ₂ v₁ v₂, Denotes D ρ M τ₁ v₁ → Denotes D ρ M τ₂ v₂ →
        (⟨τ₁, v₁⟩ : Σ s, FullModel D s) = ⟨τ₂, v₂⟩ := by
      intro hN ρ τ₁ τ₂ v₁ v₂ h1 h2
      cases hN with
      | fvar x =>
        cases h1 with
        | fvar hlu1 =>
          cases h2 with
          | fvar hlu2 =>
            rw [hlu1] at hlu2; exact Option.some.inj hlu2
      | @app A B hA =>
        cases h1 with
        | app hA1 hB1 =>
          cases h2 with
          | app hA2 hB2 =>
            cases hLC with
            | app hALC hBLC =>
              have hAnorm : IsNormal A := fun ⟨A', hs⟩ ↦ hnorm ⟨.app A' B, Xi.appR hBLC hs⟩
              have hBnorm : IsNormal B := fun ⟨B', hs⟩ ↦ hnorm ⟨.app A B', Xi.appL hALC hs⟩
              have hAsz : termSize A ≤ n := by simp only [termSize_app] at hsz; omega
              have hBsz : termSize B ≤ n := by simp only [termSize_app] at hsz; omega
              have heqA := (ih A hAsz hALC hAnorm).2 hA _ _ _ _ _ hA1 hA2
              injection heqA with hty hval
              injection hty with hσ hτ
              subst hσ; subst hτ
              have hf : _ = _ := eq_of_heq hval
              subst hf
              have ha := (ih B hBsz hBLC hBnorm).1 _ _ _ _ hB1 hB2
              subst ha; rfl
    refine ⟨?_, hneut⟩
    intro ρ τ v₁ v₂ h1 h2
    rcases hnorm.cases hLC with ⟨M₀, rfl, hM₀norm⟩ | ⟨x, args, rfl, _⟩
    · cases h1 with
      | abs L₁ hf₁ =>
        cases h2 with
        | abs L₂ hf₂ =>
          funext a
          obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L₁ ∪ L₂ ∪ M₀.fv)
          have hx1 : x ∉ L₁ := fun hc ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
          have hx2 : x ∉ L₂ := fun hc ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _ hc))
          have hxM : x ∉ M₀.fv := fun hc ↦ hx (Finset.mem_union_right _ hc)
          have hsz' : termSize (M₀ ^ fvar x) ≤ n := by
            rw [open', termSize_openRec]; simp only [termSize_abs] at hsz; omega
          have hLC' : (M₀ ^ fvar x).LC := open_lc_of_abs hLC (LC.fvar x)
          exact (ih (M₀ ^ fvar x) hsz' hLC' (hM₀norm x hxM)).1 _ _ _ _ (hf₁ x hx1 a) (hf₂ x hx2 a)
    · have heq := hneut (isNeutral_multiApp_fvar x args) ρ τ τ v₁ v₂ h1 h2
      exact eq_of_heq (Sigma.mk.inj heq).2

/-- Denotations of locally closed normal forms are unique at a fixed type and environment. -/
theorem denotes_unique_of_normal {D : Type} {ρ : SemEnv D} {M : LTerm} {τ : STy}
    {v₁ v₂ : FullModel D τ} (hLC : M.LC) (hnorm : IsNormal M)
    (h1 : Denotes D ρ M τ v₁) (h2 : Denotes D ρ M τ v₂) : v₁ = v₂ :=
  (denotes_unique_aux (termSize M) M le_rfl hLC hnorm).1 ρ τ v₁ v₂ h1 h2

private lemma denotes_multiApp_fvar_head {D : Type} {ρ : SemEnv D} {x : ℕ} :
    ∀ (args : List LTerm) (τ : STy) (v : FullModel D τ),
      Denotes D ρ ((fvar x).multiApp args) τ v →
      ∃ (σs : List STy) (u₀ : FullModel D (arrList σs τ)),
        ρ x = some ⟨arrList σs τ, u₀⟩ ∧ σs.length = args.length := by
  intro args
  induction args using List.reverseRecOn with
  | nil =>
    intro τ v hd
    cases hd with
    | fvar hlu => exact ⟨[], v, hlu, rfl⟩
  | append_singleton args a ih =>
    intro τ v hd
    rw [multiApp_tail] at hd
    cases hd with
    | @app _ _ _ σ _ f _ hM _ =>
      obtain ⟨σs, u₀, hlu, hlen⟩ := ih (σ ⤳ τ) f hM
      have harr : arrList (σs ++ [σ]) τ = arrList σs (σ ⤳ τ) := by
        rw [arrList_append, arrList_cons, arrList_nil]
      have hex : ∃ u' : FullModel D (arrList (σs ++ [σ]) τ),
          ρ x = some ⟨arrList (σs ++ [σ]) τ, u'⟩ := by
        rw [harr]; exact ⟨u₀, hlu⟩
      obtain ⟨u', hlu'⟩ := hex
      exact ⟨σs ++ [σ], u', hlu', by simp [hlen]⟩

/-! ### Partial Finite Functions and $\lambda$-Definability (`rem:G`, `prop:uniform` (4)) -/

/-- Apply an element of `FullModel D (arrN n σ τ)` to `n` arguments. -/
@[expose] def applyArrN {D : Type} {σ τ : STy} :
    ∀ {n : ℕ}, FullModel D (arrN n σ τ) → (Fin n → FullModel D σ) → FullModel D τ
  | 0, f, _ => f
  | _ + 1, f, xs => applyArrN (f (xs 0)) (fun i ↦ xs i.succ)

/-- Apply an element of `FullModel D (sigmaType L iota)` to `L` rule functions and the four
base arguments `(z_0, z_1, z_*, p_0)`. -/
@[expose] def applySigmaModel {D : Type} {L : ℕ}
    (f : FullModel D (sigmaType L iota))
    (rVals : Fin L → FullModel D (tyR iota))
    (z0Val : FullModel D (tyZ0 iota))
    (z1Val : FullModel D (tyZ1 iota))
    (zStarVal : FullModel D (tyZStar iota))
    (p0Val : FullModel D (tyP iota)) : D :=
  applyArrN f rVals z0Val z1Val zStarVal p0Val

/-- Input argument tuple for a finite function of type `sigmaType L iota` over `D`. -/
@[ext]
structure SigmaModelInput (D : Type) (L : ℕ) where
  /-- Interpretations of the `L` rule variables `r_0, ..., r_{L-1}`. -/
  rVals : Fin L → FullModel D (tyR iota)
  /-- Interpretation of `z_0`. -/
  z0Val : FullModel D (tyZ0 iota)
  /-- Interpretation of `z_1`. -/
  z1Val : FullModel D (tyZ1 iota)
  /-- Interpretation of `z_*`. -/
  zStarVal : FullModel D (tyZStar iota)
  /-- Interpretation of the initial position variable `p_0`. -/
  p0Val : FullModel D (tyP iota)

/-- A partial finite function specification of type `sigmaType L iota` over a finite base domain
`D`, given as a finite list of `(input, expectedOutput)` pairs (matching Remark `rem:G`). -/
@[ext]
structure PartialFiniteFun (D : Type) [Fintype D] (L : ℕ) where
  /-- Finite graph table of `(input, expectedOutput)` entries. -/
  table : List (SigmaModelInput D L × D)

/-- A partial finite function `F` over a finite base domain `D` is $\lambda$-definable iff there is
a closed simply typed $\lambda$-term of type `sigmaType L iota` whose denotation in `FullModel D`
agrees with every entry of `F.table`. -/
@[expose] def PartialLambdaDefinable {D : Type} [Fintype D] {L : ℕ}
    (F : PartialFiniteFun D L) : Prop :=
  ∃ M : LTerm, HasType [] M (sigmaType L iota) ∧
    ∃ f : FullModel D (sigmaType L iota),
      Denotes D (fun _ ↦ none) M (sigmaType L iota) f ∧
      ∀ entry ∈ F.table,
        applySigmaModel f entry.1.rVals entry.1.z0Val entry.1.z1Val
          entry.1.zStarVal entry.1.p0Val = entry.2

/-! ### Connecting `closeList (shapeVars L)` to `semEnvFromInput` -/

/-- Semantic environment built from a `SigmaModelInput` and `m` position functions `p_j`. -/
@[expose] def semEnvFromInput {D : Type} {L : ℕ} (inp : SigmaModelInput D L)
    (pVals : ℕ → FullModel D (tyP iota)) (m : ℕ) : SemEnv D := fun x ↦
  if 5 ≤ x ∧ x % 2 = 1 ∧ (x - 5) / 2 < m then
    some ⟨tyP iota, pVals ((x - 5) / 2)⟩
  else if hr : 4 ≤ x ∧ x % 2 = 0 ∧ (x - 4) / 2 < L then
    some ⟨tyR iota, inp.rVals ⟨(x - 4) / 2, hr.2.2⟩⟩
  else if x = varZ0 then some ⟨tyZ0 iota, inp.z0Val⟩
  else if x = varZ1 then some ⟨tyZ1 iota, inp.z1Val⟩
  else if x = varZStar then some ⟨tyZStar iota, inp.zStarVal⟩
  else none

theorem semEnvFromInput_varP {D : Type} {L m j : ℕ} (hj : j < m)
    (inp : SigmaModelInput D L) (pVals : ℕ → FullModel D (tyP iota)) :
    semEnvFromInput inp pVals m (varP j) = some ⟨tyP iota, pVals j⟩ := by
  have hp := varP_spec j
  have h1 : 5 ≤ varP j ∧ varP j % 2 = 1 ∧ (varP j - 5) / 2 < m := by omega
  simp only [semEnvFromInput, h1, and_self, ↓reduceIte]
  rw [hp.2.2]

theorem semEnvFromInput_varR {D : Type} {L m k : ℕ} (hk : k < L)
    (inp : SigmaModelInput D L) (pVals : ℕ → FullModel D (tyP iota)) :
    semEnvFromInput inp pVals m (varR k) = some ⟨tyR iota, inp.rVals ⟨k, hk⟩⟩ := by
  have hr := varR_spec k
  have h2 : 4 ≤ varR k ∧ varR k % 2 = 0 ∧ (varR k - 4) / 2 < L := by omega
  simp only [semEnvFromInput, h2, Nat.zero_ne_one, false_and, and_false, and_self,
    ↓reduceIte, ↓reduceDIte]
  have hidx : (⟨(varR k - 4) / 2, h2.2.2⟩ : Fin L) = ⟨k, hk⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx]

theorem semEnvFromInput_varZ0 {D : Type} {L m : ℕ}
    (inp : SigmaModelInput D L) (pVals : ℕ → FullModel D (tyP iota)) :
    semEnvFromInput inp pVals m varZ0 = some ⟨tyZ0 iota, inp.z0Val⟩ := by
  have := varBase_lt_four
  unfold semEnvFromInput
  split_ifs <;> (first | rfl | omega)

theorem semEnvFromInput_varZ1 {D : Type} {L m : ℕ}
    (inp : SigmaModelInput D L) (pVals : ℕ → FullModel D (tyP iota)) :
    semEnvFromInput inp pVals m varZ1 = some ⟨tyZ1 iota, inp.z1Val⟩ := by
  have := varBase_lt_four
  unfold semEnvFromInput
  split_ifs <;> (first | rfl | omega | exact absurd ‹_› varZ1_ne_varZ0)

theorem semEnvFromInput_varZStar {D : Type} {L m : ℕ}
    (inp : SigmaModelInput D L) (pVals : ℕ → FullModel D (tyP iota)) :
    semEnvFromInput inp pVals m varZStar = some ⟨tyZStar iota, inp.zStarVal⟩ := by
  have := varBase_lt_four
  unfold semEnvFromInput
  split_ifs <;>
    (first | rfl | omega | exact absurd ‹_› varZStar_ne_varZ0 | exact absurd ‹_› varZStar_ne_varZ1)

theorem semEnvFromInput_update_varP {D : Type} {L m : ℕ}
    (inp : SigmaModelInput D L) (pVals : ℕ → FullModel D (tyP iota))
    (v : FullModel D (tyP iota)) :
    Function.update (semEnvFromInput inp pVals m) (varP m) (some ⟨tyP iota, v⟩) =
      semEnvFromInput inp (Function.update pVals m v) (m + 1) := by
  funext x
  by_cases hx : x = varP m
  · subst hx
    rw [Function.update_self, semEnvFromInput_varP (Nat.lt_succ_self m), Function.update_self]
  · rw [Function.update_of_ne hx]
    unfold semEnvFromInput
    by_cases hp : 5 ≤ x ∧ x % 2 = 1 ∧ (x - 5) / 2 < m
    · have hp' : 5 ≤ x ∧ x % 2 = 1 ∧ (x - 5) / 2 < m + 1 := ⟨hp.1, hp.2.1, by omega⟩
      have hne : (x - 5) / 2 ≠ m := by omega
      simp only [hp, hp', Function.update_of_ne hne]
    · have hp' : ¬ (5 ≤ x ∧ x % 2 = 1 ∧ (x - 5) / 2 < m + 1) := by
        intro hc; apply hp; refine ⟨hc.1, hc.2.1, ?_⟩
        have hne : (x - 5) / 2 ≠ m := fun heq ↦ hx (by have := varP_spec m; omega)
        omega
      simp only [hp, hp', ↓reduceIte]

theorem semEnvFromInput_congr {D : Type} {L m : ℕ}
    {inp₁ inp₂ : SigmaModelInput D L} {pVals₁ pVals₂ : ℕ → FullModel D (tyP iota)}
    (hr : inp₁.rVals = inp₂.rVals) (hz0 : inp₁.z0Val = inp₂.z0Val)
    (hz1 : inp₁.z1Val = inp₂.z1Val) (hzs : inp₁.zStarVal = inp₂.zStarVal)
    (hp : ∀ j < m, pVals₁ j = pVals₂ j) :
    semEnvFromInput inp₁ pVals₁ m = semEnvFromInput inp₂ pVals₂ m := by
  funext x
  unfold semEnvFromInput
  split_ifs with h1 h2
  · rw [hp _ h1.2.2]
  · rw [hr]
  · rw [hz0]
  · rw [hz1]
  · rw [hzs]
  · rfl

private lemma denotes_closeList_arrN {D : Type} {σ τ : STy} :
    ∀ (n : ℕ) (xs : List ℕ) (M : LTerm) (ρ : SemEnv D) (f : FullModel D (arrN n σ τ))
      (vals : Fin n → FullModel D σ),
      xs.length = n → M.LC →
      Denotes D ρ (closeList xs M) (arrN n σ τ) f →
      Denotes D (List.foldl (fun (env : SemEnv D) (p : ℕ × FullModel D σ) ↦
          Function.update env p.1 (some ⟨σ, p.2⟩)) ρ
          (xs.zip (List.ofFn vals))) M τ (applyArrN f vals) := by
  intro n
  induction n with
  | zero =>
    intro xs M ρ f vals hlen _ h
    cases xs with
    | cons _ _ => simp at hlen
    | nil => exact h
  | succ n ih =>
    intro xs M ρ f vals hlen hLC h
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hcl_lc : (closeList xs M).LC := closeList_lc xs hLC
      have hopen : ((closeList xs M) ^* x) ^ fvar x = closeList xs M := by
        rw [close_open_to_subst _ _ _ hcl_lc (LC.fvar x), subst_refl]
      have hstep := denotes_abs_open_fresh (x := x) h (by simp [close_var_not_fvar]) (vals 0)
      rw [hopen] at hstep
      have hih := ih xs M (Function.update ρ x (some ⟨σ, vals 0⟩)) (f (vals 0))
        (fun i ↦ vals i.succ) hlen hLC hstep
      simpa [List.ofFn_succ, applyArrN] using hih

private lemma foldl_update_varR {D : Type} :
    ∀ (L : ℕ) (rVals : Fin L → FullModel D (tyR iota)) (x : ℕ),
      List.foldl (fun (env : SemEnv D) (p : ℕ × FullModel D (tyR iota)) ↦
          Function.update env p.1 (some ⟨tyR iota, p.2⟩))
        (fun _ ↦ none) (((List.range L).map varR).zip (List.ofFn rVals)) x =
      if hr : 4 ≤ x ∧ x % 2 = 0 ∧ (x - 4) / 2 < L then
        some ⟨tyR iota, rVals ⟨(x - 4) / 2, hr.2.2⟩⟩
      else none := by
  intro L
  induction L with
  | zero => intro rVals x; simp
  | succ L ih =>
    intro rVals x
    have hzip : ((List.range (L + 1)).map varR).zip (List.ofFn rVals) =
        ((List.range L).map varR).zip (List.ofFn fun i : Fin L ↦ rVals i.castSucc) ++
          [(varR L, rVals (Fin.last L))] := by
      have hof : List.ofFn rVals =
          List.ofFn (fun i : Fin L ↦ rVals i.castSucc) ++ [rVals (Fin.last L)] := by
        apply List.ext_getElem
        · simp
        · intro i h1 _
          rw [List.getElem_ofFn]
          by_cases hi : i < L
          · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]; rfl
          · have heq : i = L := by simp at h1; omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            simp [Fin.last]
      rw [List.range_succ, List.map_append, List.map_singleton, hof,
        List.zip_append (by simp)]
      rfl
    rw [hzip, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hx : x = varR L
    · subst hx
      rw [Function.update_self]
      have hr := varR_spec L
      have hcond : 4 ≤ varR L ∧ varR L % 2 = 0 ∧ (varR L - 4) / 2 < L + 1 := by omega
      have hidx : (⟨(varR L - 4) / 2, hcond.2.2⟩ : Fin (L + 1)) = Fin.last L :=
        Fin.ext (by simp only [Fin.val_last]; omega)
      simp [hcond, hidx]
    · rw [Function.update_of_ne hx, ih (fun i ↦ rVals i.castSucc) x]
      by_cases h1 : 4 ≤ x ∧ x % 2 = 0 ∧ (x - 4) / 2 < L
      · have h2 : 4 ≤ x ∧ x % 2 = 0 ∧ (x - 4) / 2 < L + 1 := ⟨h1.1, h1.2.1, by omega⟩
        simp only [h1, h2]; rfl
      · have h2 : ¬ (4 ≤ x ∧ x % 2 = 0 ∧ (x - 4) / 2 < L + 1) := by
          intro hc; apply h1; refine ⟨hc.1, hc.2.1, ?_⟩
          have hne : (x - 4) / 2 ≠ L := fun heq ↦ hx (by have := varR_spec L; omega)
          omega
        simp only [h1, h2, ↓reduceDIte]

/-- Peeling `closeList (shapeVars L) M₁` evaluates `M₁` in `semEnvFromInput`. -/
theorem denotes_closeList_shapeVars {D : Type} {L : ℕ} {M₁ : LTerm}
    {f : FullModel D (sigmaType L iota)} (hLC : M₁.LC)
    (h : Denotes D (fun _ ↦ none) (closeList (shapeVars L) M₁) (sigmaType L iota) f)
    (inp : SigmaModelInput D L) :
    Denotes D (semEnvFromInput inp (fun _ ↦ inp.p0Val) 1) M₁ iota
      (applySigmaModel f inp.rVals inp.z0Val inp.z1Val inp.zStarVal inp.p0Val) := by
  rw [shapeVars_eq_append, closeList_append] at h
  have h1 := denotes_closeList_arrN L ((List.range L).map varR)
    (closeList [varZ0, varZ1, varZStar, varP 0] M₁) (fun _ ↦ none) f inp.rVals
    (by simp) (closeList_lc _ hLC) h
  have hopen1 : ((closeList [varZ1, varZStar, varP 0] M₁) ^* varZ0) ^ fvar varZ0 =
      closeList [varZ1, varZStar, varP 0] M₁ := by
    rw [close_open_to_subst _ _ _ (closeList_lc _ hLC) (LC.fvar _), subst_refl]
  have h2 := denotes_abs_open_fresh (x := varZ0) h1 (by simp [close_var_not_fvar]) inp.z0Val
  rw [hopen1] at h2
  have hopen2 : ((closeList [varZStar, varP 0] M₁) ^* varZ1) ^ fvar varZ1 =
      closeList [varZStar, varP 0] M₁ := by
    rw [close_open_to_subst _ _ _ (closeList_lc _ hLC) (LC.fvar _), subst_refl]
  have h3 := denotes_abs_open_fresh (x := varZ1) h2 (by simp [close_var_not_fvar]) inp.z1Val
  rw [hopen2] at h3
  have hopen3 : ((closeList [varP 0] M₁) ^* varZStar) ^ fvar varZStar =
      closeList [varP 0] M₁ := by
    rw [close_open_to_subst _ _ _ (closeList_lc _ hLC) (LC.fvar _), subst_refl]
  have h4 := denotes_abs_open_fresh (x := varZStar) h3 (by simp [close_var_not_fvar]) inp.zStarVal
  rw [hopen3] at h4
  have hopen4 : (M₁ ^* varP 0) ^ fvar (varP 0) = M₁ := by
    rw [close_open_to_subst _ _ _ hLC (LC.fvar _), subst_refl]
  have h5 := denotes_abs_open_fresh (x := varP 0) h4 (by simp [close_var_not_fvar]) inp.p0Val
  simp only [closeList_nil] at h5
  rw [hopen4] at h5
  have henv_eq :
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (List.foldl (fun (env : SemEnv D) (p : ℕ × FullModel D (tyR iota)) ↦
                  Function.update env p.1 (some ⟨tyR iota, p.2⟩))
                (fun _ ↦ none) (((List.range L).map varR).zip (List.ofFn inp.rVals)))
              varZ0 (some ⟨tyZ0 iota, inp.z0Val⟩))
            varZ1 (some ⟨tyZ1 iota, inp.z1Val⟩))
          varZStar (some ⟨tyZStar iota, inp.zStarVal⟩))
        (varP 0) (some ⟨tyP iota, inp.p0Val⟩) =
      semEnvFromInput inp (fun _ ↦ inp.p0Val) 1 := by
    funext x
    by_cases hp : x = varP 0
    · subst hp; rw [Function.update_self, semEnvFromInput_varP Nat.one_pos]
    · rw [Function.update_of_ne hp]
      by_cases hzs : x = varZStar
      · subst hzs; rw [Function.update_self, semEnvFromInput_varZStar]
      · rw [Function.update_of_ne hzs]
        by_cases hz1 : x = varZ1
        · subst hz1; rw [Function.update_self, semEnvFromInput_varZ1]
        · rw [Function.update_of_ne hz1]
          by_cases hz0 : x = varZ0
          · subst hz0; rw [Function.update_self, semEnvFromInput_varZ0]
          · rw [Function.update_of_ne hz0, foldl_update_varR]
            unfold semEnvFromInput
            have hnp : ¬ (5 ≤ x ∧ x % 2 = 1 ∧ (x - 5) / 2 < 1) := by
              intro hc; exact hp (by have := varP_spec 0; omega)
            simp only [hnp, hz0, hz1, hzs, ↓reduceIte]
  rw [henv_eq] at h5
  exact h5

/-! ### Finite-Model Functions from Remark `rem:G` and Definition `def:H` -/

/-- Element `0` of `Fin (K + 5)`. -/
@[expose] def dZero (K : ℕ) : Fin (K + 5) := ⟨0, by omega⟩

/-- Element `1` of `Fin (K + 5)`. -/
@[expose] def dOne (K : ℕ) : Fin (K + 5) := ⟨1, by omega⟩

/-- Element `$` of `Fin (K + 5)`. -/
@[expose] def dDollar (K : ℕ) : Fin (K + 5) := ⟨symDollar K, by have := sym_order K; omega⟩

/-- Element `•` of `Fin (K + 5)`. -/
@[expose] def dBullet (K : ℕ) : Fin (K + 5) := ⟨symBullet K, by have := sym_order K; omega⟩

/-- Element `⊤` of `Fin (K + 5)`. -/
@[expose] def dTop (K : ℕ) : Fin (K + 5) := ⟨symTop K, by have := sym_order K; omega⟩

/-- Element `⊥` of `Fin (K + 5)`. -/
@[expose] def dBot (K : ℕ) : Fin (K + 5) := ⟨symBot K, by have := sym_order K; omega⟩

/-- Finite function realizing `δ_i` (`⊤ ↦ i`, else `⊥`) from Remark `rem:G`. -/
@[expose] def semDelta (K : ℕ) (i : Fin (K + 5)) : FullModel (Fin (K + 5)) (tyP iota) :=
  fun x ↦ if x.1 = symTop K then i else dBot K

/-- Finite function realizing `H_R` from Definition `def:H`. -/
@[expose] def semHR (K : ℕ) : FullModel (Fin (K + 5)) (tyR iota) :=
  fun h x ↦ if (h (dTop K)).1 = symBullet K ∧ x.1 = 1 then dOne K else dBot K

/-- Finite function realizing `H_0` from Definition `def:H`. -/
@[expose] def semH0 (K : ℕ) : FullModel (Fin (K + 5)) (tyZ0 iota) :=
  fun _ x ↦ if x.1 = 1 then dDollar K else dBot K

/-- Finite function realizing `H_*` from Definition `def:H`. -/
@[expose] def semHStar (K : ℕ) : FullModel (Fin (K + 5)) (tyZStar iota) :=
  fun _ g ↦ if (g (semDelta K (dBullet K))).1 = symDollar K then dDollar K else dBot K

/-- Finite function realizing `G_{ab ⇒ cd}` from Remark `rem:G` and Definition `def:G`. -/
@[expose] def semGR (K : ℕ) (r : SSTSRule) (ha : r.a ≤ K) (hb : r.b ≤ K) :
    FullModel (Fin (K + 5)) (tyR iota) :=
  fun h x ↦ ⟨evalGR K r (h (dTop K)).1 x.1, evalGR_lt ha hb x.2⟩

/-- Finite function realizing `G_0` from Remark `rem:G` and Definition `def:G`. -/
@[expose] def semG0 (K : ℕ) (hK : 1 ≤ K) : FullModel (Fin (K + 5)) (tyZ0 iota) :=
  fun h x ↦ ⟨evalG0 K (h (dTop K)).1 x.1, evalG0_lt hK⟩

/-- Finite function realizing `G_*` from Remark `rem:G` and Definition `def:G`. -/
@[expose] def semGStar (K : ℕ) (hK : 1 ≤ K) : FullModel (Fin (K + 5)) (tyZStar iota) :=
  fun h g ↦
    ⟨evalGStar K (h (dTop K)).1
        (g (semDelta K (dBullet K))).1
        (g (semDelta K (dZero K))).1
        (g (semDelta K (dOne K))).1,
      evalGStar_lt hK⟩

/-- Syntactic shape-enforcing semantic input tuple `in_H` for an SSTS `R`. -/
@[expose] def inputH (R : SSTS) : SigmaModelInput (Fin (maxSymbol R + 5)) R.length where
  rVals := fun _ ↦ semHR (maxSymbol R)
  z0Val := semH0 (maxSymbol R)
  z1Val := dOne (maxSymbol R)
  zStarVal := semHStar (maxSymbol R)
  p0Val := semDelta (maxSymbol R) (dBullet (maxSymbol R))

/-- Semantic rewriting input tuple `in_G(p0)` for an SSTS `R` with initial position symbol `p0`. -/
@[expose] def inputG (R : SSTS) (p0 : Fin (maxSymbol R + 5)) :
    SigmaModelInput (Fin (maxSymbol R + 5)) R.length where
  rVals := fun k ↦
    let hbd := rule_le_maxSymbol (List.getElem_mem k.2)
    semGR (maxSymbol R) R[k.1] hbd.1 hbd.2.1
  z0Val := semG0 (maxSymbol R) (maxSymbol_pos R)
  z1Val := dOne (maxSymbol R)
  zStarVal := semGStar (maxSymbol R) (maxSymbol_pos R)
  p0Val := semDelta (maxSymbol R) p0

/-- The 4-entry partial finite function `F_R` over the finite domain `Fin (maxSymbol R + 5)`
associated to an SSTS `R` (Remark `rem:G`, Proposition `prop:uniform` (4)). -/
@[expose] def uniformFiniteFun (R : SSTS) :
    PartialFiniteFun (Fin (maxSymbol R + 5)) R.length where
  table :=
    [(inputH R, dDollar (maxSymbol R)),
     (inputG R (dBullet (maxSymbol R)), dDollar (maxSymbol R)),
     (inputG R (dOne (maxSymbol R)), dZero (maxSymbol R)),
     (inputG R (dZero (maxSymbol R)), dOne (maxSymbol R))]

@[simp] theorem dZero_val (K : ℕ) : (dZero K).1 = 0 := rfl
@[simp] theorem dOne_val (K : ℕ) : (dOne K).1 = 1 := rfl
@[simp] theorem dDollar_val (K : ℕ) : (dDollar K).1 = symDollar K := rfl
@[simp] theorem dBullet_val (K : ℕ) : (dBullet K).1 = symBullet K := rfl
@[simp] theorem dTop_val (K : ℕ) : (dTop K).1 = symTop K := rfl
@[simp] theorem dBot_val (K : ℕ) : (dBot K).1 = symBot K := rfl

@[simp] theorem semDelta_dTop (K : ℕ) (i : Fin (K + 5)) : semDelta K i (dTop K) = i := by
  change (if (dTop K).1 = symTop K then i else dBot K) = i
  simp

theorem semHR_val (K : ℕ) (h : FullModel (Fin (K + 5)) (tyP iota)) (x : Fin (K + 5)) :
    (semHR K h x).1 = if (h (dTop K)).1 = symBullet K ∧ x.1 = 1 then 1 else symBot K := by
  change (if (h (dTop K)).1 = symBullet K ∧ x.1 = 1 then dOne K else dBot K).1 = _
  split_ifs <;> rfl

theorem semH0_val (K : ℕ) (h : FullModel (Fin (K + 5)) (tyP iota)) (x : Fin (K + 5)) :
    (semH0 K h x).1 = if x.1 = 1 then symDollar K else symBot K := by
  change (if x.1 = 1 then dDollar K else dBot K).1 = _
  split_ifs <;> rfl

theorem semHStar_val (K : ℕ) (h : FullModel (Fin (K + 5)) (tyP iota))
    (g : FullModel (Fin (K + 5)) (tyP iota ⤳ iota)) :
    (semHStar K h g).1 =
      if (g (semDelta K (dBullet K))).1 = symDollar K then symDollar K else symBot K := by
  change (if (g (semDelta K (dBullet K))).1 = symDollar K then dDollar K else dBot K).1 = _
  split_ifs <;> rfl

theorem semGR_val {K : ℕ} {r : SSTSRule} (ha : r.a ≤ K) (hb : r.b ≤ K)
    (h : FullModel (Fin (K + 5)) (tyP iota)) (x : Fin (K + 5)) :
    (semGR K r ha hb h x).1 = evalGR K r (h (dTop K)).1 x.1 := rfl

theorem semG0_val {K : ℕ} (hK : 1 ≤ K) (h : FullModel (Fin (K + 5)) (tyP iota))
    (x : Fin (K + 5)) : (semG0 K hK h x).1 = evalG0 K (h (dTop K)).1 x.1 := rfl

theorem semGStar_val {K : ℕ} (hK : 1 ≤ K) (h : FullModel (Fin (K + 5)) (tyP iota))
    (g : FullModel (Fin (K + 5)) (tyP iota ⤳ iota)) :
    (semGStar K hK h g).1 = evalGStar K (h (dTop K)).1
      (g (semDelta K (dBullet K))).1 (g (semDelta K (dZero K))).1
      (g (semDelta K (dOne K))).1 := rfl

theorem inputH_rVals (R : SSTS) (k : Fin R.length) : (inputH R).rVals k = semHR (maxSymbol R) := rfl
theorem inputH_z0Val (R : SSTS) : (inputH R).z0Val = semH0 (maxSymbol R) := rfl
theorem inputH_z1Val (R : SSTS) : (inputH R).z1Val = dOne (maxSymbol R) := rfl
theorem inputH_zStarVal (R : SSTS) : (inputH R).zStarVal = semHStar (maxSymbol R) := rfl
theorem inputH_p0Val (R : SSTS) :
    (inputH R).p0Val = semDelta (maxSymbol R) (dBullet (maxSymbol R)) := rfl

theorem inputG_rVals (R : SSTS) (p0 : Fin (maxSymbol R + 5)) (k : Fin R.length) :
    (inputG R p0).rVals k =
      semGR (maxSymbol R) R[k.1] (rule_le_maxSymbol (List.getElem_mem k.2)).1
        (rule_le_maxSymbol (List.getElem_mem k.2)).2.1 := rfl
theorem inputG_z0Val (R : SSTS) (p0 : Fin (maxSymbol R + 5)) :
    (inputG R p0).z0Val = semG0 (maxSymbol R) (maxSymbol_pos R) := rfl
theorem inputG_z1Val (R : SSTS) (p0 : Fin (maxSymbol R + 5)) :
    (inputG R p0).z1Val = dOne (maxSymbol R) := rfl
theorem inputG_zStarVal (R : SSTS) (p0 : Fin (maxSymbol R + 5)) :
    (inputG R p0).zStarVal = semGStar (maxSymbol R) (maxSymbol_pos R) := rfl
theorem inputG_p0Val (R : SSTS) (p0 : Fin (maxSymbol R + 5)) :
    (inputG R p0).p0Val = semDelta (maxSymbol R) p0 := rfl

theorem uniformFiniteFun_table (R : SSTS) :
    (uniformFiniteFun R).table =
      [(inputH R, dDollar (maxSymbol R)),
       (inputG R (dBullet (maxSymbol R)), dDollar (maxSymbol R)),
       (inputG R (dOne (maxSymbol R)), dZero (maxSymbol R)),
       (inputG R (dZero (maxSymbol R)), dOne (maxSymbol R))] := rfl

/-! ### Syntactic Shape Soundness under `inputH R` -/

private lemma semDelta_val_ne {K c : ℕ} (b a : Fin (K + 5))
    (h1 : b.1 ≠ c) (h2 : symBot K ≠ c) : (semDelta K b a).1 ≠ c := by
  unfold semDelta; by_cases h : a.1 = symTop K <;> simp [h, dBot, h1, h2]

private lemma semHR_val_ne {K c : ℕ} (h : FullModel (Fin (K + 5)) (tyP iota)) (x : Fin (K + 5))
    (h1 : 1 ≠ c) (h2 : symBot K ≠ c) : (semHR K h x).1 ≠ c := by
  unfold semHR; by_cases hc : (h (dTop K)).1 = symBullet K ∧ x.1 = 1 <;>
    simp [hc, dOne, dBot, h1, h2]

private lemma semH0_val_ne {K c : ℕ} (h : FullModel (Fin (K + 5)) (tyP iota)) (x : Fin (K + 5))
    (h1 : symDollar K ≠ c) (h2 : symBot K ≠ c) : (semH0 K h x).1 ≠ c := by
  unfold semH0; by_cases hc : x.1 = 1 <;> simp [hc, dDollar, dBot, h1, h2]

private lemma semHStar_val_ne {K c : ℕ} (h : FullModel (Fin (K + 5)) (tyP iota))
    (g : FullModel (Fin (K + 5)) (tyP iota) → Fin (K + 5))
    (h1 : symDollar K ≠ c) (h2 : symBot K ≠ c) : (semHStar K h g).1 ≠ c := by
  unfold semHStar; by_cases hc : (g (semDelta K (dBullet K))).1 = symDollar K <;>
    simp [hc, dDollar, dBot, h1, h2]

private lemma semDelta_val_eq_bullet {K : ℕ} (a : Fin (K + 5))
    (hv : (semDelta K (dBullet K) a).1 = symBullet K) : a.1 = symTop K := by
  unfold semDelta at hv; by_cases h : a.1 = symTop K
  · exact h
  · have := sym_order K; simp only [h, ↓reduceIte, dBot_val] at hv; omega

private lemma semHR_val_eq_one {K : ℕ} (hK : 1 ≤ K)
    (h : FullModel (Fin (K + 5)) (tyP iota)) (x : Fin (K + 5))
    (hv : (semHR K h x).1 = 1) : (h (dTop K)).1 = symBullet K ∧ x.1 = 1 := by
  unfold semHR at hv; by_cases hc : (h (dTop K)).1 = symBullet K ∧ x.1 = 1
  · exact hc
  · have := sym_order K; simp only [hc, ↓reduceIte, dBot_val] at hv; omega

private lemma semH0_val_eq_dollar {K : ℕ} (h : FullModel (Fin (K + 5)) (tyP iota))
    (x : Fin (K + 5)) (hv : (semH0 K h x).1 = symDollar K) : x.1 = 1 := by
  unfold semH0 at hv; by_cases hc : x.1 = 1
  · exact hc
  · have := sym_order K; simp only [hc, ↓reduceIte, dBot_val] at hv; omega

private lemma semHStar_val_eq_dollar {K : ℕ} (h : FullModel (Fin (K + 5)) (tyP iota))
    (g : FullModel (Fin (K + 5)) (tyP iota) → Fin (K + 5))
    (hv : (semHStar K h g).1 = symDollar K) :
    (g (semDelta K (dBullet K))).1 = symDollar K := by
  change (if (g (semDelta K (dBullet K))).1 = symDollar K then dDollar K else dBot K).1 =
    symDollar K at hv
  split_ifs at hv with hc
  · exact hc
  · have := sym_order K; simp only [dBot_val] at hv; omega

/-- The `m`-variable syntactic shape semantic environment `semEnvH R m`. -/
abbrev semEnvH (R : SSTS) (m : ℕ) : SemEnv (Fin (maxSymbol R + 5)) :=
  semEnvFromInput (inputH R) (fun _ ↦ semDelta (maxSymbol R) (dBullet (maxSymbol R))) m

theorem semEnvH_eq (R : SSTS) (m : ℕ) :
    semEnvH R m =
      semEnvFromInput (inputH R) (fun _ ↦ semDelta (maxSymbol R) (dBullet (maxSymbol R))) m := rfl

private lemma semEnvH_cases (R : SSTS) (m x : ℕ) {τ : STy}
    {v : FullModel (Fin (maxSymbol R + 5)) τ}
    (h : semEnvH R m x = some ⟨τ, v⟩) :
    (∃ j < m, x = varP j ∧
      (⟨τ, v⟩ : Σ s, FullModel (Fin (maxSymbol R + 5)) s) =
        ⟨tyP iota, semDelta (maxSymbol R) (dBullet (maxSymbol R))⟩) ∨
    (∃ k < R.length, x = varR k ∧
      (⟨τ, v⟩ : Σ s, FullModel (Fin (maxSymbol R + 5)) s) =
        ⟨tyR iota, semHR (maxSymbol R)⟩) ∨
    (x = varZ0 ∧
      (⟨τ, v⟩ : Σ s, FullModel (Fin (maxSymbol R + 5)) s) =
        ⟨tyZ0 iota, semH0 (maxSymbol R)⟩) ∨
    (x = varZ1 ∧
      (⟨τ, v⟩ : Σ s, FullModel (Fin (maxSymbol R + 5)) s) =
        ⟨tyZ1 iota, dOne (maxSymbol R)⟩) ∨
    (x = varZStar ∧
      (⟨τ, v⟩ : Σ s, FullModel (Fin (maxSymbol R + 5)) s) =
        ⟨tyZStar iota, semHStar (maxSymbol R)⟩) := by
  unfold semEnvH semEnvFromInput at h
  split_ifs at h with hp hr hz0 hz1 hzs
  · exact Or.inl ⟨(x - 5) / 2, hp.2.2, by have := varP_spec ((x - 5) / 2); omega,
      (Option.some.inj h).symm⟩
  · exact Or.inr (Or.inl ⟨(x - 4) / 2, hr.2.2, by have := varR_spec ((x - 4) / 2); omega,
      (Option.some.inj h).symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hz0, (Option.some.inj h).symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz1, (Option.some.inj h).symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hzs, (Option.some.inj h).symm⟩)))

private lemma arrList_eq_tyP_iota {σs : List STy} (h : arrList σs iota = tyP iota) :
    σs.length = 1 := by
  cases σs with
  | nil => simp [tyP_eq] at h
  | cons _ t1 => cases t1 <;> simp [tyP_eq] at h ⊢

private lemma arrList_eq_ty2_iota {σs : List STy} {α β : STy}
    (h : arrList σs iota = (α ⤳ β ⤳ iota)) : σs.length = 2 := by
  cases σs with
  | nil => simp at h
  | cons _ t1 => cases t1 with
    | nil => simp at h
    | cons _ t2 => cases t2 <;> simp at h ⊢

private lemma arrList_eq_iota {σs : List STy} (h : arrList σs iota = iota) : σs.length = 0 := by
  cases σs <;> simp at h ⊢

private lemma semH_fvar_multiApp_not_top {R : SSTS} {m w : ℕ} {M : LTerm}
    {v : Fin (maxSymbol R + 5)}
    (hLC : M.LC) (hnorm : IsNormal M)
    (hden : Denotes (Fin (maxSymbol R + 5))
      (Function.update (semEnvH R m) w (some ⟨iota, dTop (maxSymbol R)⟩)) M iota v)
    (hv : v.1 = symTop (maxSymbol R)) :
    M = fvar w := by
  have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
  have hs := sym_order (maxSymbol R)
  rcases hnorm.cases hLC with ⟨_, rfl, _⟩ | ⟨x, args, rfl, _⟩
  · cases hden
  · obtain ⟨σs, u₀, hlu, hlen⟩ := denotes_multiApp_fvar_head args iota v hden
    by_cases hxw : x = w
    · subst hxw
      simp only [Function.update_self, Option.some.injEq] at hlu
      have h0 : σs.length = 0 := arrList_eq_iota (Sigma.mk.inj hlu).1.symm
      cases args with
      | nil => rfl
      | cons _ _ => simp [h0] at hlen
    · exfalso
      rw [Function.update_of_ne hxw] at hlu
      rcases semEnvH_cases R m x hlu with
          ⟨j, _, _, heq⟩ | ⟨k, _, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · have h1 : σs.length = 1 := arrList_eq_tyP_iota (Sigma.mk.inj heq).1
        cases args with
        | nil => simp [h1] at hlen
        | cons A t1 => cases t1 with
          | cons _ _ => simp [h1] at hlen
          | nil =>
            simp only [multiApp] at hden
            cases hden with | app hF _ => cases hF with | fvar hlu' =>
              rw [Function.update_of_ne hxw, hlu] at hlu'
              have hEq := (Option.some.inj hlu').symm.trans heq
              injection hEq with hty hval; injection hty with hs' _; subst hs'
              have hf := eq_of_heq hval; subst hf
              exact semDelta_val_ne _ _ (by rw [dBullet_val]; omega) (by omega) hv
      · have h2 : σs.length = 2 := arrList_eq_ty2_iota (Sigma.mk.inj heq).1
        cases args with
        | nil => simp [h2] at hlen
        | cons A t1 => cases t1 with
          | nil => simp [h2] at hlen
          | cons B t2 => cases t2 with
            | cons _ _ => simp [h2] at hlen
            | nil =>
              simp only [multiApp] at hden
              cases hden with | app h1 _ => cases h1 with | app hF _ => cases hF with | fvar hlu' =>
                rw [Function.update_of_ne hxw, hlu] at hlu'
                have hEq := (Option.some.inj hlu').symm.trans heq
                injection hEq with hty hval; injection hty with hs1 hr; injection hr with hs2 _
                subst hs1; subst hs2; have hf := eq_of_heq hval; subst hf
                exact semHR_val_ne _ _ (by omega) (by omega) hv
      · have h2 : σs.length = 2 := arrList_eq_ty2_iota (Sigma.mk.inj heq).1
        cases args with
        | nil => simp [h2] at hlen
        | cons A t1 => cases t1 with
          | nil => simp [h2] at hlen
          | cons B t2 => cases t2 with
            | cons _ _ => simp [h2] at hlen
            | nil =>
              simp only [multiApp] at hden
              cases hden with | app h1 _ => cases h1 with | app hF _ => cases hF with | fvar hlu' =>
                rw [Function.update_of_ne hxw, hlu] at hlu'
                have hEq := (Option.some.inj hlu').symm.trans heq
                injection hEq with hty hval; injection hty with hs1 hr; injection hr with hs2 _
                subst hs1; subst hs2; have hf := eq_of_heq hval; subst hf
                exact semH0_val_ne _ _ (by omega) (by omega) hv
      · have h0 : σs.length = 0 := arrList_eq_iota (Sigma.mk.inj heq).1
        cases args with
        | cons _ _ => simp [h0] at hlen
        | nil =>
          cases hden with | fvar hlu' =>
            rw [Function.update_of_ne hxw, hlu] at hlu'
            have hEq := (Option.some.inj hlu').symm.trans heq
            have hf := eq_of_heq (Sigma.mk.inj hEq).2; subst hf
            rw [dOne_val] at hv; omega
      · have h2 : σs.length = 2 := arrList_eq_ty2_iota (Sigma.mk.inj heq).1
        cases args with
        | nil => simp [h2] at hlen
        | cons A t1 => cases t1 with
          | nil => simp [h2] at hlen
          | cons B t2 => cases t2 with
            | cons _ _ => simp [h2] at hlen
            | nil =>
              simp only [multiApp] at hden
              cases hden with | app h1 _ => cases h1 with | app hF _ => cases hF with | fvar hlu' =>
                rw [Function.update_of_ne hxw, hlu] at hlu'
                have hEq := (Option.some.inj hlu').symm.trans heq
                injection hEq with hty hval; injection hty with hs1 hr; injection hr with hs2 _
                subst hs1; subst hs2; have hf := eq_of_heq hval; subst hf
                exact semHStar_val_ne _ _ (by omega) (by omega) hv

private lemma semH_arg_eq_bullet {R : SSTS} {m : ℕ} {A : LTerm}
    {h : FullModel (Fin (maxSymbol R + 5)) (tyP iota)}
    (hLC : A.LC) (hnorm : IsNormal A)
    (hden : Denotes (Fin (maxSymbol R + 5)) (semEnvH R m) A (tyP iota) h)
    (hb : (h (dTop (maxSymbol R))).1 = symBullet (maxSymbol R)) :
    ∃ j < m, A = fvar (varP j) ∨ A = Term.abs (.app (fvar (varP j)) (.bvar 0)) := by
  have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
  have hs := sym_order (maxSymbol R)
  rcases hnorm.cases hLC with ⟨A₀, rfl, hA₀norm⟩ | ⟨x, args, rfl, _⟩
  · obtain ⟨w, hw⟩ := HasFresh.fresh_exists A₀.fv
    have hden' := denotes_abs_open_fresh hden hw (dTop (maxSymbol R))
    generalize hv_top : h (dTop (maxSymbol R)) = vtop at hden' hb
    have hLC' : (A₀ ^ fvar w).LC := open_lc_of_abs hLC (LC.fvar w)
    have hnorm' : IsNormal (A₀ ^ fvar w) := hA₀norm w hw
    rcases hnorm'.cases hLC' with ⟨_, hEq, _⟩ | ⟨x, args, hEq, hargs_norm⟩
    · rw [hEq] at hden'; cases hden'
    · rw [hEq] at hden'
      obtain ⟨σs, u₀, hlu, hlen⟩ := denotes_multiApp_fvar_head args iota vtop hden'
      by_cases hxw : x = w
      · exfalso; subst hxw
        simp only [Function.update_self, Option.some.injEq] at hlu
        have h0 : σs.length = 0 := arrList_eq_iota (Sigma.mk.inj hlu).1.symm
        cases args with
        | cons _ _ => simp [h0] at hlen
        | nil =>
          cases hden' with | fvar hlu' =>
            simp only [Function.update_self, Option.some.injEq] at hlu'
            have hv := eq_of_heq (Sigma.mk.inj hlu').2
            rw [← hv, dTop_val] at hb; omega
      · rw [Function.update_of_ne hxw] at hlu
        rcases semEnvH_cases R m x hlu with
            ⟨j, hjm, rfl, heq⟩ | ⟨k, _, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
        · have h1 : σs.length = 1 := arrList_eq_tyP_iota (Sigma.mk.inj heq).1
          cases args with
          | nil => simp [h1] at hlen
          | cons C t1 => cases t1 with
            | cons _ _ => simp [h1] at hlen
            | nil =>
              simp only [multiApp] at hden' hEq
              cases hden' with | app hF hC => cases hF with | fvar hlu' =>
                rw [Function.update_of_ne hxw, hlu] at hlu'
                have hEq' := (Option.some.inj hlu').symm.trans heq
                injection hEq' with hty hval; injection hty with hs' _; subst hs'
                have hf := eq_of_heq hval; subst hf
                have hCtop : _ = symTop (maxSymbol R) := semDelta_val_eq_bullet _ hb
                have hCLC : C.LC := by rw [hEq] at hLC'; cases hLC' with | app _ h => exact h
                have hCw : C = fvar w :=
                  semH_fvar_multiApp_not_top hCLC (hargs_norm C List.mem_cons_self) hC hCtop
                rw [hCw] at hEq
                have hA0eq : A₀ = .app (fvar (varP j)) (.bvar 0) := by
                  have hcl := congrArg (fun t ↦ t ^* w) hEq
                  rw [← open_close_var w A₀ hw] at hcl
                  have hne_jw : w ≠ varP j := fun c ↦ hxw c.symm
                  simpa [close, closeRec_app, closeRec_fvar, hne_jw] using hcl
                exact ⟨j, hjm, Or.inr (by rw [hA0eq])⟩
        · exfalso
          have h2 : σs.length = 2 := arrList_eq_ty2_iota (Sigma.mk.inj heq).1
          cases args with
          | nil => simp [h2] at hlen
          | cons a t1 => cases t1 with
            | nil => simp [h2] at hlen
            | cons b t2 => cases t2 with
              | cons _ _ => simp [h2] at hlen
              | nil =>
                simp only [multiApp] at hden'
                cases hden' with | app h1 _ => cases h1 with | app hF _ =>
                  cases hF with | fvar hlu' =>
                    rw [Function.update_of_ne hxw, hlu] at hlu'
                    have hEq' := (Option.some.inj hlu').symm.trans heq
                    injection hEq' with hty hval; injection hty with hs1 hr; injection hr with hs2 _
                    subst hs1; subst hs2; have hf := eq_of_heq hval; subst hf
                    exact semHR_val_ne _ _ (by omega) (by omega) hb
        · exfalso
          have h2 : σs.length = 2 := arrList_eq_ty2_iota (Sigma.mk.inj heq).1
          cases args with
          | nil => simp [h2] at hlen
          | cons a t1 => cases t1 with
            | nil => simp [h2] at hlen
            | cons b t2 => cases t2 with
              | cons _ _ => simp [h2] at hlen
              | nil =>
                simp only [multiApp] at hden'
                cases hden' with | app h1 _ => cases h1 with | app hF _ =>
                  cases hF with | fvar hlu' =>
                    rw [Function.update_of_ne hxw, hlu] at hlu'
                    have hEq' := (Option.some.inj hlu').symm.trans heq
                    injection hEq' with hty hval; injection hty with hs1 hr; injection hr with hs2 _
                    subst hs1; subst hs2; have hf := eq_of_heq hval; subst hf
                    exact semH0_val_ne _ _ (by omega) (by omega) hb
        · exfalso
          have h0 : σs.length = 0 := arrList_eq_iota (Sigma.mk.inj heq).1
          cases args with
          | cons _ _ => simp [h0] at hlen
          | nil =>
            cases hden' with | fvar hlu' =>
              rw [Function.update_of_ne hxw, hlu] at hlu'
              have hEq' := (Option.some.inj hlu').symm.trans heq
              have hf := eq_of_heq (Sigma.mk.inj hEq').2; subst hf
              rw [dOne_val] at hb; omega
        · exfalso
          have h2 : σs.length = 2 := arrList_eq_ty2_iota (Sigma.mk.inj heq).1
          cases args with
          | nil => simp [h2] at hlen
          | cons a t1 => cases t1 with
            | nil => simp [h2] at hlen
            | cons b t2 => cases t2 with
              | cons _ _ => simp [h2] at hlen
              | nil =>
                simp only [multiApp] at hden'
                cases hden' with | app h1 _ => cases h1 with | app hF _ =>
                  cases hF with | fvar hlu' =>
                    rw [Function.update_of_ne hxw, hlu] at hlu'
                    have hEq' := (Option.some.inj hlu').symm.trans heq
                    injection hEq' with hty hval; injection hty with hs1 hr; injection hr with hs2 _
                    subst hs1; subst hs2; have hf := eq_of_heq hval; subst hf
                    exact semHStar_val_ne _ _ (by omega) (by omega) hb
  · obtain ⟨σs, u₀, hlu, hlen⟩ := denotes_multiApp_fvar_head args (tyP iota) h hden
    rcases semEnvH_cases R m x hlu with
        ⟨j, hjm, rfl, heq⟩ | ⟨k, _, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · have h0 : σs.length = 0 := by
        have ht := (Sigma.mk.inj heq).1
        cases σs with
        | nil => rfl
        | cons _ t1 => cases t1 <;> simp [tyP_eq] at ht
      cases args with
      | nil => exact ⟨j, hjm, Or.inl rfl⟩
      | cons _ _ => simp [h0] at hlen
    · exfalso
      have h1 : σs.length = 1 := by
        have ht := (Sigma.mk.inj heq).1
        cases σs with
        | nil => simp [tyR_eq, tyP_eq] at ht
        | cons _ t1 => cases t1 with
          | nil => rfl
          | cons _ t2 => cases t2 <;> simp [tyR_eq, tyP_eq] at ht
      cases args with
      | nil => simp [h1] at hlen
      | cons a t1 => cases t1 with
        | cons _ _ => simp [h1] at hlen
        | nil =>
          simp only [multiApp] at hden
          cases hden with | app hF _ => cases hF with | fvar hlu' =>
            rw [hlu] at hlu'
            have hEq' := (Option.some.inj hlu').symm.trans heq
            injection hEq' with hty hval; injection hty with hs1 _; subst hs1
            have hf := eq_of_heq hval; subst hf
            exact semHR_val_ne _ _ (by omega) (by omega) hb
    · exfalso
      have h1 : σs.length = 1 := by
        have ht := (Sigma.mk.inj heq).1
        cases σs with
        | nil => simp [tyZ0_eq, tyP_eq] at ht
        | cons _ t1 => cases t1 with
          | nil => rfl
          | cons _ t2 => cases t2 <;> simp [tyZ0_eq, tyP_eq] at ht
      cases args with
      | nil => simp [h1] at hlen
      | cons a t1 => cases t1 with
        | cons _ _ => simp [h1] at hlen
        | nil =>
          simp only [multiApp] at hden
          cases hden with | app hF _ => cases hF with | fvar hlu' =>
            rw [hlu] at hlu'
            have hEq' := (Option.some.inj hlu').symm.trans heq
            injection hEq' with hty hval; injection hty with hs1 _; subst hs1
            have hf := eq_of_heq hval; subst hf
            exact semH0_val_ne _ _ (by omega) (by omega) hb
    · exfalso
      have ht := (Sigma.mk.inj heq).1
      cases σs <;> simp [tyZ1_eq, tyP_eq] at ht
    · exfalso
      have ht := (Sigma.mk.inj heq).1
      cases σs with
      | nil => simp [tyZStar_eq, tyP_eq] at ht
      | cons _ t1 => cases t1 with
        | nil => simp [tyZStar_eq, tyP_eq] at ht
        | cons _ t2 => cases t2 <;> simp [tyZStar_eq, tyP_eq] at ht

private lemma semH_inQ {R : SSTS} {m : ℕ} :
    ∀ (n : ℕ) (N : LTerm), termSize N ≤ n → N.LC → IsNormal N →
      ∀ v : Fin (maxSymbol R + 5),
        Denotes (Fin (maxSymbol R + 5)) (semEnvH R m) N iota v →
        v.1 = 1 → InQ R.length m N := by
  have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
  have hs := sym_order (maxSymbol R)
  intro n; induction n with
  | zero => intro N hsz; have := termSize_pos N; omega
  | succ n ih =>
    intro N hsz hLC hnorm v hden hv
    rcases hnorm.cases hLC with ⟨_, rfl, _⟩ | ⟨x, args, rfl, hargs_norm⟩
    · cases hden
    · obtain ⟨σs, u₀, hlu, hlen⟩ := denotes_multiApp_fvar_head args iota v hden
      rcases semEnvH_cases R m x hlu with
          ⟨j, _, _, heq⟩ | ⟨k, hk, rfl, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩
      · exfalso
        have h1 : σs.length = 1 := arrList_eq_tyP_iota (Sigma.mk.inj heq).1
        cases args with
        | nil => simp [h1] at hlen
        | cons a t1 => cases t1 with
          | cons _ _ => simp [h1] at hlen
          | nil =>
            simp only [multiApp] at hden
            cases hden with | app hF _ => cases hF with | fvar hlu' =>
              rw [hlu] at hlu'; have hEq' := (Option.some.inj hlu').symm.trans heq
              injection hEq' with hty hval; injection hty with hs' _; subst hs'
              have hf := eq_of_heq hval; subst hf
              exact semDelta_val_ne _ _ (by rw [dBullet_val]; omega) (by omega) hv
      · have h2 : σs.length = 2 := arrList_eq_ty2_iota (Sigma.mk.inj heq).1
        cases args with
        | nil => simp [h2] at hlen
        | cons A t1 => cases t1 with
          | nil => simp [h2] at hlen
          | cons N' t2 => cases t2 with
            | cons _ _ => simp [h2] at hlen
            | nil =>
              simp only [multiApp] at hden hLC hsz
              cases hden with | app h1 hN' => cases h1 with | app hF hA =>
                cases hF with | fvar hlu' =>
                  rw [hlu] at hlu'; have hEq' := (Option.some.inj hlu').symm.trans heq
                  injection hEq' with hty hval; injection hty with hs1 hr; injection hr with hs2 _
                  subst hs1; subst hs2; have hf := eq_of_heq hval; subst hf
                  have hcond := semHR_val_eq_one hK1 _ _ hv
                  cases hLC with | app h1LC hN'LC => cases h1LC with | app _ hALC =>
                    obtain ⟨j, hjm, hAj | hAj⟩ := semH_arg_eq_bullet hALC
                      (hargs_norm A List.mem_cons_self) hA hcond.1
                    · rw [hAj]
                      exact InQ.rule_p hk hjm (ih N' (by simp only [termSize_app] at hsz; omega)
                        hN'LC (hargs_norm N' (List.mem_cons_of_mem _ List.mem_cons_self)) _ hN'
                        hcond.2)
                    · rw [hAj]
                      exact InQ.rule_eta hk hjm (ih N' (by simp only [termSize_app] at hsz; omega)
                        hN'LC (hargs_norm N' (List.mem_cons_of_mem _ List.mem_cons_self)) _ hN'
                        hcond.2)
      · exfalso
        have h2 : σs.length = 2 := arrList_eq_ty2_iota (Sigma.mk.inj heq).1
        cases args with
        | nil => simp [h2] at hlen
        | cons a t1 => cases t1 with
          | nil => simp [h2] at hlen
          | cons b t2 => cases t2 with
            | cons _ _ => simp [h2] at hlen
            | nil =>
              simp only [multiApp] at hden
              cases hden with | app h1 _ => cases h1 with | app hF _ =>
                cases hF with | fvar hlu' =>
                  rw [hlu] at hlu'; have hEq' := (Option.some.inj hlu').symm.trans heq
                  injection hEq' with hty hval; injection hty with hs1 hr; injection hr with hs2 _
                  subst hs1; subst hs2; have hf := eq_of_heq hval; subst hf
                  exact semH0_val_ne _ _ (by omega) (by omega) hv
      · have h0 : σs.length = 0 := arrList_eq_iota (Sigma.mk.inj heq).1
        cases args with
        | nil => exact InQ.z1
        | cons _ _ => simp [h0] at hlen
      · exfalso
        have h2 : σs.length = 2 := arrList_eq_ty2_iota (Sigma.mk.inj heq).1
        cases args with
        | nil => simp [h2] at hlen
        | cons a t1 => cases t1 with
          | nil => simp [h2] at hlen
          | cons b t2 => cases t2 with
            | cons _ _ => simp [h2] at hlen
            | nil =>
              simp only [multiApp] at hden
              cases hden with | app h1 _ => cases h1 with | app hF _ =>
                cases hF with | fvar hlu' =>
                  rw [hlu] at hlu'; have hEq' := (Option.some.inj hlu').symm.trans heq
                  injection hEq' with hty hval; injection hty with hs1 hr; injection hr with hs2 _
                  subst hs1; subst hs2; have hf := eq_of_heq hval; subst hf
                  exact semHStar_val_ne _ _ (by omega) (by omega) hv

/-- Membership case split for `gammaCtx L α m`. -/
theorem gammaCtx_mem_cases {L m : ℕ} {α : STy} {p : (_ : ℕ) × STy}
    (hp : p ∈ gammaCtx L α m) :
    (∃ j < m, p.1 = varP j ∧ p.2 = tyP α) ∨
    (∃ k < L, p.1 = varR k ∧ p.2 = tyR α) ∨
    (p.1 = varZ0 ∧ p.2 = tyZ0 α) ∨
    (p.1 = varZ1 ∧ p.2 = tyZ1 α) ∨
    (p.1 = varZStar ∧ p.2 = tyZStar α) := by
  induction m with
  | zero =>
    simp only [gammaCtx_zero, gammaBase_eq, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨k, hk, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  | succ m ih =>
    simp only [gammaCtx_succ, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact Or.inl ⟨m, Nat.lt_succ_self m, rfl, rfl⟩
    · rcases ih hp' with ⟨j, hj, h1, h2⟩ | hrest
      · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      · exact Or.inr hrest

/-- Syntactic shape soundness under `inputH R`: any normal term of type `iota` in
`gammaCtx R.length iota m` denoting `$` in `semEnvH R m` belongs to `InR R.length m`. -/
theorem semH_inR {R : SSTS} :
    ∀ (n m : ℕ) (M : LTerm), termSize M ≤ n →
      HasType (gammaCtx R.length iota m) M iota → IsNormal M →
      ∀ v : Fin (maxSymbol R + 5),
        Denotes (Fin (maxSymbol R + 5)) (semEnvH R m) M iota v →
        v.1 = symDollar (maxSymbol R) → InR R.length m M := by
  have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
  have hs := sym_order (maxSymbol R)
  intro n; induction n with
  | zero => intro _ M hsz; have := termSize_pos M; omega
  | succ n ih =>
    intro m M hsz hty hnorm v hden hv
    have hLC := hty.lc
    rcases hnorm.cases hLC with ⟨_, rfl, _⟩ | ⟨x, args, rfl, hargs_norm⟩
    · cases hden
    · obtain ⟨σs, u₀, hlu, hlen⟩ := denotes_multiApp_fvar_head args iota v hden
      rcases semEnvH_cases R m x hlu with
          ⟨j, _, _, heq⟩ | ⟨k, _, _, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩
      · exfalso
        have h1 : σs.length = 1 := arrList_eq_tyP_iota (Sigma.mk.inj heq).1
        cases args with
        | nil => simp [h1] at hlen
        | cons a t1 => cases t1 with
          | cons _ _ => simp [h1] at hlen
          | nil =>
            simp only [multiApp] at hden
            cases hden with | app hF _ => cases hF with | fvar hlu' =>
              rw [hlu] at hlu'; have hEq' := (Option.some.inj hlu').symm.trans heq
              injection hEq' with hty' hval; injection hty' with hs' _; subst hs'
              have hf := eq_of_heq hval; subst hf
              exact semDelta_val_ne _ _ (by rw [dBullet_val]; omega) (by omega) hv
      · exfalso
        have h2 : σs.length = 2 := arrList_eq_ty2_iota (Sigma.mk.inj heq).1
        cases args with
        | nil => simp [h2] at hlen
        | cons a t1 => cases t1 with
          | nil => simp [h2] at hlen
          | cons b t2 => cases t2 with
            | cons _ _ => simp [h2] at hlen
            | nil =>
              simp only [multiApp] at hden
              cases hden with | app h1 _ => cases h1 with | app hF _ =>
                cases hF with | fvar hlu' =>
                  rw [hlu] at hlu'; have hEq' := (Option.some.inj hlu').symm.trans heq
                  injection hEq' with hty' hval; injection hty' with hs1 hr; injection hr with hs2 _
                  subst hs1; subst hs2; have hf := eq_of_heq hval; subst hf
                  exact semHR_val_ne _ _ (by omega) (by omega) hv
      · have h2 : σs.length = 2 := arrList_eq_ty2_iota (Sigma.mk.inj heq).1
        cases args with
        | nil => simp [h2] at hlen
        | cons A t1 => cases t1 with
          | nil => simp [h2] at hlen
          | cons N t2 => cases t2 with
            | cons _ _ => simp [h2] at hlen
            | nil =>
              simp only [multiApp] at hden hLC
              cases hden with | app h1 hN => cases h1 with | app hF _ =>
                cases hF with | fvar hlu' =>
                  rw [hlu] at hlu'; have hEq' := (Option.some.inj hlu').symm.trans heq
                  injection hEq' with hty' hval; injection hty' with hs1 hr; injection hr with hs2 _
                  subst hs1; subst hs2; have hf := eq_of_heq hval; subst hf
                  have hN1 := semH0_val_eq_dollar _ _ hv
                  cases hLC with | app _ hNLC =>
                    exact InR.z0 (semH_inQ (termSize N) N le_rfl hNLC
                      (hargs_norm N (List.mem_cons_of_mem _ List.mem_cons_self)) _ hN hN1)
      · exfalso
        have h0 : σs.length = 0 := arrList_eq_iota (Sigma.mk.inj heq).1
        cases args with
        | cons _ _ => simp [h0] at hlen
        | nil =>
          cases hden with | fvar hlu' =>
            rw [hlu] at hlu'; have hEq' := (Option.some.inj hlu').symm.trans heq
            have hf := eq_of_heq (Sigma.mk.inj hEq').2; subst hf
            rw [dOne_val] at hv; omega
      · have h2 : σs.length = 2 := arrList_eq_ty2_iota (Sigma.mk.inj heq).1
        cases args with
        | nil => simp [h2] at hlen
        | cons A t1 => cases t1 with
          | nil => simp [h2] at hlen
          | cons B t2 => cases t2 with
            | cons _ _ => simp [h2] at hlen
            | nil =>
              have hB_ty : HasType (gammaCtx R.length iota m) B ((iota ⤳ iota) ⤳ iota) := by
                obtain ⟨τs, hlen', hhead_ty, hargs_ty⟩ :=
                  HasType.multiApp_fvar_inv (Ns := [A, B]) hty
                have heq_z := nodupKeys_eq_of_mem (gammaCtx_wf R.length iota m) hhead_ty
                  (mem_gammaCtx_zStar R.length m iota)
                cases τs with
                | nil => simp at hlen'
                | cons s0 t0 => cases t0 with
                  | nil => simp at hlen'
                  | cons s1 t1 => cases t1 with
                    | cons _ _ => simp at hlen'
                    | nil =>
                      simp only [arrList_cons, arrList_nil, tyZStar_eq] at heq_z
                      injection heq_z with _ hr; injection hr with hs1 _
                      subst hs1; exact hargs_ty 1 (by simp)
              simp only [multiApp] at hden hLC hsz
              cases hden with | app h1 hB => cases h1 with | app hF _ =>
                cases hF with | fvar hlu' =>
                  rw [hlu] at hlu'; have hEq' := (Option.some.inj hlu').symm.trans heq
                  injection hEq' with hty' hval; injection hty' with hs1 hr; injection hr with hs2 _
                  subst hs1; subst hs2; have hf := eq_of_heq hval; subst hf
                  have hBd := semHStar_val_eq_dollar _ _ hv
                  have hB_norm : IsNormal B :=
                    hargs_norm B (List.mem_cons_of_mem _ List.mem_cons_self)
                  rcases hB_norm.cases hB_ty.lc with ⟨B₀, rfl, hB₀norm⟩ | ⟨y, bargs, rfl, _⟩
                  · have hfresh_dom : varP m ∉ Context.dom (gammaCtx R.length iota m) :=
                      varP_not_mem_gammaCtx_dom R.length m iota
                    have hB₀_fv : varP m ∉ B₀.fv := fun hc ↦ hfresh_dom (hB_ty.fv_subset hc)
                    have hB₀_ty : HasType (gammaCtx R.length iota (m + 1)) (B₀ ^ fvar (varP m))
                        iota := hB_ty.abs_open_fresh hfresh_dom
                    have hB₀_den := denotes_abs_open_fresh hB hB₀_fv
                      (semDelta (maxSymbol R) (dBullet (maxSymbol R)))
                    have hupd : Function.update (semEnvH R m) (varP m)
                        (some ⟨iota ⤳ iota, semDelta (maxSymbol R) (dBullet (maxSymbol R))⟩) =
                        semEnvH R (m + 1) := by
                      change Function.update (semEnvH R m) (varP m)
                        (some ⟨tyP iota, semDelta (maxSymbol R) (dBullet (maxSymbol R))⟩) = _
                      rw [semEnvH, semEnvFromInput_update_varP]
                      congr 1; funext j; by_cases hj : j = m <;> simp [hj]
                    rw [hupd] at hB₀_den
                    have hB₀_sz : termSize (B₀ ^ fvar (varP m)) ≤ n := by
                      rw [open', termSize_openRec]
                      simp only [termSize_app, termSize_abs] at hsz; omega
                    exact InR.zStar hB₀_fv (ih (m + 1) (B₀ ^ fvar (varP m)) hB₀_sz hB₀_ty
                      (hB₀norm (varP m) hB₀_fv) _ hB₀_den hBd)
                  · exfalso
                    obtain ⟨τs, _, hy_mem, _⟩ := HasType.multiApp_fvar_inv hB_ty
                    rcases gammaCtx_mem_cases hy_mem with ⟨_, _, _, hty_y⟩ | ⟨_, _, _, hty_y⟩ |
                        ⟨_, hty_y⟩ | ⟨_, hty_y⟩ | ⟨_, hty_y⟩
                    · cases τs with
                      | nil => simp [tyP_eq] at hty_y
                      | cons _ t1 => cases t1 <;> simp [tyP_eq] at hty_y
                    · cases τs with
                      | nil => simp [tyR_eq] at hty_y
                      | cons _ t1 => cases t1 with
                        | nil => simp [tyR_eq] at hty_y
                        | cons _ t2 => cases t2 <;> simp [tyR_eq] at hty_y
                    · cases τs with
                      | nil => simp [tyZ0_eq] at hty_y
                      | cons _ t1 => cases t1 with
                        | nil => simp [tyZ0_eq] at hty_y
                        | cons _ t2 => cases t2 <;> simp [tyZ0_eq] at hty_y
                    · cases τs <;> simp [tyZ1_eq] at hty_y
                    · cases τs with
                      | nil => simp [tyZStar_eq] at hty_y
                      | cons _ t1 => cases t1 with
                        | nil => simp [tyZStar_eq] at hty_y
                        | cons _ t2 => cases t2 <;> simp [tyZStar_eq] at hty_y

end Papers.arxiv_2602_02091
