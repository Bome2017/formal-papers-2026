module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie Cailler, Noé Delorme, Simon Perdrix,
   Sophie Tourret, "Towards Term-based Verification of Diagrammatic Equivalence",
   arXiv:2602.11035, https://arxiv.org/abs/2602.11035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Confluence
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2602_11035.Preprocessing

import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Terminating and Confluent Rewriting System `R` for State-and-Effect-Free PROs

This module formalizes Section 3.2 (`main.tex:396-617`) of
*Towards Term-based Verification of Diagrammatic Equivalence* (`arXiv:2602.11035`).

## Main definitions

* `CommonRootRule`: the nine structural rewrite rules `(R1)–(R9)` (`fig:prors`) shared between
  `R` and `R₀`.
* `ProRootRule`: the eleven rewrite rules `(R1)–(R11)` of `R` (`fig:prors`, `main.tex:406-496`).
* `CtxStep`, `ProStep`, and `ProStepPP`: contextual closure of root rewrite rules on `⟨Σ⟩` and
  its restriction to `⟨Σ⟩^pp`.
* `beta`, `delta`, `paramD`, and `deltaNat`: the termination measures from Figure 3
  (`fig:quantities`, `main.tex:534-587`). Note that when a rule `(R10)` or `(R11)` is applied
  inside a context `K[·]` at right-`;` nesting depth `r`, `δ_D` decreases by at least
  `1 / D^(r + 1) ≥ 1 / D^(β(t) + 1)`, and `D^(β(t)) * δ_D(t) = deltaNat D (β(t)) t ∈ ℕ`,
  yielding well-founded decrease in `ℕ ×ₗ ℕ`.

## Main results

* `pro_soundness`: Proposition 1 (`prop:prosoundness`, `main.tex:399-401`),
  `t₁ →*_R t₂ → PRO_Σ ⊢ t₁ = t₂`.
* `pro_terminating`: Proposition 2 (`prop:proterminaison`, `main.tex:500-502`),
  `R` terminates (`Relation.Terminating`).
* `nf_preserved`: Lemma 2 (`lem:nfispreserved`, `main.tex:526-528`),
  `t₁ →*_R t₂ → NF(t₁) = NF(t₂)`.
* `isNormalForm_of_proNormal`: Lemma 3 (`lem:nfterminaison`, `main.tex:589-591`),
  `t ∈ ⟨Σ⟩^pp → t ↛_R → t ∈ ⟨Σ⟩^nf`.
* `pro_confluent`: Proposition 3 (`prop:proconfluence`, `main.tex:600-602`),
  `R` is confluent on `⟨Σ⟩^pp` (`Relation.Confluent`).
* `pro_eqv_of_nf_eq`: Theorem 1 (`main.tex:609-611`),
  `NF(t₁) = NF(t₂) → t₁ ↔*_R t₂` for any `t₁, t₂ ∈ ⟨Σ⟩^pp`.
-/

public section

namespace Papers.arxiv_2602_11035

universe u

/-! ### Rewrite rules `(R1)–(R11)` and contextual closure (`fig:prors`, `main.tex:406-496`) -/

/-- The nine structural rewrite rules `(R1)–(R9)` (`fig:prors`) shared by `R` and `R₀`. -/
inductive CommonRootRule (S : Signature.{u}) : Term S → Term S → Prop
  /-- `(R1)`: `(t ; u) ; v → t ; (u ; v)`. -/
  | seq_assoc (t u v : Term S) (htu : t.cod = u.dom) (huv : u.cod = v.dom) :
      CommonRootRule S (Term.seq (Term.seq t u htu) v (by simp [huv]))
        (Term.seq t (Term.seq u v huv) (by simp [htu]))
  /-- `(R2)`: `(t ⊗ u) ⊗ v → t ⊗ (u ⊗ v)`. -/
  | par_assoc (t u v : Term S) :
      CommonRootRule S (Term.par (Term.par t u) v) (Term.par t (Term.par u v))
  /-- `(R3)`: `id_n ; t → t`. -/
  | seq_id_left (t : Term S) :
      CommonRootRule S (Term.seq (Term.id t.dom) t (by simp)) t
  /-- `(R4)`: `t ; id_n → t`. -/
  | seq_id_right (t : Term S) :
      CommonRootRule S (Term.seq t (Term.id t.cod) (by simp)) t
  /-- `(R5)`: `id_n ⊗ id_m → id_{n+m}`. -/
  | id_par_id (n m : ℕ) :
      CommonRootRule S (Term.par (Term.id n) (Term.id m)) (Term.id (n + m))
  /-- `(R6)`: `id_n ⊗ (id_m ⊗ t) → id_{n+m} ⊗ t`. -/
  | id_par_id_ctx (n m : ℕ) (t : Term S) :
      CommonRootRule S (Term.par (Term.id n) (Term.par (Term.id m) t))
        (Term.par (Term.id (n + m)) t)
  /-- `(R7)`: `u ⊗ v → (u ⊗ id_{dom v}) ; (id_{cod u} ⊗ v)` if `u ≠ id_n ∧ v ≠ id_m`. -/
  | par_split (u v : Term S) (hu : ¬ u.raw.isId) (hv : ¬ v.raw.isId) :
      CommonRootRule S (Term.par u v)
        (Term.seq (Term.par u (Term.id v.dom)) (Term.par (Term.id u.cod) v) (by simp))
  /-- `(R8)`: `id_n ⊗ (u ; v) → (id_n ⊗ u) ; (id_n ⊗ v)`. -/
  | id_par_seq (n : ℕ) (u v : Term S) (h : u.cod = v.dom) :
      CommonRootRule S (Term.par (Term.id n) (Term.seq u v h))
        (Term.seq (Term.par (Term.id n) u) (Term.par (Term.id n) v) (by simp [h]))
  /-- `(R9)`: `(u ; v) ⊗ id_n → (u ⊗ id_n) ; (v ⊗ id_n)`. -/
  | seq_par_id (u v : Term S) (h : u.cod = v.dom) (n : ℕ) :
      CommonRootRule S (Term.par (Term.seq u v h) (Term.id n))
        (Term.seq (Term.par u (Term.id n)) (Term.par v (Term.id n)) (by simp [h]))

/-- Root rewrite rules `(R1)–(R11)` of the PRO rewriting system `R` (`fig:prors`,
`main.tex:406-496`). -/
inductive ProRootRule (S : Signature.{u}) : Term S → Term S → Prop
  /-- One of the structural rules `(R1)–(R9)`. -/
  | common {t₁ t₂ : Term S} : CommonRootRule S t₁ t₂ → ProRootRule S t₁ t₂
  /-- `(R10)`: `L^{k₁}_{ℓ₁}(g₁) ; L^{k₂}_{ℓ₂}(g₂)` rewrites to
  `L^{k₂}_{ℓ₂ + def(g₁)}(g₂) ; L^{k₁ - def(g₂)}_{ℓ₁}(g₁)` if `k₁ ≥ k₂ + dom(g₂)`. -/
  | layer_comm (k₁ ℓ₁ k₂ ℓ₂ : ℕ) (g₁ g₂ : S.Gen)
      (hmatch : (layerTerm (S := S) k₁ ℓ₁ g₁).cod = (layerTerm (S := S) k₂ ℓ₂ g₂).dom)
      (hge : k₂ + S.dom g₂ ≤ k₁) :
      ProRootRule S
        (Term.seq (layerTerm k₁ ℓ₁ g₁) (layerTerm k₂ ℓ₂ g₂) hmatch)
        (Term.seq
          (layerTerm k₂ (ℓ₂ + S.dom g₁ - S.cod g₁) g₂)
          (layerTerm (k₁ + S.cod g₂ - S.dom g₂) ℓ₁ g₁)
          (by simp only [layerTerm_cod, layerTerm_dom] at hmatch ⊢; omega))
  /-- `(R11)`: `L^{k₁}_{ℓ₁}(g₁) ; (L^{k₂}_{ℓ₂}(g₂) ; t)` rewrites to
  `L^{k₂}_{ℓ₂ + def(g₁)}(g₂) ; (L^{k₁ - def(g₂)}_{ℓ₁}(g₁) ; t)` if `k₁ ≥ k₂ + dom(g₂)`. -/
  | layer_comm_ctx (k₁ ℓ₁ k₂ ℓ₂ : ℕ) (g₁ g₂ : S.Gen) (t : Term S)
      (hmatch : (layerTerm (S := S) k₁ ℓ₁ g₁).cod = (layerTerm (S := S) k₂ ℓ₂ g₂).dom)
      (h2t : (layerTerm (S := S) k₂ ℓ₂ g₂).cod = t.dom)
      (hge : k₂ + S.dom g₂ ≤ k₁) :
      ProRootRule S
        (Term.seq (layerTerm k₁ ℓ₁ g₁) (Term.seq (layerTerm k₂ ℓ₂ g₂) t h2t)
          (by simp [hmatch]))
        (Term.seq
          (layerTerm k₂ (ℓ₂ + S.dom g₁ - S.cod g₁) g₂)
          (Term.seq (layerTerm (k₁ + S.cod g₂ - S.dom g₂) ℓ₁ g₁) t
            (by simp only [layerTerm_cod, layerTerm_dom] at hmatch h2t ⊢; omega))
          (by simp only [Term.dom_seq, layerTerm_cod, layerTerm_dom] at hmatch ⊢; omega))

/-- Contextual closure `K[L] → K[R]` of a root rewrite relation `R` (`main.tex:398`). -/
inductive CtxStep {S : Signature.{u}} (R : Term S → Term S → Prop) : Term S → Term S → Prop
  | root {t₁ t₂ : Term S} : R t₁ t₂ → CtxStep R t₁ t₂
  | seq_left {u₁ u₂ v : Term S} (h₁ : u₁.cod = v.dom) (h₂ : u₂.cod = v.dom) :
      CtxStep R u₁ u₂ → CtxStep R (Term.seq u₁ v h₁) (Term.seq u₂ v h₂)
  | seq_right {u v₁ v₂ : Term S} (h₁ : u.cod = v₁.dom) (h₂ : u.cod = v₂.dom) :
      CtxStep R v₁ v₂ → CtxStep R (Term.seq u v₁ h₁) (Term.seq u v₂ h₂)
  | par_left {u₁ u₂ v : Term S} :
      CtxStep R u₁ u₂ → CtxStep R (Term.par u₁ v) (Term.par u₂ v)
  | par_right {u v₁ v₂ : Term S} :
      CtxStep R v₁ v₂ → CtxStep R (Term.par u v₁) (Term.par u v₂)

/-- Single-step rewrite relation `→_R` of the PRO rewriting system `R` on `⟨Σ⟩`. -/
abbrev ProStep {S : Signature.{u}} : Term S → Term S → Prop :=
  CtxStep (ProRootRule S)

/-- Restriction of `→_R` to preprocessed terms `⟨Σ⟩^pp`. -/
@[expose]
def ProStepPP {S : Signature.{u}} (a b : PreprocessedTerm S) : Prop :=
  ProStep a.toTerm b.toTerm

/-- Characterization of `ProStepPP` in terms of `ProStep`. -/
theorem proStepPP_iff {S : Signature.{u}} (a b : PreprocessedTerm S) :
    ProStepPP a b ↔ ProStep a.toTerm b.toTerm := Iff.rfl

namespace CommonRootRule

variable {S : Signature.{u}}

theorem dom_eq {t₁ t₂ : Term S} (h : CommonRootRule S t₁ t₂) : t₁.dom = t₂.dom := by
  cases h <;> simp [Nat.add_assoc]

theorem cod_eq {t₁ t₂ : Term S} (h : CommonRootRule S t₁ t₂) : t₁.cod = t₂.cod := by
  cases h <;> simp [Nat.add_assoc]

theorem preserves_shielded {L R : Bool} {t₁ t₂ : Term S}
    (h : CommonRootRule S t₁ t₂) (hs : t₁.raw.Shielded L R) : t₂.raw.Shielded L R := by
  cases h with
  | seq_assoc t u v _ _ => exact ⟨hs.1.1, hs.1.2, hs.2⟩
  | par_assoc t u v => exact ⟨hs.1.1, hs.1.2, hs.2⟩
  | seq_id_left t => exact hs.2
  | seq_id_right t => exact hs.1
  | id_par_id n m => trivial
  | id_par_id_ctx n m t => exact ⟨trivial, hs.2.2⟩
  | par_split u v _ _ => exact ⟨⟨hs.1, trivial⟩, ⟨trivial, hs.2⟩⟩
  | id_par_seq n u v _ => exact ⟨⟨trivial, hs.2.1⟩, ⟨trivial, hs.2.2⟩⟩
  | seq_par_id u v _ n => exact ⟨⟨hs.1.1, trivial⟩, ⟨hs.1.2, trivial⟩⟩

theorem proEq {E : Term S → Term S → Prop} {t₁ t₂ : Term S}
    (h : CommonRootRule S t₁ t₂) : ProEq S E t₁ t₂ := by
  cases h with
  | seq_assoc t u v htu huv => exact ProEq.seq_assoc t u v htu huv
  | par_assoc t u v => exact ProEq.par_assoc t u v
  | seq_id_left _ => exact ProEq.seq_id_left t₂
  | seq_id_right _ => exact ProEq.seq_id_right t₂
  | id_par_id n m => exact ProEq.symm (ProEq.id_par n m)
  | id_par_id_ctx n m t => exact ProEq.par_id_id_left n m t
  | par_split u v _ _ => exact ProEq.par_split u v
  | id_par_seq n u v h => exact ProEq.id_par_seq n u v h
  | seq_par_id u v h n => exact ProEq.seq_par_id u v h n

theorem maxAbsDef_eq {t₁ t₂ : Term S} (h : CommonRootRule S t₁ t₂) :
    t₁.raw.maxAbsDef S = t₂.raw.maxAbsDef S := by
  cases h <;> simp [max_assoc, max_self]

end CommonRootRule

namespace CtxStep

variable {S : Signature.{u}} {R : Term S → Term S → Prop}

theorem dom_eq (hdom : ∀ {a b}, R a b → a.dom = b.dom)
    {t₁ t₂ : Term S} (h : CtxStep R t₁ t₂) : t₁.dom = t₂.dom := by
  induction h with
  | root hr => exact hdom hr
  | seq_left _ _ _ ih => exact ih
  | seq_right _ _ _ _ => rfl
  | par_left _ ih => simp [ih]
  | par_right _ ih => simp [ih]

theorem cod_eq (hcod : ∀ {a b}, R a b → a.cod = b.cod)
    {t₁ t₂ : Term S} (h : CtxStep R t₁ t₂) : t₁.cod = t₂.cod := by
  induction h with
  | root hr => exact hcod hr
  | seq_left _ _ _ _ => rfl
  | seq_right _ _ _ ih => exact ih
  | par_left _ ih => simp [ih]
  | par_right _ ih => simp [ih]

/-- Equivalence between `CtxStep R` and explicit context substitution `K[L] → K[R]`
(`main.tex:398`). -/
theorem iff_context (hdom : ∀ {a b}, R a b → a.dom = b.dom)
    (hcod : ∀ {a b}, R a b → a.cod = b.cod) {t₁ t₂ : Term S} :
    CtxStep R t₁ t₂ ↔
      ∃ (r s : ℕ) (K : Context S r s) (a b : Term S)
        (hra : a.dom = r) (hsa : a.cod = s) (hrb : b.dom = r) (hsb : b.cod = s),
        R a b ∧ t₁ = K.fill a hra hsa ∧ t₂ = K.fill b hrb hsb := by
  constructor
  · intro h
    induction h with
    | root hr =>
      exact ⟨_, _, ⟨.hole, trivial⟩, _, _, rfl, rfl, (hdom hr).symm, (hcod hr).symm, hr,
        (Context.fill_hole _ _ _).symm, (Context.fill_hole _ _ _).symm⟩
    | @seq_left u₁ u₂ v h₁ h₂ _ ih =>
      rcases ih with ⟨r, s, ⟨K, hK⟩, a, b, hra, hsa, hrb, hsb, hr, rfl, rfl⟩
      have hcd : K.cod S r s = v.dom := by simpa [Context.fill_cod] using h₁
      exact ⟨r, s, ⟨.seqLeft K v.raw, ⟨hK, v.wf, hcd⟩⟩, a, b, hra, hsa, hrb, hsb, hr,
        (Context.fill_seqLeft ⟨K, hK⟩ v hcd a hra hsa).symm,
        (Context.fill_seqLeft ⟨K, hK⟩ v hcd b hrb hsb).symm⟩
    | @seq_right u v₁ v₂ h₁ h₂ _ ih =>
      rcases ih with ⟨r, s, ⟨K, hK⟩, a, b, hra, hsa, hrb, hsb, hr, rfl, rfl⟩
      have hcd : u.cod = K.dom S r s := by simpa [Context.fill_dom] using h₁
      exact ⟨r, s, ⟨.seqRight u.raw K, ⟨u.wf, hK, hcd⟩⟩, a, b, hra, hsa, hrb, hsb, hr,
        (Context.fill_seqRight u ⟨K, hK⟩ hcd a hra hsa).symm,
        (Context.fill_seqRight u ⟨K, hK⟩ hcd b hrb hsb).symm⟩
    | @par_left u₁ u₂ v _ ih =>
      rcases ih with ⟨r, s, ⟨K, hK⟩, a, b, hra, hsa, hrb, hsb, hr, rfl, rfl⟩
      exact ⟨r, s, ⟨.parLeft K v.raw, ⟨hK, v.wf⟩⟩, a, b, hra, hsa, hrb, hsb, hr,
        (Context.fill_parLeft ⟨K, hK⟩ v a hra hsa).symm,
        (Context.fill_parLeft ⟨K, hK⟩ v b hrb hsb).symm⟩
    | @par_right u v₁ v₂ _ ih =>
      rcases ih with ⟨r, s, ⟨K, hK⟩, a, b, hra, hsa, hrb, hsb, hr, rfl, rfl⟩
      exact ⟨r, s, ⟨.parRight u.raw K, ⟨u.wf, hK⟩⟩, a, b, hra, hsa, hrb, hsb, hr,
        (Context.fill_parRight u ⟨K, hK⟩ a hra hsa).symm,
        (Context.fill_parRight u ⟨K, hK⟩ b hrb hsb).symm⟩
  · rintro ⟨r, s, ⟨K, hK⟩, a, b, hra, hsa, hrb, hsb, hr, rfl, rfl⟩
    induction K with
    | hole =>
      rw [Context.fill_hole, Context.fill_hole]
      exact .root hr
    | seqLeft K v ih =>
      rcases hK with ⟨hK', hv, hcd⟩
      rw [Context.fill_seqLeft ⟨K, hK'⟩ ⟨v, hv⟩ hcd a hra hsa,
        Context.fill_seqLeft ⟨K, hK'⟩ ⟨v, hv⟩ hcd b hrb hsb]
      exact .seq_left _ _ (ih hK')
    | seqRight u K ih =>
      rcases hK with ⟨hu, hK', hcd⟩
      rw [Context.fill_seqRight ⟨u, hu⟩ ⟨K, hK'⟩ hcd a hra hsa,
        Context.fill_seqRight ⟨u, hu⟩ ⟨K, hK'⟩ hcd b hrb hsb]
      exact .seq_right _ _ (ih hK')
    | parLeft K v ih =>
      rcases hK with ⟨hK', hv⟩
      rw [Context.fill_parLeft ⟨K, hK'⟩ ⟨v, hv⟩ a hra hsa,
        Context.fill_parLeft ⟨K, hK'⟩ ⟨v, hv⟩ b hrb hsb]
      exact .par_left (ih hK')
    | parRight u K ih =>
      rcases hK with ⟨hu, hK'⟩
      rw [Context.fill_parRight ⟨u, hu⟩ ⟨K, hK'⟩ a hra hsa,
        Context.fill_parRight ⟨u, hu⟩ ⟨K, hK'⟩ b hrb hsb]
      exact .par_right (ih hK')

theorem preserves_shielded (hR : ∀ {L R' : Bool} {a b : Term S},
    R a b → a.raw.Shielded L R' → b.raw.Shielded L R')
    {L R' : Bool} {t₁ t₂ : Term S} (h : CtxStep R t₁ t₂) (hs : t₁.raw.Shielded L R') :
    t₂.raw.Shielded L R' := by
  induction h generalizing L R' with
  | root hr => exact hR hr hs
  | seq_left _ _ _ ih => exact ⟨ih hs.1, hs.2⟩
  | seq_right _ _ _ ih => exact ⟨hs.1, ih hs.2⟩
  | par_left _ ih => exact ⟨ih hs.1, hs.2⟩
  | par_right _ ih => exact ⟨hs.1, ih hs.2⟩

theorem proEq {E : Term S → Term S → Prop} (hR : ∀ {a b}, R a b → ProEq S E a b)
    {t₁ t₂ : Term S} (h : CtxStep R t₁ t₂) : ProEq S E t₁ t₂ := by
  induction h with
  | root hr => exact hR hr
  | seq_left h₁ h₂ _ ih => exact ProEq.seq_left h₁ h₂ ih
  | seq_right h₁ h₂ _ ih => exact ProEq.seq_right h₁ h₂ ih
  | par_left _ ih => exact ProEq.par_left ih
  | par_right _ ih => exact ProEq.par_right ih

theorem reflTransGen_proEq {E : Term S → Term S → Prop}
    (hR : ∀ {a b}, R a b → ProEq S E a b) {t₁ t₂ : Term S}
    (h : Relation.ReflTransGen (CtxStep R) t₁ t₂) : ProEq S E t₁ t₂ := by
  induction h with
  | refl => exact ProEq.refl t₁
  | tail _ step ih => exact ProEq.trans ih (proEq hR step)

end CtxStep

/-! ### Soundness of `R` (Proposition 1, `prop:prosoundness`, `main.tex:399-404`) -/

theorem ProRootRule.dom_eq {S : Signature.{u}} {t₁ t₂ : Term S}
    (h : ProRootRule S t₁ t₂) : t₁.dom = t₂.dom := by
  cases h with
  | common hc => exact hc.dom_eq
  | layer_comm k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ hmatch hge =>
    simp only [Term.dom_seq, layerTerm_dom, layerTerm_cod] at hmatch ⊢; omega
  | layer_comm_ctx k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ t hmatch _ hge =>
    simp only [Term.dom_seq, layerTerm_dom, layerTerm_cod] at hmatch ⊢; omega

theorem ProRootRule.cod_eq {S : Signature.{u}} {t₁ t₂ : Term S}
    (h : ProRootRule S t₁ t₂) : t₁.cod = t₂.cod := by
  cases h with
  | common hc => exact hc.cod_eq
  | layer_comm k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ hmatch hge =>
    simp only [Term.cod_seq, layerTerm_dom, layerTerm_cod] at hmatch ⊢; omega
  | layer_comm_ctx k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ t hmatch _ _ => rfl

theorem ProRootRule.preserves_shielded {S : Signature.{u}} {L R : Bool} {t₁ t₂ : Term S}
    (h : ProRootRule S t₁ t₂) (hs : t₁.raw.Shielded L R) : t₂.raw.Shielded L R := by
  cases h with
  | common hc => exact hc.preserves_shielded hs
  | layer_comm _ _ _ _ _ _ _ _ =>
    exact ⟨RawTerm.shielded_layerRaw L R _ _ _, RawTerm.shielded_layerRaw L R _ _ _⟩
  | layer_comm_ctx _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨RawTerm.shielded_layerRaw L R _ _ _, ⟨RawTerm.shielded_layerRaw L R _ _ _, hs.2.2⟩⟩

/-- `ProStep` preserves the preprocessed fragment `⟨Σ⟩^pp`. -/
theorem ProStep.preserves_isPreprocessed {S : Signature.{u}} {t₁ t₂ : Term S}
    (h : ProStep t₁ t₂) (ht₁ : t₁.IsPreprocessed) : t₂.IsPreprocessed :=
  (Term.isPreprocessed_iff t₂).mpr
    (CtxStep.preserves_shielded (fun hr hs ↦ ProRootRule.preserves_shielded hr hs) h
      ((Term.isPreprocessed_iff t₁).mp ht₁))

/-- Multi-step `ProStep` preserves `⟨Σ⟩^pp`. -/
theorem ProStep.reflTransGen_preserves_isPreprocessed {S : Signature.{u}} {t₁ t₂ : Term S}
    (h : Relation.ReflTransGen (ProStep (S := S)) t₁ t₂) (ht₁ : t₁.IsPreprocessed) :
    t₂.IsPreprocessed := by
  induction h with
  | refl => exact ht₁
  | tail _ step ih => exact step.preserves_isPreprocessed ih

/-- The literal image of `preprocess` (`g ↦ L^0_0(g)`) is not closed under `ProStep`:
preprocessing `id_1 ⊗ g` gives `id_1 ⊗ (id_0 ⊗ (g ⊗ id_0))`, which reduces in one `(R6)` step
to `L^1_0(g)`, outside the range of `preprocess`. -/
theorem proStep_not_closed_on_preprocess_image {S : Signature.{u}} (g : S.Gen) :
    ∃ u t : Term S, ProStep (preprocess u) t ∧ ∀ v : Term S, preprocess v ≠ t := by
  refine ⟨Term.par (Term.id 1) (Term.gen g), layerTerm 1 0 g, ?_,
    (not_in_preprocess_image_of_nf g).2⟩
  rw [preprocess_par, preprocess_id, preprocess_gen, layerTerm_eq, layerTerm_eq]
  exact CtxStep.root (ProRootRule.common (CommonRootRule.id_par_id_ctx 1 0
    (Term.par (Term.gen (S := S) g) (Term.id 0))))

private theorem proRootRule_layer_comm_proEq {S : Signature.{u}} {E : Term S → Term S → Prop}
    (k₁ ℓ₁ k₂ ℓ₂ : ℕ) (g₁ g₂ : S.Gen)
    (hmatch : (layerTerm (S := S) k₁ ℓ₁ g₁).cod = (layerTerm (S := S) k₂ ℓ₂ g₂).dom)
    (hge : k₂ + S.dom g₂ ≤ k₁) :
    ProEq S E
      (Term.seq (layerTerm k₁ ℓ₁ g₁) (layerTerm k₂ ℓ₂ g₂) hmatch)
      (Term.seq
        (layerTerm k₂ (ℓ₂ + S.dom g₁ - S.cod g₁) g₂)
        (layerTerm (k₁ + S.cod g₂ - S.dom g₂) ℓ₁ g₁)
        (by simp only [layerTerm_cod, layerTerm_dom] at hmatch ⊢; omega)) := by
  let d := k₁ - (k₂ + S.dom g₂)
  have hk₁ : k₁ = k₂ + S.dom g₂ + d := by omega
  have hℓ₂ : ℓ₂ = d + S.cod g₁ + ℓ₁ := by
    simp only [layerTerm_cod, layerTerm_dom] at hmatch; omega
  have hk₁' : k₁ + S.cod g₂ - S.dom g₂ = k₂ + S.cod g₂ + d := by omega
  have hℓ₂' : ℓ₂ + S.dom g₁ - S.cod g₁ = d + S.dom g₁ + ℓ₁ := by
    simp only [layerTerm_cod, layerTerm_dom] at hmatch; omega
  have hslide := ProEq.disjoint_slide (E := E) k₂ d ℓ₁ (Term.gen g₁) (Term.gen g₂)
  convert hslide using 1
  · ext; simp [layerRaw_eq, hk₁, hℓ₂]
  · ext; simp [layerRaw_eq, hk₁', hℓ₂']

theorem ProRootRule.proEq {S : Signature.{u}} {E : Term S → Term S → Prop} {t₁ t₂ : Term S}
    (h : ProRootRule S t₁ t₂) : ProEq S E t₁ t₂ := by
  cases h with
  | common hc => exact hc.proEq
  | layer_comm k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ hmatch hge =>
    exact proRootRule_layer_comm_proEq k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ hmatch hge
  | layer_comm_ctx k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ t hmatch h2t hge =>
    have hcomm := proRootRule_layer_comm_proEq (E := E) k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ hmatch hge
    have h1 := ProEq.symm (ProEq.seq_assoc (E := E) (layerTerm k₁ ℓ₁ g₁) (layerTerm k₂ ℓ₂ g₂) t
      hmatch h2t)
    have h2 : ProEq S E
        (Term.seq (Term.seq (layerTerm k₁ ℓ₁ g₁) (layerTerm k₂ ℓ₂ g₂) hmatch) t (by simp [h2t]))
        (Term.seq
          (Term.seq
            (layerTerm k₂ (ℓ₂ + S.dom g₁ - S.cod g₁) g₂)
            (layerTerm (k₁ + S.cod g₂ - S.dom g₂) ℓ₁ g₁)
            (by simp only [layerTerm_cod, layerTerm_dom] at hmatch ⊢; omega))
          t
          (by simp only [Term.cod_seq, layerTerm_cod, layerTerm_dom] at hmatch h2t ⊢; omega)) :=
      ProEq.seq_left _ _ hcomm
    have h3 := ProEq.seq_assoc (E := E)
      (layerTerm k₂ (ℓ₂ + S.dom g₁ - S.cod g₁) g₂)
      (layerTerm (k₁ + S.cod g₂ - S.dom g₂) ℓ₁ g₁) t
      (by simp only [layerTerm_cod, layerTerm_dom] at hmatch ⊢; omega)
      (by simp only [layerTerm_cod, layerTerm_dom] at hmatch h2t ⊢; omega)
    exact ProEq.trans h1 (ProEq.trans h2 h3)

/-- **Proposition 1** (`prop:prosoundness`, `main.tex:399-404`):
`t₁ →*_R t₂ → PRO_Σ ⊢ t₁ = t₂` for any terms `t₁, t₂` (in particular for `t₁, t₂ ∈ ⟨Σ⟩^pp`). -/
theorem pro_soundness {S : Signature.{u}} {t₁ t₂ : Term S}
    (h : Relation.ReflTransGen (ProStep (S := S)) t₁ t₂) :
    FreeProEq S t₁ t₂ :=
  CtxStep.reflTransGen_proEq (fun hr ↦ hr.proEq) h

/-! ### Termination of `R` (Figure 3 and Prop. 2, `prop:proterminaison`, `main.tex:500-587`) -/

/-- The positive quantity `β : ⟨Σ⟩ → ℕ` from Figure 3 (`fig:quantities`, `main.tex:539-560`). -/
@[expose]
def beta {Gen : Type u} : RawTerm Gen → ℕ
  | .id _ => 2
  | .gen _ => 5
  | .seq u v => 2 * beta u + beta v + 1
  | .par u v => beta u ^ 2 * beta v

@[simp] theorem beta_id {Gen : Type u} (n : ℕ) : beta (RawTerm.id n : RawTerm Gen) = 2 := rfl
@[simp] theorem beta_gen {Gen : Type u} (g : Gen) : beta (RawTerm.gen g) = 5 := rfl
@[simp] theorem beta_seq {Gen : Type u} (u v : RawTerm Gen) :
    beta (RawTerm.seq u v) = 2 * beta u + beta v + 1 := rfl
@[simp] theorem beta_par {Gen : Type u} (u v : RawTerm Gen) :
    beta (RawTerm.par u v) = beta u ^ 2 * beta v := rfl

/-- The positive quantity `δ_D : ⟨Σ⟩ → ℚ` from Figure 3 (`fig:quantities`, `main.tex:539-560`). -/
@[expose]
def delta {Gen : Type u} (D : ℕ) : RawTerm Gen → ℚ
  | .id _ => 0
  | .gen _ => 0
  | .seq u v => delta D u + (1 / (D : ℚ)) * delta D v
  | .par (.id n) v => (n : ℚ) + delta D v
  | .par u v => delta D u + delta D v

@[simp] theorem delta_id {Gen : Type u} (D n : ℕ) :
    delta D (RawTerm.id n : RawTerm Gen) = 0 := rfl
@[simp] theorem delta_gen {Gen : Type u} (D : ℕ) (g : Gen) :
    delta D (RawTerm.gen g) = 0 := rfl
@[simp] theorem delta_seq {Gen : Type u} (D : ℕ) (u v : RawTerm Gen) :
    delta D (RawTerm.seq u v) = delta D u + (1 / (D : ℚ)) * delta D v := rfl
@[simp] theorem delta_par_id {Gen : Type u} (D n : ℕ) (v : RawTerm Gen) :
    delta D (RawTerm.par (RawTerm.id n) v) = (n : ℚ) + delta D v := rfl
theorem delta_par_of_not_isId {Gen : Type u} (D : ℕ) {u v : RawTerm Gen} (hu : ¬ u.isId) :
    delta D (RawTerm.par u v) = delta D u + delta D v := by
  cases u with
  | id _ => exact (hu trivial).elim
  | gen _ | seq _ _ | par _ _ => rfl

/-- The denominator-cleared natural-number version `D^B · δ_D(t)` of `δ_D(t)`, satisfying
`(deltaNat D B t : ℚ) = delta D t * (D : ℚ) ^ B` whenever `1 ≤ D` and `beta t ≤ B`. -/
@[expose]
def deltaNat {Gen : Type u} (D : ℕ) : ℕ → RawTerm Gen → ℕ
  | _, .id _ => 0
  | _, .gen _ => 0
  | B, .seq u v => deltaNat D B u + deltaNat D (B - 1) v
  | B, .par (.id n) v => n * D ^ B + deltaNat D B v
  | B, .par u v => deltaNat D B u + deltaNat D B v

/-- The term-dependent parameter `D(t) := 2 + max_{g ∈ gen(t)} |def(g)|` (`main.tex:506`). -/
@[expose]
def paramD (S : Signature.{u}) (t : RawTerm S.Gen) : ℕ :=
  2 + t.maxAbsDef S

theorem beta_ge_two {Gen : Type u} (t : RawTerm Gen) : 2 ≤ beta t := by
  induction t with
  | id _ => exact le_rfl
  | gen _ => simp [beta]
  | seq u v ihu ihv => simp only [beta]; omega
  | par u v ihu ihv =>
    simp only [beta]
    have h1 : 4 ≤ beta u ^ 2 := by nlinarith
    nlinarith

theorem beta_ge_five_of_not_isId {Gen : Type u} {t : RawTerm Gen} (h : ¬ t.isId) :
    5 ≤ beta t := by
  cases t with
  | id _ => exact (h trivial).elim
  | gen _ => exact le_rfl
  | seq u v =>
    have hu := beta_ge_two u
    have hv := beta_ge_two v
    simp only [beta]; omega
  | par u v =>
    have hu := beta_ge_two u
    have hv := beta_ge_two v
    simp only [beta]
    nlinarith

@[simp] theorem beta_layerRaw {Gen : Type u} (k ℓ : ℕ) (g : Gen) :
    beta (layerRaw k ℓ g) = 200 := by
  simp [layerRaw_eq, beta]

@[simp] theorem delta_layerRaw {Gen : Type u} (D k ℓ : ℕ) (g : Gen) :
    delta D (layerRaw k ℓ g) = (k : ℚ) := by
  simp [layerRaw_eq, delta]

theorem paramD_ge_two {S : Signature.{u}} (t : RawTerm S.Gen) : 2 ≤ paramD S t := by
  simp only [paramD]; omega

theorem deltaNat_cast_eq {Gen : Type u} {D B : ℕ} (hD : 0 < D) {t : RawTerm Gen}
    (hB : beta t ≤ B) :
    (deltaNat D B t : ℚ) = delta D t * (D : ℚ) ^ B := by
  induction t generalizing B with
  | id _ => simp [deltaNat, delta]
  | gen _ => simp [deltaNat, delta]
  | seq u v ihu ihv =>
    have hBu : beta u ≤ B := by simp only [beta] at hB; omega
    have hBv : beta v ≤ B - 1 := by simp only [beta] at hB; omega
    have hBpos : 1 ≤ B := by
      have hu := beta_ge_two u
      simp only [beta] at hB; omega
    have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
    simp only [deltaNat, delta, Nat.cast_add]
    rw [ihu hBu, ihv hBv]
    have hpow : (D : ℚ) ^ B = (D : ℚ) * (D : ℚ) ^ (B - 1) := by
      conv_lhs => rw [← Nat.add_sub_cancel' hBpos, Nat.add_comm]
      rw [pow_succ']
    rw [hpow]
    field_simp [hDq]
  | par u v ihu ihv =>
    have hu2 := beta_ge_two u
    have hv2 := beta_ge_two v
    have hsq4 : 4 ≤ beta u ^ 2 := by nlinarith
    have hBu : beta u ≤ B := by
      simp only [beta] at hB
      nlinarith
    have hBv : beta v ≤ B := by
      simp only [beta] at hB
      nlinarith [mul_le_mul_of_nonneg_right hsq4 (Nat.zero_le (beta v))]
    cases u with
    | id n =>
      simp only [deltaNat, delta, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      rw [ihv hBv]
      ring
    | gen g =>
      have h2 := ihv hBv
      simp only [deltaNat, delta, zero_add]
      exact h2
    | seq u₁ u₂ =>
      have h1 := ihu hBu
      have h2 := ihv hBv
      simp only [deltaNat, delta, Nat.cast_add] at h1 h2 ⊢
      linarith
    | par u₁ u₂ =>
      have h1 := ihu hBu
      have h2 := ihv hBv
      simp only [deltaNat, delta, Nat.cast_add] at h1 h2 ⊢
      linarith

theorem commonRootRule_beta_lt {S : Signature.{u}} {t₁ t₂ : Term S}
    (h : CommonRootRule S t₁ t₂) : beta t₂.raw < beta t₁.raw := by
  cases h with
  | seq_assoc t u v _ _ =>
    have ht := beta_ge_two t.raw
    simp only [Term.raw_seq, beta]; omega
  | par_assoc t u v =>
    have ht := beta_ge_two t.raw
    have hu := beta_ge_two u.raw
    have hv := beta_ge_two v.raw
    simp only [Term.raw_par, beta]
    have h4 : 4 ≤ beta t.raw ^ 2 := by nlinarith
    have hsq : beta t.raw ^ 2 < (beta t.raw ^ 2) ^ 2 := by nlinarith
    have hpos : 0 < beta u.raw ^ 2 * beta v.raw := by positivity
    nlinarith
  | seq_id_left _ =>
    simp only [Term.raw_seq, Term.raw_id, beta]; omega
  | seq_id_right _ =>
    have ht := beta_ge_two t₂.raw
    simp only [Term.raw_seq, Term.raw_id, beta]; omega
  | id_par_id n m => simp [beta]
  | id_par_id_ctx n m t =>
    have ht := beta_ge_two t.raw
    simp only [Term.raw_par, Term.raw_id, beta]; omega
  | par_split u v hu hv =>
    have hbu := beta_ge_five_of_not_isId hu
    have hbv := beta_ge_five_of_not_isId hv
    have hsq : 25 ≤ beta u.raw ^ 2 := by nlinarith
    simp only [Term.raw_par, Term.raw_seq, Term.raw_id, beta]
    nlinarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ beta v.raw - 4 by omega)]
  | id_par_seq n u v _ =>
    simp only [Term.raw_par, Term.raw_seq, Term.raw_id, beta]; omega
  | seq_par_id u v _ n =>
    have hu := beta_ge_two u.raw
    have hv := beta_ge_two v.raw
    simp only [Term.raw_par, Term.raw_seq, Term.raw_id, beta]
    nlinarith

theorem proRootRule_maxAbsDef_eq {S : Signature.{u}} {t₁ t₂ : Term S}
    (h : ProRootRule S t₁ t₂) : t₁.raw.maxAbsDef S = t₂.raw.maxAbsDef S := by
  cases h with
  | common hc => exact hc.maxAbsDef_eq
  | layer_comm _ _ _ _ g₁ g₂ _ _ =>
    simp [max_comm]
  | layer_comm_ctx _ _ _ _ g₁ g₂ t _ _ _ =>
    simp only [Term.raw_seq, layerTerm_raw, layerRaw_maxAbsDef, RawTerm.maxAbsDef_seq]
    rw [← max_assoc, max_comm (S.defect g₁).natAbs (S.defect g₂).natAbs, max_assoc]

theorem proStep_paramD_eq {S : Signature.{u}} {t₁ t₂ : Term S}
    (h : ProStep t₁ t₂) : paramD S t₁.raw = paramD S t₂.raw := by
  unfold paramD
  congr 1
  induction h with
  | root hr => exact proRootRule_maxAbsDef_eq hr
  | seq_left _ _ _ ih => simp [ih]
  | seq_right _ _ _ ih => simp [ih]
  | par_left _ ih => simp [ih]
  | par_right _ ih => simp [ih]

/-- Context monotonicity of `beta`: strict decrease is preserved in every context. -/
theorem ctxStep_beta_lt_of_root {S : Signature.{u}} {R : Term S → Term S → Prop}
    {t₁ t₂ : Term S} (h : CtxStep R t₁ t₂)
    (hroot : ∀ {a b}, R a b → beta b.raw < beta a.raw) :
    beta t₂.raw < beta t₁.raw := by
  induction h with
  | root hr => exact hroot hr
  | seq_left _ _ _ ih => simp only [Term.raw_seq, beta]; omega
  | seq_right _ _ _ ih => simp only [Term.raw_seq, beta]; omega
  | @par_left u₁ u₂ v _ ih =>
    have hv := beta_ge_two v.raw
    simp only [Term.raw_par, beta]
    have hsq : beta u₂.raw ^ 2 < beta u₁.raw ^ 2 := by nlinarith
    nlinarith
  | @par_right u v₁ v₂ _ ih =>
    have hu := beta_ge_two u.raw
    simp only [Term.raw_par, beta]
    have hpos : 0 < beta u.raw ^ 2 := by nlinarith
    nlinarith

/-- Core `δ_D` strict decrease for a layer commutation `(R10)`/`(R11)` (`main.tex:516-523`). -/
theorem layer_comm_delta_lt {S : Signature.{u}} (hS : S.StateEffectFree)
    {D k₁ k₂ : ℕ} {g₂ : S.Gen}
    (hD : 2 + (S.defect g₂).natAbs ≤ D) (hge : k₂ + S.dom g₂ ≤ k₁) :
    (k₂ : ℚ) + (1 / (D : ℚ)) * ((k₁ + S.cod g₂ - S.dom g₂ : ℕ) : ℚ) <
      (k₁ : ℚ) + (1 / (D : ℚ)) * (k₂ : ℚ) := by
  have hDpos : (0 : ℚ) < (D : ℚ) := by
    have : 0 < D := by omega
    exact Nat.cast_pos.mpr this
  have hdom2 : 1 ≤ S.dom g₂ := hS.dom_pos g₂
  have hnat : k₁ + S.cod g₂ - S.dom g₂ + S.dom g₂ = k₁ + S.cod g₂ := by omega
  have hdef_bound : (S.cod g₂ : ℤ) - (S.dom g₂ : ℤ) ≤ (S.defect g₂).natAbs := by
    simp only [Signature.defect_eq_sub]; omega
  have hD_int : (2 : ℤ) + ((S.cod g₂ : ℤ) - (S.dom g₂ : ℤ)) ≤ (D : ℤ) := by
    have h1 : (2 : ℤ) + ((S.defect g₂).natAbs : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
    omega
  have hstep : (D : ℤ) * (k₂ : ℤ) + ((k₁ + S.cod g₂ - S.dom g₂ : ℕ) : ℤ) <
      (D : ℤ) * (k₁ : ℤ) + (k₂ : ℤ) := by
    have hcast : ((k₁ + S.cod g₂ - S.dom g₂ : ℕ) : ℤ) =
        (k₁ : ℤ) + (S.cod g₂ : ℤ) - (S.dom g₂ : ℤ) := by
      omega
    rw [hcast]
    have hmul : ((D : ℤ) - 1) * 1 ≤ ((D : ℤ) - 1) * ((k₁ : ℤ) - (k₂ : ℤ)) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  have hq : (D : ℚ) * (k₂ : ℚ) + ((k₁ + S.cod g₂ - S.dom g₂ : ℕ) : ℚ) <
      (D : ℚ) * (k₁ : ℚ) + (k₂ : ℚ) := by
    exact_mod_cast hstep
  have hDq : (D : ℚ) ≠ 0 := ne_of_gt hDpos
  rw [show (k₂ : ℚ) + 1 / (D : ℚ) * ((k₁ + S.cod g₂ - S.dom g₂ : ℕ) : ℚ) =
      ((D : ℚ) * (k₂ : ℚ) + ((k₁ + S.cod g₂ - S.dom g₂ : ℕ) : ℚ)) / (D : ℚ) by
    field_simp [hDq]]
  rw [show (k₁ : ℚ) + 1 / (D : ℚ) * (k₂ : ℚ) =
      ((D : ℚ) * (k₁ : ℚ) + (k₂ : ℚ)) / (D : ℚ) by
    field_simp [hDq]]
  exact div_lt_div_of_pos_right hq hDpos

/-- Every step of `ProStep` either strictly decreases `beta`, or preserves `beta` and strictly
decreases `delta D` (for `D ≥ paramD t₁`) while keeping `¬ isId` on both sides. -/
theorem proStep_measure_decrease {S : Signature.{u}} (hS : S.StateEffectFree)
    {D : ℕ} {t₁ t₂ : Term S} (h : ProStep t₁ t₂) (hD : paramD S t₁.raw ≤ D) :
    beta t₂.raw < beta t₁.raw ∨
      (beta t₂.raw = beta t₁.raw ∧ delta D t₂.raw < delta D t₁.raw ∧
        ¬ t₁.raw.isId ∧ ¬ t₂.raw.isId) := by
  have hDpos : (0 : ℚ) < (D : ℚ) := by
    have : 2 ≤ D := (paramD_ge_two t₁.raw).trans hD
    exact Nat.cast_pos.mpr (by omega)
  induction h with
  | root hr =>
    cases hr with
    | common hc => exact Or.inl (commonRootRule_beta_lt hc)
    | layer_comm k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ hmatch hge =>
      right
      refine ⟨by simp, ?_, by simp, by simp⟩
      have hDg₂ : 2 + (S.defect g₂).natAbs ≤ D := by
        have hmem : g₂ ∈ (Term.seq (layerTerm k₁ ℓ₁ g₁) (layerTerm k₂ ℓ₂ g₂) hmatch).raw.gens := by
          simp
        have hle := RawTerm.natAbs_defect_le_maxAbsDef hmem
        simp only [paramD] at hD; omega
      simpa using layer_comm_delta_lt hS hDg₂ hge
    | layer_comm_ctx k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ t hmatch h2t hge =>
      right
      refine ⟨by simp, ?_, by simp, by simp⟩
      have hDg₂ : 2 + (S.defect g₂).natAbs ≤ D := by
        have hmem : g₂ ∈ (Term.seq (layerTerm k₁ ℓ₁ g₁)
            (Term.seq (layerTerm k₂ ℓ₂ g₂) t h2t) (by simp [hmatch])).raw.gens := by
          simp
        have hle := RawTerm.natAbs_defect_le_maxAbsDef hmem
        simp only [paramD] at hD; omega
      have hlt := layer_comm_delta_lt hS hDg₂ hge
      simp only [Term.raw_seq, layerTerm_raw, delta_seq, delta_layerRaw]
      linarith
  | @seq_left u₁ u₂ v h₁ h₂ _ ih =>
    have hDu : paramD S u₁.raw ≤ D := by
      simp only [paramD, Term.raw_seq, RawTerm.maxAbsDef_seq] at hD ⊢
      exact (Nat.add_le_add_left (le_max_left _ _) 2).trans hD
    rcases ih hDu with hβ | ⟨hβeq, hδ, _, _⟩
    · left; simp only [Term.raw_seq, beta_seq]; omega
    · right
      refine ⟨by simp only [Term.raw_seq, beta_seq, hβeq], ?_, by simp, by simp⟩
      simp only [Term.raw_seq, delta_seq]; linarith
  | @seq_right u v₁ v₂ h₁ h₂ _ ih =>
    have hDv : paramD S v₁.raw ≤ D := by
      simp only [paramD, Term.raw_seq, RawTerm.maxAbsDef_seq] at hD ⊢
      exact (Nat.add_le_add_left (le_max_right _ _) 2).trans hD
    rcases ih hDv with hβ | ⟨hβeq, hδ, _, _⟩
    · left; simp only [Term.raw_seq, beta_seq]; omega
    · right
      refine ⟨by simp only [Term.raw_seq, beta_seq, hβeq], ?_, by simp, by simp⟩
      simp only [Term.raw_seq, delta_seq]
      have hinv : (0 : ℚ) < 1 / (D : ℚ) := div_pos zero_lt_one hDpos
      nlinarith
  | @par_left u₁ u₂ v _ ih =>
    have hDu : paramD S u₁.raw ≤ D := by
      simp only [paramD, Term.raw_par, RawTerm.maxAbsDef_par] at hD ⊢
      exact (Nat.add_le_add_left (le_max_left _ _) 2).trans hD
    rcases ih hDu with hβ | ⟨hβeq, hδ, hu₁, hu₂⟩
    · left
      have hv := beta_ge_two v.raw
      simp only [Term.raw_par, beta_par]
      have hsq : beta u₂.raw ^ 2 < beta u₁.raw ^ 2 := by nlinarith
      nlinarith
    · right
      refine ⟨by simp only [Term.raw_par, beta_par, hβeq], ?_, by simp, by simp⟩
      have hδ1 := delta_par_of_not_isId D (v := v.raw) hu₁
      have hδ2 := delta_par_of_not_isId D (v := v.raw) hu₂
      simp only [Term.raw_par, hδ1, hδ2]
      linarith
  | @par_right u v₁ v₂ _ ih =>
    have hDv : paramD S v₁.raw ≤ D := by
      simp only [paramD, Term.raw_par, RawTerm.maxAbsDef_par] at hD ⊢
      exact (Nat.add_le_add_left (le_max_right _ _) 2).trans hD
    rcases ih hDv with hβ | ⟨hβeq, hδ, _, _⟩
    · left
      have hu := beta_ge_two u.raw
      simp only [Term.raw_par, beta_par]
      have hpos : 0 < beta u.raw ^ 2 := by nlinarith
      nlinarith
    · right
      refine ⟨by simp only [Term.raw_par, beta_par, hβeq], ?_, by simp, by simp⟩
      cases hru : u.raw <;> simp only [Term.raw_par, hru, delta] <;> linarith

/-- **Proposition 2** (`prop:proterminaison`, `main.tex:500-513`):
The PRO rewriting system `R` terminates on `⟨Σ⟩` whenever `S` is state-and-effect-free. -/
theorem pro_terminating {S : Signature.{u}} (hS : S.StateEffectFree) :
    Relation.Terminating (ProStep (S := S)) := by
  let measure : Term S → ℕ × ℕ := fun t ↦
    (beta t.raw, deltaNat (paramD S t.raw) (beta t.raw) t.raw)
  have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) measure) :=
    InvImage.wf measure (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  refine Subrelation.wf (fun {t₂ t₁} hstep ↦ ?_) hwf
  have hD_eq := proStep_paramD_eq hstep
  have hDpos : 0 < paramD S t₁.raw := by have := paramD_ge_two t₁.raw; omega
  rcases proStep_measure_decrease hS hstep le_rfl with hβ | ⟨hβeq, hδ, _, _⟩
  · exact Prod.Lex.left _ _ hβ
  · have hDposq : (0 : ℚ) < (paramD S t₁.raw : ℚ) ^ beta t₁.raw :=
      pow_pos (Nat.cast_pos.mpr hDpos) _
    have hnat_lt : deltaNat (paramD S t₂.raw) (beta t₂.raw) t₂.raw <
        deltaNat (paramD S t₁.raw) (beta t₁.raw) t₁.raw := by
      rw [← hD_eq, hβeq]
      have hq : (deltaNat (paramD S t₁.raw) (beta t₁.raw) t₂.raw : ℚ) <
          (deltaNat (paramD S t₁.raw) (beta t₁.raw) t₁.raw : ℚ) := by
        rw [deltaNat_cast_eq hDpos (le_of_eq hβeq), deltaNat_cast_eq hDpos le_rfl]
        exact mul_lt_mul_of_pos_right hδ hDposq
      exact_mod_cast hq
    change Prod.Lex (· < ·) (· < ·) (beta t₂.raw, deltaNat (paramD S t₂.raw) (beta t₂.raw) t₂.raw)
      (beta t₁.raw, deltaNat (paramD S t₁.raw) (beta t₁.raw) t₁.raw)
    rw [hβeq]
    exact Prod.Lex.right _ (by simpa [hβeq] using hnat_lt)

/-- Restriction of Proposition 2 to preprocessed terms `⟨Σ⟩^pp`. -/
theorem pro_terminating_pp {S : Signature.{u}} (hS : S.StateEffectFree) :
    Relation.Terminating (ProStepPP (S := S)) :=
  InvImage.wf PreprocessedTerm.toTerm (pro_terminating hS)

/-! ### Invariance of `NF` under `R` (Lemma 2, `lem:nfispreserved`, `main.tex:526-531`) -/

private theorem nfRep_preserved_common {S : Signature.{u}} (hS : S.StateEffectFree)
    {t₁ t₂ : Term S} (h : CommonRootRule S t₁ t₂) :
    NFRep.ofRaw S t₁.raw = NFRep.ofRaw S t₂.raw := by
  cases h with
  | seq_assoc t u v htu huv =>
    obtain ⟨wft, _, codt⟩ := NFRep.ofRaw_wf_dom_cod t.wf
    obtain ⟨wfu, domu, codu⟩ := NFRep.ofRaw_wf_dom_cod u.wf
    obtain ⟨wfv, domv, _⟩ := NFRep.ofRaw_wf_dom_cod v.wf
    exact NFRep.seq_assoc hS wft wfu wfv (by rw [codt, domu]; exact htu)
      (by rw [codu, domv]; exact huv)
  | par_assoc t u v =>
    exact NFRep.par_assoc (NFRep.ofRaw_wf_dom_cod t.wf).1
      (NFRep.ofRaw_wf_dom_cod u.wf).1 (NFRep.ofRaw_wf_dom_cod v.wf).1
  | seq_id_left _ => rfl
  | seq_id_right _ =>
    exact NFRep.seq_id_right (NFRep.ofRaw_wf_dom_cod t₂.wf).2.2
  | id_par_id n m => rfl
  | id_par_id_ctx n m t =>
    exact (NFRep.par_assoc (a := .id n) (b := .id m) (NFRep.wellFormed_id n)
      (NFRep.wellFormed_id m) (NFRep.ofRaw_wf_dom_cod t.wf).1).symm
  | par_split u v _ _ =>
    obtain ⟨wfu, _, codu⟩ := NFRep.ofRaw_wf_dom_cod u.wf
    obtain ⟨wfv, domv, _⟩ := NFRep.ofRaw_wf_dom_cod v.wf
    have hsu := NFRep.ofRaw_isSorted hS u.wf
    have hsv := NFRep.ofRaw_isSorted hS v.wf
    simpa [codu, domv, Term.dom_eq_raw_dom, Term.cod_eq_raw_cod] using
      NFRep.par_eq_seq hS wfu wfv hsu hsv
  | id_par_seq n u v _ =>
    exact NFRep.par_id_left_seq n (NFRep.ofRaw S u.raw) (NFRep.ofRaw S v.raw)
  | seq_par_id u v h n =>
    obtain ⟨wfu, _, codu⟩ := NFRep.ofRaw_wf_dom_cod u.wf
    obtain ⟨wfv, domv, _⟩ := NFRep.ofRaw_wf_dom_cod v.wf
    exact NFRep.par_id_right_seq n wfu wfv (by rw [codu, domv]; exact h)

private theorem nfRep_preserved_root {S : Signature.{u}} (hS : S.StateEffectFree)
    {t₁ t₂ : Term S} (h : ProRootRule S t₁ t₂) :
    NFRep.ofRaw S t₁.raw = NFRep.ofRaw S t₂.raw := by
  cases h with
  | common hc => exact nfRep_preserved_common hS hc
  | layer_comm k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ hmatch hge =>
    have hmatch' : (Layer.mk (S := S) k₁ ℓ₁ g₁).cod = (Layer.mk (S := S) k₂ ℓ₂ g₂).dom := by
      simpa [Layer.cod_mk, Layer.dom_mk] using hmatch
    have hcomm := NFRep.seq_layer_comm hS ⟨k₁, ℓ₁, g₁⟩ ⟨k₂, ℓ₂, g₂⟩
      (.id (k₂ + S.cod g₂ + ℓ₂)) hmatch' hge (NFRep.wellFormed_id _) rfl
    have hR1 : NFRep.seq (.layers (S := S) ⟨k₂, ℓ₂, g₂⟩ []) (.id (k₂ + S.cod g₂ + ℓ₂)) =
        .layers ⟨k₂, ℓ₂, g₂⟩ [] := rfl
    have hR2 : NFRep.seq (.layers (S := S) ⟨k₁ + S.cod g₂ - S.dom g₂, ℓ₁, g₁⟩ [])
        (.id (k₂ + S.cod g₂ + ℓ₂)) =
        .layers ⟨k₁ + S.cod g₂ - S.dom g₂, ℓ₁, g₁⟩ [] := rfl
    rw [hR1, hR2] at hcomm
    simpa [NFRep.ofRaw_layerRaw] using hcomm
  | layer_comm_ctx k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ t hmatch h2t hge =>
    obtain ⟨wft, domt, _⟩ := NFRep.ofRaw_wf_dom_cod t.wf
    have hmatch' : (Layer.mk (S := S) k₁ ℓ₁ g₁).cod = (Layer.mk (S := S) k₂ ℓ₂ g₂).dom := by
      simpa [Layer.cod_mk, Layer.dom_mk] using hmatch
    have h2t' : (Layer.mk (S := S) k₂ ℓ₂ g₂).cod = (NFRep.ofRaw S t.raw).dom := by
      rw [domt]; simpa [Layer.cod_mk, Term.dom_eq_raw_dom] using h2t
    have hcomm := NFRep.seq_layer_comm hS ⟨k₁, ℓ₁, g₁⟩ ⟨k₂, ℓ₂, g₂⟩
      (NFRep.ofRaw S t.raw) hmatch' hge wft h2t'
    simpa [NFRep.ofRaw_layerRaw] using hcomm

private theorem nfRep_preserved_step {S : Signature.{u}} (hS : S.StateEffectFree)
    {t₁ t₂ : Term S} (h : ProStep t₁ t₂) :
    NFRep.ofRaw S t₁.raw = NFRep.ofRaw S t₂.raw := by
  induction h with
  | root hr => exact nfRep_preserved_root hS hr
  | seq_left _ _ _ ih => simp [ih]
  | seq_right _ _ _ ih => simp [ih]
  | par_left _ ih => simp [ih]
  | par_right _ ih => simp [ih]

/-- **Lemma 2** (`lem:nfispreserved`, `main.tex:526-531`):
`t₁ →*_R t₂ → NF(t₁) = NF(t₂)` for any terms `t₁, t₂` (in particular for `t₁, t₂ ∈ ⟨Σ⟩^pp`). -/
theorem nf_preserved {S : Signature.{u}} (hS : S.StateEffectFree) {t₁ t₂ : Term S}
    (h : Relation.ReflTransGen (ProStep (S := S)) t₁ t₂) :
    nf t₁ = nf t₂ := by
  rw [nf_eq_iff_ofRaw_eq]
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (nfRep_preserved_step hS step)

/-! ### Normal forms of `R` (Lemma 3, `lem:nfterminaison`, `main.tex:589-598`) -/

private theorem normal_seq_left {S : Signature.{u}} {R : Term S → Term S → Prop}
    {u v : Term S} {h : u.cod = v.dom}
    (hcod : ∀ {a b}, R a b → a.cod = b.cod)
    (hn : Relation.Normal (CtxStep R) (Term.seq u v h)) :
    Relation.Normal (CtxStep R) u := by
  rintro ⟨u', hu'⟩
  have h2 : u'.cod = v.dom := (CtxStep.cod_eq hcod hu').symm.trans h
  exact hn ⟨Term.seq u' v h2, CtxStep.seq_left h h2 hu'⟩

private theorem normal_seq_right {S : Signature.{u}} {R : Term S → Term S → Prop}
    {u v : Term S} {h : u.cod = v.dom}
    (hdom : ∀ {a b}, R a b → a.dom = b.dom)
    (hn : Relation.Normal (CtxStep R) (Term.seq u v h)) :
    Relation.Normal (CtxStep R) v := by
  rintro ⟨v', hv'⟩
  have h2 : u.cod = v'.dom := h.trans (CtxStep.dom_eq hdom hv')
  exact hn ⟨Term.seq u v' h2, CtxStep.seq_right h h2 hv'⟩

private theorem normal_par_left {S : Signature.{u}} {R : Term S → Term S → Prop}
    {u v : Term S} (hn : Relation.Normal (CtxStep R) (Term.par u v)) :
    Relation.Normal (CtxStep R) u := by
  rintro ⟨u', hu'⟩
  exact hn ⟨Term.par u' v, CtxStep.par_left hu'⟩

private theorem normal_par_right {S : Signature.{u}} {R : Term S → Term S → Prop}
    {u v : Term S} (hn : Relation.Normal (CtxStep R) (Term.par u v)) :
    Relation.Normal (CtxStep R) v := by
  rintro ⟨v', hv'⟩
  exact hn ⟨Term.par u v', CtxStep.par_right hv'⟩

/-- Any `CommonRootRule`-normal parallel composition `u ⊗ v` with `u ≠ gen _` and `v ≠ gen _`
must be a single layer `L^k_ℓ(g)` (`main.tex:596`). -/
theorem par_eq_layer_of_common_normal {S : Signature.{u}} {R : Term S → Term S → Prop}
    (hcommon : ∀ {a b}, CommonRootRule S a b → R a b)
    {u v : Term S}
    (hu_nogen : ∀ g, u.raw ≠ .gen g) (hv_nogen : ∀ g, v.raw ≠ .gen g)
    (hn : Relation.Normal (CtxStep R) (Term.par u v)) :
    ∃ k ℓ g, (Term.par u v).raw = layerRaw k ℓ g := by
  -- Step 1: `u` must be `id k`
  rcases u with ⟨uraw, uwf⟩
  rcases v with ⟨vraw, vwf⟩
  have hu_id : ∃ k, uraw = .id k := by
    cases uraw with
    | id k => exact ⟨k, rfl⟩
    | gen g => exact (hu_nogen g rfl).elim
    | par u₁ u₂ =>
      exact (hn ⟨Term.par ⟨u₁, uwf.1⟩ (Term.par ⟨u₂, uwf.2⟩ ⟨vraw, vwf⟩),
        .root (hcommon (.par_assoc ⟨u₁, uwf.1⟩ ⟨u₂, uwf.2⟩ ⟨vraw, vwf⟩))⟩).elim
    | seq u₁ u₂ =>
      cases vraw with
      | id n =>
        exact (hn ⟨_, .root (hcommon (.seq_par_id ⟨u₁, uwf.1⟩ ⟨u₂, uwf.2.1⟩ uwf.2.2 n))⟩).elim
      | gen g => exact (hv_nogen g rfl).elim
      | seq _ _ | par _ _ =>
        exact (hn ⟨_, .root (hcommon (.par_split ⟨.seq u₁ u₂, uwf⟩ ⟨_, vwf⟩
          (by simp) (by simp)))⟩).elim
  rcases hu_id with ⟨k, rfl⟩
  -- Step 2: `v` must be `v₁ ⊗ v₂`
  have hv_par : ∃ v₁ v₂, vraw = .par v₁ v₂ := by
    cases vraw with
    | id m => exact (hn ⟨Term.id (k + m), .root (hcommon (.id_par_id k m))⟩).elim
    | gen g => exact (hv_nogen g rfl).elim
    | seq v₁ v₂ =>
      exact (hn ⟨_, .root (hcommon (.id_par_seq k ⟨v₁, vwf.1⟩ ⟨v₂, vwf.2.1⟩ vwf.2.2))⟩).elim
    | par v₁ v₂ => exact ⟨v₁, v₂, rfl⟩
  rcases hv_par with ⟨v₁, v₂, rfl⟩
  have hnv : Relation.Normal (CtxStep R) (Term.par ⟨v₁, vwf.1⟩ ⟨v₂, vwf.2⟩) :=
    normal_par_right hn
  -- Step 3: `v₁` must be `gen g`
  have hv₁_gen : ∃ g, v₁ = .gen g := by
    cases v₁ with
    | gen g => exact ⟨g, rfl⟩
    | id m =>
      exact (hn ⟨_, .root (hcommon (.id_par_id_ctx k m ⟨v₂, vwf.2⟩))⟩).elim
    | par a b =>
      exact (hnv ⟨_, .root (hcommon (.par_assoc ⟨a, vwf.1.1⟩ ⟨b, vwf.1.2⟩ ⟨v₂, vwf.2⟩))⟩).elim
    | seq a b =>
      cases v₂ with
      | id m =>
        exact (hnv ⟨_, .root (hcommon (.seq_par_id ⟨a, vwf.1.1⟩ ⟨b, vwf.1.2.1⟩
          vwf.1.2.2 m))⟩).elim
      | gen _ | seq _ _ | par _ _ =>
        exact (hnv ⟨_, .root (hcommon (.par_split ⟨.seq a b, vwf.1⟩ ⟨_, vwf.2⟩
          (by simp) (by simp)))⟩).elim
  rcases hv₁_gen with ⟨g, rfl⟩
  -- Step 4: `v₂` must be `id ℓ`
  have hv₂_id : ∃ ℓ, v₂ = .id ℓ := by
    cases v₂ with
    | id ℓ => exact ⟨ℓ, rfl⟩
    | gen _ | seq _ _ | par _ _ =>
      exact (hnv ⟨_, .root (hcommon (.par_split (Term.gen g) ⟨_, vwf.2⟩
        (by simp) (by simp)))⟩).elim
  rcases hv₂_id with ⟨ℓ, rfl⟩
  exact ⟨k, ℓ, g, rfl⟩

/-- **Lemma 3** (`lem:nfterminaison`, `main.tex:589-598`):
Every `R`-normal preprocessed term `t ∈ ⟨Σ⟩^pp` is in normal form (`t ∈ ⟨Σ⟩^nf`). -/
theorem isNormalForm_of_proNormal {S : Signature.{u}} {t : Term S}
    (hpp : t.IsPreprocessed) (hn : Relation.Normal (ProStep (S := S)) t) :
    t.IsNormalForm := by
  rw [Term.isPreprocessed_iff] at hpp
  rw [Term.isNormalForm_iff]
  rcases t with ⟨raw, wf⟩
  induction raw with
  | id n => exact RawTerm.IsNormalForm.id n
  | gen g => exact (Bool.false_ne_true hpp.1).elim
  | par u v _ _ =>
    have hu_nogen : ∀ g, u ≠ .gen g := by
      rintro g rfl; exact Bool.false_ne_true hpp.1.1
    have hv_nogen : ∀ g, v ≠ .gen g := by
      rintro g rfl; exact Bool.false_ne_true hpp.2.2
    obtain ⟨k, ℓ, g, hEq⟩ := par_eq_layer_of_common_normal ProRootRule.common
      (u := ⟨u, wf.1⟩) (v := ⟨v, wf.2⟩) hu_nogen hv_nogen hn
    have hEq' : RawTerm.par u v = layerRaw k ℓ g := hEq
    change (RawTerm.par u v).IsNormalForm S
    rw [hEq']
    exact RawTerm.IsNormalForm.layers (RawTerm.IsNFLayers.single k ℓ g)
  | seq u v ihu ihv =>
    rcases wf with ⟨huwf, hvwf, huv⟩
    have hnu : Relation.Normal ProStep ⟨u, huwf⟩ :=
      normal_seq_left (u := ⟨u, huwf⟩) (v := ⟨v, hvwf⟩) (h := huv) ProRootRule.cod_eq hn
    have hnv : Relation.Normal ProStep ⟨v, hvwf⟩ :=
      normal_seq_right (u := ⟨u, huwf⟩) (v := ⟨v, hvwf⟩) (h := huv) ProRootRule.dom_eq hn
    have hnf_u : u.IsNormalForm S := ihu huwf hpp.1 hnu
    have hnf_v : v.IsNormalForm S := ihv hvwf hpp.2 hnv
    cases hnf_u with
    | id n =>
      have hdom : (Term.mk v hvwf).dom = n := huv.symm
      subst hdom
      exact (hn ⟨⟨v, hvwf⟩, .root (.common (.seq_id_left ⟨v, hvwf⟩))⟩).elim
    | layers hlu =>
      cases hlu with
      | cons k ℓ g hrest _ =>
        rcases huwf with ⟨hw1, hw2, h12⟩
        exact (hn ⟨_, .root (.common (.seq_assoc ⟨layerRaw k ℓ g, hw1⟩ ⟨_, hw2⟩
          ⟨v, hvwf⟩ h12 huv))⟩).elim
      | single k₁ ℓ₁ g₁ =>
        cases hnf_v with
        | id m =>
          have hcod : (layerTerm (S := S) k₁ ℓ₁ g₁).cod = m := huv
          subst hcod
          exact (hn ⟨layerTerm k₁ ℓ₁ g₁,
            .root (.common (.seq_id_right (layerTerm k₁ ℓ₁ g₁)))⟩).elim
        | layers hlv =>
          cases hlv with
          | single k₂ ℓ₂ g₂ =>
            by_cases hlt : k₁ < k₂ + S.dom g₂
            · exact RawTerm.IsNormalForm.layers
                (RawTerm.IsNFLayers.cons k₁ ℓ₁ g₁ (RawTerm.IsNFLayers.single k₂ ℓ₂ g₂) hlt)
            · have hge : k₂ + S.dom g₂ ≤ k₁ := Nat.le_of_not_lt hlt
              exact (hn ⟨_, .root (.layer_comm k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ huv hge)⟩).elim
          | cons k₂ ℓ₂ g₂ hrest hlt2 =>
            by_cases hlt : k₁ < k₂ + S.dom g₂
            · exact RawTerm.IsNormalForm.layers
                (RawTerm.IsNFLayers.cons k₁ ℓ₁ g₁
                  (RawTerm.IsNFLayers.cons k₂ ℓ₂ g₂ hrest hlt2) hlt)
            · have hge : k₂ + S.dom g₂ ≤ k₁ := Nat.le_of_not_lt hlt
              rcases hvwf with ⟨_, hwrest, h2r⟩
              exact (hn ⟨_, .root (.layer_comm_ctx k₁ ℓ₁ k₂ ℓ₂ g₁ g₂ ⟨_, hwrest⟩
                huv h2r hge)⟩).elim

/-! ### Confluence and Completeness (Proposition 3 and Theorem 1, `main.tex:600-614`) -/

/-- Every preprocessed term rewrites in `R` to its normal form `NF(t)`. -/
theorem proStep_reflTransGen_nf {S : Signature.{u}} (hS : S.StateEffectFree)
    {t : Term S} (hpp : t.IsPreprocessed) :
    Relation.ReflTransGen (ProStep (S := S)) t (nf t) := by
  obtain ⟨u, htu, hnu⟩ := (pro_terminating hS).to_normalizing t
  have hupp : u.IsPreprocessed := ProStep.reflTransGen_preserves_isPreprocessed htu hpp
  have hunf : u.IsNormalForm := isNormalForm_of_proNormal hupp hnu
  have heq : nf t = u := (nf_preserved hS htu).trans (nf_of_isNormalForm hunf)
  rwa [heq]

/-- **Proposition 3** (`prop:proconfluence`, `main.tex:600-605`, unbundled on `⟨Σ⟩^pp`):
if `t ∈ ⟨Σ⟩^pp`, `t →*_R u`, and `t →*_R v`, then `u` and `v` are joinable (at `NF(t)`). -/
theorem pro_confluent_of_isPreprocessed {S : Signature.{u}} (hS : S.StateEffectFree)
    {t u v : Term S} (hpp : t.IsPreprocessed)
    (hu : Relation.ReflTransGen (ProStep (S := S)) t u)
    (hv : Relation.ReflTransGen (ProStep (S := S)) t v) :
    Relation.Join (Relation.ReflTransGen (ProStep (S := S))) u v := by
  have hupp := ProStep.reflTransGen_preserves_isPreprocessed hu hpp
  have hvpp := ProStep.reflTransGen_preserves_isPreprocessed hv hpp
  refine ⟨nf t, ?_, ?_⟩
  · rw [nf_preserved hS hu]; exact proStep_reflTransGen_nf hS hupp
  · rw [nf_preserved hS hv]; exact proStep_reflTransGen_nf hS hvpp

/-- Lift `ReflTransGen ProStepPP` down to `ReflTransGen ProStep`. -/
theorem proStepPP_reflTransGen_toTerm {S : Signature.{u}} {a b : PreprocessedTerm S}
    (h : Relation.ReflTransGen (ProStepPP (S := S)) a b) :
    Relation.ReflTransGen (ProStep (S := S)) a.toTerm b.toTerm := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail step

/-- Lift `ReflTransGen ProStep` up to `ReflTransGen ProStepPP`. -/
theorem proStep_reflTransGen_toPP {S : Signature.{u}} {a b : PreprocessedTerm S}
    (h : Relation.ReflTransGen (ProStep (S := S)) a.toTerm b.toTerm) :
    Relation.ReflTransGen (ProStepPP (S := S)) a b := by
  generalize hx : a.toTerm = x at h
  generalize hy : b.toTerm = y at h
  induction h generalizing a b with
  | refl =>
    have hab : a = b := PreprocessedTerm.ext (hx.trans hy.symm)
    subst hab; exact .refl
  | @tail c d hxc hcd ih =>
    have hpc : c.IsPreprocessed :=
      ProStep.reflTransGen_preserves_isPreprocessed hxc (hx ▸ a.preprocessed)
    have h1 : Relation.ReflTransGen (ProStepPP (S := S)) a ⟨c, hpc⟩ := ih hx rfl
    have hstep : ProStepPP ⟨c, hpc⟩ b := by
      unfold ProStepPP
      rw [hy]
      exact hcd
    exact h1.tail hstep

/-- **Proposition 3** (`prop:proconfluence`, `main.tex:600-605`):
The rewriting system `R` is confluent in `⟨Σ⟩^pp` (`Relation.Confluent ProStepPP`). -/
theorem pro_confluent {S : Signature.{u}} (hS : S.StateEffectFree) :
    Relation.Confluent (ProStepPP (S := S)) := by
  intro a b c hab hac
  obtain ⟨w, hbw, hcw⟩ := pro_confluent_of_isPreprocessed hS a.preprocessed
    (proStepPP_reflTransGen_toTerm hab) (proStepPP_reflTransGen_toTerm hac)
  have hwpp : w.IsPreprocessed :=
    ProStep.reflTransGen_preserves_isPreprocessed hbw b.preprocessed
  exact ⟨⟨w, hwpp⟩, proStep_reflTransGen_toPP hbw, proStep_reflTransGen_toPP hcw⟩

/-- **Theorem 1** (`main.tex:609-614`, joinability form):
`NF(t₁) = NF(t₂)` implies `t₁` and `t₂` rewrite in `R` to a common normal form. -/
theorem pro_join_of_nf_eq {S : Signature.{u}} (hS : S.StateEffectFree)
    {t₁ t₂ : Term S} (h₁ : t₁.IsPreprocessed) (h₂ : t₂.IsPreprocessed)
    (hnf : nf t₁ = nf t₂) :
    Relation.Join (Relation.ReflTransGen (ProStep (S := S))) t₁ t₂ :=
  ⟨nf t₁, proStep_reflTransGen_nf hS h₁, hnf ▸ proStep_reflTransGen_nf hS h₂⟩

/-- **Theorem 1** (`main.tex:609-614`):
`NF(t₁) = NF(t₂) → t₁ ↔*_R t₂` for any `t₁, t₂ ∈ ⟨Σ⟩^pp`. -/
theorem pro_eqv_of_nf_eq {S : Signature.{u}} (hS : S.StateEffectFree)
    {t₁ t₂ : Term S} (h₁ : t₁.IsPreprocessed) (h₂ : t₂.IsPreprocessed)
    (hnf : nf t₁ = nf t₂) :
    Relation.EqvGen (ProStep (S := S)) t₁ t₂ := by
  obtain ⟨w, h1w, h2w⟩ := pro_join_of_nf_eq hS h₁ h₂ hnf
  exact Relation.EqvGen.trans t₁ w t₂ h1w.to_eqvGen (Relation.EqvGen.symm _ _ h2w.to_eqvGen)

end Papers.arxiv_2602_11035
