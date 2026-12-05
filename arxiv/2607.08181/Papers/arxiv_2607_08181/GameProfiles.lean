module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lehr, Florian Bruse, "Finite
   Convergence of the Modal Mu-Calculus on Almost-Periodic Words", arXiv:2607.08181,
   https://arxiv.org/abs/2607.08181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Finite.Defs
public import Papers.arxiv_2607_08181.BddStratEval
public import Papers.arxiv_2607_08181.FinParityGames

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Finite Parity-Game Profile Semigroup and Reduced-Game Duality

Defines the finite monotone profile semigroup `GameProfile Q P`, the single-letter parity game
`letterGame` and word-profile morphism `wordProfile` for a well-named closed `NNF` formula `φ₀`,
and the finite reduced parity games `redGame f` and `redGameDual f` together with their duality
partition theorem `redGame_union_dual`.

## Main definitions

* `GameProfile`: finite semigroup of monotone profiles `(Q × Fin P → Bool) → Q → Bool`.
* `LetterV`, `letterGame`, `letterProfile`, `wordProfile`: single-letter parity game and
  nonempty-word semigroup morphism into `GameProfile (Subf φ₀) (2 * k + 1)`.
* `RedV`, `redGame`, `redGameDual`: reduced finite parity games for Player 0 and Player 1 on an
  idempotent profile `f`.

## Main results

* `wordProfile_append`: semigroup homomorphism law for `wordProfile` on nonempty words.
* `redGame_union_dual`: every subformula `q` is won by Player 0 in `redGame f` or by Player 1 in
  `redGameDual f`.
-/

public section

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence

universe u

variable {α : Type u}

/-! ### Finite Parity-Game Profile Semigroup -/

/-- Monotone parity-game profile `(Q × Fin P → Bool) → (Q → Bool)`. -/
structure GameProfile (Q : Type u) (P : ℕ) where
  /-- Underlying monotone Boolean profile transformer. -/
  fn : (Q × Fin P → Bool) → Q → Bool
  /-- Monotonicity with respect to pointwise inclusion of exit targets. -/
  mono : ∀ T₁ T₂ : Q × Fin P → Bool,
    (∀ x, T₁ x = true → T₂ x = true) → ∀ q, fn T₁ q = true → fn T₂ q = true

theorem GameProfile.ext {Q : Type u} {P : ℕ} {f g : GameProfile Q P} (h : f.fn = g.fn) :
    f = g := by
  cases f; cases g; congr

/-- Semigroup multiplication of parity-game profiles via min-priority composition. -/
def GameProfile.mul {Q : Type u} {P : ℕ} (f g : GameProfile Q P) : GameProfile Q P where
  fn T q := f.fn (fun x ↦ g.fn (fun y ↦ T (y.1, min x.2 y.2)) x.1) q
  mono _ _ hT q hq :=
    f.mono _ _ (fun x hx ↦ g.mono _ _ (fun _ hy ↦ hT _ hy) x.1 hx) q hq

instance instSemigroupGameProfile (Q : Type u) (P : ℕ) : Semigroup (GameProfile Q P) where
  mul := GameProfile.mul
  mul_assoc f g h := by
    apply GameProfile.ext
    funext T q
    change f.fn (fun x ↦ g.fn (fun y ↦ h.fn (fun z ↦ T (z.1, min (min x.2 y.2) z.2)) y.1) x.1) q =
      f.fn (fun x ↦ g.fn (fun y ↦ h.fn (fun z ↦ T (z.1, min x.2 (min y.2 z.2))) y.1) x.1) q
    congr 1; funext x; congr 1; funext y; congr 1; funext z
    simp only [min_assoc]

theorem GameProfile.mul_fn {Q : Type u} {P : ℕ} (f g : GameProfile Q P)
    (T : Q × Fin P → Bool) (q : Q) :
    (f * g).fn T q = f.fn (fun x ↦ g.fn (fun y ↦ T (y.1, min x.2 y.2)) x.1) q := by
  rfl

/-- Dual profile `f.dual U q := !(f (!U) q)` exchanging Player 0 and Player 1 targets. -/
def GameProfile.dual {Q : Type u} {P : ℕ} (f : GameProfile Q P) : GameProfile Q P where
  fn U q := !(f.fn (fun x ↦ !(U x)) q)
  mono U₁ U₂ hU q hq := by
    simp only [Bool.not_eq_true'] at hq ⊢
    by_contra hne
    have htrue : f.fn (fun x ↦ !(U₂ x)) q = true := Bool.eq_true_of_not_eq_false hne
    have hle : ∀ x, (!U₂ x) = true → (!U₁ x) = true := by
      intro x hx
      cases h1 : U₁ x
      · rfl
      · rw [hU x h1] at hx
        exact hx
    have h2 := f.mono _ _ hle q htrue
    rw [hq] at h2
    exact Bool.false_ne_true h2

theorem GameProfile.dual_fn {Q : Type u} {P : ℕ} (f : GameProfile Q P) (U : Q × Fin P → Bool)
    (q : Q) : f.dual.fn U q = !(f.fn (fun x ↦ !(U x)) q) := by
  rfl

theorem finite_gameProfile {Q : Type u} [Finite Q] (P : ℕ) : Finite (GameProfile Q P) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have hfin : Finite ((Q × Fin P → Bool) → Q → Bool) := Finite.of_fintype _
  exact @Finite.of_injective _ _ hfin GameProfile.fn fun _ _ h ↦ GameProfile.ext h

/-! ### Single-Letter Parity Game and Word-Profile Morphism -/

/-- Vertex type of the single-letter parity game (`(q, runningMinPrio)` or win/loss sink). -/
abbrev LetterV (Q : Type u) (P : ℕ) : Type u :=
  (Q × Fin P) ⊕ Bool

theorem finite_letterV {Q : Type u} [Finite Q] (P : ℕ) : Finite (LetterV Q P) := by
  have : Fintype Q := Fintype.ofFinite Q
  exact Finite.of_fintype (LetterV Q P)

/-- Single-letter parity game for letter `a : α` and exit target `T` on `Subf φ₀`. -/
noncomputable def letterGame {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool) :
    FinParityGame (LetterV (Subf φ₀) (2 * k + 1)) where
  owner
    | .inl (q, _) => match q.1 with | .and _ _ => true | _ => false
    | .inr _ => false
  prio
    | .inl (q, _) => (subfPrio hwn₀ q).1
    | .inr true => 2 * k
    | .inr false => 2 * k + 1
  edges := {uv |
    match uv.1 with
    | .inr b => uv.2 = .inr b
    | .inl (q, p) =>
      let p' := min p (subfPrio hwn₀ q)
      match hq : q.1 with
      | .bot => uv.2 = .inr false
      | .top => uv.2 = .inr true
      | .atom c => uv.2 = .inr (@decide (a = c) (Classical.propDecidable _))
      | .natom c => uv.2 = .inr (@decide (a ≠ c) (Classical.propDecidable _))
      | .or ψ₁ ψ₂ =>
        uv.2 = .inl (⟨ψ₁, NNF.subformulas_trans NNF.mem_subformulas_or_left (hq ▸ q.2)⟩, p') ∨
        uv.2 = .inl (⟨ψ₂, NNF.subformulas_trans NNF.mem_subformulas_or_right (hq ▸ q.2)⟩, p')
      | .and ψ₁ ψ₂ =>
        uv.2 = .inl (⟨ψ₁, NNF.subformulas_trans NNF.mem_subformulas_and_left (hq ▸ q.2)⟩, p') ∨
        uv.2 = .inl (⟨ψ₂, NNF.subformulas_trans NNF.mem_subformulas_and_right (hq ▸ q.2)⟩, p')
      | .next ψ =>
        uv.2 = .inr (T (⟨ψ, NNF.subformulas_trans NNF.mem_subformulas_next (hq ▸ q.2)⟩, p'))
      | .var X => uv.2 = .inl (binderBody hwn₀ X, p')
      | .fp _ _ ψ =>
        uv.2 = .inl (⟨ψ, NNF.subformulas_trans NNF.mem_subformulas_fp (hq ▸ q.2)⟩, p')}
  hasEdge u := by
    cases u with
    | inr b => exact ⟨.inr b, rfl⟩
    | inl qp =>
      rcases qp with ⟨⟨ψ, hψ⟩, p⟩
      cases ψ with
      | bot | top | atom _ | natom _ | next _ | var _ | fp _ _ _ => exact ⟨_, rfl⟩
      | or _ _ => exact ⟨_, Or.inl rfl⟩
      | and _ _ => exact ⟨_, Or.inl rfl⟩

@[simp]
theorem letterGame_prio_inl {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool) (q : Subf φ₀) (p : Fin (2 * k + 1)) :
    (letterGame hwn₀ a T).prio (.inl (q, p)) = (subfPrio hwn₀ q).1 := by
  rfl

theorem letterGame_owner_inl {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool) (q : Subf φ₀) (p : Fin (2 * k + 1)) :
    (letterGame hwn₀ a T).owner (.inl (q, p)) =
      (match q.1 with | .and _ _ => true | _ => false) := by
  rfl

theorem letterGame_edge_bot_iff {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool) {q : Subf φ₀} (hq : q.1 = .bot)
    (p : Fin (2 * k + 1)) (v : LetterV (Subf φ₀) (2 * k + 1)) :
    (letterGame hwn₀ a T).edge (.inl (q, p)) v ↔ v = .inr false := by
  rcases q with ⟨χ, hχ⟩; dsimp only at hq; subst hq; rfl

theorem letterGame_edge_top_iff {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool) {q : Subf φ₀} (hq : q.1 = .top)
    (p : Fin (2 * k + 1)) (v : LetterV (Subf φ₀) (2 * k + 1)) :
    (letterGame hwn₀ a T).edge (.inl (q, p)) v ↔ v = .inr true := by
  rcases q with ⟨χ, hχ⟩; dsimp only at hq; subst hq; rfl

theorem letterGame_edge_atom_iff {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a c : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool) {q : Subf φ₀} (hq : q.1 = .atom c)
    (p : Fin (2 * k + 1)) (v : LetterV (Subf φ₀) (2 * k + 1)) :
    (letterGame hwn₀ a T).edge (.inl (q, p)) v ↔
      v = .inr (@decide (a = c) (Classical.propDecidable _)) := by
  rcases q with ⟨χ, hχ⟩; dsimp only at hq; subst hq; rfl

theorem letterGame_edge_natom_iff {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a c : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool) {q : Subf φ₀} (hq : q.1 = .natom c)
    (p : Fin (2 * k + 1)) (v : LetterV (Subf φ₀) (2 * k + 1)) :
    (letterGame hwn₀ a T).edge (.inl (q, p)) v ↔
      v = .inr (@decide (a ≠ c) (Classical.propDecidable _)) := by
  rcases q with ⟨χ, hχ⟩; dsimp only at hq; subst hq; rfl

theorem letterGame_edge_or_iff {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool) {q : Subf φ₀} {ψ₁ ψ₂ : NNF α ℕ}
    (hq : q.1 = .or ψ₁ ψ₂) (p : Fin (2 * k + 1)) (v : LetterV (Subf φ₀) (2 * k + 1)) :
    (letterGame hwn₀ a T).edge (.inl (q, p)) v ↔
      v = .inl (⟨ψ₁, NNF.subformulas_trans NNF.mem_subformulas_or_left (hq ▸ q.2)⟩,
        min p (subfPrio hwn₀ q)) ∨
      v = .inl (⟨ψ₂, NNF.subformulas_trans NNF.mem_subformulas_or_right (hq ▸ q.2)⟩,
        min p (subfPrio hwn₀ q)) := by
  rcases q with ⟨χ, hχ⟩; dsimp only at hq; subst hq; rfl

theorem letterGame_edge_and_iff {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool) {q : Subf φ₀} {ψ₁ ψ₂ : NNF α ℕ}
    (hq : q.1 = .and ψ₁ ψ₂) (p : Fin (2 * k + 1)) (v : LetterV (Subf φ₀) (2 * k + 1)) :
    (letterGame hwn₀ a T).edge (.inl (q, p)) v ↔
      v = .inl (⟨ψ₁, NNF.subformulas_trans NNF.mem_subformulas_and_left (hq ▸ q.2)⟩,
        min p (subfPrio hwn₀ q)) ∨
      v = .inl (⟨ψ₂, NNF.subformulas_trans NNF.mem_subformulas_and_right (hq ▸ q.2)⟩,
        min p (subfPrio hwn₀ q)) := by
  rcases q with ⟨χ, hχ⟩; dsimp only at hq; subst hq; rfl

theorem letterGame_edge_next_iff {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool) {q : Subf φ₀} {ψ : NNF α ℕ}
    (hq : q.1 = .next ψ) (p : Fin (2 * k + 1)) (v : LetterV (Subf φ₀) (2 * k + 1)) :
    (letterGame hwn₀ a T).edge (.inl (q, p)) v ↔
      v = .inr (T (⟨ψ, NNF.subformulas_trans NNF.mem_subformulas_next (hq ▸ q.2)⟩, p)) := by
  rcases q with ⟨χ, hχ⟩; dsimp only at hq; subst hq
  have hpr : subfPrio hwn₀ ⟨.next ψ, hχ⟩ = topPrio k := by
    apply Fin.ext
    rw [topPrio_val]
    exact subfPrio_nonvar hwn₀ (q := ⟨.next ψ, hχ⟩) (fun X h ↦ by dsimp only at h; cases h)
  change v = .inr (T (⟨ψ, _⟩, min p (subfPrio hwn₀ ⟨.next ψ, hχ⟩))) ↔ _
  rw [hpr, min_topPrio_right]

theorem letterGame_edge_var_iff {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool) {q : Subf φ₀} {X : ℕ}
    (hq : q.1 = .var X) (p : Fin (2 * k + 1)) (v : LetterV (Subf φ₀) (2 * k + 1)) :
    (letterGame hwn₀ a T).edge (.inl (q, p)) v ↔
      v = .inl (binderBody hwn₀ X, min p (subfPrio hwn₀ q)) := by
  rcases q with ⟨χ, hχ⟩; dsimp only at hq; subst hq; rfl

theorem letterGame_edge_fp_iff {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool) {q : Subf φ₀} {σ : FixpointOp} {X : ℕ}
    {ψ : NNF α ℕ} (hq : q.1 = .fp σ X ψ) (p : Fin (2 * k + 1))
    (v : LetterV (Subf φ₀) (2 * k + 1)) :
    (letterGame hwn₀ a T).edge (.inl (q, p)) v ↔
      v = .inl (⟨ψ, NNF.subformulas_trans NNF.mem_subformulas_fp (hq ▸ q.2)⟩,
        min p (subfPrio hwn₀ q)) := by
  rcases q with ⟨χ, hχ⟩; dsimp only at hq; subst hq; rfl

theorem letterGame_edge_inl_prio {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    {a : α} {T : Subf φ₀ × Fin (2 * k + 1) → Bool} {q q' : Subf φ₀} {p p' : Fin (2 * k + 1)}
    (h : (letterGame hwn₀ a T).edge (.inl (q, p)) (.inl (q', p'))) :
    p' = min p (subfPrio hwn₀ q) := by
  rcases q with ⟨χ, hχ⟩
  cases χ with
  | bot => rw [letterGame_edge_bot_iff hwn₀ a T rfl] at h; cases h
  | top => rw [letterGame_edge_top_iff hwn₀ a T rfl] at h; cases h
  | atom c => rw [letterGame_edge_atom_iff hwn₀ a c T rfl] at h; cases h
  | natom c => rw [letterGame_edge_natom_iff hwn₀ a c T rfl] at h; cases h
  | next _ => rw [letterGame_edge_next_iff hwn₀ a T rfl] at h; cases h
  | or _ _ =>
    rw [letterGame_edge_or_iff hwn₀ a T rfl] at h
    rcases h with h | h <;> exact (Prod.mk.inj (Sum.inl.inj h)).2
  | and _ _ =>
    rw [letterGame_edge_and_iff hwn₀ a T rfl] at h
    rcases h with h | h <;> exact (Prod.mk.inj (Sum.inl.inj h)).2
  | var _ =>
    rw [letterGame_edge_var_iff hwn₀ a T rfl] at h
    exact (Prod.mk.inj (Sum.inl.inj h)).2
  | fp _ _ _ =>
    rw [letterGame_edge_fp_iff hwn₀ a T rfl] at h
    exact (Prod.mk.inj (Sum.inl.inj h)).2

/-- Player 0 winning region predicate of `letterGame hwn₀ a T`. -/
def LetterWin₀ {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool)
    (v : LetterV (Subf φ₀) (2 * k + 1)) : Prop :=
  ∃ (W₀ : Set (LetterV (Subf φ₀) (2 * k + 1))) (σ₀ : _ → _),
    v ∈ W₀ ∧ (letterGame hwn₀ a T).IsValidStrat false W₀ σ₀ ∧
    ∀ π, π 0 ∈ W₀ → (letterGame hwn₀ a T).FollowsStrat false σ₀ π →
      (letterGame hwn₀ a T).WinsParity false π

theorem not_mem_W₀_sink_false {k : ℕ} {φ₀ : NNF α ℕ} {hwn₀ : NNF.WellNamed ∅ 0 k φ₀}
    {a : α} {T : Subf φ₀ × Fin (2 * k + 1) → Bool}
    {W₀ : Set (LetterV (Subf φ₀) (2 * k + 1))} {σ₀ : _ → _}
    (hval : (letterGame hwn₀ a T).IsValidStrat false W₀ σ₀)
    (hwin : ∀ π, π 0 ∈ W₀ → (letterGame hwn₀ a T).FollowsStrat false σ₀ π →
      (letterGame hwn₀ a T).WinsParity false π) :
    Sum.inr false ∉ W₀ := by
  rw [FinParityGame.isValidStrat_iff] at hval
  intro hm
  have hfol : (letterGame hwn₀ a T).FollowsStrat false σ₀ (fun _ ↦ Sum.inr false) := by
    rw [FinParityGame.followsStrat_iff]
    intro _
    refine ⟨rfl, fun _ ↦ ?_⟩
    exact (hval.1 _ hm rfl).1.symm
  obtain ⟨d, hpar, hinf, _⟩ := FinParityGame.winsParity_iff.mp (hwin _ hm hfol)
  obtain ⟨n, _, hp⟩ := hinf 0
  dsimp only [letterGame] at hp
  simp only [Bool.false_eq_true, ↓reduceIte] at hpar
  omega

theorem not_mem_W₁_sink_true {k : ℕ} {φ₀ : NNF α ℕ} {hwn₀ : NNF.WellNamed ∅ 0 k φ₀}
    {a : α} {T : Subf φ₀ × Fin (2 * k + 1) → Bool}
    {W₁ : Set (LetterV (Subf φ₀) (2 * k + 1))} {σ₁ : _ → _}
    (hwin : ∀ π, π 0 ∈ W₁ → (letterGame hwn₀ a T).FollowsStrat true σ₁ π →
      (letterGame hwn₀ a T).WinsParity true π) :
    Sum.inr true ∉ W₁ := by
  intro hm
  have hfol : (letterGame hwn₀ a T).FollowsStrat true σ₁ (fun _ ↦ Sum.inr true) :=
    FinParityGame.followsStrat_iff.mpr fun _ ↦
      ⟨rfl, fun h ↦ False.elim (Bool.false_ne_true h)⟩
  obtain ⟨d, hpar, hinf, _⟩ := FinParityGame.winsParity_iff.mp (hwin _ hm hfol)
  obtain ⟨n, _, hp⟩ := hinf 0
  dsimp only [letterGame] at hp
  simp only [↓reduceIte] at hpar
  omega

/-- Mutual exclusion of Player 0 and Player 1 winning strategies on any parity game. -/
theorem disjoint_win_strats {V : Type u} {G : FinParityGame V} {W₀ W₁ : Set V}
    {σ₀ σ₁ : V → V}
    (hv0 : G.IsValidStrat false W₀ σ₀)
    (hw0 : ∀ π, π 0 ∈ W₀ → G.FollowsStrat false σ₀ π → G.WinsParity false π)
    (hv1 : G.IsValidStrat true W₁ σ₁)
    (hw1 : ∀ π, π 0 ∈ W₁ → G.FollowsStrat true σ₁ π → G.WinsParity true π)
    {v : V} (h0 : v ∈ W₀) (h1 : v ∈ W₁) : False := by
  rw [FinParityGame.isValidStrat_iff] at hv0 hv1
  let step : V → V := fun x ↦ if G.owner x = false then σ₀ x else σ₁ x
  let π : ℕ → V := fun n ↦ Nat.rec v (fun _ cur ↦ step cur) n
  have hπ_in : ∀ n, π n ∈ W₀ ∧ π n ∈ W₁ ∧ G.edge (π n) (π (n + 1)) ∧
      (G.owner (π n) = false → π (n + 1) = σ₀ (π n)) ∧
      (G.owner (π n) = true → π (n + 1) = σ₁ (π n)) := by
    intro n
    induction n with
    | zero =>
      change v ∈ W₀ ∧ v ∈ W₁ ∧ G.edge v (step v) ∧
        (G.owner v = false → step v = σ₀ v) ∧ (G.owner v = true → step v = σ₁ v)
      cases hown : G.owner v
      · exact ⟨h0, h1, by simpa [step, hown] using (hv0.1 v h0 hown).1,
          fun _ ↦ by simp [step, hown], fun h ↦ False.elim (Bool.false_ne_true h)⟩
      · exact ⟨h0, h1, by simpa [step, hown] using (hv1.1 v h1 hown).1,
          fun h ↦ False.elim (Bool.false_ne_true h.symm), fun _ ↦ by simp [step, hown]⟩
    | succ n ih =>
      obtain ⟨hn0, hn1, hedge, hs0, hs1⟩ := ih
      have hn1_0 : π (n + 1) ∈ W₀ := by
        cases hown : G.owner (π n)
        · rw [hs0 hown]; exact (hv0.1 _ hn0 hown).2
        · exact hv0.2 _ hn0 (by simp [hown]) _ hedge
      have hn1_1 : π (n + 1) ∈ W₁ := by
        cases hown : G.owner (π n)
        · exact hv1.2 _ hn1 (by simp [hown]) _ hedge
        · rw [hs1 hown]; exact (hv1.1 _ hn1 hown).2
      change π (n + 1) ∈ W₀ ∧ π (n + 1) ∈ W₁ ∧ G.edge (π (n + 1)) (step (π (n + 1))) ∧
        (G.owner (π (n + 1)) = false → step (π (n + 1)) = σ₀ (π (n + 1))) ∧
        (G.owner (π (n + 1)) = true → step (π (n + 1)) = σ₁ (π (n + 1)))
      cases hown : G.owner (π (n + 1))
      · exact ⟨hn1_0, hn1_1, by simpa [step, hown] using (hv0.1 _ hn1_0 hown).1,
          fun _ ↦ by simp [step, hown], fun h ↦ False.elim (Bool.false_ne_true h)⟩
      · exact ⟨hn1_0, hn1_1, by simpa [step, hown] using (hv1.1 _ hn1_1 hown).1,
          fun h ↦ False.elim (Bool.false_ne_true h.symm), fun _ ↦ by simp [step, hown]⟩
  exact FinParityGame.not_winsParity_both
    ⟨hw0 π h0 (FinParityGame.followsStrat_iff.mpr fun n ↦
        ⟨(hπ_in n).2.2.1, (hπ_in n).2.2.2.1⟩),
     hw1 π h1 (FinParityGame.followsStrat_iff.mpr fun n ↦
        ⟨(hπ_in n).2.2.1, (hπ_in n).2.2.2.2⟩)⟩

theorem letterWin₀_iff_W₀ {k : ℕ} {φ₀ : NNF α ℕ} {hwn₀ : NNF.WellNamed ∅ 0 k φ₀}
    {a : α} {T : Subf φ₀ × Fin (2 * k + 1) → Bool}
    {W₀ W₁ : Set (LetterV (Subf φ₀) (2 * k + 1))} {σ₀ σ₁ : _ → _}
    (hun : W₀ ∪ W₁ = Set.univ)
    (hv0 : (letterGame hwn₀ a T).IsValidStrat false W₀ σ₀)
    (hw0 : ∀ π, π 0 ∈ W₀ → (letterGame hwn₀ a T).FollowsStrat false σ₀ π →
      (letterGame hwn₀ a T).WinsParity false π)
    (hv1 : (letterGame hwn₀ a T).IsValidStrat true W₁ σ₁)
    (hw1 : ∀ π, π 0 ∈ W₁ → (letterGame hwn₀ a T).FollowsStrat true σ₁ π →
      (letterGame hwn₀ a T).WinsParity true π)
    (v : LetterV (Subf φ₀) (2 * k + 1)) :
    LetterWin₀ hwn₀ a T v ↔ v ∈ W₀ := by
  constructor
  · rintro ⟨W₀', σ₀', hv', hv0', hw0'⟩
    have hm : v ∈ W₀ ∪ W₁ := hun.symm ▸ Set.mem_univ v
    rcases hm with h0 | h1
    · exact h0
    · exact False.elim (disjoint_win_strats hv0' hw0' hv1 hw1 hv' h1)
  · intro hv0_mem
    exact ⟨W₀, σ₀, hv0_mem, hv0, hw0⟩

/-- Single-letter profile `letterProfile hwn₀ a`. -/
noncomputable def letterProfile {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a : α) : GameProfile (Subf φ₀) (2 * k + 1) where
  fn T q := by classical exact decide (LetterWin₀ hwn₀ a T (.inl (q, topPrio k)))
  mono T₁ T₂ hT q hq := by
    classical
    simp only [decide_eq_true_eq] at hq ⊢
    obtain ⟨W₀, σ₀, hmem, hv0, hw0⟩ := hq
    have hnotF : Sum.inr false ∉ W₀ := not_mem_W₀_sink_false hv0 hw0
    have hv0' := FinParityGame.isValidStrat_iff.mp hv0
    have hedge_eq : ∀ u ∈ W₀, ∀ v,
        (letterGame hwn₀ a T₁).edge u v ↔ (letterGame hwn₀ a T₂).edge u v := by
      intro u hu v
      cases u with
      | inr b => rfl
      | inl qp =>
        rcases qp with ⟨⟨ψ, hψ⟩, p⟩
        cases ψ with
        | next χ =>
          rw [letterGame_edge_next_iff hwn₀ a T₁ rfl, letterGame_edge_next_iff hwn₀ a T₂ rfl]
          have hT1 : T₁ (⟨χ, NNF.subformulas_trans NNF.mem_subformulas_next hψ⟩, p) = true := by
            have hstep := hv0'.1 _ hu rfl
            rw [letterGame_edge_next_iff hwn₀ a T₁ rfl] at hstep
            cases hval : T₁ (⟨χ, NNF.subformulas_trans NNF.mem_subformulas_next hψ⟩, p)
            · rw [hval] at hstep
              exact False.elim (hnotF (hstep.1 ▸ hstep.2))
            · rfl
          rw [hT1, hT _ hT1]
        | bot | top | atom _ | natom _ | or _ _ | and _ _ | var _ | fp _ _ _ => rfl
    have hval2 : (letterGame hwn₀ a T₂).IsValidStrat false W₀ σ₀ :=
      FinParityGame.isValidStrat_iff.mpr
        ⟨fun u hu hown ↦ ⟨(hedge_eq u hu (σ₀ u)).mp (hv0'.1 u hu hown).1, (hv0'.1 u hu hown).2⟩,
         fun u hu hown v hv ↦ hv0'.2 u hu hown v ((hedge_eq u hu v).mpr hv)⟩
    refine ⟨W₀, σ₀, hmem, hval2, fun π h0 hfol ↦ ?_⟩
    have hstay : ∀ n, π n ∈ W₀ := fun n ↦
      FinParityGame.mem_of_isValidStrat hval2 h0 hfol n
    have hfol' := FinParityGame.followsStrat_iff.mp hfol
    exact FinParityGame.winsParity_iff.mpr <|
      (FinParityGame.winsParity_iff (G := letterGame hwn₀ a T₁)).mp <|
        hw0 π h0 (FinParityGame.followsStrat_iff.mpr fun n ↦
          ⟨(hedge_eq (π n) (hstay n) (π (n + 1))).mpr (hfol' n).1, (hfol' n).2⟩)

theorem letterProfile_fn_eq_true_iff {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (a : α) (T : Subf φ₀ × Fin (2 * k + 1) → Bool) (q : Subf φ₀) :
    (letterProfile hwn₀ a).fn T q = true ↔ LetterWin₀ hwn₀ a T (.inl (q, topPrio k)) := by
  classical
  change decide (LetterWin₀ hwn₀ a T (.inl (q, topPrio k))) = true ↔ _
  exact decide_eq_true_iff

/-- Identity profile `T ↦ (q ↦ T (q, topPrio k))` (used only on empty list). -/
def idProfile {k : ℕ} (φ₀ : NNF α ℕ) : GameProfile (Subf φ₀) (2 * k + 1) where
  fn T q := T (q, topPrio k)
  mono _ _ hT _ hq := hT _ hq

/-- Word-profile semigroup morphism on nonempty words over `α`. -/
noncomputable def wordProfile {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) :
    List α → GameProfile (Subf φ₀) (2 * k + 1)
  | [] => idProfile φ₀
  | [a] => letterProfile hwn₀ a
  | a :: b :: rest => letterProfile hwn₀ a * wordProfile hwn₀ (b :: rest)

theorem wordProfile_append {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) :
    ∀ u v : List α, u ≠ [] → v ≠ [] →
      wordProfile hwn₀ (u ++ v) = wordProfile hwn₀ u * wordProfile hwn₀ v := by
  intro u
  induction u with
  | nil => intro _ hu; exact False.elim (hu rfl)
  | cons a rest ih =>
    intro v _ hv
    cases rest with
    | nil =>
      cases v with
      | nil => exact False.elim (hv rfl)
      | cons b v' => rfl
    | cons b rest' =>
      change letterProfile hwn₀ a * wordProfile hwn₀ ((b :: rest') ++ v) =
        (letterProfile hwn₀ a * wordProfile hwn₀ (b :: rest')) * wordProfile hwn₀ v
      rw [ih v (List.cons_ne_nil _ _) hv, mul_assoc]

theorem wordProfile_extract_succ {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (w : ωSequence α) {j t : ℕ} (hlt : j + 1 < t) :
    wordProfile hwn₀ (w.extract j t) =
      letterProfile hwn₀ (w j) * wordProfile hwn₀ (w.extract (j + 1) t) := by
  have h1 : [w j] = w.extract j (j + 1) := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rw [ωSequence.get_extract (by omega), Nat.add_zero]; rfl
  have hcat : [w j] ++ w.extract (j + 1) t = w.extract j t := by
    rw [h1]; exact ωSequence.append_extract_extract (by omega) (by omega)
  rw [← hcat, wordProfile_append hwn₀ [w j] (w.extract (j + 1) t) (List.cons_ne_nil _ _)
    (fun heq ↦ by have := ωSequence.extract_eq_nil_iff.mp heq; omega)]
  rfl

theorem wordProfile_extract_single {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (w : ωSequence α) (j : ℕ) :
    wordProfile hwn₀ (w.extract j (j + 1)) = letterProfile hwn₀ (w j) := by
  have h1 : w.extract j (j + 1) = [w j] := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rw [ωSequence.get_extract (by omega), Nat.add_zero]; rfl
  rw [h1]; rfl

/-! ### Finite Reduced Parity Games `redGame` and `redGameDual` + Duality -/

/-- Vertex type of the reduced finite parity game on a profile over `(Q, Fin P)`. -/
abbrev RedV (Q : Type u) (P : ℕ) : Type u :=
  Q ⊕ (Q × Fin P → Bool) ⊕ (Q × Fin P) ⊕ Bool

theorem finite_redV {Q : Type u} [Finite Q] (P : ℕ) : Finite (RedV Q P) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  exact Finite.of_fintype (RedV Q P)

/-- Reduced finite parity game `H_f` for Player 0 (`false`) on profile `f`. -/
def redGame {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1)) :
    FinParityGame (RedV Q (2 * k + 1)) where
  owner
    | .inl _ => false
    | .inr (.inl _) => true
    | .inr (.inr (.inl _)) => false
    | .inr (.inr (.inr _)) => false
  prio
    | .inl _ => 2 * k
    | .inr (.inl _) => 2 * k
    | .inr (.inr (.inl (_, p))) => p.1
    | .inr (.inr (.inr true)) => 2 * k
    | .inr (.inr (.inr false)) => 2 * k + 1
  edges := {uv |
    match uv.1 with
    | .inl q =>
      (∃ T, f.fn T q = true ∧ uv.2 = .inr (.inl T)) ∨
      ((∀ T, f.fn T q = false) ∧ uv.2 = .inr (.inr (.inr false)))
    | .inr (.inl T) =>
      (∃ x, T x = true ∧ uv.2 = .inr (.inr (.inl x))) ∨
      ((∀ x, T x = false) ∧ uv.2 = .inr (.inr (.inr true)))
    | .inr (.inr (.inl (q', _))) => uv.2 = .inl q'
    | .inr (.inr (.inr b)) => uv.2 = .inr (.inr (.inr b))}
  hasEdge u := by
    cases u with
    | inl q =>
      by_cases h : ∃ T, f.fn T q = true
      · obtain ⟨T, hT⟩ := h; exact ⟨.inr (.inl T), Or.inl ⟨T, hT, rfl⟩⟩
      · refine ⟨.inr (.inr (.inr false)), Or.inr ⟨fun T ↦ ?_, rfl⟩⟩
        exact Bool.eq_false_iff.mpr fun ht ↦ h ⟨T, ht⟩
    | inr u =>
      rcases u with T | ⟨q', p⟩ | b
      · by_cases h : ∃ x, T x = true
        · obtain ⟨x, hx⟩ := h; exact ⟨.inr (.inr (.inl x)), Or.inl ⟨x, hx, rfl⟩⟩
        · refine ⟨.inr (.inr (.inr true)), Or.inr ⟨fun x ↦ ?_, rfl⟩⟩
          exact Bool.eq_false_iff.mpr fun ht ↦ h ⟨x, ht⟩
      · exact ⟨.inl q', rfl⟩
      · exact ⟨.inr (.inr (.inr b)), rfl⟩

/-- Dual reduced finite parity game `H_f^∂` for Player 1 (`true`) on `f.dual`. -/
def redGameDual {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1)) :
    FinParityGame (RedV Q (2 * k + 1)) where
  owner
    | .inl _ => true
    | .inr (.inl _) => false
    | .inr (.inr (.inl _)) => false
    | .inr (.inr (.inr _)) => false
  prio
    | .inl _ => 2 * k
    | .inr (.inl _) => 2 * k
    | .inr (.inr (.inl (_, p))) => p.1
    | .inr (.inr (.inr true)) => 2 * k
    | .inr (.inr (.inr false)) => 2 * k + 1
  edges := {uv |
    match uv.1 with
    | .inl q =>
      (∃ U, f.dual.fn U q = true ∧ uv.2 = .inr (.inl U)) ∨
      ((∀ U, f.dual.fn U q = false) ∧ uv.2 = .inr (.inr (.inr true)))
    | .inr (.inl U) =>
      (∃ x, U x = true ∧ uv.2 = .inr (.inr (.inl x))) ∨
      ((∀ x, U x = false) ∧ uv.2 = .inr (.inr (.inr false)))
    | .inr (.inr (.inl (q', _))) => uv.2 = .inl q'
    | .inr (.inr (.inr b)) => uv.2 = .inr (.inr (.inr b))}
  hasEdge u := by
    cases u with
    | inl q =>
      by_cases h : ∃ U, f.dual.fn U q = true
      · obtain ⟨U, hU⟩ := h; exact ⟨.inr (.inl U), Or.inl ⟨U, hU, rfl⟩⟩
      · refine ⟨.inr (.inr (.inr true)), Or.inr ⟨fun U ↦ ?_, rfl⟩⟩
        exact Bool.eq_false_iff.mpr fun ht ↦ h ⟨U, ht⟩
    | inr u =>
      rcases u with U | ⟨q', p⟩ | b
      · by_cases h : ∃ x, U x = true
        · obtain ⟨x, hx⟩ := h; exact ⟨.inr (.inr (.inl x)), Or.inl ⟨x, hx, rfl⟩⟩
        · refine ⟨.inr (.inr (.inr false)), Or.inr ⟨fun x ↦ ?_, rfl⟩⟩
          exact Bool.eq_false_iff.mpr fun ht ↦ h ⟨x, ht⟩
      · exact ⟨.inl q', rfl⟩
      · exact ⟨.inr (.inr (.inr b)), rfl⟩

@[simp] theorem redGame_owner_inl {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1)) (q : Q) :
    (redGame f).owner (.inl q) = false := by rfl
@[simp] theorem redGame_owner_tgt {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (T : Q × Fin (2 * k + 1) → Bool) : (redGame f).owner (.inr (.inl T)) = true := by rfl
@[simp] theorem redGame_owner_exit {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (x : Q × Fin (2 * k + 1)) : (redGame f).owner (.inr (.inr (.inl x))) = false := by rfl

@[simp] theorem redGame_prio_inl {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1)) (q : Q) :
    (redGame f).prio (.inl q) = 2 * k := by rfl
@[simp] theorem redGame_prio_tgt {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (T : Q × Fin (2 * k + 1) → Bool) : (redGame f).prio (.inr (.inl T)) = 2 * k := by rfl
@[simp] theorem redGame_prio_exit {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (x : Q × Fin (2 * k + 1)) : (redGame f).prio (.inr (.inr (.inl x))) = x.2.1 := by rfl

@[simp] theorem redGameDual_owner_inl {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (q : Q) : (redGameDual f).owner (.inl q) = true := by rfl
@[simp] theorem redGameDual_owner_tgt {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (U : Q × Fin (2 * k + 1) → Bool) : (redGameDual f).owner (.inr (.inl U)) = false := by rfl
@[simp] theorem redGameDual_owner_exit {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (x : Q × Fin (2 * k + 1)) : (redGameDual f).owner (.inr (.inr (.inl x))) = false := by rfl

@[simp] theorem redGameDual_prio_inl {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (q : Q) : (redGameDual f).prio (.inl q) = 2 * k := by rfl
@[simp] theorem redGameDual_prio_tgt {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (U : Q × Fin (2 * k + 1) → Bool) : (redGameDual f).prio (.inr (.inl U)) = 2 * k := by rfl
@[simp] theorem redGameDual_prio_exit {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (x : Q × Fin (2 * k + 1)) : (redGameDual f).prio (.inr (.inr (.inl x))) = x.2.1 := by rfl

theorem redGame_edge_inl_iff {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1)) (q : Q)
    (v : RedV Q (2 * k + 1)) :
    (redGame f).edge (.inl q) v ↔
      (∃ T, f.fn T q = true ∧ v = .inr (.inl T)) ∨
      ((∀ T, f.fn T q = false) ∧ v = .inr (.inr (.inr false))) := by
  rfl

theorem redGame_edge_tgt_iff {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (T : Q × Fin (2 * k + 1) → Bool) (v : RedV Q (2 * k + 1)) :
    (redGame f).edge (.inr (.inl T)) v ↔
      (∃ x, T x = true ∧ v = .inr (.inr (.inl x))) ∨
      ((∀ x, T x = false) ∧ v = .inr (.inr (.inr true))) := by
  rfl

theorem redGame_edge_exit_iff {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (x : Q × Fin (2 * k + 1)) (v : RedV Q (2 * k + 1)) :
    (redGame f).edge (.inr (.inr (.inl x))) v ↔ v = .inl x.1 := by
  rfl

theorem redGameDual_edge_inl_iff {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1)) (q : Q)
    (v : RedV Q (2 * k + 1)) :
    (redGameDual f).edge (.inl q) v ↔
      (∃ U, f.dual.fn U q = true ∧ v = .inr (.inl U)) ∨
      ((∀ U, f.dual.fn U q = false) ∧ v = .inr (.inr (.inr true))) := by
  rfl

theorem redGameDual_edge_tgt_iff {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (U : Q × Fin (2 * k + 1) → Bool) (v : RedV Q (2 * k + 1)) :
    (redGameDual f).edge (.inr (.inl U)) v ↔
      (∃ x, U x = true ∧ v = .inr (.inr (.inl x))) ∨
      ((∀ x, U x = false) ∧ v = .inr (.inr (.inr false))) := by
  rfl

theorem redGameDual_edge_exit_iff {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    (x : Q × Fin (2 * k + 1)) (v : RedV Q (2 * k + 1)) :
    (redGameDual f).edge (.inr (.inr (.inl x))) v ↔ v = .inl x.1 := by
  rfl

theorem redGame_sink_false_not_W₀ {Q : Type u} {k : ℕ} {f : GameProfile Q (2 * k + 1)}
    {W₀ : Set (RedV Q (2 * k + 1))} {σ₀ : _ → _}
    (hval : (redGame f).IsValidStrat false W₀ σ₀)
    (hwin : ∀ π, π 0 ∈ W₀ → (redGame f).FollowsStrat false σ₀ π →
      (redGame f).WinsParity false π) :
    Sum.inr (.inr (.inr false)) ∉ W₀ := by
  rw [FinParityGame.isValidStrat_iff] at hval
  intro hm
  have hfol : (redGame f).FollowsStrat false σ₀ (fun _ ↦ .inr (.inr (.inr false))) :=
    FinParityGame.followsStrat_iff.mpr fun _ ↦
      ⟨rfl, fun _ ↦ (hval.1 _ hm rfl).1.symm⟩
  obtain ⟨d, hpar, hinf, _⟩ := FinParityGame.winsParity_iff.mp (hwin _ hm hfol)
  obtain ⟨n, _, hp⟩ := hinf 0
  dsimp only [redGame] at hp
  simp only [Bool.false_eq_true, ↓reduceIte] at hpar
  omega

theorem redGameDual_sink_false_not_W₀ {Q : Type u} {k : ℕ} {f : GameProfile Q (2 * k + 1)}
    {W₀ : Set (RedV Q (2 * k + 1))} {σ₀ : _ → _}
    (hval : (redGameDual f).IsValidStrat false W₀ σ₀)
    (hwin : ∀ π, π 0 ∈ W₀ → (redGameDual f).FollowsStrat false σ₀ π →
      (redGameDual f).WinsParity false π) :
    Sum.inr (.inr (.inr false)) ∉ W₀ := by
  rw [FinParityGame.isValidStrat_iff] at hval
  intro hm
  have hfol : (redGameDual f).FollowsStrat false σ₀ (fun _ ↦ .inr (.inr (.inr false))) :=
    FinParityGame.followsStrat_iff.mpr fun _ ↦
      ⟨rfl, fun _ ↦ (hval.1 _ hm rfl).1.symm⟩
  obtain ⟨d, hpar, hinf, _⟩ := FinParityGame.winsParity_iff.mp (hwin _ hm hfol)
  obtain ⟨n, _, hp⟩ := hinf 0
  dsimp only [redGameDual] at hp
  simp only [Bool.false_eq_true, ↓reduceIte] at hpar
  omega

theorem redGameDual_sink_true_not_W₁ {Q : Type u} {k : ℕ} {f : GameProfile Q (2 * k + 1)}
    {W₁ : Set (RedV Q (2 * k + 1))} {σ₁ : _ → _}
    (hwin : ∀ π, π 0 ∈ W₁ → (redGameDual f).FollowsStrat true σ₁ π →
      (redGameDual f).WinsParity true π) :
    Sum.inr (.inr (.inr true)) ∉ W₁ := by
  intro hm
  have hfol : (redGameDual f).FollowsStrat true σ₁ (fun _ ↦ .inr (.inr (.inr true))) :=
    FinParityGame.followsStrat_iff.mpr fun _ ↦
      ⟨rfl, fun h ↦ False.elim (Bool.false_ne_true h)⟩
  obtain ⟨d, hpar, hinf, _⟩ := FinParityGame.winsParity_iff.mp (hwin _ hm hfol)
  obtain ⟨n, _, hp⟩ := hinf 0
  dsimp only [redGameDual] at hp
  simp only [↓reduceIte] at hpar
  omega

/-- **Reduced-Game Duality**: every `q : Q` is won by Player 0 in `redGame f` or by Player 1 in
`redGameDual f`. -/
theorem redGame_union_dual {Q : Type u} {k : ℕ} (f : GameProfile Q (2 * k + 1))
    {W₀ W₁ W₀' W₁' : Set (RedV Q (2 * k + 1))} {σ₁ τ₀ : _ → _}
    (hun : W₀ ∪ W₁ = Set.univ)
    (hv1 : (redGame f).IsValidStrat true W₁ σ₁)
    (hw1 : ∀ π, π 0 ∈ W₁ → (redGame f).FollowsStrat true σ₁ π → (redGame f).WinsParity true π)
    (hun' : W₀' ∪ W₁' = Set.univ)
    (hv0' : (redGameDual f).IsValidStrat false W₀' τ₀)
    (hw0' : ∀ π, π 0 ∈ W₀' → (redGameDual f).FollowsStrat false τ₀ π →
      (redGameDual f).WinsParity false π) :
    ∀ q : Q, Sum.inl q ∈ W₀ ∨ Sum.inl q ∈ W₁' := by
  classical
  have hnotF' : Sum.inr (.inr (.inr false)) ∉ W₀' := redGameDual_sink_false_not_W₀ hv0' hw0'
  rw [FinParityGame.isValidStrat_iff] at hv1 hv0'
  intro q
  by_cases hq1 : Sum.inl q ∈ W₁'
  · exact Or.inr hq1
  · left
    have hq0' : Sum.inl q ∈ W₀' := by
      rcases (hun'.symm ▸ Set.mem_univ (Sum.inl q) : Sum.inl q ∈ W₀' ∪ W₁') with h | h
      · exact h
      · exact False.elim (hq1 h)
    let T_of : Q → Q × Fin (2 * k + 1) → Bool := fun q' x ↦
      decide (∃ U, f.dual.fn U q' = true ∧ τ₀ (.inr (.inl U)) = .inr (.inr (.inl x)))
    have hT_true : ∀ q', Sum.inl q' ∈ W₀' → f.fn (T_of q') q' = true := by
      intro q' hq'
      by_contra hne
      have hfalse : f.fn (T_of q') q' = false := Bool.eq_false_iff.mpr hne
      let U₀ : Q × Fin (2 * k + 1) → Bool := fun x ↦ !(T_of q' x)
      have hU0_dual : f.dual.fn U₀ q' = true := by
        rw [GameProfile.dual_fn]
        have hfun : (fun x ↦ !(U₀ x)) = T_of q' := funext fun x ↦ Bool.not_not _
        rw [hfun, hfalse]; rfl
      have hU0_in : Sum.inr (.inl U₀) ∈ W₀' :=
        hv0'.2 (.inl q') hq' (by simp [redGameDual]) (.inr (.inl U₀)) (Or.inl ⟨U₀, hU0_dual, rfl⟩)
      have hstep := hv0'.1 (.inr (.inl U₀)) hU0_in rfl
      rcases hstep.1 with ⟨x, hxU0, hτeq⟩ | ⟨_, hτeq⟩
      · have hTx : T_of q' x = true := by
          simp only [T_of, decide_eq_true_eq]
          exact ⟨U₀, hU0_dual, hτeq⟩
        simp only [U₀, hTx, Bool.not_true, Bool.false_eq_true] at hxU0
      · exact hnotF' (hτeq ▸ hstep.2)
    have hT_succ : ∀ q' x, Sum.inl q' ∈ W₀' → T_of q' x = true →
        ∃ U, f.dual.fn U q' = true ∧ τ₀ (.inr (.inl U)) = .inr (.inr (.inl x)) ∧
          Sum.inr (.inr (.inl x)) ∈ W₀' ∧ Sum.inl x.1 ∈ W₀' := by
      intro q' x hq' hTx
      simp only [T_of, decide_eq_true_eq] at hTx
      obtain ⟨U, hU, hτeq⟩ := hTx
      have hU_in : Sum.inr (.inl U) ∈ W₀' :=
        hv0'.2 (.inl q') hq' (by simp [redGameDual]) (.inr (.inl U)) (Or.inl ⟨U, hU, rfl⟩)
      have hx_in : Sum.inr (.inr (.inl x)) ∈ W₀' := hτeq ▸ (hv0'.1 (.inr (.inl U)) hU_in rfl).2
      have hq''_in : Sum.inl x.1 ∈ W₀' := by
        have hstep := hv0'.1 (.inr (.inr (.inl x))) hx_in rfl
        exact hstep.1 ▸ hstep.2
      exact ⟨U, hU, hτeq, hx_in, hq''_in⟩
    have hq_not_W1 : Sum.inl q ∉ W₁ := by
      intro hqW1
      have hround : ∀ s : {q' : Q // Sum.inl q' ∈ W₀' ∧ Sum.inl q' ∈ W₁},
          ∃ (x : Q × Fin (2 * k + 1)) (U : Q × Fin (2 * k + 1) → Bool),
            T_of s.1 x = true ∧
            σ₁ (.inr (.inl (T_of s.1))) = .inr (.inr (.inl x)) ∧
            f.dual.fn U s.1 = true ∧
            τ₀ (.inr (.inl U)) = .inr (.inr (.inl x)) ∧
            Sum.inl x.1 ∈ W₀' ∧ Sum.inl x.1 ∈ W₁ := by
        rintro ⟨q', hq'0, hq'1⟩
        have hTf := hT_true q' hq'0
        have hT_in_W1 : Sum.inr (.inl (T_of q')) ∈ W₁ :=
          hv1.2 (.inl q') hq'1 (by simp [redGame]) (.inr (.inl (T_of q')))
            (Or.inl ⟨T_of q', hTf, rfl⟩)
        have hstep1 := hv1.1 (.inr (.inl (T_of q'))) hT_in_W1 rfl
        rcases hstep1.1 with ⟨x, hxT, hσeq⟩ | ⟨_, hσeq⟩
        · obtain ⟨U, hU, hτeq, _, hx0'⟩ := hT_succ q' x hq'0 hxT
          have hx_in_W1 : Sum.inr (.inr (.inl x)) ∈ W₁ := hσeq ▸ hstep1.2
          have hq''_in_W1 : Sum.inl x.1 ∈ W₁ :=
            hv1.2 (.inr (.inr (.inl x))) hx_in_W1 (by simp [redGame]) (.inl x.1) rfl
          exact ⟨x, U, hxT, hσeq, hU, hτeq, hx0', hq''_in_W1⟩
        · exfalso
          have hsink_in : Sum.inr (.inr (.inr true)) ∈ W₁ := hσeq ▸ hstep1.2
          have hfol_sink : (redGame f).FollowsStrat true σ₁ (fun _ ↦ .inr (.inr (.inr true))) :=
            FinParityGame.followsStrat_iff.mpr fun _ ↦
              ⟨rfl, fun h ↦ False.elim (Bool.false_ne_true h)⟩
          obtain ⟨d, hpar, hinf, _⟩ :=
            FinParityGame.winsParity_iff.mp (hw1 _ hsink_in hfol_sink)
          obtain ⟨_, _, hp⟩ := hinf 0
          dsimp only [redGame] at hp
          simp only [↓reduceIte] at hpar
          omega
      choose nextX nextU hnxT hnxσ hnxU hnxτ hnx0 hnx1 using hround
      let State := {q' : Q // Sum.inl q' ∈ W₀' ∧ Sum.inl q' ∈ W₁}
      let s0 : State := ⟨q, hq0', hqW1⟩
      let seq : ℕ → State := fun r ↦
        Nat.rec s0 (fun _ acc ↦ ⟨(nextX acc).1, hnx0 acc, hnx1 acc⟩) r
      have hseq_succ : ∀ r, (seq (r + 1)).1 = (nextX (seq r)).1 := fun _ ↦ rfl
      let πf : ℕ → RedV Q (2 * k + 1) := fun n ↦
        match n % 3 with
        | 0 => .inl (seq (n / 3)).1
        | 1 => .inr (.inl (T_of (seq (n / 3)).1))
        | _ => .inr (.inr (.inl (nextX (seq (n / 3)))))
      let πd : ℕ → RedV Q (2 * k + 1) := fun n ↦
        match n % 3 with
        | 0 => .inl (seq (n / 3)).1
        | 1 => .inr (.inl (nextU (seq (n / 3))))
        | _ => .inr (.inr (.inl (nextX (seq (n / 3)))))
      have hprio_eq : ∀ n, (redGame f).prio (πf n) = (redGameDual f).prio (πd n) := by
        intro n
        dsimp only [πf, πd]
        have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod with h | h | h <;> simp [h, redGame, redGameDual]
      have hfol_f : (redGame f).FollowsStrat true σ₁ πf := by
        rw [FinParityGame.followsStrat_iff]
        intro n
        have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod with h | h | h
        · have h1 : (n + 1) % 3 = 1 := by omega
          have hd : (n + 1) / 3 = n / 3 := by omega
          simp only [πf, h, h1, hd]
          exact ⟨Or.inl ⟨T_of (seq (n / 3)).1, hT_true _ (seq (n / 3)).2.1, rfl⟩,
            fun hown ↦ False.elim (Bool.false_ne_true hown)⟩
        · have h1 : (n + 1) % 3 = 2 := by omega
          have hd : (n + 1) / 3 = n / 3 := by omega
          simp only [πf, h, h1, hd]
          exact ⟨Or.inl ⟨nextX (seq (n / 3)), hnxT (seq (n / 3)), rfl⟩,
            fun _ ↦ (hnxσ (seq (n / 3))).symm⟩
        · have h1 : (n + 1) % 3 = 0 := by omega
          have hd : (n + 1) / 3 = n / 3 + 1 := by omega
          simp only [πf, h, h1, hd, hseq_succ]
          exact ⟨rfl, fun hown ↦ False.elim (Bool.false_ne_true hown)⟩
      have hfol_d : (redGameDual f).FollowsStrat false τ₀ πd := by
        rw [FinParityGame.followsStrat_iff]
        intro n
        have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod with h | h | h
        · have h1 : (n + 1) % 3 = 1 := by omega
          have hd : (n + 1) / 3 = n / 3 := by omega
          simp only [πd, h, h1, hd]
          exact ⟨Or.inl ⟨nextU (seq (n / 3)), hnxU (seq (n / 3)), rfl⟩,
            fun hown ↦ False.elim (Bool.false_ne_true hown.symm)⟩
        · have h1 : (n + 1) % 3 = 2 := by omega
          have hd : (n + 1) / 3 = n / 3 := by omega
          simp only [πd, h, h1, hd]
          have hstep_d := hnxτ (seq (n / 3))
          have hU_in : Sum.inr (.inl (nextU (seq (n / 3)))) ∈ W₀' :=
            hv0'.2 _ (seq (n / 3)).2.1 (by simp [redGameDual]) _
              (Or.inl ⟨nextU (seq (n / 3)), hnxU (seq (n / 3)), rfl⟩)
          have hedge_d : (redGameDual f).edge (.inr (.inl (nextU (seq (n / 3)))))
              (.inr (.inr (.inl (nextX (seq (n / 3)))))) :=
            hstep_d ▸ (hv0'.1 _ hU_in rfl).1
          exact ⟨hedge_d, fun _ ↦ hstep_d.symm⟩
        · have h1 : (n + 1) % 3 = 0 := by omega
          have hd : (n + 1) / 3 = n / 3 + 1 := by omega
          simp only [πd, h, h1, hd, hseq_succ]
          have hstep_exit :
              (redGameDual f).edge (.inr (.inr (.inl (nextX (seq (n / 3))))))
                (τ₀ (.inr (.inr (.inl (nextX (seq (n / 3))))))) :=
            (hv0'.1 (.inr (.inr (.inl (nextX (seq (n / 3)))))) (by
              have hU_in : Sum.inr (.inl (nextU (seq (n / 3)))) ∈ W₀' :=
                hv0'.2 _ (seq (n / 3)).2.1 (by simp [redGameDual]) _
                  (Or.inl ⟨nextU (seq (n / 3)), hnxU (seq (n / 3)), rfl⟩)
              exact (hnxτ (seq (n / 3))) ▸ (hv0'.1 _ hU_in rfl).2) rfl).1
          exact ⟨rfl, fun _ ↦ hstep_exit.symm⟩
      have hwin_f : (redGame f).WinsParity true πf :=
        hw1 πf (by simpa [πf, seq, s0] using hqW1) hfol_f
      have hwin_d : (redGameDual f).WinsParity false πd :=
        hw0' πd (by simpa [πd, seq, s0] using hq0') hfol_d
      obtain ⟨d1, hp1, hinf1, hge1⟩ := FinParityGame.winsParity_iff.mp hwin_f
      obtain ⟨d0, hp0, hinf0, hge0⟩ := FinParityGame.winsParity_iff.mp hwin_d
      have hinf0' : ∀ N, ∃ n ≥ N, (redGame f).prio (πf n) = d0 := fun N ↦ by
        obtain ⟨n, hn, hp⟩ := hinf0 N; exact ⟨n, hn, (hprio_eq n).trans hp⟩
      have hge0' : ∃ N, ∀ n ≥ N, d0 ≤ (redGame f).prio (πf n) := by
        obtain ⟨N, hN⟩ := hge0; exact ⟨N, fun n hn ↦ by rw [hprio_eq n]; exact hN n hn⟩
      have heq := FinParityGame.minInfPrio_unique hinf1 hge1 hinf0' hge0'
      subst heq
      simp at hp0 hp1
      omega
    rcases (hun.symm ▸ Set.mem_univ (Sum.inl q) : Sum.inl q ∈ W₀ ∪ W₁) with h | h
    · exact h
    · exact False.elim (hq_not_W1 h)

end Papers.arxiv_2607_08181
