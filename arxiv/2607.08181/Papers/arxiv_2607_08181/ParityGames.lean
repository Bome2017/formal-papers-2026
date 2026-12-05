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
public import Mathlib.Basic.Finite.Defs
public import Papers.arxiv_2607_08181.MuCalculus
public import Papers.arxiv_2607_08181.NNF
public import Papers.arxiv_2607_08181.TrivialAutomata
public import Papers.arxiv_2607_08181.UnfoldMu
public import Papers.arxiv_2607_08181.Words

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Papers.arxiv_2607_08181.BddStratEval
import Papers.arxiv_2607_08181.FinParityGames
import Papers.arxiv_2607_08181.GameProfiles
import Papers.arxiv_2607_08181.MuConvergence
import Papers.arxiv_2607_08181.SemigroupFactorization

/-!
# Finite Convergence on Almost-Periodic Words via Parity-Game Profiles

Applies `exists_bounded_idempotent_factorization` to the finite parity-game profile morphism
`wordProfile` of a well-named closed `NNF` formula `φ₀`, solves the finite reduced parity game
`redGame f` and its dual `redGameDual f` via `finParityGame_determinacy`, and glues positional
letter- and block-level strategies into `BddStrat` witnesses with a uniform bad-priority visit
bound `N`. Combining `BddStrat.eval₀` and `BddStrat.eval₁` proves finite convergence on
almost-periodic words, Proposition `prop:mfcs` (`main.tex:325-329`), and the main characterization
theorem (`main.tex:123-124, 358-359`).

## Main results

* `hasFiniteConvergence_of_isAlmostPeriodic`: every almost-periodic word over a finite alphabet
  has finite convergence for the modal μ-calculus `L_μ`.
* `hasFiniteConvergence_of_wordHasBoundedRuns`: Proposition `prop:mfcs` (`main.tex:325-329`):
  every word over a finite alphabet on which all trivial automata have bounded runs has finite
  convergence.
* `hasFiniteConvergence_iff_isAlmostPeriodic`: main characterization theorem
  (`main.tex:123-124, 358-359`): an infinite word over a finite alphabet has finite convergence
  for `L_μ` if and only if it is almost periodic.
-/

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence

universe u

variable {α : Type u}

/-! ### Segment Letter Target Function -/

/-- Target function for the single-letter game at position `pos` within a segment ending at
`segEnd` with accumulated segment priority `segPrio` and segment-exit target `segTgt`. -/
private noncomputable def segLetterTgt {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (w : ωSequence α) (pos segEnd : ℕ) (segPrio : Fin (2 * k + 1))
    (segTgt : Subf φ₀ × Fin (2 * k + 1) → Bool) :
    Subf φ₀ × Fin (2 * k + 1) → Bool :=
  if pos + 1 < segEnd then
    fun x ↦ (wordProfile hwn₀ (w.extract (pos + 1) segEnd)).fn
      (fun y ↦ segTgt (y.1, min (min segPrio x.2) y.2)) x.1
  else
    fun x ↦ segTgt (x.1, min segPrio x.2)

private lemma letterProfile_segLetterTgt {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀)
    (w : ωSequence α) {pos segEnd : ℕ} (hlt : pos < segEnd)
    (segPrio : Fin (2 * k + 1)) (segTgt : Subf φ₀ × Fin (2 * k + 1) → Bool) (r : Subf φ₀) :
    (letterProfile hwn₀ (w pos)).fn (segLetterTgt hwn₀ w pos segEnd segPrio segTgt) r =
      (wordProfile hwn₀ (w.extract pos segEnd)).fn
        (fun y ↦ segTgt (y.1, min segPrio y.2)) r := by
  by_cases h : pos + 1 < segEnd
  · rw [wordProfile_extract_succ hwn₀ w h, GameProfile.mul_fn]
    simp only [segLetterTgt, h, ↓reduceIte, min_assoc]
  · have heq : segEnd = pos + 1 := by omega
    subst heq
    rw [wordProfile_extract_single hwn₀ w pos]
    simp only [segLetterTgt, h, ↓reduceIte]

private lemma sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℕ) (M : ℕ)
    (hf : ∀ x ∈ s, f x ≤ M) : ∑ x ∈ s, f x ≤ s.card * M := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    omega

/-! ### Factored Glued-Strategy Context and Bounded-Visit Analysis -/

/-- Bundled idempotent factorization and solved finite parity games for a well-named `NNF`
formula `φ₀` on an almost-periodic word `w`. -/
private structure GluedCtx (w : ωSequence α) {k : ℕ} {φ₀ : NNF α ℕ}
    (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) where
  finLV : Fintype (LetterV (Subf φ₀) (2 * k + 1))
  finRV : Fintype (RedV (Subf φ₀) (2 * k + 1))
  f : GameProfile (Subf φ₀) (2 * k + 1)
  L : ℕ
  q : ℕ → ℕ
  hq_lt : ∀ m, q m < q (m + 1)
  hq_gap : ∀ m, q (m + 1) - q m ≤ L
  hq_f : ∀ m, wordProfile hwn₀ (w.extract (q m) (q (m + 1))) = f
  W₀R : Set (RedV (Subf φ₀) (2 * k + 1))
  W₁D : Set (RedV (Subf φ₀) (2 * k + 1))
  σ₀R : RedV (Subf φ₀) (2 * k + 1) → RedV (Subf φ₀) (2 * k + 1)
  σ₁D : RedV (Subf φ₀) (2 * k + 1) → RedV (Subf φ₀) (2 * k + 1)
  hv0R : (redGame f).IsValidStrat false W₀R σ₀R
  hw0R : ∀ π, π 0 ∈ W₀R → (redGame f).FollowsStrat false σ₀R π → (redGame f).WinsParity false π
  hv1D : (redGameDual f).IsValidStrat true W₁D σ₁D
  hw1D : ∀ π, π 0 ∈ W₁D → (redGameDual f).FollowsStrat true σ₁D π →
    (redGameDual f).WinsParity true π
  hdual : ∀ r : Subf φ₀, Sum.inl r ∈ W₀R ∨ Sum.inl r ∈ W₁D
  W₀L : α → (Subf φ₀ × Fin (2 * k + 1) → Bool) → Set (LetterV (Subf φ₀) (2 * k + 1))
  W₁L : α → (Subf φ₀ × Fin (2 * k + 1) → Bool) → Set (LetterV (Subf φ₀) (2 * k + 1))
  σ₀L : α → (Subf φ₀ × Fin (2 * k + 1) → Bool) →
    LetterV (Subf φ₀) (2 * k + 1) → LetterV (Subf φ₀) (2 * k + 1)
  σ₁L : α → (Subf φ₀ × Fin (2 * k + 1) → Bool) →
    LetterV (Subf φ₀) (2 * k + 1) → LetterV (Subf φ₀) (2 * k + 1)
  hv0L : ∀ a T, (letterGame hwn₀ a T).IsValidStrat false (W₀L a T) (σ₀L a T)
  hw0L : ∀ a T π, π 0 ∈ W₀L a T → (letterGame hwn₀ a T).FollowsStrat false (σ₀L a T) π →
    (letterGame hwn₀ a T).WinsParity false π
  hv1L : ∀ a T, (letterGame hwn₀ a T).IsValidStrat true (W₁L a T) (σ₁L a T)
  hw1L : ∀ a T π, π 0 ∈ W₁L a T → (letterGame hwn₀ a T).FollowsStrat true (σ₁L a T) π →
    (letterGame hwn₀ a T).WinsParity true π
  hletter_mem_iff : ∀ (p : Bool) a T r,
    (letterProfile hwn₀ a).fn T r = !p ↔
      Sum.inl (r, topPrio k) ∈ (if p then W₁L a T else W₀L a T)
  blockTgt : Bool → Subf φ₀ → Subf φ₀ × Fin (2 * k + 1) → Bool
  hblk_spec : ∀ (p : Bool) (r : Subf φ₀),
    Sum.inl r ∈ (if p then W₁D else W₀R) →
      f.fn (blockTgt p r) r = !p ∧
      (let V_T : RedV (Subf φ₀) (2 * k + 1) :=
          Sum.inr (.inl (if p then fun x ↦ !(blockTgt p r x) else blockTgt p r));
       (if p then σ₁D else σ₀R) (.inl r) = V_T ∧
       (if p then redGameDual f else redGame f).edge (.inl r) V_T ∧
       V_T ∈ (if p then W₁D else W₀R) ∧
       ∀ x, blockTgt p r x = !p →
         (if p then redGameDual f else redGame f).edge V_T (.inr (.inr (.inl x))) ∧
         Sum.inr (.inr (.inl x)) ∈ (if p then W₁D else W₀R) ∧
         Sum.inl x.1 ∈ (if p then W₁D else W₀R))

namespace GluedCtx

variable {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ} {hwn₀ : NNF.WellNamed ∅ 0 k φ₀}

private def RG (C : GluedCtx w hwn₀) (p : Bool) : FinParityGame (RedV (Subf φ₀) (2 * k + 1)) :=
  if p then redGameDual C.f else redGame C.f

private def WR (C : GluedCtx w hwn₀) (p : Bool) : Set (RedV (Subf φ₀) (2 * k + 1)) :=
  if p then C.W₁D else C.W₀R

private def σR (C : GluedCtx w hwn₀) (p : Bool) :
    RedV (Subf φ₀) (2 * k + 1) → RedV (Subf φ₀) (2 * k + 1) :=
  if p then C.σ₁D else C.σ₀R

private def WL (C : GluedCtx w hwn₀) (p : Bool) (a : α)
    (T : Subf φ₀ × Fin (2 * k + 1) → Bool) : Set (LetterV (Subf φ₀) (2 * k + 1)) :=
  if p then C.W₁L a T else C.W₀L a T

private def σL (C : GluedCtx w hwn₀) (p : Bool) (a : α)
    (T : Subf φ₀ × Fin (2 * k + 1) → Bool) :
    LetterV (Subf φ₀) (2 * k + 1) → LetterV (Subf φ₀) (2 * k + 1) :=
  if p then C.σ₁L a T else C.σ₀L a T

private def N_L (C : GluedCtx w hwn₀) : ℕ :=
  @Fintype.card (LetterV (Subf φ₀) (2 * k + 1)) C.finLV

private def N_R (C : GluedCtx w hwn₀) : ℕ :=
  @Fintype.card (RedV (Subf φ₀) (2 * k + 1)) C.finRV

private def M_pref (C : GluedCtx w hwn₀) : ℕ :=
  max (C.q 0) C.L

private def N_bound (C : GluedCtx w hwn₀) : ℕ :=
  (C.M_pref + (C.N_R + 2) * C.L) * C.N_L

private noncomputable def T_pref (C : GluedCtx w hwn₀) : Subf φ₀ × Fin (2 * k + 1) → Bool :=
  fun x ↦ @decide (Sum.inl x.1 ∈ C.W₀R) (Classical.propDecidable _)

private noncomputable def segTgtOf (C : GluedCtx w hwn₀) (p : Bool) (inTail : Bool)
    (startQ : Subf φ₀) : Subf φ₀ × Fin (2 * k + 1) → Bool :=
  if inTail then C.blockTgt p startQ else C.T_pref

private def segEndOf (C : GluedCtx w hwn₀) (m₀ : ℕ) (inTail : Bool) (bIdx : ℕ) : ℕ :=
  if inTail then C.q (bIdx + 1) else C.q m₀

private noncomputable def letterTgtOf (C : GluedCtx w hwn₀) (p : Bool) (m₀ pos : ℕ)
    (inTail : Bool) (bIdx : ℕ) (startQ : Subf φ₀) (segPrio : Fin (2 * k + 1)) :
    Subf φ₀ × Fin (2 * k + 1) → Bool :=
  segLetterTgt hwn₀ w pos (C.segEndOf m₀ inTail bIdx) segPrio (C.segTgtOf p inTail startQ)

private lemma hq_strict (C : GluedCtx w hwn₀) : StrictMono C.q :=
  strictMono_nat_of_lt_succ C.hq_lt

private lemma T_pref_ok (C : GluedCtx w hwn₀) (p : Bool) (x : Subf φ₀ × Fin (2 * k + 1))
    (hx : C.T_pref x = !p) : Sum.inl x.1 ∈ C.WR p := by
  cases p with
  | false =>
    simp only [T_pref, Bool.not_false, decide_eq_true_eq] at hx
    exact hx
  | true =>
    simp only [T_pref, Bool.not_true, decide_eq_false_iff_not] at hx
    rcases C.hdual x.1 with h0 | h1
    · exact False.elim (hx h0)
    · exact h1

private lemma WL_val (C : GluedCtx w hwn₀) (p : Bool) (a : α)
    (T : Subf φ₀ × Fin (2 * k + 1) → Bool) :
    (letterGame hwn₀ a T).IsValidStrat p (C.WL p a T) (C.σL p a T) := by
  cases p
  · exact C.hv0L a T
  · exact C.hv1L a T

private lemma WL_win (C : GluedCtx w hwn₀) (p : Bool) (a : α)
    (T : Subf φ₀ × Fin (2 * k + 1) → Bool) (π : ℕ → LetterV (Subf φ₀) (2 * k + 1)) :
    π 0 ∈ C.WL p a T → (letterGame hwn₀ a T).FollowsStrat p (C.σL p a T) π →
      (letterGame hwn₀ a T).WinsParity p π := by
  cases p
  · exact C.hw0L a T π
  · exact C.hw1L a T π

private lemma WL_not_bad_sink (C : GluedCtx w hwn₀) (p : Bool) (a : α)
    (T : Subf φ₀ × Fin (2 * k + 1) → Bool) : Sum.inr p ∉ C.WL p a T := by
  cases p
  · exact not_mem_W₀_sink_false (C.hv0L a T) (C.hw0L a T)
  · exact not_mem_W₁_sink_true (C.hw1L a T)

private lemma WR_win (C : GluedCtx w hwn₀) (p : Bool)
    (π : ℕ → RedV (Subf φ₀) (2 * k + 1)) :
    π 0 ∈ C.WR p → (C.RG p).FollowsStrat p (C.σR p) π → (C.RG p).WinsParity p π := by
  cases p
  · exact C.hw0R π
  · exact C.hw1D π

end GluedCtx

/-- Flat state structure for the glued strategy starting from `(i₀, m₀)` for player `p`. -/
private structure GluedState {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} (C : GluedCtx w hwn₀) (i₀ m₀ : ℕ) (p : Bool) where
  pos : ℕ
  inTail : Bool
  bIdx : ℕ
  startQ : Subf φ₀
  subf : Subf φ₀
  curPrio : Fin (2 * k + 1)
  segPrio : Fin (2 * k + 1)
  hdom : if inTail = true then
      m₀ ≤ bIdx ∧ C.q bIdx ≤ pos ∧ pos < C.q (bIdx + 1) ∧ Sum.inl startQ ∈ C.WR p
    else i₀ ≤ pos ∧ pos < C.q m₀
  hwin : Sum.inl (subf, curPrio) ∈
    C.WL p (w pos) (C.letterTgtOf p m₀ pos inTail bIdx startQ segPrio)

private noncomputable def GluedState.lTgt {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {C : GluedCtx w hwn₀} {i₀ m₀ : ℕ} {p : Bool}
    (s : GluedState C i₀ m₀ p) : Subf φ₀ × Fin (2 * k + 1) → Bool :=
  C.letterTgtOf p m₀ s.pos s.inTail s.bIdx s.startQ s.segPrio

/-- Single step of the glued strategy: either an intra-letter move in `letterGame` or a `next`
advance across positions/blocks. -/
private def gluedStep {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {C : GluedCtx w hwn₀} {i₀ m₀ : ℕ} {p : Bool}
    (s s' : GluedState C i₀ m₀ p) : Prop :=
  ((∀ ψ : NNF α ℕ, s.subf.1 ≠ .next ψ) ∧
    s'.pos = s.pos ∧ s'.inTail = s.inTail ∧ s'.bIdx = s.bIdx ∧
    s'.startQ = s.startQ ∧ s'.segPrio = s.segPrio ∧
    (letterGame hwn₀ (w s.pos) s.lTgt).edge
      (.inl (s.subf, s.curPrio)) (.inl (s'.subf, s'.curPrio)) ∧
    ((letterGame hwn₀ (w s.pos) s.lTgt).owner (.inl (s.subf, s.curPrio)) = p →
      Sum.inl (s'.subf, s'.curPrio) =
        C.σL p (w s.pos) s.lTgt (.inl (s.subf, s.curPrio)))) ∨
  (∃ ψ : NNF α ℕ, s.subf.1 = .next ψ ∧ s'.subf.1 = ψ ∧
    s'.pos = s.pos + 1 ∧ s'.curPrio = topPrio k ∧
    if s.pos + 1 < C.segEndOf m₀ s.inTail s.bIdx then
      s'.inTail = s.inTail ∧ s'.bIdx = s.bIdx ∧ s'.startQ = s.startQ ∧
      s'.segPrio = min s.segPrio s.curPrio
    else
      s'.inTail = true ∧ s'.bIdx = (if s.inTail then s.bIdx + 1 else m₀) ∧
      s'.startQ = s'.subf ∧ s'.segPrio = topPrio k)

private lemma glued_pos_mono {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {C : GluedCtx w hwn₀} {i₀ m₀ : ℕ} {p : Bool}
    {m : ℕ} {γ : Fin (m + 1) → GluedState C i₀ m₀ p}
    (hstep : ∀ i : Fin m, gluedStep (γ i.castSucc) (γ i.succ)) :
    Monotone (fun i : Fin (m + 1) ↦ (γ i).pos) := by
  intro a b hab
  have hwalk : ∀ r (hr : a.1 + r ≤ m), (γ a).pos ≤ (γ ⟨a.1 + r, by omega⟩).pos := by
    intro r
    induction r with
    | zero => intro _; exact le_refl _
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have hs := hstep ⟨a.1 + r, by omega⟩
      have hcast : (⟨a.1 + r, by omega⟩ : Fin m).castSucc = ⟨a.1 + r, by omega⟩ := Fin.ext rfl
      have hsucc : (⟨a.1 + r, by omega⟩ : Fin m).succ = ⟨a.1 + (r + 1), by omega⟩ :=
        Fin.ext (by simp [Fin.succ]; omega)
      rw [hcast, hsucc] at hs
      rcases hs with ⟨_, hp, _⟩ | ⟨_, _, _, hp, _⟩ <;> omega
  have hres := hwalk (b.1 - a.1) (by omega)
  have hbeq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (m + 1)) = b := Fin.ext (by dsimp; omega)
  rwa [hbeq] at hres

private lemma glued_inTail_mono {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} {C : GluedCtx w hwn₀} {i₀ m₀ : ℕ} {p : Bool}
    {m : ℕ} {γ : Fin (m + 1) → GluedState C i₀ m₀ p}
    (hstep : ∀ i : Fin m, gluedStep (γ i.castSucc) (γ i.succ))
    {u v : Fin (m + 1)} (huv : u ≤ v) (hu : (γ u).inTail = true) :
    (γ v).inTail = true := by
  have hwalk : ∀ r (hr : u.1 + r ≤ m), (γ ⟨u.1 + r, by omega⟩).inTail = true := by
    intro r
    induction r with
    | zero => intro _; exact hu
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have hs := hstep ⟨u.1 + r, by omega⟩
      have hcast : (⟨u.1 + r, by omega⟩ : Fin m).castSucc = ⟨u.1 + r, by omega⟩ := Fin.ext rfl
      have hsucc : (⟨u.1 + r, by omega⟩ : Fin m).succ = ⟨u.1 + (r + 1), by omega⟩ :=
        Fin.ext (by simp [Fin.succ]; omega)
      rw [hcast, hsucc] at hs
      rcases hs with ⟨_, _, ht, _⟩ | ⟨_, _, _, _, _, hbr⟩
      · exact ht.trans h1
      · by_cases hlt : (γ ⟨u.1 + r, by omega⟩).pos + 1 <
            C.segEndOf m₀ (γ ⟨u.1 + r, by omega⟩).inTail (γ ⟨u.1 + r, by omega⟩).bIdx
        · simp only [hlt, ↓reduceIte] at hbr; exact hbr.1.trans h1
        · simp only [hlt, ↓reduceIte] at hbr; exact hbr.1
  have hres := hwalk (v.1 - u.1) (by omega)
  have hveq : (⟨u.1 + (v.1 - u.1), by omega⟩ : Fin (m + 1)) = v := Fin.ext (by dsimp; omega)
  rwa [hveq] at hres

/-- At most `C.N_L` bad-priority visits at any single word position `j`. -/
private lemma glued_fiber_le {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} (C : GluedCtx w hwn₀) {i₀ m₀ : ℕ} {p : Bool}
    {d : ℕ} (hbad : d % 2 ≠ if p then 1 else 0)
    {m : ℕ} {γ : Fin (m + 1) → GluedState C i₀ m₀ p}
    (hstep : ∀ i : Fin m, gluedStep (γ i.castSucc) (γ i.succ))
    (hge : ∀ i : Fin (m + 1), d ≤ (subfPrio hwn₀ (γ i).subf).1)
    {S : Finset (Fin (m + 1))} (hS : ∀ i ∈ S, (subfPrio hwn₀ (γ i).subf).1 = d)
    (j : ℕ) : (S.filter fun i ↦ (γ i).pos = j).card ≤ C.N_L := by
  classical
  have hpos_mono := glued_pos_mono hstep
  let F := S.filter fun i ↦ (γ i).pos = j
  change F.card ≤ C.N_L
  by_cases hFne : F.Nonempty
  · let a : Fin (m + 1) := F.min' hFne
    let b : Fin (m + 1) := F.max' hFne
    have haF : a ∈ F := F.min'_mem hFne
    have hbF : b ∈ F := F.max'_mem hFne
    have ha_pos : (γ a).pos = j := (Finset.mem_filter.mp haF).2
    have hb_pos : (γ b).pos = j := (Finset.mem_filter.mp hbF).2
    have hab : a.1 ≤ b.1 := F.min'_le b hbF
    have hconst_pos : ∀ t (ht : t ≤ m), a.1 ≤ t → t ≤ b.1 → (γ ⟨t, by omega⟩).pos = j := by
      intro t ht h1 h2
      have hle1 : (γ a).pos ≤ (γ ⟨t, by omega⟩).pos := hpos_mono (show a ≤ ⟨t, by omega⟩ from h1)
      have hle2 : (γ ⟨t, by omega⟩).pos ≤ (γ b).pos :=
        hpos_mono (show (⟨t, by omega⟩ : Fin (m + 1)) ≤ b from h2)
      omega
    have hconst_meta : ∀ r (hr : a.1 + r ≤ b.1),
        (γ ⟨a.1 + r, by omega⟩).inTail = (γ a).inTail ∧
        (γ ⟨a.1 + r, by omega⟩).bIdx = (γ a).bIdx ∧
        (γ ⟨a.1 + r, by omega⟩).startQ = (γ a).startQ ∧
        (γ ⟨a.1 + r, by omega⟩).segPrio = (γ a).segPrio := by
      intro r
      induction r with
      | zero => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
      | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        have hs := hstep ⟨a.1 + r, by omega⟩
        have hcast : (⟨a.1 + r, by omega⟩ : Fin m).castSucc = ⟨a.1 + r, by omega⟩ := Fin.ext rfl
        have hsucc : (⟨a.1 + r, by omega⟩ : Fin m).succ = ⟨a.1 + (r + 1), by omega⟩ :=
          Fin.ext (by simp [Fin.succ]; omega)
        rw [hcast, hsucc] at hs
        rcases hs with ⟨_, _, ht, hb, hsq, hsp, _, _⟩ | ⟨_, _, _, hinc, _⟩
        · exact ⟨ht.trans h1.1, hb.trans h1.2.1, hsq.trans h1.2.2.1, hsp.trans h1.2.2.2⟩
        · have hp1 := hconst_pos (a.1 + r) (by omega) (by omega) (by omega)
          have hp2 := hconst_pos (a.1 + (r + 1)) (by omega) (by omega) (by omega)
          omega
    let len := b.1 - a.1
    let T0 := (γ a).lTgt
    let lpath : Fin (len + 1) → LetterV (Subf φ₀) (2 * k + 1) := fun r ↦
      .inl ((γ ⟨a.1 + r.1, by omega⟩).subf, (γ ⟨a.1 + r.1, by omega⟩).curPrio)
    have hlpath_step : ∀ r : Fin len,
        (letterGame hwn₀ (w j) T0).edge (lpath r.castSucc) (lpath r.succ) ∧
        ((letterGame hwn₀ (w j) T0).owner (lpath r.castSucc) = p →
          lpath r.succ = C.σL p (w j) T0 (lpath r.castSucc)) := by
      intro r
      have hs := hstep ⟨a.1 + r.1, by omega⟩
      have hcast : (⟨a.1 + r.1, by omega⟩ : Fin m).castSucc = ⟨a.1 + r.castSucc.1, by omega⟩ :=
        Fin.ext rfl
      have hsucc : (⟨a.1 + r.1, by omega⟩ : Fin m).succ = ⟨a.1 + r.succ.1, by omega⟩ :=
        Fin.ext (by simp [Fin.succ]; omega)
      rw [hcast, hsucc] at hs
      rcases hs with ⟨_, _, _, _, _, _, hedge, hst⟩ | ⟨_, _, _, hinc, _⟩
      · have hm := hconst_meta r.1 (by omega)
        have hp : (γ ⟨a.1 + r.castSucc.1, by omega⟩).pos = j :=
          hconst_pos (a.1 + r.1) (by omega) (by omega) (by omega)
        have hT_eq : (γ ⟨a.1 + r.castSucc.1, by omega⟩).lTgt = T0 := by
          simp only [GluedState.lTgt, T0, hp, ha_pos]
          change C.letterTgtOf p m₀ j (γ ⟨a.1 + r.1, _⟩).inTail (γ ⟨a.1 + r.1, _⟩).bIdx
            (γ ⟨a.1 + r.1, _⟩).startQ (γ ⟨a.1 + r.1, _⟩).segPrio = _
          rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
        rw [hp, hT_eq] at hedge hst
        exact ⟨hedge, hst⟩
      · have hp1 := hconst_pos (a.1 + r.1) (by omega) (by omega) (by omega)
        have hp2 := hconst_pos (a.1 + (r.1 + 1)) (by omega) (by omega) (by omega)
        have hcast' : (⟨a.1 + r.castSucc.1, by omega⟩ : Fin (m + 1)) = ⟨a.1 + r.1, by omega⟩ :=
          Fin.ext rfl
        have hsucc' : (⟨a.1 + r.succ.1, by omega⟩ : Fin (m + 1)) = ⟨a.1 + (r.1 + 1), by omega⟩ :=
          Fin.ext (by simp [Fin.succ])
        rw [hcast', hsucc'] at hinc
        omega
    have hlpath0 : lpath 0 ∈ C.WL p (w j) T0 := by
      have ha_eq : (⟨a.1 + 0, by omega⟩ : Fin (m + 1)) = a := Fin.ext (by simp)
      change Sum.inl ((γ ⟨a.1 + 0, _⟩).subf, (γ ⟨a.1 + 0, _⟩).curPrio) ∈ C.WL p (w j) T0
      rw [ha_eq, ← ha_pos]
      exact (γ a).hwin
    have hcard_l : (Finset.univ.filter fun r : Fin (len + 1) ↦
        (letterGame hwn₀ (w j) T0).prio (lpath r) = d).card ≤ C.N_L :=
      @FinParityGame.bounded_bad_prio_visits _ C.finLV _ _ _ _
        (C.WL_win p (w j) T0) _ hbad _ lpath hlpath0 hlpath_step
        (fun r ↦ by simpa [lpath] using hge ⟨a.1 + r.1, by omega⟩)
    let inj : Fin (m + 1) → Fin (len + 1) := fun i ↦
      if hi : i ∈ F then ⟨i.1 - a.1, by have := F.le_max' i hi; omega⟩ else 0
    have hinj_mem : ∀ i ∈ F, inj i ∈ Finset.univ.filter fun r : Fin (len + 1) ↦
        (letterGame hwn₀ (w j) T0).prio (lpath r) = d := by
      intro i hi
      have hle_a : a.1 ≤ i.1 := F.min'_le i hi
      have hle_b : i.1 ≤ b.1 := F.le_max' i hi
      have hi_eq : (⟨a.1 + (i.1 - a.1), by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [inj, hi, ↓reduceDIte, lpath, letterGame_prio_inl]
      rw [hi_eq]
      exact hS i (Finset.mem_filter.mp hi).1
    have hinj_on : Set.InjOn inj (F : Set (Fin (m + 1))) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 : a.1 ≤ i₁.1 := F.min'_le i₁ hi₁
      have h2 : a.1 ≤ i₂.1 := F.min'_le i₂ hi₂
      have hv := congrArg Fin.val heq
      simp only [inj, show i₁ ∈ F from hi₁, show i₂ ∈ F from hi₂, ↓reduceDIte] at hv
      exact Fin.ext (by omega)
    exact le_trans (Finset.card_le_card_of_injOn inj hinj_mem hinj_on) hcard_l
  · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]
    exact Nat.zero_le _

/-- Block-level reduced-game transition extracted across a full tail block `[e₁, e₂)` from
`q b` to `q (b + 1)`. -/
private lemma glued_block_trans {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} (C : GluedCtx w hwn₀) {i₀ m₀ : ℕ} {p : Bool}
    {d : ℕ} (hd : d < 2 * k)
    {m : ℕ} {γ : Fin (m + 1) → GluedState C i₀ m₀ p}
    (hstep : ∀ i : Fin m, gluedStep (γ i.castSucc) (γ i.succ))
    (hge : ∀ i : Fin (m + 1), d ≤ (subfPrio hwn₀ (γ i).subf).1)
    {S : Finset (Fin (m + 1))} (hS : ∀ i ∈ S, (subfPrio hwn₀ (γ i).subf).1 = d)
    {b e₁ e₂ : ℕ} (he1_le : e₁ ≤ m) (he2_le : e₂ ≤ m) (he1_lt : e₁ < e₂)
    (he1_tl : (γ ⟨e₁, by omega⟩).inTail = true)
    (he1_b : (γ ⟨e₁, by omega⟩).bIdx = b)
    (he1_sq : (γ ⟨e₁, by omega⟩).startQ = (γ ⟨e₁, by omega⟩).subf)
    (he1_cp : (γ ⟨e₁, by omega⟩).curPrio = topPrio k)
    (he1_sp : (γ ⟨e₁, by omega⟩).segPrio = topPrio k)
    (he1_min : ∀ t (ht : t < e₁), (γ ⟨t, by omega⟩).pos < C.q b)
    (he2_pos : (γ ⟨e₂, by omega⟩).pos = C.q (b + 1))
    (he2_prev : (γ ⟨e₂ - 1, by omega⟩).pos + 1 = C.q (b + 1))
    (he2_min : ∀ t (ht : t < e₂), (γ ⟨t, by omega⟩).pos < C.q (b + 1)) :
    let r₁ := (γ ⟨e₁, by omega⟩).subf
    let r₂ := (γ ⟨e₂, by omega⟩).subf
    Sum.inl r₁ ∈ C.WR p ∧
    ∃ p_b : Fin (2 * k + 1),
      d ≤ p_b.1 ∧
      C.blockTgt p r₁ (r₂, p_b) = !p ∧
      ((∃ i ∈ S, (γ i).inTail = true ∧ (γ i).bIdx = b) → p_b.1 = d) := by
  have hpos_mono := glued_pos_mono hstep
  let r₁ := (γ ⟨e₁, by omega⟩).subf
  let r₂ := (γ ⟨e₂, by omega⟩).subf
  have hr1_WR : Sum.inl r₁ ∈ C.WR p := by
    have hst := (γ ⟨e₁, by omega⟩).hdom
    simp only [he1_tl, ↓reduceIte] at hst
    simpa [r₁, he1_sq] using hst.2.2.2
  have hblock_inv : ∀ r (hr : e₁ + r < e₂),
      let idx : Fin (m + 1) := ⟨e₁ + r, by omega⟩
      (γ idx).inTail = true ∧ (γ idx).bIdx = b ∧ (γ idx).startQ = r₁ ∧
      d ≤ (min (γ idx).segPrio (γ idx).curPrio).1 ∧
      (∀ u (hu1 : e₁ ≤ u) (hu2 : u < e₁ + r),
        (min (γ idx).segPrio (γ idx).curPrio).1 ≤
          (subfPrio hwn₀ (γ ⟨u, by omega⟩).subf).1) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨he1_tl, he1_b, he1_sq, ?_, fun u h1 h2 ↦ by omega⟩
      change d ≤ (min (γ ⟨e₁, _⟩).segPrio (γ ⟨e₁, _⟩).curPrio).1
      rw [he1_sp, he1_cp]
      simp [topPrio_val]
      omega
    | succ r ih =>
      intro hr
      have hih := ih (by omega)
      have hs := hstep ⟨e₁ + r, by omega⟩
      have hcast : (⟨e₁ + r, by omega⟩ : Fin m).castSucc = ⟨e₁ + r, by omega⟩ := Fin.ext rfl
      have hsucc : (⟨e₁ + r, by omega⟩ : Fin m).succ = ⟨e₁ + (r + 1), by omega⟩ :=
        Fin.ext (by simp [Fin.succ]; omega)
      rw [hcast, hsucc] at hs
      have hpos_next_lt : (γ ⟨e₁ + (r + 1), by omega⟩).pos < C.q (b + 1) :=
        he2_min (e₁ + (r + 1)) hr
      rcases hs with ⟨_, _, htl', hb', hsq', hsp', hedge, _⟩ |
          ⟨_, hsub_c, _, hpinc, hcur', hbr⟩
      · have hcur_eq : (γ ⟨e₁ + (r + 1), by omega⟩).curPrio =
            min (γ ⟨e₁ + r, by omega⟩).curPrio (subfPrio hwn₀ (γ ⟨e₁ + r, by omega⟩).subf) :=
          letterGame_edge_inl_prio hwn₀ hedge
        have hmin_eq : min (γ ⟨e₁ + (r + 1), by omega⟩).segPrio
              (γ ⟨e₁ + (r + 1), by omega⟩).curPrio =
            min (min (γ ⟨e₁ + r, by omega⟩).segPrio (γ ⟨e₁ + r, by omega⟩).curPrio)
              (subfPrio hwn₀ (γ ⟨e₁ + r, by omega⟩).subf) := by
          rw [hsp', hcur_eq, min_assoc]
        refine ⟨htl'.trans hih.1, hb'.trans hih.2.1, hsq'.trans hih.2.2.1, ?_, ?_⟩
        · rw [hmin_eq]
          exact le_min hih.2.2.2.1 (hge ⟨e₁ + r, by omega⟩)
        · intro u hu1 hu2
          rw [hmin_eq]
          change min (min (γ ⟨e₁ + r, _⟩).segPrio (γ ⟨e₁ + r, _⟩).curPrio).1
            (subfPrio hwn₀ (γ ⟨e₁ + r, _⟩).subf).1 ≤ _
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu2) with hlt | rfl
          · exact le_trans (min_le_left _ _) (hih.2.2.2.2 u hu1 hlt)
          · exact min_le_right _ _
      · have hlt_end : (γ ⟨e₁ + r, by omega⟩).pos + 1 <
            C.segEndOf m₀ (γ ⟨e₁ + r, by omega⟩).inTail (γ ⟨e₁ + r, by omega⟩).bIdx := by
          have htl_r : (γ ⟨e₁ + r, by omega⟩).inTail = true := hih.1
          have hb_r : (γ ⟨e₁ + r, by omega⟩).bIdx = b := hih.2.1
          simp only [GluedCtx.segEndOf, htl_r, hb_r, ↓reduceIte]
          omega
        simp only [hlt_end, ↓reduceIte] at hbr
        have hmin_eq : min (γ ⟨e₁ + (r + 1), by omega⟩).segPrio
              (γ ⟨e₁ + (r + 1), by omega⟩).curPrio =
            min (γ ⟨e₁ + r, by omega⟩).segPrio (γ ⟨e₁ + r, by omega⟩).curPrio := by
          rw [hbr.2.2.2, hcur', min_topPrio_right]
        refine ⟨hbr.1.trans hih.1, hbr.2.1.trans hih.2.1, hbr.2.2.1.trans hih.2.2.1, ?_, ?_⟩
        · rw [hmin_eq]; exact hih.2.2.2.1
        · intro u hu1 hu2
          rw [hmin_eq]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu2) with hlt | rfl
          · exact hih.2.2.2.2 u hu1 hlt
          · have hpr_next : (subfPrio hwn₀ (γ ⟨e₁ + r, by omega⟩).subf).1 = 2 * k :=
              subfPrio_nonvar hwn₀ (fun X h ↦ by rw [hsub_c] at h; cases h)
            change (min (γ ⟨e₁ + r, _⟩).segPrio (γ ⟨e₁ + r, _⟩).curPrio).1 ≤
              (subfPrio hwn₀ (γ ⟨e₁ + r, _⟩).subf).1
            rw [hpr_next]
            exact Nat.le_of_lt_succ
              (min (γ ⟨e₁ + r, by omega⟩).segPrio (γ ⟨e₁ + r, by omega⟩).curPrio).2
  have hinv_end := hblock_inv (e₂ - 1 - e₁) (by omega)
  have hend_eq : (⟨e₁ + (e₂ - 1 - e₁), by omega⟩ : Fin (m + 1)) = ⟨e₂ - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hend_eq] at hinv_end
  let p_b := min (γ ⟨e₂ - 1, by omega⟩).segPrio (γ ⟨e₂ - 1, by omega⟩).curPrio
  have hstep_exit := hstep ⟨e₂ - 1, by omega⟩
  have hcast2 : (⟨e₂ - 1, by omega⟩ : Fin m).castSucc = ⟨e₂ - 1, by omega⟩ := Fin.ext rfl
  have hsucc2 : (⟨e₂ - 1, by omega⟩ : Fin m).succ = ⟨e₂, by omega⟩ :=
    Fin.ext (by simp [Fin.succ]; omega)
  rw [hcast2, hsucc2] at hstep_exit
  rcases hstep_exit with ⟨_, hpeq, _⟩ | ⟨ψ, hsub_end, hsub_r2, _, _, _⟩
  · omega
  · have hbt_ok : C.blockTgt p r₁ (r₂, p_b) = !p := by
      let s_end := γ ⟨e₂ - 1, by omega⟩
      have hmem_end : Sum.inl (s_end.subf, s_end.curPrio) ∈ C.WL p (w s_end.pos) s_end.lTgt :=
        s_end.hwin
      have htl_end : s_end.inTail = true := hinv_end.1
      have hb_end : s_end.bIdx = b := hinv_end.2.1
      have hsq_end : s_end.startQ = r₁ := hinv_end.2.2.1
      have hlt_not : ¬ s_end.pos + 1 < C.segEndOf m₀ s_end.inTail s_end.bIdx := by
        simp only [GluedCtx.segEndOf, htl_end, hb_end, ↓reduceIte, s_end, he2_prev]
        exact lt_irrefl _
      have hT_end_eq : s_end.lTgt = fun x ↦ C.blockTgt p r₁ (x.1, min s_end.segPrio x.2) := by
        funext x
        simp only [GluedState.lTgt, GluedCtx.letterTgtOf, segLetterTgt, hlt_not, ↓reduceIte]
        simp only [GluedCtx.segTgtOf, htl_end, hsq_end, ↓reduceIte]
      have hr2_sub : (⟨ψ, NNF.subformulas_trans NNF.mem_subformulas_next
          (hsub_end ▸ s_end.subf.2)⟩ : Subf φ₀) = r₂ :=
        Subtype.ext hsub_r2.symm
      have hedge_sink : (letterGame hwn₀ (w s_end.pos) s_end.lTgt).edge
          (.inl (s_end.subf, s_end.curPrio)) (.inr (C.blockTgt p r₁ (r₂, p_b))) := by
        rw [letterGame_edge_next_iff hwn₀ _ _ hsub_end, hr2_sub, hT_end_eq]
      have hown_f : (letterGame hwn₀ (w s_end.pos) s_end.lTgt).owner
          (.inl (s_end.subf, s_end.curPrio)) = false := by
        rw [letterGame_owner_inl, hsub_end]
      have hsink_in : Sum.inr (C.blockTgt p r₁ (r₂, p_b)) ∈ C.WL p (w s_end.pos) s_end.lTgt := by
        cases p with
        | false =>
          have hst := (FinParityGame.isValidStrat_iff.mp (C.WL_val false _ _)).1 _ hmem_end hown_f
          have h1 := (letterGame_edge_next_iff hwn₀ _ _ hsub_end _ _).mp hst.1
          rw [hr2_sub] at h1
          have h2 : s_end.lTgt (r₂, s_end.curPrio) = C.blockTgt false r₁ (r₂, p_b) :=
            congrFun hT_end_eq (r₂, s_end.curPrio)
          rw [h2] at h1
          exact h1 ▸ hst.2
        | true =>
          exact (FinParityGame.isValidStrat_iff.mp (C.WL_val true _ _)).2 _ hmem_end
            (by rw [hown_f]; decide) _ hedge_sink
      by_contra hne_bt
      have heq_p : C.blockTgt p r₁ (r₂, p_b) = p := by
        cases hval : C.blockTgt p r₁ (r₂, p_b) <;> cases p <;> simp [hval] at hne_bt ⊢
      rw [heq_p] at hsink_in
      exact C.WL_not_bad_sink p _ _ hsink_in
    refine ⟨hr1_WR, p_b, hinv_end.2.2.2.1, hbt_ok, ?_⟩
    rintro ⟨i, hiS, hi_tl, hi_b⟩
    have hi_st := (γ i).hdom
    simp only [hi_tl, ↓reduceIte, hi_b] at hi_st
    have hi_ge : e₁ ≤ i.1 := by
      by_contra hlt
      have hmin := he1_min i.1 (by omega)
      have hfi : (⟨i.1, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
      rw [hfi] at hmin
      have : C.q b ≤ (γ i).pos := hi_st.2.1
      omega
    have hi_lt : i.1 < e₂ := by
      by_contra hge2
      have hmono : (γ ⟨e₂, by omega⟩).pos ≤ (γ i).pos :=
        hpos_mono (show (⟨e₂, by omega⟩ : Fin (m + 1)) ≤ i from
          show e₂ ≤ i.1 by omega)
      rw [he2_pos] at hmono
      have : (γ i).pos < C.q (b + 1) := hi_st.2.2.1
      omega
    have hi_ne_end : i.1 ≠ e₂ - 1 := by
      intro heq_i
      have hpr_i : (subfPrio hwn₀ (γ i).subf).1 = d := hS i hiS
      have hpr_e : (subfPrio hwn₀ (γ ⟨e₂ - 1, by omega⟩).subf).1 = 2 * k :=
        subfPrio_nonvar hwn₀ (fun X h ↦ by rw [hsub_end] at h; cases h)
      have hfi : i = ⟨e₂ - 1, by omega⟩ := Fin.ext heq_i
      rw [hfi, hpr_e] at hpr_i
      omega
    have hle_d : p_b.1 ≤ d := by
      have h1 := hinv_end.2.2.2.2 i.1 hi_ge (by omega)
      have hfi : (⟨i.1, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
      rw [hfi, hS i hiS] at h1
      exact h1
    have hge_d := hinv_end.2.2.2.1
    omega

/-- Bound on interior tail blocks `BMid` via `bounded_bad_prio_visits` on `C.RG p`. -/
private lemma glued_bmid_le {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} (C : GluedCtx w hwn₀) {i₀ m₀ : ℕ} {p : Bool}
    {d : ℕ} (hd : d < 2 * k) (hbad : d % 2 ≠ if p then 1 else 0)
    {m : ℕ} {γ : Fin (m + 1) → GluedState C i₀ m₀ p}
    (hstep : ∀ i : Fin m, gluedStep (γ i.castSucc) (γ i.succ))
    (hge : ∀ i : Fin (m + 1), d ≤ (subfPrio hwn₀ (γ i).subf).1)
    {S : Finset (Fin (m + 1))} (hS : ∀ i ∈ S, (subfPrio hwn₀ (γ i).subf).1 = d)
    {b₁ b₂ : ℕ} {i₁ i₂ : Fin (m + 1)}
    (hi₁_tl : (γ i₁).inTail = true) (hi₂_tl : (γ i₂).inTail = true)
    (hb₁_eq : (γ i₁).bIdx = b₁) (hb₂_eq : (γ i₂).bIdx = b₂)
    (hb12 : b₁ + 1 < b₂)
    (BMid : Finset ℕ)
    (hBMid : ∀ b ∈ BMid, b₁ < b ∧ b < b₂ ∧
      ∃ i ∈ S, (γ i).inTail = true ∧ (γ i).bIdx = b) :
    BMid.card ≤ C.N_R := by
  classical
  have hpos_mono := glued_pos_mono hstep
  let c := b₂ - (b₁ + 1)
  have hc_pos : 0 < c := by omega
  have hi₁_pos : (γ i₁).pos < C.q (b₁ + 1) := by
    have hst := (γ i₁).hdom
    simp only [hi₁_tl, ↓reduceIte, hb₁_eq] at hst
    exact hst.2.2.1
  have hi₂_pos : C.q b₂ ≤ (γ i₂).pos := by
    have hst := (γ i₂).hdom
    simp only [hi₂_tl, ↓reduceIte, hb₂_eq] at hst
    exact hst.2.1
  have henter_ex : ∀ b, b₁ + 1 ≤ b → b ≤ b₂ →
      ∃ t : ℕ, ∃ _ : t ≤ m, C.q b ≤ (γ ⟨t, by omega⟩).pos := fun b _ hb2 ↦
    ⟨i₂.1, by omega, le_trans (C.hq_strict.monotone hb2) hi₂_pos⟩
  let enterIdx : ℕ → ℕ := fun b ↦
    if h : ∃ t : ℕ, ∃ _ : t ≤ m, C.q b ≤ (γ ⟨t, by omega⟩).pos then Nat.find h else 0
  have henter_spec : ∀ b, b₁ + 1 ≤ b → b ≤ b₂ →
      let e := enterIdx b
      0 < e ∧ ∃ he : e ≤ m, i₁.1 < e ∧
      (γ ⟨e, by omega⟩).pos = C.q b ∧
      (γ ⟨e - 1, by omega⟩).pos + 1 = C.q b ∧
      (γ ⟨e, by omega⟩).inTail = true ∧
      (γ ⟨e, by omega⟩).bIdx = b ∧
      (γ ⟨e, by omega⟩).startQ = (γ ⟨e, by omega⟩).subf ∧
      (γ ⟨e, by omega⟩).curPrio = topPrio k ∧
      (γ ⟨e, by omega⟩).segPrio = topPrio k ∧
      (∀ t (ht : t < e), (γ ⟨t, by omega⟩).pos < C.q b) := by
    intro b hb1 hb2
    have hex := henter_ex b hb1 hb2
    have he_spec : ∃ he : enterIdx b ≤ m, C.q b ≤ (γ ⟨enterIdx b, by omega⟩).pos := by
      simp only [enterIdx, hex, ↓reduceDIte]
      exact Nat.find_spec hex
    obtain ⟨he_le, he_ge_q⟩ := he_spec
    have he_min : ∀ t (ht : t < enterIdx b), (γ ⟨t, by omega⟩).pos < C.q b := by
      intro t ht
      have hnot : ¬ (∃ htm : t ≤ m, C.q b ≤ (γ ⟨t, by omega⟩).pos) := by
        simp only [enterIdx, hex, ↓reduceDIte] at ht
        exact Nat.find_min hex ht
      by_contra hge_t
      exact hnot ⟨by omega, by omega⟩
    have hi₁_lt : i₁.1 < enterIdx b := by
      by_contra hle
      have hmono : (γ ⟨enterIdx b, by omega⟩).pos ≤ (γ i₁).pos :=
        hpos_mono (show (⟨enterIdx b, by omega⟩ : Fin (m + 1)) ≤ i₁ from
          show enterIdx b ≤ i₁.1 by omega)
      have hqb : C.q (b₁ + 1) ≤ C.q b := C.hq_strict.monotone hb1
      omega
    have he_pos : 0 < enterIdx b := by omega
    have hprev_lt : (γ ⟨enterIdx b - 1, by omega⟩).pos < C.q b :=
      he_min (enterIdx b - 1) (by omega)
    have hstep_e := hstep ⟨enterIdx b - 1, by omega⟩
    have hsucc_e : (⟨enterIdx b - 1, by omega⟩ : Fin m).succ =
        ⟨enterIdx b, by omega⟩ := Fin.ext (by simp [Fin.succ]; omega)
    have hcast_e : (⟨enterIdx b - 1, by omega⟩ : Fin m).castSucc =
        ⟨enterIdx b - 1, by omega⟩ := Fin.ext rfl
    rw [hsucc_e, hcast_e] at hstep_e
    rcases hstep_e with ⟨_, hpeq, _⟩ | ⟨_, _, _, hpinc, hcur_e, hbr⟩
    · omega
    · have hp_e : (γ ⟨enterIdx b, by omega⟩).pos = C.q b := by omega
      have hp_prev : (γ ⟨enterIdx b - 1, by omega⟩).pos + 1 = C.q b := by omega
      have hprev_tl : (γ ⟨enterIdx b - 1, by omega⟩).inTail = true :=
        glued_inTail_mono hstep
          (show i₁ ≤ ⟨enterIdx b - 1, by omega⟩ from show i₁.1 ≤ enterIdx b - 1 by omega) hi₁_tl
      have hprev_st := (γ ⟨enterIdx b - 1, by omega⟩).hdom
      simp only [hprev_tl, ↓reduceIte] at hprev_st
      have hprev_b : (γ ⟨enterIdx b - 1, by omega⟩).bIdx + 1 = b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : C.q ((γ ⟨enterIdx b - 1, by omega⟩).bIdx + 1) < C.q b := C.hq_strict hlt
          have h2 : (γ ⟨enterIdx b - 1, by omega⟩).pos <
              C.q ((γ ⟨enterIdx b - 1, by omega⟩).bIdx + 1) := hprev_st.2.2.1
          omega
        · have h1 : C.q b ≤ C.q (γ ⟨enterIdx b - 1, by omega⟩).bIdx :=
            C.hq_strict.monotone (by omega)
          have h2 : C.q (γ ⟨enterIdx b - 1, by omega⟩).bIdx ≤
              (γ ⟨enterIdx b - 1, by omega⟩).pos := hprev_st.2.1
          omega
      have hnot_lt_end : ¬ (γ ⟨enterIdx b - 1, by omega⟩).pos + 1 <
          C.segEndOf m₀ (γ ⟨enterIdx b - 1, by omega⟩).inTail
            (γ ⟨enterIdx b - 1, by omega⟩).bIdx := by
        simp only [GluedCtx.segEndOf, hprev_tl, ↓reduceIte, hprev_b, hp_prev]
        exact lt_irrefl _
      simp only [hnot_lt_end, ↓reduceIte] at hbr
      simp only [hprev_tl, hprev_b, ↓reduceIte] at hbr
      exact ⟨he_pos, he_le, hi₁_lt, hp_e, hp_prev, hbr.1, hbr.2.1, hbr.2.2.1,
        hcur_e, hbr.2.2.2, he_min⟩
  have hblk_tr : ∀ j (hj : j < c),
      let e₁ := enterIdx (b₁ + 1 + j)
      let e₂ := enterIdx (b₁ + 1 + j + 1)
      let r₁ := (γ ⟨e₁, by
        have := (henter_spec (b₁ + 1 + j) (by omega) (by omega)).2.1; omega⟩).subf
      let r₂ := (γ ⟨e₂, by
        have := (henter_spec (b₁ + 1 + j + 1) (by omega) (by omega)).2.1; omega⟩).subf
      Sum.inl r₁ ∈ C.WR p ∧
      ∃ p_b : Fin (2 * k + 1),
        d ≤ p_b.1 ∧ C.blockTgt p r₁ (r₂, p_b) = !p ∧
        ((∃ i ∈ S, (γ i).inTail = true ∧ (γ i).bIdx = b₁ + 1 + j) → p_b.1 = d) := by
    intro j hj
    have hsp1 := henter_spec (b₁ + 1 + j) (by omega) (by omega)
    have hsp2 := henter_spec (b₁ + 1 + j + 1) (by omega) (by omega)
    obtain ⟨_, he1_le, _, he1_pos, _, he1_tl, he1_b, he1_sq, he1_cp, he1_sp, he1_min⟩ := hsp1
    obtain ⟨_, he2_le, _, he2_pos, he2_prev, _, _, _, _, _, he2_min⟩ := hsp2
    have he1_lt : enterIdx (b₁ + 1 + j) < enterIdx (b₁ + 1 + j + 1) := by
      by_contra hge12
      have hmono : (γ ⟨enterIdx (b₁ + 1 + j + 1), by omega⟩).pos ≤
          (γ ⟨enterIdx (b₁ + 1 + j), by omega⟩).pos :=
        hpos_mono (show (⟨enterIdx (b₁ + 1 + j + 1), by omega⟩ : Fin (m + 1)) ≤
          ⟨enterIdx (b₁ + 1 + j), by omega⟩ from
          show enterIdx (b₁ + 1 + j + 1) ≤ enterIdx (b₁ + 1 + j) by omega)
      have hlt_q := C.hq_lt (b₁ + 1 + j)
      rw [he1_pos, he2_pos] at hmono
      omega
    exact glued_block_trans C hd hstep hge hS he1_le he2_le he1_lt he1_tl he1_b he1_sq
      he1_cp he1_sp he1_min he2_pos he2_prev he2_min
  let rOf : ℕ → Subf φ₀ := fun j ↦
    if h : b₁ + 1 + j ≤ b₂ then
      (γ ⟨enterIdx (b₁ + 1 + j),
        by have := (henter_spec (b₁ + 1 + j) (by omega) h).2.1; omega⟩).subf
    else ⟨φ₀, NNF.self_mem_subformulas φ₀⟩
  let pOf : ℕ → Fin (2 * k + 1) := fun j ↦
    if hj : j < c then Classical.choose (hblk_tr j hj).2 else topPrio k
  have hpOf_spec : ∀ j (hj : j < c),
      Sum.inl (rOf j) ∈ C.WR p ∧ d ≤ (pOf j).1 ∧
      C.blockTgt p (rOf j) (rOf (j + 1), pOf j) = !p ∧
      ((∃ i ∈ S, (γ i).inTail = true ∧ (γ i).bIdx = b₁ + 1 + j) → (pOf j).1 = d) := by
    intro j hj
    have htr := hblk_tr j hj
    have hsp := Classical.choose_spec htr.2
    have hle1 : b₁ + 1 + j ≤ b₂ := by omega
    have hle2 : b₁ + 1 + j + 1 ≤ b₂ := by omega
    have hadd : b₁ + 1 + (j + 1) = b₁ + 1 + j + 1 := by omega
    have hr1_eq : rOf j = (γ ⟨enterIdx (b₁ + 1 + j),
        by have := (henter_spec (b₁ + 1 + j) (by omega) hle1).2.1; omega⟩).subf := by
      simp only [rOf, hle1, ↓reduceDIte]
    have hr2_eq : rOf (j + 1) = (γ ⟨enterIdx (b₁ + 1 + j + 1),
        by have := (henter_spec (b₁ + 1 + j + 1) (by omega) hle2).2.1; omega⟩).subf := by
      simp only [rOf, hadd, hle2, ↓reduceDIte]
    have hp_eq : pOf j = Classical.choose htr.2 := by simp only [pOf, hj, ↓reduceDIte]
    rw [hr1_eq, hr2_eq, hp_eq]
    exact ⟨htr.1, hsp⟩
  let rpath : Fin (3 * c + 1) → RedV (Subf φ₀) (2 * k + 1) := fun idx ↦
    match idx.1 % 3 with
    | 0 => .inl (rOf (idx.1 / 3))
    | 1 => .inr (.inl (if p then fun x ↦ !(C.blockTgt p (rOf (idx.1 / 3)) x)
        else C.blockTgt p (rOf (idx.1 / 3))))
    | _ => .inr (.inr (.inl (rOf (idx.1 / 3 + 1), pOf (idx.1 / 3))))
  have hrpath_0 : rpath 0 ∈ C.WR p := by
    have h0 : rpath 0 = .inl (rOf 0) := by simp [rpath]
    rw [h0]
    exact (hpOf_spec 0 hc_pos).1
  have hrpath_step : ∀ idx : Fin (3 * c),
      (C.RG p).edge (rpath idx.castSucc) (rpath idx.succ) ∧
      ((C.RG p).owner (rpath idx.castSucc) = p →
        rpath idx.succ = C.σR p (rpath idx.castSucc)) := by
    intro idx
    have hj : idx.1 / 3 < c := by omega
    have hsp := hpOf_spec (idx.1 / 3) hj
    have hblk := C.hblk_spec p (rOf (idx.1 / 3)) hsp.1
    have hcast : idx.castSucc = ⟨idx.1, by omega⟩ := Fin.ext rfl
    have hsucc : idx.succ = ⟨idx.1 + 1, by omega⟩ := Fin.ext (by simp [Fin.succ])
    rw [hcast, hsucc]
    have hmod : idx.1 % 3 = 0 ∨ idx.1 % 3 = 1 ∨ idx.1 % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · have hm' : (idx.1 + 1) % 3 = 1 := by omega
      have hd' : (idx.1 + 1) / 3 = idx.1 / 3 := by omega
      simp only [rpath, hm0, hm', hd']
      exact ⟨hblk.2.2.1, fun _ ↦ hblk.2.1.symm⟩
    · have hm' : (idx.1 + 1) % 3 = 2 := by omega
      have hd' : (idx.1 + 1) / 3 = idx.1 / 3 := by omega
      simp only [rpath, hm1, hm', hd']
      refine ⟨(hblk.2.2.2.2 _ hsp.2.2.1).1, fun hown ↦ ?_⟩
      cases p
      · simp only [GluedCtx.RG, Bool.false_eq_true, ↓reduceIte, redGame_owner_tgt] at hown
        exact False.elim (Bool.false_ne_true hown.symm)
      · simp only [GluedCtx.RG, ↓reduceIte, redGameDual_owner_tgt] at hown
        exact False.elim (Bool.false_ne_true hown)
    · have hm' : (idx.1 + 1) % 3 = 0 := by omega
      have hd' : (idx.1 + 1) / 3 = idx.1 / 3 + 1 := by omega
      simp only [rpath, hm2, hm', hd']
      have hedge : (C.RG p).edge (.inr (.inr (.inl (rOf (idx.1 / 3 + 1), pOf (idx.1 / 3)))))
          (.inl (rOf (idx.1 / 3 + 1))) := by
        cases p
        · exact (redGame_edge_exit_iff C.f _ _).mpr rfl
        · exact (redGameDual_edge_exit_iff C.f _ _).mpr rfl
      refine ⟨hedge, fun hown ↦ ?_⟩
      cases p with
      | false =>
        have hval_r := (FinParityGame.isValidStrat_iff.mp C.hv0R).1 _
          (hblk.2.2.2.2 _ hsp.2.2.1).2.1 (redGame_owner_exit C.f _)
        exact ((redGame_edge_exit_iff C.f _ _).mp hval_r.1).symm
      | true =>
        simp only [GluedCtx.RG, ↓reduceIte, redGameDual_owner_exit] at hown
        exact False.elim (Bool.false_ne_true hown)
  have hrpath_ge : ∀ idx : Fin (3 * c + 1), d ≤ (C.RG p).prio (rpath idx) := by
    intro idx
    have hmod : idx.1 % 3 = 0 ∨ idx.1 % 3 = 1 ∨ idx.1 % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · simp only [rpath, hm0]
      cases p
      · simp only [GluedCtx.RG, Bool.false_eq_true, ↓reduceIte, redGame_prio_inl]; omega
      · simp only [GluedCtx.RG, ↓reduceIte, redGameDual_prio_inl]; omega
    · simp only [rpath, hm1]
      cases p
      · simp only [GluedCtx.RG, Bool.false_eq_true, ↓reduceIte, redGame_prio_tgt]; omega
      · simp only [GluedCtx.RG, ↓reduceIte, redGameDual_prio_tgt]; omega
    · have hj : idx.1 / 3 < c := by omega
      simp only [rpath, hm2]
      have hge_j := (hpOf_spec (idx.1 / 3) hj).2.1
      cases p
      · simp only [GluedCtx.RG, Bool.false_eq_true, ↓reduceIte, redGame_prio_exit]; exact hge_j
      · simp only [GluedCtx.RG, ↓reduceIte, redGameDual_prio_exit]; exact hge_j
  have hcard_R : (Finset.univ.filter fun idx : Fin (3 * c + 1) ↦
      (C.RG p).prio (rpath idx) = d).card ≤ C.N_R :=
    @FinParityGame.bounded_bad_prio_visits _ C.finRV _ _ _ _
      (C.WR_win p) _ hbad _ rpath hrpath_0 hrpath_step hrpath_ge
  let injB : ℕ → Fin (3 * c + 1) := fun b ↦
    if hb : b₁ < b ∧ b < b₂ then ⟨3 * (b - (b₁ + 1)) + 2, by omega⟩ else 0
  have hinjB_mem : ∀ b ∈ BMid, injB b ∈ Finset.univ.filter fun idx : Fin (3 * c + 1) ↦
      (C.RG p).prio (rpath idx) = d := by
    intro b hb
    obtain ⟨hb1, hb2, i, hiS, hi_tl, hi_b⟩ := hBMid b hb
    have hj : b - (b₁ + 1) < c := by omega
    have hpd := (hpOf_spec (b - (b₁ + 1)) hj).2.2.2 ⟨i, hiS, hi_tl, by omega⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hmod2 : (3 * (b - (b₁ + 1)) + 2) % 3 = 2 := by omega
    have hdiv2 : (3 * (b - (b₁ + 1)) + 2) / 3 = b - (b₁ + 1) := by omega
    simp only [injB, hb1, hb2, and_self, ↓reduceDIte, rpath, hmod2, hdiv2]
    cases p
    · simp only [GluedCtx.RG, Bool.false_eq_true, ↓reduceIte, redGame_prio_exit]; exact hpd
    · simp only [GluedCtx.RG, ↓reduceIte, redGameDual_prio_exit]; exact hpd
  have hinjB_on : Set.InjOn injB (BMid : Set ℕ) := by
    intro x hx y hy heq
    have hx' := hBMid x hx
    have hy' := hBMid y hy
    have hv := congrArg Fin.val heq
    simp only [injB, hx'.1, hx'.2.1, hy'.1, hy'.2.1, and_self, ↓reduceDIte] at hv
    omega
  exact le_trans (Finset.card_le_card_of_injOn injB hinjB_mem hinjB_on) hcard_R

/-- At most `(C.N_R + 2) * C.L` tail positions carry a bad-priority visit. -/
private lemma glued_tail_le {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} (C : GluedCtx w hwn₀) {i₀ m₀ : ℕ} {p : Bool}
    {d : ℕ} (hd : d < 2 * k) (hbad : d % 2 ≠ if p then 1 else 0)
    {m : ℕ} {γ : Fin (m + 1) → GluedState C i₀ m₀ p}
    (hstep : ∀ i : Fin m, gluedStep (γ i.castSucc) (γ i.succ))
    (hge : ∀ i : Fin (m + 1), d ≤ (subfPrio hwn₀ (γ i).subf).1)
    {S : Finset (Fin (m + 1))} (hS : ∀ i ∈ S, (subfPrio hwn₀ (γ i).subf).1 = d) :
    ((S.image fun i ↦ (γ i).pos).filter fun j ↦ C.q m₀ ≤ j).card ≤ (C.N_R + 2) * C.L := by
  classical
  let J := S.image fun i ↦ (γ i).pos
  let J_tail := J.filter fun j ↦ C.q m₀ ≤ j
  change J_tail.card ≤ (C.N_R + 2) * C.L
  let BSet : Finset ℕ := (S.filter fun i ↦ (γ i).inTail = true).image fun i ↦ (γ i).bIdx
  by_cases hBne : BSet.Nonempty
  · let b₁ := BSet.min' hBne
    let b₂ := BSet.max' hBne
    have hJ_tail_in : ∀ j ∈ J_tail, ∃ b ∈ BSet, C.q b ≤ j ∧ j < C.q (b + 1) := by
      intro j hj
      obtain ⟨hjJ, hjge⟩ := Finset.mem_filter.mp hj
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hjJ
      have htl : (γ i).inTail = true := by
        by_contra hnt
        have hfl : (γ i).inTail = false := Bool.eq_false_iff.mpr hnt
        have hst := (γ i).hdom
        simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hst
        omega
      have hst := (γ i).hdom
      simp only [htl, ↓reduceIte] at hst
      exact ⟨(γ i).bIdx, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hiS, htl⟩),
        hst.2.1, hst.2.2.1⟩
    have hBSet_le : BSet.card ≤ C.N_R + 2 := by
      let BMid := BSet.filter fun b ↦ b₁ < b ∧ b < b₂
      have hB_sub : BSet ⊆ insert b₁ (insert b₂ BMid) := by
        intro b hb
        by_cases h1 : b = b₁
        · subst h1; exact Finset.mem_insert_self _ _
        · by_cases h2 : b = b₂
          · subst h2; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · have hge1 : b₁ ≤ b := BSet.min'_le b hb
            have hle2 : b ≤ b₂ := BSet.le_max' b hb
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨hb, by omega, by omega⟩))
      suffices hBMid_le : BMid.card ≤ C.N_R by
        calc BSet.card ≤ (insert b₁ (insert b₂ BMid)).card := Finset.card_le_card hB_sub
          _ ≤ BMid.card + 2 := by
            have h1 := Finset.card_insert_le b₁ (insert b₂ BMid)
            have h2 := Finset.card_insert_le b₂ BMid
            omega
          _ ≤ C.N_R + 2 := by omega
      by_cases hMne : BMid.Nonempty
      · have hb12 : b₁ + 1 < b₂ := by
          obtain ⟨b, hb⟩ := hMne
          have := (Finset.mem_filter.mp hb).2
          omega
        obtain ⟨i₁, hi₁F, hb₁_eq⟩ := Finset.mem_image.mp (BSet.min'_mem hBne)
        obtain ⟨i₂, hi₂F, hb₂_eq⟩ := Finset.mem_image.mp (BSet.max'_mem hBne)
        exact glued_bmid_le C hd hbad hstep hge hS (Finset.mem_filter.mp hi₁F).2
          (Finset.mem_filter.mp hi₂F).2 hb₁_eq hb₂_eq hb12 BMid fun b hb ↦ by
            obtain ⟨hbB, h1, h2⟩ := Finset.mem_filter.mp hb
            obtain ⟨i, hiF, hi_b⟩ := Finset.mem_image.mp hbB
            obtain ⟨hiS, hi_tl⟩ := Finset.mem_filter.mp hiF
            exact ⟨h1, h2, i, hiS, hi_tl, hi_b⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hMne]
        exact Nat.zero_le _
    have hJ_tail_sub : J_tail ⊆ BSet.biUnion fun b ↦ Finset.Ico (C.q b) (C.q (b + 1)) := by
      intro j hj
      obtain ⟨b, hbB, h1, h2⟩ := hJ_tail_in j hj
      exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩
    calc J_tail.card
        ≤ (BSet.biUnion fun b ↦ Finset.Ico (C.q b) (C.q (b + 1))).card :=
          Finset.card_le_card hJ_tail_sub
      _ ≤ ∑ b ∈ BSet, (Finset.Ico (C.q b) (C.q (b + 1))).card := Finset.card_biUnion_le
      _ ≤ BSet.card * C.L :=
        sum_le_card_mul BSet _ C.L fun b _ ↦ by simpa using C.hq_gap b
      _ ≤ (C.N_R + 2) * C.L := Nat.mul_le_mul_right C.L hBSet_le
  · have hJt0 : J_tail = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hjJ, hjge⟩ := Finset.mem_filter.mp hj
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hjJ
      have htl : (γ i).inTail = true := by
        by_contra hnt
        have hfl : (γ i).inTail = false := Bool.eq_false_iff.mpr hnt
        have hst := (γ i).hdom
        simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hst
        omega
      exact hBne ⟨(γ i).bIdx, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hiS, htl⟩)⟩
    rw [hJt0]
    exact Nat.zero_le _

/-- Combined bad-priority visit bound `≤ C.N_bound` on every finite `gluedStep` path. -/
private lemma glued_bdd_visits {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} (C : GluedCtx w hwn₀) {i₀ m₀ : ℕ} {p : Bool}
    (hm₀_gap : C.q m₀ - i₀ ≤ C.M_pref) :
    ∀ d < 2 * k, d % 2 ≠ (if p then 1 else 0) →
      ∀ (m : ℕ) (γ : Fin (m + 1) → GluedState C i₀ m₀ p),
        (∀ i : Fin m, gluedStep (γ i.castSucc) (γ i.succ)) →
        (∀ i : Fin (m + 1), d ≤ (subfPrio hwn₀ (γ i).subf).1) →
        ∀ S : Finset (Fin (m + 1)),
          (∀ i ∈ S, (subfPrio hwn₀ (γ i).subf).1 = d) → S.card ≤ C.N_bound := by
  classical
  intro d hd hbad m γ hstep hge S hS
  let J : Finset ℕ := S.image fun i ↦ (γ i).pos
  have hS_le_J : S.card ≤ J.card * C.N_L := by
    calc S.card = ∑ j ∈ J, (S.filter fun i ↦ (γ i).pos = j).card :=
          Finset.card_eq_sum_card_image (fun i ↦ (γ i).pos) S
      _ ≤ J.card * C.N_L :=
        sum_le_card_mul J _ C.N_L fun j _ ↦ glued_fiber_le C hbad hstep hge hS j
  let J_pref := J.filter fun j ↦ j < C.q m₀
  let J_tail := J.filter fun j ↦ C.q m₀ ≤ j
  have hJ_split : J.card ≤ J_pref.card + J_tail.card := by
    have hsub : J ⊆ J_pref ∪ J_tail := fun j hj ↦ by
      by_cases hlt : j < C.q m₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, by omega⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hJ_pref_le : J_pref.card ≤ C.M_pref := by
    have hsub : J_pref ⊆ Finset.Ico i₀ (C.q m₀) := by
      intro j hj
      obtain ⟨hjJ, hjlt⟩ := Finset.mem_filter.mp hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hjJ
      refine Finset.mem_Ico.mpr ⟨?_, hjlt⟩
      have hst := (γ i).hdom
      cases htl : (γ i).inTail
      · simp only [htl, Bool.false_eq_true, ↓reduceIte] at hst; exact hst.1
      · simp only [htl, ↓reduceIte] at hst
        have hm_le : C.q m₀ ≤ C.q (γ i).bIdx := C.hq_strict.monotone hst.1
        omega
    exact le_trans (Finset.card_le_card hsub) (by simpa using hm₀_gap)
  have hJ_tail_le : J_tail.card ≤ (C.N_R + 2) * C.L :=
    glued_tail_le C hd hbad hstep hge hS
  calc S.card ≤ J.card * C.N_L := hS_le_J
    _ ≤ (C.M_pref + (C.N_R + 2) * C.L) * C.N_L := Nat.mul_le_mul_right C.N_L (by omega)

/-- Assemble a `BddStrat w hwn₀ p C.N_bound` starting at position `i₀` and root formula `φ₀`. -/
private lemma glued_build_strat {w : ωSequence α} {k : ℕ} {φ₀ : NNF α ℕ}
    {hwn₀ : NNF.WellNamed ∅ 0 k φ₀} (C : GluedCtx w hwn₀) (i₀ m₀ : ℕ) (p : Bool)
    (hm₀_gt : i₀ < C.q m₀) (hm₀_gap : C.q m₀ - i₀ ≤ C.M_pref)
    (hinit_ok : (wordProfile hwn₀ (w.extract i₀ (C.q m₀))).fn C.T_pref
      ⟨φ₀, NNF.self_mem_subformulas φ₀⟩ = !p) :
    ∃ B : BddStrat w hwn₀ p C.N_bound, ∃ s₀ : B.St, B.pos s₀ = i₀ ∧ (B.subf s₀).1 = φ₀ := by
  have hmk_letter : ∀ (s : GluedState C i₀ m₀ p) (q' : Subf φ₀) (p' : Fin (2 * k + 1)),
      (∀ ψ : NNF α ℕ, s.subf.1 ≠ .next ψ) →
      (letterGame hwn₀ (w s.pos) s.lTgt).edge (.inl (s.subf, s.curPrio)) (.inl (q', p')) →
      ((letterGame hwn₀ (w s.pos) s.lTgt).owner (.inl (s.subf, s.curPrio)) = p →
        Sum.inl (q', p') = C.σL p (w s.pos) s.lTgt (.inl (s.subf, s.curPrio))) →
      ∃ s' : GluedState C i₀ m₀ p, gluedStep s s' ∧ s'.pos = s.pos ∧ s'.subf = q' := by
    intro s q' p' hnotnext hedge hst
    have hwin' : Sum.inl (q', p') ∈ C.WL p (w s.pos) s.lTgt := by
      have hval := FinParityGame.isValidStrat_iff.mp (C.WL_val p (w s.pos) s.lTgt)
      by_cases hown : (letterGame hwn₀ (w s.pos) s.lTgt).owner (.inl (s.subf, s.curPrio)) = p
      · rw [hst hown]; exact (hval.1 _ s.hwin hown).2
      · exact hval.2 _ s.hwin hown _ hedge
    exact ⟨⟨s.pos, s.inTail, s.bIdx, s.startQ, q', p', s.segPrio, s.hdom, hwin'⟩,
      Or.inl ⟨hnotnext, rfl, rfl, rfl, rfl, rfl, hedge, hst⟩, rfl, rfl⟩
  have hown_step : ∀ (s : GluedState C i₀ m₀ p),
      (letterGame hwn₀ (w s.pos) s.lTgt).owner (.inl (s.subf, s.curPrio)) = p →
      (letterGame hwn₀ (w s.pos) s.lTgt).edge (.inl (s.subf, s.curPrio))
        (C.σL p (w s.pos) s.lTgt (.inl (s.subf, s.curPrio))) ∧
      C.σL p (w s.pos) s.lTgt (.inl (s.subf, s.curPrio)) ∈ C.WL p (w s.pos) s.lTgt :=
    fun s hown ↦ (FinParityGame.isValidStrat_iff.mp (C.WL_val p (w s.pos) s.lTgt)).1 _ s.hwin hown
  have hsink_ok : ∀ (s : GluedState C i₀ m₀ p) (b : Bool),
      (letterGame hwn₀ (w s.pos) s.lTgt).owner (.inl (s.subf, s.curPrio)) = false →
      (∀ v, (letterGame hwn₀ (w s.pos) s.lTgt).edge (.inl (s.subf, s.curPrio)) v ↔ v = .inr b) →
      b = !p := by
    intro s b hown_f hedge_iff
    have hmem : Sum.inl (s.subf, s.curPrio) ∈ C.WL p (w s.pos) s.lTgt := s.hwin
    have hsink_in : Sum.inr b ∈ C.WL p (w s.pos) s.lTgt := by
      cases p with
      | false =>
        have hst := hown_step s hown_f
        exact ((hedge_iff _).mp hst.1) ▸ hst.2
      | true =>
        exact (FinParityGame.isValidStrat_iff.mp (C.WL_val true _ _)).2 _ hmem
          (by rw [hown_f]; decide) _ ((hedge_iff _).mpr rfl)
    by_contra hne
    have heq_p : b = p := by
      cases p <;> cases b <;> first | rfl | exact False.elim (hne rfl)
    exact C.WL_not_bad_sink p _ _ (heq_p ▸ hsink_in)
  let B : BddStrat w hwn₀ p C.N_bound :=
    { St := GluedState C i₀ m₀ p
      pos := GluedState.pos
      subf := GluedState.subf
      edges := {p | gluedStep p.1 p.2}
      no_bot := fun s hp0 hbot ↦ by
        subst hp0
        have hb := hsink_ok s false (by rw [letterGame_owner_inl, hbot])
          (letterGame_edge_bot_iff hwn₀ _ _ hbot _)
        exact Bool.false_ne_true hb
      no_top := fun s hp1 htop ↦ by
        subst hp1
        have hb := hsink_ok s true (by rw [letterGame_owner_inl, htop])
          (letterGame_edge_top_iff hwn₀ _ _ htop _)
        exact Bool.false_ne_true hb.symm
      atom_ok := fun s a hatom ↦ by
        have hb := hsink_ok s (@decide (w s.pos = a) (Classical.propDecidable _))
          (by rw [letterGame_owner_inl, hatom]) (letterGame_edge_atom_iff hwn₀ _ a _ hatom _)
        cases p with
        | false =>
          simpa using (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hb
        | true =>
          simpa using (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mp hb
      natom_ok := fun s a hnatom ↦ by
        have hb := hsink_ok s (@decide (w s.pos ≠ a) (Classical.propDecidable _))
          (by rw [letterGame_owner_inl, hnatom]) (letterGame_edge_natom_iff hwn₀ _ a _ hnatom _)
        cases p with
        | false =>
          simpa using (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hb
        | true =>
          simpa using not_not.mp ((@decide_eq_false_iff_not _ (Classical.propDecidable _)).mp hb)
      or_step := fun s ψ₁ ψ₂ hor ↦ by
        have hnotnext : ∀ ψ, s.subf.1 ≠ .next ψ := fun ψ h ↦ by rw [hor] at h; cases h
        have hown_f : (letterGame hwn₀ (w s.pos) s.lTgt).owner
            (.inl (s.subf, s.curPrio)) = false := by
          rw [letterGame_owner_inl, hor]
        let p' := min s.curPrio (subfPrio hwn₀ s.subf)
        let q₁ : Subf φ₀ :=
          ⟨ψ₁, NNF.subformulas_trans NNF.mem_subformulas_or_left (hor ▸ s.subf.2)⟩
        let q₂ : Subf φ₀ :=
          ⟨ψ₂, NNF.subformulas_trans NNF.mem_subformulas_or_right (hor ▸ s.subf.2)⟩
        have hedge1 := (letterGame_edge_or_iff hwn₀ (w s.pos) s.lTgt hor s.curPrio
          (.inl (q₁, p'))).mpr (Or.inl rfl)
        have hedge2 := (letterGame_edge_or_iff hwn₀ (w s.pos) s.lTgt hor s.curPrio
          (.inl (q₂, p'))).mpr (Or.inr rfl)
        cases p with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hst := hown_step s hown_f
          rcases (letterGame_edge_or_iff hwn₀ _ _ hor _ _).mp hst.1 with h1 | h1
          · obtain ⟨s', hstep', hpos', hsub'⟩ :=
              hmk_letter s q₁ p' hnotnext hedge1 (fun _ ↦ h1.symm)
            exact ⟨s', hstep', hpos', Or.inl (congrArg Subtype.val hsub')⟩
          · obtain ⟨s', hstep', hpos', hsub'⟩ :=
              hmk_letter s q₂ p' hnotnext hedge2 (fun _ ↦ h1.symm)
            exact ⟨s', hstep', hpos', Or.inr (congrArg Subtype.val hsub')⟩
        | true =>
          simp only [↓reduceIte]
          have hne_own : (letterGame hwn₀ (w s.pos) s.lTgt).owner
              (.inl (s.subf, s.curPrio)) ≠ true := by rw [hown_f]; decide
          obtain ⟨s₁, hs1, hp1, hq1⟩ := hmk_letter s q₁ p' hnotnext hedge1
            (fun h ↦ False.elim (hne_own h))
          obtain ⟨s₂, hs2, hp2, hq2⟩ := hmk_letter s q₂ p' hnotnext hedge2
            (fun h ↦ False.elim (hne_own h))
          exact ⟨⟨s₁, hs1, hp1, congrArg Subtype.val hq1⟩,
            ⟨s₂, hs2, hp2, congrArg Subtype.val hq2⟩⟩
      and_step := fun s ψ₁ ψ₂ hand ↦ by
        have hnotnext : ∀ ψ, s.subf.1 ≠ .next ψ := fun ψ h ↦ by rw [hand] at h; cases h
        have hown_t : (letterGame hwn₀ (w s.pos) s.lTgt).owner
            (.inl (s.subf, s.curPrio)) = true := by
          rw [letterGame_owner_inl, hand]
        let p' := min s.curPrio (subfPrio hwn₀ s.subf)
        let q₁ : Subf φ₀ :=
          ⟨ψ₁, NNF.subformulas_trans NNF.mem_subformulas_and_left (hand ▸ s.subf.2)⟩
        let q₂ : Subf φ₀ :=
          ⟨ψ₂, NNF.subformulas_trans NNF.mem_subformulas_and_right (hand ▸ s.subf.2)⟩
        have hedge1 := (letterGame_edge_and_iff hwn₀ (w s.pos) s.lTgt hand s.curPrio
          (.inl (q₁, p'))).mpr (Or.inl rfl)
        have hedge2 := (letterGame_edge_and_iff hwn₀ (w s.pos) s.lTgt hand s.curPrio
          (.inl (q₂, p'))).mpr (Or.inr rfl)
        cases p with
        | true =>
          simp only [↓reduceIte]
          have hst := hown_step s hown_t
          rcases (letterGame_edge_and_iff hwn₀ _ _ hand _ _).mp hst.1 with h1 | h1
          · obtain ⟨s', hstep', hpos', hsub'⟩ :=
              hmk_letter s q₁ p' hnotnext hedge1 (fun _ ↦ h1.symm)
            exact ⟨s', hstep', hpos', Or.inl (congrArg Subtype.val hsub')⟩
          · obtain ⟨s', hstep', hpos', hsub'⟩ :=
              hmk_letter s q₂ p' hnotnext hedge2 (fun _ ↦ h1.symm)
            exact ⟨s', hstep', hpos', Or.inr (congrArg Subtype.val hsub')⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hne_own : (letterGame hwn₀ (w s.pos) s.lTgt).owner
              (.inl (s.subf, s.curPrio)) ≠ false := by rw [hown_t]; decide
          obtain ⟨s₁, hs1, hp1, hq1⟩ := hmk_letter s q₁ p' hnotnext hedge1
            (fun h ↦ False.elim (hne_own h))
          obtain ⟨s₂, hs2, hp2, hq2⟩ := hmk_letter s q₂ p' hnotnext hedge2
            (fun h ↦ False.elim (hne_own h))
          exact ⟨⟨s₁, hs1, hp1, congrArg Subtype.val hq1⟩,
            ⟨s₂, hs2, hp2, congrArg Subtype.val hq2⟩⟩
      next_step := fun s ψ hnext ↦ by
        let q' : Subf φ₀ :=
          ⟨ψ, NNF.subformulas_trans NNF.mem_subformulas_next (hnext ▸ s.subf.2)⟩
        have hlTgt_ok : s.lTgt (q', s.curPrio) = !p :=
          hsink_ok s (s.lTgt (q', s.curPrio)) (by rw [letterGame_owner_inl, hnext])
            (letterGame_edge_next_iff hwn₀ _ _ hnext _)
        by_cases hlt_end : s.pos + 1 < C.segEndOf m₀ s.inTail s.bIdx
        · let sp' := min s.segPrio s.curPrio
          have hwin' : Sum.inl (q', topPrio k) ∈ C.WL p (w (s.pos + 1))
              (C.letterTgtOf p m₀ (s.pos + 1) s.inTail s.bIdx s.startQ sp') := by
            rw [GluedCtx.WL, ← C.hletter_mem_iff p, GluedCtx.letterTgtOf,
              letterProfile_segLetterTgt hwn₀ w hlt_end]
            simp only [GluedState.lTgt, GluedCtx.letterTgtOf, segLetterTgt, hlt_end,
              ↓reduceIte] at hlTgt_ok
            exact hlTgt_ok
          have hinv' : if s.inTail = true then
              m₀ ≤ s.bIdx ∧ C.q s.bIdx ≤ s.pos + 1 ∧ s.pos + 1 < C.q (s.bIdx + 1) ∧
                Sum.inl s.startQ ∈ C.WR p
              else i₀ ≤ s.pos + 1 ∧ s.pos + 1 < C.q m₀ := by
            have hst := s.hdom
            cases htl : s.inTail
            · simp only [htl, Bool.false_eq_true, ↓reduceIte] at hst ⊢
              simp only [GluedCtx.segEndOf, htl, Bool.false_eq_true, ↓reduceIte] at hlt_end
              exact ⟨by omega, hlt_end⟩
            · simp only [htl, ↓reduceIte] at hst ⊢
              simp only [GluedCtx.segEndOf, htl, ↓reduceIte] at hlt_end
              exact ⟨hst.1, by omega, hlt_end, hst.2.2.2⟩
          let s' : GluedState C i₀ m₀ p :=
            ⟨s.pos + 1, s.inTail, s.bIdx, s.startQ, q', topPrio k, sp', hinv', hwin'⟩
          exact ⟨s', Or.inr ⟨ψ, hnext, rfl, rfl, rfl, by simp [hlt_end, s', sp']⟩, rfl, rfl⟩
        · let b' := if s.inTail then s.bIdx + 1 else m₀
          have hpos_eq_qb' : s.pos + 1 = C.q b' := by
            have hst := s.hdom
            cases htl : s.inTail
            · simp only [htl, Bool.false_eq_true, ↓reduceIte] at hst
              simp only [GluedCtx.segEndOf, htl, Bool.false_eq_true, ↓reduceIte] at hlt_end
              simp only [b', htl, Bool.false_eq_true, ↓reduceIte]
              omega
            · simp only [htl, ↓reduceIte] at hst
              simp only [GluedCtx.segEndOf, htl, ↓reduceIte] at hlt_end
              simp only [b', htl, ↓reduceIte]
              omega
          have hb'_ge : m₀ ≤ b' := by
            have hst := s.hdom
            cases htl : s.inTail
            · simp [b', htl]
            · simp only [htl, ↓reduceIte] at hst
              simp only [b', htl, ↓reduceIte]
              omega
          have hq'_WR : Sum.inl q' ∈ C.WR p := by
            simp only [GluedState.lTgt, GluedCtx.letterTgtOf, segLetterTgt, hlt_end,
              ↓reduceIte] at hlTgt_ok
            cases htl : s.inTail
            · simp only [GluedCtx.segTgtOf, htl, Bool.false_eq_true, ↓reduceIte] at hlTgt_ok
              exact C.T_pref_ok p _ hlTgt_ok
            · have hst := s.hdom
              simp only [htl, ↓reduceIte] at hst
              simp only [GluedCtx.segTgtOf, htl, ↓reduceIte] at hlTgt_ok
              exact ((C.hblk_spec p s.startQ hst.2.2.2).2.2.2.2 _ hlTgt_ok).2.2
          have hwin' : Sum.inl (q', topPrio k) ∈
              C.WL p (w (s.pos + 1)) (C.letterTgtOf p m₀ (s.pos + 1) true b' q' (topPrio k)) := by
            rw [GluedCtx.WL, ← C.hletter_mem_iff p, GluedCtx.letterTgtOf, GluedCtx.segEndOf]
            simp only [↓reduceIte]
            have hlt_b' : s.pos + 1 < C.q (b' + 1) := by rw [hpos_eq_qb']; exact C.hq_lt b'
            rw [letterProfile_segLetterTgt hwn₀ w hlt_b']
            simp only [GluedCtx.segTgtOf, ↓reduceIte, hpos_eq_qb', C.hq_f b', min_topPrio_left]
            exact (C.hblk_spec p q' hq'_WR).1
          let s' : GluedState C i₀ m₀ p :=
            ⟨s.pos + 1, true, b', q', q', topPrio k, topPrio k,
              ⟨hb'_ge, le_of_eq hpos_eq_qb'.symm, by rw [hpos_eq_qb']; exact C.hq_lt b', hq'_WR⟩,
              hwin'⟩
          exact ⟨s', Or.inr ⟨ψ, hnext, rfl, rfl, rfl, by simp [hlt_end, s', b']⟩, rfl, rfl⟩
      fp_step := fun s σ X ψ hfp ↦ by
        have hnotnext : ∀ χ, s.subf.1 ≠ .next χ := fun χ h ↦ by rw [hfp] at h; cases h
        let p' := min s.curPrio (subfPrio hwn₀ s.subf)
        let q' : Subf φ₀ := ⟨ψ, NNF.subformulas_trans NNF.mem_subformulas_fp (hfp ▸ s.subf.2)⟩
        have hedge := (letterGame_edge_fp_iff hwn₀ (w s.pos) s.lTgt hfp s.curPrio
          (.inl (q', p'))).mpr rfl
        have hst_fn : (letterGame hwn₀ (w s.pos) s.lTgt).owner (.inl (s.subf, s.curPrio)) = p →
            Sum.inl (q', p') = C.σL p (w s.pos) s.lTgt (.inl (s.subf, s.curPrio)) := fun hown ↦
          ((letterGame_edge_fp_iff hwn₀ _ _ hfp _ _).mp (hown_step s hown).1).symm
        obtain ⟨s', hs', hp', hq'⟩ := hmk_letter s q' p' hnotnext hedge hst_fn
        exact ⟨s', hs', hp', congrArg Subtype.val hq'⟩
      var_step := fun s X hvar ↦ by
        have hnotnext : ∀ χ, s.subf.1 ≠ .next χ := fun χ h ↦ by rw [hvar] at h; cases h
        let p' := min s.curPrio (subfPrio hwn₀ s.subf)
        let q' : Subf φ₀ := binderBody hwn₀ X
        have hedge := (letterGame_edge_var_iff hwn₀ (w s.pos) s.lTgt hvar s.curPrio
          (.inl (q', p'))).mpr rfl
        have hst_fn : (letterGame hwn₀ (w s.pos) s.lTgt).owner (.inl (s.subf, s.curPrio)) = p →
            Sum.inl (q', p') = C.σL p (w s.pos) s.lTgt (.inl (s.subf, s.curPrio)) := fun hown ↦
          ((letterGame_edge_var_iff hwn₀ _ _ hvar _ _).mp (hown_step s hown).1).symm
        obtain ⟨s', hs', hp', hq'⟩ := hmk_letter s q' p' hnotnext hedge hst_fn
        exact ⟨s', hs', hp', congrArg Subtype.val hq'⟩
      bdd_visits := glued_bdd_visits C hm₀_gap }
  have hwin0 : Sum.inl (⟨φ₀, NNF.self_mem_subformulas φ₀⟩, topPrio k) ∈ C.WL p (w i₀)
      (C.letterTgtOf p m₀ i₀ false m₀ ⟨φ₀, NNF.self_mem_subformulas φ₀⟩ (topPrio k)) := by
    rw [GluedCtx.WL, ← C.hletter_mem_iff p, GluedCtx.letterTgtOf, GluedCtx.segEndOf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [letterProfile_segLetterTgt hwn₀ w hm₀_gt]
    simp only [GluedCtx.segTgtOf, Bool.false_eq_true, ↓reduceIte, min_topPrio_left]
    exact hinit_ok
  let s₀ : GluedState C i₀ m₀ p :=
    ⟨i₀, false, m₀, ⟨φ₀, NNF.self_mem_subformulas φ₀⟩,
      ⟨φ₀, NNF.self_mem_subformulas φ₀⟩, topPrio k, topPrio k, ⟨le_refl i₀, hm₀_gt⟩, hwin0⟩
  exact ⟨B, s₀, rfl, rfl⟩

/-- Construct `GluedCtx w hwn₀` from almost-periodicity of `w` via bounded idempotent
factorization and finite parity-game determinacy. -/
private lemma exists_gluedCtx [Finite α] {w : ωSequence α} (hw : IsAlmostPeriodic w)
    {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) :
    Nonempty (GluedCtx w hwn₀) := by
  classical
  have _ := finite_subf φ₀
  have _ := finite_gameProfile (Q := Subf φ₀) (2 * k + 1)
  have _ := finite_letterV (Q := Subf φ₀) (2 * k + 1)
  have _ := finite_redV (Q := Subf φ₀) (2 * k + 1)
  let finLV : Fintype (LetterV (Subf φ₀) (2 * k + 1)) := Fintype.ofFinite _
  let finRV : Fintype (RedV (Subf φ₀) (2 * k + 1)) := Fintype.ofFinite _
  obtain ⟨f, L, q, _, hq_lt, hq_gap, hq_f⟩ :=
    exists_bounded_idempotent_factorization hw (wordProfile hwn₀) (wordProfile_append hwn₀)
  obtain ⟨W₀R, W₁R, σ₀R, σ₁R, hunR, _, hv0R, hw0R, hv1R, hw1R⟩ :=
    FinParityGame.finParityGame_determinacy (redGame f)
  obtain ⟨W₀D, W₁D, σ₀D, σ₁D, hunD, _, hv0D, hw0D, hv1D, hw1D⟩ :=
    FinParityGame.finParityGame_determinacy (redGameDual f)
  have hdual := redGame_union_dual f hunR hv1R hw1R hunD hv0D hw0D
  have hnotF_R := redGame_sink_false_not_W₀ hv0R hw0R
  have hnotT_D := redGameDual_sink_true_not_W₁ hw1D
  choose W₀L W₁L σ₀L σ₁L hunL hdisL hv0L hw0L hv1L hw1L using
    fun a T ↦ FinParityGame.finParityGame_determinacy (letterGame hwn₀ a T)
  have hletter_mem_iff : ∀ (p : Bool) a T r,
      (letterProfile hwn₀ a).fn T r = !p ↔
        Sum.inl (r, topPrio k) ∈ (if p then W₁L a T else W₀L a T) := by
    intro p a T r
    have hiff := letterWin₀_iff_W₀ (hunL a T) (hv0L a T) (hw0L a T) (hv1L a T) (hw1L a T)
      (.inl (r, topPrio k))
    cases p with
    | false => simpa [letterProfile_fn_eq_true_iff] using hiff
    | true =>
      simp only [Bool.not_true, ↓reduceIte, Bool.eq_false_iff, ne_eq,
        letterProfile_fn_eq_true_iff, hiff]
      refine ⟨fun hnot ↦ ((hunL a T).symm ▸ Set.mem_univ _).resolve_left hnot, fun h1 h0 ↦ ?_⟩
      exact (hdisL a T).subset ⟨h0, h1⟩
  have hblk_tgt_ex : ∀ (p : Bool) (r : Subf φ₀), Sum.inl r ∈ (if p then W₁D else W₀R) →
      ∃ T : Subf φ₀ × Fin (2 * k + 1) → Bool,
        f.fn T r = !p ∧
        (let V_T : RedV (Subf φ₀) (2 * k + 1) :=
            Sum.inr (.inl (if p then fun x ↦ !(T x) else T));
         (if p then σ₁D else σ₀R) (.inl r) = V_T ∧
         (if p then redGameDual f else redGame f).edge (.inl r) V_T ∧
         V_T ∈ (if p then W₁D else W₀R) ∧
         ∀ x, T x = !p →
           (if p then redGameDual f else redGame f).edge V_T (.inr (.inr (.inl x))) ∧
           Sum.inr (.inr (.inl x)) ∈ (if p then W₁D else W₀R) ∧
           Sum.inl x.1 ∈ (if p then W₁D else W₀R)) := by
    intro p r hr
    cases p with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hr ⊢
      have hst := (FinParityGame.isValidStrat_iff.mp hv0R).1 (.inl r) hr (redGame_owner_inl f r)
      rcases (redGame_edge_inl_iff f r _).mp hst.1 with ⟨T, hTf, hσeq⟩ | ⟨_, hσeq⟩
      · refine ⟨T, hTf, hσeq, (redGame_edge_inl_iff f r _).mpr (Or.inl ⟨T, hTf, rfl⟩),
          hσeq ▸ hst.2, fun x hxT ↦ ?_⟩
        have hT_in : Sum.inr (.inl T) ∈ W₀R := hσeq ▸ hst.2
        have hx_edge : (redGame f).edge (.inr (.inl T)) (.inr (.inr (.inl x))) :=
          (redGame_edge_tgt_iff f T _).mpr (Or.inl ⟨x, hxT, rfl⟩)
        have hx_in : Sum.inr (.inr (.inl x)) ∈ W₀R :=
          (FinParityGame.isValidStrat_iff.mp hv0R).2 _ hT_in (by simp) _ hx_edge
        have hq_in : Sum.inl x.1 ∈ W₀R := by
          have hs := (FinParityGame.isValidStrat_iff.mp hv0R).1 _ hx_in (redGame_owner_exit f x)
          exact ((redGame_edge_exit_iff f x _).mp hs.1) ▸ hs.2
        exact ⟨hx_edge, hx_in, hq_in⟩
      · exact False.elim (hnotF_R (hσeq ▸ hst.2))
    | true =>
      simp only [↓reduceIte, Bool.not_true] at hr ⊢
      have hst := (FinParityGame.isValidStrat_iff.mp hv1D).1 (.inl r) hr
        (redGameDual_owner_inl f r)
      rcases (redGameDual_edge_inl_iff f r _).mp hst.1 with ⟨U, hUf, hσeq⟩ | ⟨_, hσeq⟩
      · let T : Subf φ₀ × Fin (2 * k + 1) → Bool := fun x ↦ !(U x)
        have hTf : f.fn T r = false := by
          rw [GameProfile.dual_fn] at hUf
          simpa [T] using hUf
        have hnotT : (fun x ↦ !(T x)) = U := funext fun x ↦ Bool.not_not _
        refine ⟨T, hTf, by simpa [hnotT] using hσeq,
          by simpa [hnotT] using (redGameDual_edge_inl_iff f r _).mpr (Or.inl ⟨U, hUf, rfl⟩),
          by simpa [hnotT] using hσeq ▸ hst.2, fun x hxT ↦ ?_⟩
        have hUx : U x = true := by simp only [T, Bool.not_eq_false'] at hxT; exact hxT
        have hU_in : Sum.inr (.inl U) ∈ W₁D := hσeq ▸ hst.2
        have hx_edge : (redGameDual f).edge (.inr (.inl U)) (.inr (.inr (.inl x))) :=
          (redGameDual_edge_tgt_iff f U _).mpr (Or.inl ⟨x, hUx, rfl⟩)
        have hx_in : Sum.inr (.inr (.inl x)) ∈ W₁D :=
          (FinParityGame.isValidStrat_iff.mp hv1D).2 _ hU_in (by simp) _ hx_edge
        have hq_in : Sum.inl x.1 ∈ W₁D :=
          (FinParityGame.isValidStrat_iff.mp hv1D).2 _ hx_in (by simp) (.inl x.1)
            ((redGameDual_edge_exit_iff f x _).mpr rfl)
        simpa [hnotT] using ⟨hx_edge, hx_in, hq_in⟩
      · exact False.elim (hnotT_D (hσeq ▸ hst.2))
  let blockTgt : Bool → Subf φ₀ → Subf φ₀ × Fin (2 * k + 1) → Bool := fun p r ↦
    if hr : Sum.inl r ∈ (if p then W₁D else W₀R) then Classical.choose (hblk_tgt_ex p r hr)
    else fun _ ↦ false
  have hblk_spec : ∀ (p : Bool) (r : Subf φ₀) (hr : Sum.inl r ∈ (if p then W₁D else W₀R)),
      f.fn (blockTgt p r) r = !p ∧
      (let V_T : RedV (Subf φ₀) (2 * k + 1) :=
          Sum.inr (.inl (if p then fun x ↦ !(blockTgt p r x) else blockTgt p r));
       (if p then σ₁D else σ₀R) (.inl r) = V_T ∧
       (if p then redGameDual f else redGame f).edge (.inl r) V_T ∧
       V_T ∈ (if p then W₁D else W₀R) ∧
       ∀ x, blockTgt p r x = !p →
         (if p then redGameDual f else redGame f).edge V_T (.inr (.inr (.inl x))) ∧
         Sum.inr (.inr (.inl x)) ∈ (if p then W₁D else W₀R) ∧
         Sum.inl x.1 ∈ (if p then W₁D else W₀R)) := by
    intro p r hr
    simp only [blockTgt, hr, ↓reduceDIte]
    exact Classical.choose_spec (hblk_tgt_ex p r hr)
  exact ⟨⟨finLV, finRV, f, L, q, hq_lt, hq_gap, hq_f, W₀R, W₁D, σ₀R, σ₁D, hv0R, hw0R, hv1D, hw1D,
    hdual, W₀L, W₁L, σ₀L, σ₁L, hv0L, hw0L, hv1L, hw1L, hletter_mem_iff, blockTgt, hblk_spec⟩⟩

/-! ### Finite Convergence Theorems -/

private lemma exists_nnf_convergence_of_wellNamed [Finite α] {w : ωSequence α}
    (hw : IsAlmostPeriodic w) {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) :
    ∃ N : ℕ, ∀ n ≥ N,
      NNF.semClosed w (φ₀.unfold n) = NNF.semClosed w φ₀ ∧
      NNF.semClosed w (φ₀.unfoldMu n) = NNF.semClosed w φ₀ := by
  classical
  obtain ⟨C⟩ := exists_gluedCtx hw hwn₀
  refine ⟨C.N_bound + 1, fun n hn ↦ ?_⟩
  have hpt : ∀ i : ℕ, (i ∈ NNF.semClosed w (φ₀.unfold n) ↔ i ∈ NNF.semClosed w φ₀) ∧
      (i ∈ NNF.semClosed w (φ₀.unfoldMu n) ↔ i ∈ NNF.semClosed w φ₀) := by
    intro i
    have hex_m0 : ∃ m, i < C.q m :=
      ⟨i + 1, lt_of_lt_of_le (Nat.lt_succ_self _) (C.hq_strict.id_le _)⟩
    let m₀ := Nat.find hex_m0
    have hm₀_gt : i < C.q m₀ := Nat.find_spec hex_m0
    have hm₀_gap : C.q m₀ - i ≤ C.M_pref := by
      cases hm : m₀ with
      | zero => simp only [GluedCtx.M_pref]; omega
      | succ m =>
        have hnot := Nat.find_min hex_m0 (show m < m₀ by omega)
        have hgap := C.hq_gap m
        have hlt_eq : C.q m₀ = C.q (m + 1) := congrArg C.q hm
        simp only [GluedCtx.M_pref]; omega
    cases hval : (wordProfile hwn₀ (w.extract i (C.q m₀))).fn C.T_pref
        ⟨φ₀, NNF.self_mem_subformulas φ₀⟩ with
    | true =>
      obtain ⟨B, s₀, hpos0, hsub0⟩ := glued_build_strat C i m₀ false hm₀_gt hm₀_gap hval
      obtain ⟨hsem, hunf⟩ := B.eval₀ hn hsub0
      have hmu := B.eval₀_unfoldMu hn hsub0
      rw [hpos0] at hsem hunf hmu
      exact ⟨⟨fun _ ↦ hsem, fun _ ↦ hunf⟩, ⟨fun _ ↦ hsem, fun _ ↦ hmu⟩⟩
    | false =>
      obtain ⟨B, s₀, hpos0, hsub0⟩ := glued_build_strat C i m₀ true hm₀_gt hm₀_gap hval
      obtain ⟨hsem, hunf⟩ := B.eval₁ hn hsub0
      rw [hpos0] at hsem hunf
      exact ⟨⟨fun h ↦ False.elim (hunf h), fun h ↦ False.elim (hsem h)⟩,
        ⟨fun h ↦ False.elim (hsem (NNF.semClosed_unfoldMu_le w n hwn₀ h)),
         fun h ↦ False.elim (hsem h)⟩⟩
  exact ⟨Set.ext fun i ↦ (hpt i).1, Set.ext fun i ↦ (hpt i).2⟩

public section

/-- **Finite `μ`-Unfolding Convergence**: on any almost-periodic word over a finite alphabet, every
well-named closed `NNF` formula agrees with its partial `μ`-unfolding `φ₀.unfoldMu N` for some `N`.
-/
theorem exists_nnf_unfoldMu_of_isAlmostPeriodic [Finite α] {w : ωSequence α}
    (hw : IsAlmostPeriodic w) {k : ℕ} {φ₀ : NNF α ℕ} (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) :
    ∃ N : ℕ, ∀ n ≥ N, NNF.semClosed w (φ₀.unfoldMu n) = NNF.semClosed w φ₀ := by
  obtain ⟨N, hN⟩ := exists_nnf_convergence_of_wellNamed hw hwn₀
  exact ⟨N, fun n hn ↦ (hN n hn).2⟩

/-- **Finite Convergence on Almost-Periodic Words**: every almost-periodic infinite word over a
finite alphabet satisfies finite convergence for the modal μ-calculus `L_μ`. -/
theorem hasFiniteConvergence_of_isAlmostPeriodic [Finite α] {w : ωSequence α}
    (hw : IsAlmostPeriodic w) : HasFiniteConvergence w := by
  rw [hasFiniteConvergence_iff]
  intro φ hwf hcl
  let ψ := φ.toNNF
  have hψ_cl : ψ.IsClosed := Formula.toNNF_isClosed hcl
  obtain ⟨N, hN⟩ := exists_nnf_convergence_of_wellNamed hw (NNF.renameUnique_wellNamed hψ_cl)
  refine ⟨N, equivToUnfolding_iff.mpr fun m hm ↦ ?_⟩
  rw [← Formula.toNNF_unfold_sem w m hwf hcl, ← Formula.toNNF_sem w hwf hcl]
  change NNF.semClosed w (ψ.unfold m) = NNF.semClosed w ψ
  rw [← NNF.sem_unfold_renameUnique w m hψ_cl, ← NNF.sem_renameUnique w hψ_cl]
  exact (hN m hm).1

/-- **Proposition `prop:mfcs`** (`main.tex:325-329`): over a finite alphabet, if every trivial
automaton has bounded runs on `w`, then `w` has finite convergence for `L_μ`. -/
theorem hasFiniteConvergence_of_wordHasBoundedRuns [Finite α] {w : ωSequence α}
    (hw : WordHasBoundedRuns w) : HasFiniteConvergence w :=
  hasFiniteConvergence_of_isAlmostPeriodic (isAlmostPeriodic_of_wordHasBoundedRuns hw)

/-- **Main Characterization Theorem** (`main.tex:123-124, 358-359`): an infinite word `w` over a
finite alphabet has finite convergence for the modal μ-calculus `L_μ` if and only if `w` is
almost periodic. -/
theorem hasFiniteConvergence_iff_isAlmostPeriodic [Finite α] {w : ωSequence α} :
    HasFiniteConvergence w ↔ IsAlmostPeriodic w :=
  ⟨fun h ↦ isAlmostPeriodic_of_wordHasBoundedRuns (wordHasBoundedRuns_of_hasFiniteConvergence h),
   hasFiniteConvergence_of_isAlmostPeriodic⟩

end

end Papers.arxiv_2607_08181
