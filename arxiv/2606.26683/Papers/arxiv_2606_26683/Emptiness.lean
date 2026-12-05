module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kutrib, Andreas Malcher, Matthias
   Wendlandt, "On some Open Problems for Finite Automata with Translucent Input Letters",
   arXiv:2606.26683, https://arxiv.org/abs/2606.26683, DOI: https://doi.org/10.4204/EPTCS.446.5.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Relation.FiniteClosure
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2606_26683.Transducer

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Decidability of Emptiness for `nrNFAwtl` and `nrDFAwtl` (Section 4)

This module formalizes Section 4 (Theorem 12, `theo:empty-dec`) of Kutrib, Malcher, and
Wendlandt (`arXiv:2606.26683`): the emptiness problem `L(M) = ∅` is decidable for every finite
`nrNFAwtl` (and in particular every `nrDFAwtl`).

The proof proceeds in three stages following the paper:
1. **Sweep-loop elimination** (`TranslucentNFA.nrLanguage_eq_zero_iff_bounded`): if `M` accepts
   any word, it accepts some word in at most `|Q|` sweeps (`< |Q|` returns).
2. **Sweep-bounded restriction** (`TranslucentNFA.restrictSweeps`): attaching a `Fin k` sweep
   counter restricts `M` to at most `k` sweeps while preserving determinism and matching
   `M.nrLanguageBounded k`.
3. **Computable decision procedure** (`TranslucentNFA.nrIsEmpty`,
   `TranslucentNFA.decidableNrLanguageEmpty`): via Proposition 11 (`toNIUFST`), exact-sweep NFA
   simulation (`toExactSweepsNFA`), and computable reachability (`Relation.reflTransGenFinset`
   from `CslibFrontier.Foundations.Relation.FiniteClosure`).

## Main definitions

* `Papers.arxiv_2606_26683.TranslucentNFA.restrictSweeps`: finite-counter `k`-sweep restriction.
* `Papers.arxiv_2606_26683.TranslucentNFA.canReturn`: return-target predicate on endmarkers.
* `Papers.arxiv_2606_26683.nfaIsEmpty`: computable NFA emptiness test via
  `Relation.reflTransGenFinset`.
* `Papers.arxiv_2606_26683.TranslucentNFA.nrIsEmpty`: computable emptiness test returning `Bool`.
* `Papers.arxiv_2606_26683.TranslucentNFA.decidableNrLanguageEmpty`: computable `Decidable`
  instance for `M.nrLanguage = 0`.

## Main results

* `TranslucentNFA.nrLanguage_eq_zero_iff_bounded`: `L(M) = ∅ ↔ L_{≤ |Q|}(M) = ∅`.
* `TranslucentNFA.restrictSweeps_nrLanguage`, `TranslucentNFA.restrictSweeps_makesAtMostSweeps`,
  `TranslucentNFA.restrictSweeps_isDeterministic`: correctness of the finite-counter restriction.
* `TranslucentNFA.nrIsEmpty_eq_true_iff`: **Theorem 12** (`theo:empty-dec`), correctness of the
  computable emptiness decision procedure.
-/

namespace Papers.arxiv_2606_26683

public section

universe u v

/-! ### Stage 1: Sweep-loop elimination via blank-padded tape sweeps -/

private def eraseOpt {α : Type v} : List (Option α) → List α
  | [] => []
  | none :: xs => eraseOpt xs
  | some a :: xs => a :: eraseOpt xs

private theorem eraseOpt_append {α : Type v} (u v : List (Option α)) :
    eraseOpt (u ++ v) = eraseOpt u ++ eraseOpt v := by
  induction u with
  | nil => rfl
  | cons o os ih => cases o <;> simp [eraseOpt, ih]

private theorem eraseOpt_map_some {α : Type v} (w : List α) :
    eraseOpt (w.map some) = w := by
  induction w with
  | nil => rfl
  | cons a ws ih => simp [eraseOpt, ih]

private def applyMask {α : Type v} : List (Option α) → List Bool → List (Option α)
  | [], _ => []
  | _, [] => []
  | o :: os, b :: bs => (if b then o else none) :: applyMask os bs

private inductive PaddedSweep {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) :
    Q → List (Option α) → Q → List (Option α) → Prop where
  | nil (q : Q) : PaddedSweep M q [] q []
  | blank {q p : Q} {t t' : List (Option α)} (h : PaddedSweep M q t p t') :
      PaddedSweep M q (none :: t) p (none :: t')
  | skip {q p : Q} {a : α} {t t' : List (Option α)}
      (ha : a ∈ M.translucent q) (h : PaddedSweep M q t p t') :
      PaddedSweep M q (some a :: t) p (some a :: t')
  | consume {q q' p : Q} {a : α} {t t' : List (Option α)}
      (hna : a ∉ M.translucent q) (hq' : q' ∈ M.step q a) (h : PaddedSweep M q' t p t') :
      PaddedSweep M q (some a :: t) p (none :: t')

private theorem PaddedSweep.append {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {q₁ q₂ q₃ : Q} {t₁ t₁' t₂ t₂' : List (Option α)}
    (h₁ : PaddedSweep M q₁ t₁ q₂ t₁') (h₂ : PaddedSweep M q₂ t₂ q₃ t₂') :
    PaddedSweep M q₁ (t₁ ++ t₂) q₃ (t₁' ++ t₂') := by
  induction h₁ with
  | nil => exact h₂
  | blank _ ih => exact PaddedSweep.blank (ih h₂)
  | skip ha _ ih => exact PaddedSweep.skip ha (ih h₂)
  | consume hna hq' _ ih => exact PaddedSweep.consume hna hq' (ih h₂)

private theorem PaddedSweep.copy {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {q : Q} {t : List (Option α)} (htr : ∀ a ∈ eraseOpt t, a ∈ M.translucent q) :
    PaddedSweep M q t q t := by
  induction t with
  | nil => exact PaddedSweep.nil q
  | cons o os ih =>
    cases o with
    | none => exact PaddedSweep.blank (ih htr)
    | some a =>
      exact PaddedSweep.skip (htr a (by simp [eraseOpt]))
        (ih (fun b hb => htr b (by simp [eraseOpt, hb])))

private theorem PaddedSweep.mask {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {q p : Q} {t t' : List (Option α)} (h : PaddedSweep M q t p t') :
    ∀ (m : List Bool),
      List.Forall₂ (fun o b => b = false → o ≠ none) t' m →
      PaddedSweep M q (applyMask t m) p (applyMask t' m) := by
  induction h with
  | nil q =>
    intro m hm; cases hm; exact PaddedSweep.nil q
  | blank _ ih =>
    intro m hm
    cases m with
    | nil => cases hm
    | cons b bs =>
      cases hm with
      | cons hb hrest =>
        cases b with
        | false => exact absurd rfl (hb rfl)
        | true => simpa [applyMask] using PaddedSweep.blank (ih bs hrest)
  | skip ha _ ih =>
    intro m hm
    cases m with
    | nil => cases hm
    | cons b bs =>
      cases hm with
      | cons _ hrest =>
        cases b with
        | false => simpa [applyMask] using PaddedSweep.blank (ih bs hrest)
        | true => simpa [applyMask] using PaddedSweep.skip ha (ih bs hrest)
  | consume hna hq' _ ih =>
    intro m hm
    cases m with
    | nil => cases hm
    | cons b bs =>
      cases hm with
      | cons hb hrest =>
        cases b with
        | false => exact absurd rfl (hb rfl)
        | true => simpa [applyMask] using PaddedSweep.consume hna hq' (ih bs hrest)

private def TapeMono {α : Type v} (t t' : List (Option α)) : Prop :=
  List.Forall₂ (fun o o' => o' = none ∨ o = o') t t'

private theorem TapeMono.refl {α : Type v} (t : List (Option α)) : TapeMono t t :=
  List.forall₂_iff_get.2 ⟨rfl, fun _ _ _ => Or.inr rfl⟩

private theorem TapeMono.trans {α : Type v} {t₁ t₂ t₃ : List (Option α)}
    (h₁ : TapeMono t₁ t₂) (h₂ : TapeMono t₂ t₃) : TapeMono t₁ t₃ := by
  induction h₁ generalizing t₃ with
  | nil => cases h₂; exact List.Forall₂.nil
  | cons hab _ ih =>
    cases h₂ with
    | cons hbc hrest =>
      refine List.Forall₂.cons ?_ (ih hrest)
      rcases hbc with rfl | rfl
      · exact Or.inl rfl
      · exact hab

private theorem PaddedSweep.mono {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {q p : Q} {t t' : List (Option α)} (h : PaddedSweep M q t p t') : TapeMono t t' := by
  induction h with
  | nil => exact List.Forall₂.nil
  | blank _ ih => exact List.Forall₂.cons (Or.inl rfl) ih
  | skip _ _ ih => exact List.Forall₂.cons (Or.inr rfl) ih
  | consume _ _ _ ih => exact List.Forall₂.cons (Or.inl rfl) ih

private theorem mask_pullback {α : Type v} {t t' : List (Option α)} {m : List Bool}
    (hmono : TapeMono t t')
    (hm : List.Forall₂ (fun o b => b = false → o ≠ none) t' m) :
    List.Forall₂ (fun o b => b = false → o ≠ none) t m := by
  induction hmono generalizing m with
  | nil => cases hm; exact List.Forall₂.nil
  | cons hcell _ ih =>
    cases hm with
    | cons hb hrest =>
      refine List.Forall₂.cons ?_ (ih hrest)
      intro hbf
      have hne := hb hbf
      rcases hcell with hnone | heq
      · exact absurd hnone hne
      · rwa [heq]

private theorem zipMask_props {α : Type v} {ti tj : List (Option α)} (hmono : TapeMono ti tj) :
    let m := List.zipWith (fun ci cj => ci.isNone || cj.isSome) ti tj
    List.Forall₂ (fun o b => b = false → o ≠ none) ti m ∧ applyMask ti m = tj := by
  induction hmono with
  | nil => exact ⟨List.Forall₂.nil, rfl⟩
  | @cons oi oj ti' tj' hcell _ ih =>
    rcases ih with ⟨hf, hap⟩
    cases oi with
    | none =>
      have hoj : oj = none := hcell.elim id Eq.symm
      subst hoj
      exact ⟨List.Forall₂.cons (fun h => by cases h) hf, by simp [applyMask, hap]⟩
    | some a =>
      cases oj with
      | none =>
        exact ⟨List.Forall₂.cons (fun _ h => by cases h) hf, by simp [applyMask, hap]⟩
      | some b =>
        have hab : a = b := by
          rcases hcell with h | h
          · cases h
          · exact Option.some.inj h
        subst hab
        exact ⟨List.Forall₂.cons (fun h => by cases h) hf, by simp [applyMask, hap]⟩

private inductive PaddedReturns {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) :
    ℕ → Q → List (Option α) → Q → List (Option α) → Prop where
  | zero (q : Q) (t : List (Option α)) : PaddedReturns M 0 q t q t
  | step {r : ℕ} {q q_end q' p : Q} {targets : Set Q} {t t₁ t₂ : List (Option α)}
      (hs : PaddedSweep M q t q_end t₁)
      (hend : M.endStep q_end = .returnTo targets)
      (hq' : q' ∈ targets)
      (hrest : PaddedReturns M r q' t₁ p t₂) :
      PaddedReturns M (r + 1) q t p t₂

private theorem PaddedReturns.mono {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {r : ℕ} {q p : Q} {t t' : List (Option α)} (h : PaddedReturns M r q t p t') :
    TapeMono t t' := by
  induction h with
  | zero _ t => exact TapeMono.refl t
  | step hs _ _ _ ih => exact hs.mono.trans ih

private theorem PaddedReturns.mask {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {r : ℕ} {q p : Q} {t t' : List (Option α)} (h : PaddedReturns M r q t p t') :
    ∀ (m : List Bool),
      List.Forall₂ (fun o b => b = false → o ≠ none) t' m →
      PaddedReturns M r q (applyMask t m) p (applyMask t' m) := by
  induction h with
  | zero q t => intro m _; exact PaddedReturns.zero q (applyMask t m)
  | step hs hend hq' hrest ih =>
    intro m hm
    have hm1 := mask_pullback hrest.mono hm
    exact PaddedReturns.step (hs.mask m hm1) hend hq' (ih m hm)

private theorem PaddedReturns.trans {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {r₁ r₂ : ℕ} {q₁ q₂ q₃ : Q} {t₁ t₂ t₃ : List (Option α)}
    (h₁ : PaddedReturns M r₁ q₁ t₁ q₂ t₂) (h₂ : PaddedReturns M r₂ q₂ t₂ q₃ t₃) :
    PaddedReturns M (r₁ + r₂) q₁ t₁ q₃ t₃ := by
  induction h₁ with
  | zero => simpa using h₂
  | step hs hend hq' _ ih =>
    rw [Nat.succ_add]
    exact PaddedReturns.step hs hend hq' (ih h₂)

private theorem paddedReturns_to_chain {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {r : ℕ} {q p : Q} {t t' : List (Option α)} (h : PaddedReturns M r q t p t') :
    ∃ (st : Fin (r + 1) → Q) (tp : Fin (r + 1) → List (Option α)),
      st 0 = q ∧ tp 0 = t ∧ st (Fin.last r) = p ∧ tp (Fin.last r) = t' ∧
      ∀ j : Fin r, ∃ (q_end : Q) (targets : Set Q),
        PaddedSweep M (st j.castSucc) (tp j.castSucc) q_end (tp j.succ) ∧
        M.endStep q_end = .returnTo targets ∧ st j.succ ∈ targets := by
  induction h with
  | zero q t =>
    exact ⟨fun _ => q, fun _ => t, rfl, rfl, rfl, rfl, fun j => Fin.elim0 j⟩
  | @step r' q q_end q' p targets t t₁ t₂ hs hend hq' _ ih =>
    obtain ⟨st, tp, hst0, htp0, hstl, htpl, hstep⟩ := ih
    refine ⟨Fin.cons q st, Fin.cons t tp, rfl, rfl, hstl, htpl, fun j => ?_⟩
    refine Fin.cases ?_ (fun j' => hstep j') j
    exact ⟨q_end, targets, by simpa [hst0, htp0] using hs, hend, by simpa [hst0] using hq'⟩

private theorem chain_to_paddedReturns {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {r : ℕ} {st : Fin (r + 1) → Q} {tp : Fin (r + 1) → List (Option α)}
    (hstep : ∀ j : Fin r, ∃ (q_end : Q) (targets : Set Q),
      PaddedSweep M (st j.castSucc) (tp j.castSucc) q_end (tp j.succ) ∧
      M.endStep q_end = .returnTo targets ∧ st j.succ ∈ targets) :
    ∀ (d : ℕ) (a : ℕ) (ha : a + d ≤ r),
      PaddedReturns M d (st ⟨a, by omega⟩) (tp ⟨a, by omega⟩)
        (st ⟨a + d, by omega⟩) (tp ⟨a + d, by omega⟩) := by
  intro d
  induction d with
  | zero =>
    intro a ha
    simpa using PaddedReturns.zero (M := M) (st ⟨a, by omega⟩) (tp ⟨a, by omega⟩)
  | succ d' ih =>
    intro a ha
    have hj : a < r := by omega
    obtain ⟨q_end, targets, hs, hend, hq'⟩ := hstep ⟨a, hj⟩
    have hrest := ih (a + 1) (by omega)
    have h1 : (⟨a, hj⟩ : Fin r).castSucc = ⟨a, by omega⟩ := rfl
    have h2 : (⟨a, hj⟩ : Fin r).succ = ⟨a + 1, by omega⟩ := rfl
    rw [h1, h2] at hs
    rw [h2] at hq'
    have h3 : (⟨a + 1 + d', by omega⟩ : Fin (r + 1)) = ⟨a + (d' + 1), by omega⟩ := by
      ext; dsimp; omega
    rw [h3] at hrest
    exact PaddedReturns.step hs hend hq' hrest

private theorem paddedSweep_to_nr {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {q p : Q} {t t' : List (Option α)} (h : PaddedSweep M q t p t') :
    ∀ (u x : List α), (∀ c ∈ x, c ∈ M.translucent q) →
      ∃ (v₁ v₂ : List α),
        x ++ eraseOpt t' = v₁ ++ v₂ ∧
        (∀ c ∈ v₂, c ∈ M.translucent p) ∧
        NRReachReturns M 0 (.running u q (x ++ eraseOpt t)) (.running (u ++ v₁) p v₂) := by
  induction h with
  | nil q =>
    intro u x hx
    refine ⟨[], x, by simp [eraseOpt], hx, ?_⟩
    simpa [eraseOpt] using NRReachReturns.refl (M := M) (.running u q x)
  | blank _ ih => exact ih
  | @skip q p a t t' ha _ ih =>
    intro u x hx
    have hx' : ∀ c ∈ x ++ [a], c ∈ M.translucent q := by
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hx c hc
      · simp only [List.mem_singleton] at hc; subst hc; exact ha
    obtain ⟨v₁, v₂, heq, hv₂, hreach⟩ := ih u (x ++ [a]) hx'
    exact ⟨v₁, v₂, by simpa [eraseOpt, List.append_assoc] using heq, hv₂,
      by simpa [eraseOpt, List.append_assoc] using hreach⟩
  | @consume q q' p a t t' hna hq' _ ih =>
    intro u x hx
    obtain ⟨v₁', v₂, heq, hv₂, hreach⟩ := ih (u ++ x) [] (fun _ hc => by cases hc)
    refine ⟨x ++ v₁', v₂, by simpa [eraseOpt, List.append_assoc] using congrArg (x ++ ·) heq,
      hv₂, ?_⟩
    have h0 : NRReachReturns M 0 (.running u q (x ++ a :: eraseOpt t))
        (.running (u ++ x ++ v₁') p v₂) :=
      NRReachReturns.consume hx hna hq' (by simpa [List.append_assoc] using hreach)
    simpa [eraseOpt, List.append_assoc] using h0

private theorem paddedReturns_to_nr {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {r : ℕ} {q p : Q} {t t' : List (Option α)} (h : PaddedReturns M r q t p t') :
    NRReachReturns M r (.running [] q (eraseOpt t)) (.running [] p (eraseOpt t')) := by
  induction h with
  | zero q t => exact NRReachReturns.refl _
  | @step r' q q_end q' p targets t t₁ t₂ hs hend hq' _ ih =>
    obtain ⟨v₁, v₂, heq, hv₂, hreach⟩ := paddedSweep_to_nr hs [] [] (fun _ h => by cases h)
    simp only [List.nil_append] at heq hreach
    have hret : NRReachReturns M 1 (.running v₁ q_end v₂) (.running [] q' (eraseOpt t₁)) := by
      rw [heq]; exact NRReachReturns.returnEnd hv₂ hend hq' (NRReachReturns.refl _)
    have h1 := M.nrReachReturns_trans hreach hret
    simpa [Nat.add_comm] using M.nrReachReturns_trans h1 ih

private theorem split_opt_of_eraseOpt {α : Type v} {t : List (Option α)}
    {x y : List α} {a : α} (heq : eraseOpt t = x ++ a :: y) :
    ∃ t₁ t₂, t = t₁ ++ some a :: t₂ ∧ eraseOpt t₁ = x ∧ eraseOpt t₂ = y := by
  induction t generalizing x with
  | nil => simp [eraseOpt] at heq
  | cons o os ih =>
    cases o with
    | none =>
      obtain ⟨t₁, t₂, rfl, h1, h2⟩ := ih heq
      exact ⟨none :: t₁, t₂, rfl, h1, h2⟩
    | some b =>
      cases x with
      | nil =>
        simp only [eraseOpt, List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨[], os, rfl, rfl, rfl⟩
      | cons c xs =>
        simp only [eraseOpt, List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, hrest⟩ := heq
        obtain ⟨t₁, t₂, rfl, h1, h2⟩ := ih hrest
        exact ⟨some b :: t₁, t₂, rfl, by simp [eraseOpt, h1], h2⟩

private theorem nr_to_padded_accept {Q : Type u} {α : Type v} {M : TranslucentNFA Q α} :
    ∀ {r : ℕ} {c₁ c₂ : NRConfig Q α},
      NRReachReturns M r c₁ c₂ → c₂ = .accept →
      ∀ {u v : List α} {q : Q} {tu tv : List (Option α)},
        c₁ = .running u q v → eraseOpt tu = u → eraseOpt tv = v →
        ∃ (q_end p_acc : Q) (tv' t_mid t_end : List (Option α)),
          PaddedSweep M q tv q_end tv' ∧
          ((r = 0 ∧ M.endStep q_end = .accept) ∨
           (∃ (r' : ℕ) (targets : Set Q) (q_next : Q),
              r = r' + 1 ∧ M.endStep q_end = .returnTo targets ∧ q_next ∈ targets ∧
              PaddedReturns M r' q_next (tu ++ tv') p_acc t_mid ∧
              ∃ p_end, PaddedSweep M p_acc t_mid p_end t_end ∧ M.endStep p_end = .accept)) := by
  intro r c₁ c₂ hreach
  induction hreach with
  | refl c => intro h1 _ _ _ _ _ h2; subst h1; cases h2
  | @consume r₀ u₀ x y q₀ p₀ a c₂ hx ha hp hrest ih =>
    intro hc₂ u v q tu tv hc₁ hu hv
    cases hc₁
    obtain ⟨t₁, t₂, rfl, ht₁, ht₂⟩ := split_opt_of_eraseOpt hv
    have hu' : eraseOpt (tu ++ t₁ ++ [none]) = u₀ ++ x := by
      simp [eraseOpt_append, eraseOpt, hu, ht₁]
    obtain ⟨q_end, p_acc, tv', t_mid, t_end, hsw_rest, hcase⟩ := ih hc₂ rfl hu' ht₂
    have hsw₁ : PaddedSweep M q₀ t₁ q₀ t₁ := PaddedSweep.copy (ht₁.symm ▸ hx)
    have hsw_tot : PaddedSweep M q₀ (t₁ ++ some a :: t₂) q_end (t₁ ++ none :: tv') :=
      hsw₁.append (PaddedSweep.consume ha hp hsw_rest)
    refine ⟨q_end, p_acc, t₁ ++ none :: tv', t_mid, t_end, hsw_tot, ?_⟩
    rcases hcase with h0 | ⟨r', targets, q_next, hr, hend, hqn, hret, p_end, hsw_f, hacc_f⟩
    · exact Or.inl h0
    · refine Or.inr ⟨r', targets, q_next, hr, hend, hqn, ?_, p_end, hsw_f, hacc_f⟩
      simpa [List.append_assoc] using hret
  | @returnEnd r₀ u₀ v₀ q₀ p₀ targets c₂ hv_tr hend hp hrest ih =>
    intro hc₂ u v q tu tv hc₁ hu hv
    cases hc₁
    have huv : eraseOpt (tu ++ tv) = u₀ ++ v₀ := by rw [eraseOpt_append, hu, hv]
    obtain ⟨q_end, p_acc, tv', t_mid, t_end, hsw_next, hcase⟩ :=
      ih hc₂ (tu := []) (tv := tu ++ tv) rfl rfl huv
    have hsw_v : PaddedSweep M q₀ tv q₀ tv := PaddedSweep.copy (hv.symm ▸ hv_tr)
    rcases hcase with ⟨hr0, hacc⟩ | ⟨r', tgs, qn, hr, hend', hqn, hret', p_end, hsw_f, hacc_f⟩
    · refine ⟨q₀, p₀, tv, tu ++ tv, tv', hsw_v, Or.inr ⟨0, targets, p₀, by omega, hend, hp,
        PaddedReturns.zero p₀ (tu ++ tv), q_end, hsw_next, hacc⟩⟩
    · refine ⟨q₀, p_acc, tv, t_mid, t_end, hsw_v, Or.inr ⟨r' + 1, targets, p₀, by omega, hend, hp,
        PaddedReturns.step hsw_next hend' hqn (by simpa using hret'), p_end, hsw_f, hacc_f⟩⟩
  | @acceptEnd r₀ u₀ v₀ q₀ c₂ hv_tr hend hrest _ =>
    intro hc₂ u v q tu tv hc₁ _ hv
    cases hc₁
    cases hrest
    have hsw_v : PaddedSweep M q₀ tv q₀ tv := PaddedSweep.copy (hv.symm ▸ hv_tr)
    exact ⟨q₀, q₀, tv, [], [], hsw_v, Or.inl ⟨rfl, hend⟩⟩

private theorem shorten_returns_ge_card {Q : Type u} {α : Type v} [Fintype Q]
    (M : TranslucentNFA Q α) {r : ℕ} (hr : Fintype.card Q ≤ r)
    {w : List α} (hacc : NRReachReturns M r (.running [] M.start w) .accept) :
    ∃ (r' : ℕ) (w' : List α), r' < r ∧ NRReachReturns M r' (.running [] M.start w') .accept := by
  obtain ⟨q_end, p_acc, tv', t_mid, t_end, hsw0, hcase⟩ :=
    nr_to_padded_accept hacc rfl (tu := []) (tv := w.map some) rfl rfl (eraseOpt_map_some w)
  have hrpos : 1 ≤ r := by
    have : 0 < Fintype.card Q := Fintype.card_pos_iff.2 ⟨M.start⟩
    omega
  rcases hcase with ⟨hr0, _⟩ | ⟨r₁, targets, q₁, hr_eq, hend0, hq1, hret₁, p_end, hsw_f, hacc_f⟩
  · omega
  · have htot : PaddedReturns M r M.start (w.map some) p_acc t_mid := by
      rw [hr_eq]
      exact PaddedReturns.step hsw0 hend0 hq1 (by simpa using hret₁)
    obtain ⟨st, tp, hst0, htp0, hstl, htpl, hstep⟩ := paddedReturns_to_chain htot
    have hcard : Fintype.card Q < Fintype.card (Fin (r + 1)) := by simp; omega
    obtain ⟨i, j, hij, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt st hcard
    have hcut : ∀ (a b : Fin (r + 1)), a.val < b.val → st a = st b →
        ∃ (r' : ℕ) (w' : List α),
          r' < r ∧ NRReachReturns M r' (.running [] M.start w') .accept := by
      intro a b hab hstab
      have ha_run : PaddedReturns M a.val M.start (w.map some) (st a) (tp a) := by
        have h := chain_to_paddedReturns hstep a.val 0 (by omega)
        have h0 : (⟨0, by omega⟩ : Fin (r + 1)) = 0 := rfl
        have ha' : (⟨0 + a.val, by omega⟩ : Fin (r + 1)) = a := by ext; simp
        rwa [h0, ha', hst0, htp0] at h
      have hmid_run : PaddedReturns M (b.val - a.val) (st a) (tp a) (st b) (tp b) := by
        have h := chain_to_paddedReturns hstep (b.val - a.val) a.val (by omega)
        have ha' : (⟨a.val, by omega⟩ : Fin (r + 1)) = a := by ext; rfl
        have hb' : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (r + 1)) = b := by ext; dsimp; omega
        rwa [ha', hb'] at h
      have hb_run : PaddedReturns M (r - b.val) (st b) (tp b) p_acc t_mid := by
        have h := chain_to_paddedReturns hstep (r - b.val) b.val (by omega)
        have hb' : (⟨b.val, by omega⟩ : Fin (r + 1)) = b := by ext; rfl
        have hr' : (⟨b.val + (r - b.val), by omega⟩ : Fin (r + 1)) = Fin.last r := by
          ext; dsimp [Fin.last]; omega
        rwa [hb', hr', hstl, htpl] at h
      obtain ⟨hm_ok, hm_eq⟩ := zipMask_props hmid_run.mono
      set m := List.zipWith (fun ci cj => ci.isNone || cj.isSome) (tp a) (tp b)
      have ha_masked : PaddedReturns M a.val M.start (applyMask (w.map some) m) (st b) (tp b) := by
        have h := ha_run.mask m hm_ok
        rwa [hm_eq, hstab] at h
      have hcomb : PaddedReturns M (a.val + (r - b.val)) M.start (applyMask (w.map some) m)
          p_acc t_mid := ha_masked.trans hb_run
      have hnr1 := paddedReturns_to_nr hcomb
      obtain ⟨v₁, v₂, _, hv₂, hnr2⟩ := paddedSweep_to_nr hsw_f [] [] (fun _ h => by cases h)
      simp only [List.nil_append] at hnr2
      have hnr3 : NRReachReturns M 0 (.running v₁ p_end v₂) .accept :=
        NRReachReturns.acceptEnd hv₂ hacc_f (NRReachReturns.refl _)
      have hnr_tot := M.nrReachReturns_trans hnr1 (M.nrReachReturns_trans hnr2 hnr3)
      refine ⟨a.val + (r - b.val), eraseOpt (applyMask (w.map some) m), by omega, ?_⟩
      simpa using hnr_tot
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hlt
    · exact hcut i j hlt hst
    · exact hcut j i hlt hst.symm

namespace TranslucentNFA

/-- **Sweep-bound reduction**: `L(M) = ∅` if and only if `M` accepts no word in at most `|Q|`
sweeps (`< |Q|` return moves). -/
theorem nrLanguage_eq_zero_iff_bounded {Q : Type u} {α : Type v} [Fintype Q]
    (M : TranslucentNFA Q α) :
    M.nrLanguage = 0 ↔ M.nrLanguageBounded (Fintype.card Q) = 0 := by
  constructor
  · intro h0
    ext w
    change w ∈ M.nrLanguageBounded (Fintype.card Q) ↔ False
    simp only [iff_false]
    intro hw
    have hmem : w ∈ M.nrLanguage := M.nrLanguageBounded_le_nrLanguage (Fintype.card Q) hw
    rw [h0] at hmem
    exact hmem
  · intro h0
    ext w
    change w ∈ M.nrLanguage ↔ False
    simp only [iff_false]
    intro hw
    rw [M.mem_nrLanguage_iff] at hw
    obtain ⟨r, hreach⟩ :=
      TranslucentNFA.exists_nrReachReturns_of_steps (TranslucentNFA.nrSteps_accept_iff_plus.2 hw)
    clear hw
    have hex : ∃ w', w' ∈ M.nrLanguageBounded (Fintype.card Q) := by
      induction r using Nat.strong_induction_on generalizing w with
      | ind r ih =>
        by_cases hlt : r < Fintype.card Q
        · exact ⟨w, M.mem_nrLanguageBounded_iff.2 ⟨r, hlt, hreach⟩⟩
        · obtain ⟨r', w', hr'_lt, hreach'⟩ :=
            shorten_returns_ge_card M (Nat.le_of_not_lt hlt) hreach
          exact ih r' hr'_lt w' hreach'
    obtain ⟨w', hw'⟩ := hex
    rw [h0] at hw'
    exact hw'

/-! ### Stage 2: Finite-counter `k`-sweep restriction `M.restrictSweeps` -/

/-- Restrict an `nrNFAwtl` `M` to make at most `k` sweeps (`hk : 1 ≤ k`) by attaching a `Fin k`
sweep counter to the state set, matching the construction in Theorem 12 (`main.tex:1137–1140`). -/
def restrictSweeps {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k) :
    TranslucentNFA (Q × Fin k) α where
  start := (M.start, ⟨0, hk⟩)
  translucent qi := M.translucent qi.1
  step qi a := { p | p.1 ∈ M.step qi.1 a ∧ p.2 = qi.2 }
  endStep qi :=
    match M.endStep qi.1 with
    | .accept => .accept
    | .returnTo targets =>
      if hi : qi.2.val + 1 < k then
        .returnTo { p | p.1 ∈ targets ∧ p.2 = ⟨qi.2.val + 1, hi⟩ }
      else
        .returnTo ∅

/-- `M.restrictSweeps k hk` preserves determinism (`nrDFAwtl`). -/
theorem restrictSweeps_isDeterministic {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    (hdet : M.IsDeterministic) (k : ℕ) (hk : 1 ≤ k) :
    (M.restrictSweeps k hk).IsDeterministic := by
  rw [isDeterministic_iff] at hdet ⊢
  constructor
  · rintro ⟨q, i⟩ a ⟨q₁, i₁⟩ ⟨h1, rfl⟩ ⟨q₂, i₂⟩ ⟨h2, hi₂⟩
    dsimp at hi₂; subst hi₂
    exact Prod.ext (hdet.1 q a h1 h2) rfl
  · rintro ⟨q, i⟩
    have hsub := hdet.2 q
    dsimp [restrictSweeps]
    cases hend : M.endStep q with
    | accept => trivial
    | returnTo targets =>
      rw [hend] at hsub
      split_ifs with hi
      · rintro ⟨q₁, i₁⟩ ⟨h1, rfl⟩ ⟨q₂, i₂⟩ ⟨h2, hi₂⟩
        dsimp at hi₂; subst hi₂
        exact Prod.ext (hsub h1 h2) rfl
      · exact Set.subsingleton_empty

private theorem restrictSweeps_reach_fwd {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {k : ℕ} {hk : 1 ≤ k} :
    ∀ {r : ℕ} {c₁ c₂ : NRConfig (Q × Fin k) α},
      NRReachReturns (M.restrictSweeps k hk) r c₁ c₂ →
      ∀ {u v : List α} {q : Q} {i : Fin k},
        c₁ = .running u (q, i) v →
        (c₂ = .accept → i.val + r < k ∧ NRReachReturns M r (.running u q v) .accept) ∧
        (∀ u' q' i' v', c₂ = .running u' (q', i') v' → i'.val = i.val + r ∧ i.val + r < k) := by
  intro r c₁ c₂ hreach
  induction hreach with
  | refl c =>
    intro u v q i hc
    subst hc
    exact ⟨(fun h => by cases h), fun u' q' i' v' h => by
      cases h; exact ⟨by simp, by simp⟩⟩
  | @consume r₀ u₀ x y qi₁ qi₂ a c₂ hx ha hp hrest ih =>
    intro u v q i hc
    cases hc
    obtain ⟨hq₂, hi₂⟩ := hp
    rcases qi₂ with ⟨q₂, i₂⟩
    dsimp at hq₂ hi₂; subst hi₂
    obtain ⟨hacc, hrun⟩ := ih rfl
    exact ⟨fun hc₂ => ⟨(hacc hc₂).1, NRReachReturns.consume hx ha hq₂ (hacc hc₂).2⟩, hrun⟩
  | @returnEnd r₀ u₀ v₀ qi₁ qi₂ targets c₂ hv hend hp hrest ih =>
    intro u v q i hc
    cases hc
    dsimp [restrictSweeps] at hend
    cases hm : M.endStep q with
    | accept => rw [hm] at hend; cases hend
    | returnTo tgs =>
      rw [hm] at hend
      split_ifs at hend with hi
      · cases hend
        obtain ⟨hq₂, hi₂⟩ := hp
        rcases qi₂ with ⟨q₂, i₂⟩
        dsimp at hq₂ hi₂; subst hi₂
        obtain ⟨hacc, hrun⟩ := ih rfl
        refine ⟨fun hc₂ => ?_, fun u' q' i' v' hc₂ => ?_⟩
        · obtain ⟨hlt, hnr⟩ := hacc hc₂
          dsimp at hlt
          exact ⟨by omega, NRReachReturns.returnEnd hv hm hq₂ hnr⟩
        · obtain ⟨heq, hlt⟩ := hrun u' q' i' v' hc₂
          dsimp at heq hlt
          exact ⟨by omega, by omega⟩
      · cases hend; exact absurd hp (Set.notMem_empty _)
  | @acceptEnd r₀ u₀ v₀ qi₁ c₂ hv hend hrest ih =>
    intro u v q i hc
    cases hc
    dsimp [restrictSweeps] at hend
    cases hm : M.endStep q with
    | accept =>
      refine ⟨fun _ => ⟨?_, ?_⟩, fun u' q' i' v' hc₂ => ?_⟩
      · cases hrest; simp
      · cases hrest with
        | refl => exact NRReachReturns.acceptEnd hv hm (NRReachReturns.refl _)
      · cases hrest with
        | refl => cases hc₂
    | returnTo tgs =>
      rw [hm] at hend
      split_ifs at hend

private theorem restrictSweeps_reach_bwd {Q : Type u} {α : Type v} {M : TranslucentNFA Q α}
    {k : ℕ} {hk : 1 ≤ k} :
    ∀ {r : ℕ} {c₁ c₂ : NRConfig Q α},
      NRReachReturns M r c₁ c₂ → c₂ = .accept →
      ∀ {u v : List α} {q : Q} {i : Fin k},
        c₁ = .running u q v → i.val + r < k →
        NRReachReturns (M.restrictSweeps k hk) r (.running u (q, i) v) .accept := by
  intro r c₁ c₂ hreach
  induction hreach with
  | refl c => intro h1 _ _ _ _ h2; subst h1; cases h2
  | @consume r₀ u₀ x y q₀ p₀ a c₂ hx ha hp hrest ih =>
    intro hc₂ u v q i hc₁ hir
    cases hc₁
    exact NRReachReturns.consume (p := (p₀, i)) hx ha ⟨hp, rfl⟩ (ih hc₂ rfl hir)
  | @returnEnd r₀ u₀ v₀ q₀ p₀ targets c₂ hv hend hp hrest ih =>
    intro hc₂ u v q i hc₁ hir
    cases hc₁
    have hi : i.val + 1 < k := by omega
    have hend' : (M.restrictSweeps k hk).endStep (q₀, i) =
        .returnTo { p | p.1 ∈ targets ∧ p.2 = ⟨i.val + 1, hi⟩ } := by
      dsimp [restrictSweeps]
      rw [hend]
      simp [hi]
    exact NRReachReturns.returnEnd (p := (p₀, ⟨i.val + 1, hi⟩)) hv hend' ⟨hp, rfl⟩
      (ih hc₂ rfl (by dsimp; omega))
  | @acceptEnd r₀ u₀ v₀ q₀ c₂ hv hend hrest _ =>
    intro hc₂ u v q i hc₁ _
    cases hc₁
    cases hrest
    have hend' : (M.restrictSweeps k hk).endStep (q₀, i) = .accept := by
      dsimp [restrictSweeps]; rw [hend]
    exact NRReachReturns.acceptEnd hv hend' (NRReachReturns.refl _)

/-- `M.restrictSweeps k hk` makes at most `k` sweeps on every computation. -/
theorem restrictSweeps_makesAtMostSweeps {Q : Type u} {α : Type v} (M : TranslucentNFA Q α)
    (k : ℕ) (hk : 1 ≤ k) : (M.restrictSweeps k hk).MakesAtMostSweeps k := by
  rw [makesAtMostSweeps_iff]
  intro w r c hreach
  cases c with
  | accept => simpa using ((restrictSweeps_reach_fwd hreach rfl).1 rfl).1
  | running u qi v =>
    rcases qi with ⟨q', i'⟩
    simpa using ((restrictSweeps_reach_fwd hreach rfl).2 u q' i' v rfl).2

/-- `M.restrictSweeps k hk` accepts exactly `M.nrLanguageBounded k`. -/
theorem restrictSweeps_nrLanguage {Q : Type u} {α : Type v} (M : TranslucentNFA Q α)
    (k : ℕ) (hk : 1 ≤ k) : (M.restrictSweeps k hk).nrLanguage = M.nrLanguageBounded k := by
  ext w
  rw [mem_nrLanguage_iff, mem_nrLanguageBounded_iff]
  constructor
  · intro hacc
    obtain ⟨r, hreach⟩ :=
      TranslucentNFA.exists_nrReachReturns_of_steps (TranslucentNFA.nrSteps_accept_iff_plus.2 hacc)
    obtain ⟨hlt, hnr⟩ := (restrictSweeps_reach_fwd hreach rfl).1 rfl
    exact ⟨r, by simpa using hlt, hnr⟩
  · rintro ⟨r, hrk, hreach⟩
    have h := restrictSweeps_reach_bwd (hk := hk) hreach rfl (i := ⟨0, hk⟩) rfl (by simpa using hrk)
    exact TranslucentNFA.nrSteps_accept_iff_plus.1 (TranslucentNFA.nrReachReturns_to_steps h)

/-! ### Stage 3: Computable NFA emptiness via `Relation.reflTransGenFinset` and Theorem 12 -/

/-- Return-target predicate `M.canReturn q r`: `M.endStep q = .returnTo targets` with
`r ∈ targets`. -/
def canReturn {Q : Type u} {α : Type v} (M : TranslucentNFA Q α) (q r : Q) : Prop :=
  match M.endStep q with
  | .accept => False
  | .returnTo targets => r ∈ targets

/-- Characterization of `TranslucentNFA.canReturn`. -/
theorem canReturn_iff {Q : Type u} {α : Type v} {M : TranslucentNFA Q α} {q r : Q} :
    M.canReturn q r ↔ ∃ targets : Set Q, M.endStep q = .returnTo targets ∧ r ∈ targets := by
  dsimp [canReturn]
  cases h : M.endStep q with
  | accept => simp
  | returnTo ts => simp

end TranslucentNFA

/-- One-step state reachability relation of an `NFA`: `s` transitions to `s'` on some letter `a`. -/
def nfaStepRel {α : Type v} {S : Type u} (N : NFA α S) (s s' : S) : Prop :=
  ∃ a : α, s' ∈ N.step s a

private theorem evalFrom_singleton_iff_reflTransGen {α : Type v} {S : Type u} (N : NFA α S)
    {s t : S} :
    (∃ w : List α, t ∈ N.evalFrom {s} w) ↔ Relation.ReflTransGen (nfaStepRel N) s t := by
  constructor
  · rintro ⟨w, hw⟩
    induction w generalizing s with
    | nil =>
      simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hw
      rw [hw]
    | cons a ws ih =>
      rw [NFA.evalFrom_cons, NFA.mem_evalFrom_iff_exists] at hw
      obtain ⟨s₁, hs₁, hrest⟩ := hw
      simp only [NFA.stepSet_singleton] at hs₁
      have hrest' : t ∈ N.evalFrom {s₁} ws := by
        rw [NFA.mem_evalFrom_iff_exists]; exact ⟨s₁, rfl, hrest⟩
      exact Relation.ReflTransGen.head ⟨a, hs₁⟩ (ih hrest')
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], by simp [NFA.evalFrom_nil]⟩
    | head hstep _ ih =>
      obtain ⟨a, ha⟩ := hstep
      obtain ⟨w, hw⟩ := ih
      refine ⟨a :: w, ?_⟩
      rw [NFA.evalFrom_cons, NFA.mem_evalFrom_iff_exists]
      rw [NFA.mem_evalFrom_iff_exists] at hw
      obtain ⟨_, rfl, h'⟩ := hw
      exact ⟨_, by simpa [NFA.stepSet_singleton] using ha, h'⟩

@[instance_reducible]
private def decNfaStepRel {α : Type v} {S : Type u} [Fintype α]
    (N : NFA α S) [∀ s a, DecidablePred (· ∈ N.step s a)] : DecidableRel (nfaStepRel N) :=
  fun _ _ => Fintype.decidableExistsFintype

/-- Computable emptiness test for a finite `NFA` using `Relation.reflTransGenFinset` from
`CslibFrontier.Foundations.Relation.FiniteClosure`. -/
def nfaIsEmpty {α : Type v} {S : Type u} [Fintype α] [Fintype S] [DecidableEq S]
    (N : NFA α S)
    [DecidablePred (· ∈ N.start)]
    [DecidablePred (· ∈ N.accept)]
    [∀ s a, DecidablePred (· ∈ N.step s a)] : Bool :=
  !decide (∃ s : S, ∃ t : S,
    s ∈ N.start ∧ t ∈ N.accept ∧
      (s, t) ∈ @Relation.reflTransGenFinset S (nfaStepRel N) _ _ (decNfaStepRel N))

/-- `nfaIsEmpty N = true` if and only if `N.accepts = 0`. -/
theorem nfaIsEmpty_eq_true_iff {α : Type v} {S : Type u} [Fintype α] [Fintype S] [DecidableEq S]
    (N : NFA α S)
    [DecidablePred (· ∈ N.start)]
    [DecidablePred (· ∈ N.accept)]
    [∀ s a, DecidablePred (· ∈ N.step s a)] :
    nfaIsEmpty N = true ↔ N.accepts = 0 := by
  simp only [nfaIsEmpty, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · intro h
    ext w
    change w ∈ N.accepts ↔ False
    simp only [iff_false, NFA.mem_accepts]
    rintro ⟨t, ht, heval⟩
    rw [NFA.mem_evalFrom_iff_exists] at heval
    obtain ⟨s, hs, hfrom⟩ := heval
    have hreach : Relation.ReflTransGen (nfaStepRel N) s t :=
      (evalFrom_singleton_iff_reflTransGen N).1
        ⟨w, by rw [NFA.mem_evalFrom_iff_exists]; exact ⟨s, rfl, hfrom⟩⟩
    exact h s t hs ht ((@Relation.mem_reflTransGenFinset S (nfaStepRel N) _ _
      (decNfaStepRel N) s t).2 hreach)
  · intro h0 s t hs ht hmem
    have hreach := (@Relation.mem_reflTransGenFinset S (nfaStepRel N) _ _
      (decNfaStepRel N) s t).1 hmem
    obtain ⟨w, hw⟩ := (evalFrom_singleton_iff_reflTransGen N).2 hreach
    rw [NFA.mem_evalFrom_iff_exists] at hw
    obtain ⟨s', rfl, hfrom⟩ := hw
    have hw_acc : w ∈ N.accepts := by
      rw [NFA.mem_accepts]
      exact ⟨t, ht, by rw [NFA.mem_evalFrom_iff_exists]; exact ⟨s', hs, hfrom⟩⟩
    rw [h0] at hw_acc
    exact hw_acc

section ComputableDecidability

variable {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]

@[instance_reducible]
private def decToNIUFSTAccept (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k) :
    DecidablePred (· ∈ (M.toNIUFST k hk).accept) := fun s =>
  decidable_of_iff (s = Sum.inr ()) (M.mem_toNIUFST_accept_iff k hk).symm

@[instance_reducible]
private def decToNIUFSTStepIn (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k)
    [∀ q a, Decidable (a ∈ M.translucent q)]
    [∀ q a q', Decidable (q' ∈ M.step q a)] :
    ∀ s a, DecidablePred (· ∈ (M.toNIUFST k hk).stepIn s a) := fun s a p =>
  match s with
  | Sum.inr () => decidable_of_iff False (M.mem_toNIUFST_stepIn_inr_iff k hk a p).symm
  | Sum.inl (q, i) =>
    decidable_of_iff
      ((a ∈ M.translucent q ∧ p = (Sum.inl (q, i), .letter a)) ∨
        (a ∉ M.translucent q ∧ ∃ q' : Q, q' ∈ M.step q a ∧ p = (Sum.inl (q', i), .blank)))
      (M.mem_toNIUFST_stepIn_inl_iff k hk q i a p).symm

@[instance_reducible]
private def decToNIUFSTStepOut (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k)
    [∀ q a, Decidable (a ∈ M.translucent q)]
    [∀ q a q', Decidable (q' ∈ M.step q a)]
    [∀ q r, Decidable (M.canReturn q r)] :
    ∀ s d, DecidablePred (· ∈ (M.toNIUFST k hk).stepOut s d) := fun s d p =>
  match s, d with
  | Sum.inr (), d => decidable_of_iff False (M.mem_toNIUFST_stepOut_inr_iff k hk d p).symm
  | Sum.inl (q, i), .blank =>
    decidable_of_iff (p = (Sum.inl (q, i), .blank))
      (M.mem_toNIUFST_stepOut_blank_iff k hk q i p).symm
  | Sum.inl (q, i), .letter x =>
    decidable_of_iff
      ((x ∈ M.translucent q ∧ p = (Sum.inl (q, i), .letter x)) ∨
        (x ∉ M.translucent q ∧ ∃ q' : Q, q' ∈ M.step q x ∧ p = (Sum.inl (q', i), .blank)))
      (M.mem_toNIUFST_stepOut_letter_iff k hk q i x p).symm
  | Sum.inl (q, i), .endmarker =>
    have haccDec : Decidable (M.endStep q = .accept) :=
      match h : M.endStep q with
      | .accept => isTrue rfl
      | .returnTo _ => isFalse (by intro hc; cases hc)
    decidable_of_iff
      ((∃ (q' : Q) (hi : i.val + 1 < k),
          M.canReturn q q' ∧ p = (Sum.inl (q', ⟨i.val + 1, hi⟩), .endmarker)) ∨
        (M.endStep q = .accept ∧ p = (Sum.inr (), .endmarker)))
      (by
        dsimp only
        rw [M.mem_toNIUFST_stepOut_endmarker_iff k hk q i p]
        constructor
        · rintro (⟨q', hi, hret, hp⟩ | h)
          · obtain ⟨targets, hend, hq'⟩ := M.canReturn_iff.1 hret
            exact Or.inl ⟨targets, q', hi, hend, hq', hp⟩
          · exact Or.inr h
        · rintro (⟨targets, q', hi, hend, hq', hp⟩ | h)
          · exact Or.inl ⟨q', hi, M.canReturn_iff.2 ⟨targets, hend, hq'⟩, hp⟩
          · exact Or.inr h)

@[instance_reducible]
private def decMultiStepIn {QT Δ : Type*} [Fintype Δ]
    (T : NIUFST QT α Δ) (m : ℕ)
    [∀ s a, DecidablePred (· ∈ T.stepIn s a)]
    [∀ s d, DecidablePred (· ∈ T.stepOut s d)]
    (c c' : Fin (m + 1) → QT) (a : α) : Decidable (T.MultiStepIn m c c' a) :=
  decidable_of_iff
    (∃ y : Fin (m + 1) → Δ,
      (c' 0, y 0) ∈ T.stepIn (c 0) a ∧
      ∀ j : Fin m, (c' j.succ, y j.succ) ∈ T.stepOut (c j.succ) (y j.castSucc))
    T.multiStepIn_iff.symm

@[instance_reducible]
private def decMultiStepOut {QT Δ : Type*} [Fintype Δ]
    (T : NIUFST QT α Δ) (m : ℕ)
    [∀ s d, DecidablePred (· ∈ T.stepOut s d)]
    (c c' : Fin (m + 1) → QT) (d₀ : Δ) : Decidable (T.MultiStepOut m c c' d₀) :=
  decidable_of_iff
    (∃ y : Fin (m + 1) → Δ,
      (c' 0, y 0) ∈ T.stepOut (c 0) d₀ ∧
      ∀ j : Fin m, (c' j.succ, y j.succ) ∈ T.stepOut (c j.succ) (y j.castSucc))
    T.multiStepOut_iff.symm

@[instance_reducible]
private def decExactSweepsStart (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    DecidablePred (· ∈ ((M.toNIUFST k hk).toExactSweepsNFA m).start) := fun p =>
  decidable_of_iff (p.2 = p.1 ∧ p.1 0 = (M.toNIUFST k hk).start)
    ((M.toNIUFST k hk).mem_toExactSweepsNFA_start_iff m p).symm

@[instance_reducible]
private def decExactSweepsAccept (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    [∀ q a, Decidable (a ∈ M.translucent q)]
    [∀ q a q', Decidable (q' ∈ M.step q a)]
    [∀ q r, Decidable (M.canReturn q r)] :
    DecidablePred (· ∈ ((M.toNIUFST k hk).toExactSweepsNFA m).accept) := fun p =>
  let T := M.toNIUFST k hk
  have : DecidablePred (· ∈ T.accept) := decToNIUFSTAccept M k hk
  have : ∀ s d, DecidablePred (· ∈ T.stepOut s d) := decToNIUFSTStepOut M k hk
  have : ∀ c c' d₀, Decidable (T.MultiStepOut m c c' d₀) := decMultiStepOut T m
  decidable_of_iff
    (∃ e : Fin (m + 1) → ((Q × Fin k) ⊕ Unit),
      T.MultiStepOut m p.2 e T.endmarker ∧
      (∀ j : Fin m, e j.castSucc = p.1 j.succ ∧ e j.castSucc ∉ T.accept) ∧
      e (Fin.last m) ∈ T.accept)
    (T.mem_toExactSweepsNFA_accept_iff m p).symm

@[instance_reducible]
private def decExactSweepsStep (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    [∀ q a, Decidable (a ∈ M.translucent q)]
    [∀ q a q', Decidable (q' ∈ M.step q a)]
    [∀ q r, Decidable (M.canReturn q r)] :
    ∀ p a, DecidablePred (· ∈ ((M.toNIUFST k hk).toExactSweepsNFA m).step p a) := fun p a p' =>
  let T := M.toNIUFST k hk
  have : ∀ s a, DecidablePred (· ∈ T.stepIn s a) := decToNIUFSTStepIn M k hk
  have : ∀ s d, DecidablePred (· ∈ T.stepOut s d) := decToNIUFSTStepOut M k hk
  have : ∀ c c' a, Decidable (T.MultiStepIn m c c' a) := decMultiStepIn T m
  decidable_of_iff (p'.1 = p.1 ∧ T.MultiStepIn m p.2 p'.2 a)
    (T.mem_toExactSweepsNFA_step_iff m p a p').symm

private def exactSweepsIsEmpty (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    [∀ q a, Decidable (a ∈ M.translucent q)]
    [∀ q a q', Decidable (q' ∈ M.step q a)]
    [∀ q r, Decidable (M.canReturn q r)] : Bool :=
  @nfaIsEmpty _ _ _ _ _ ((M.toNIUFST k hk).toExactSweepsNFA m)
    (decExactSweepsStart M k hk m)
    (decExactSweepsAccept M k hk m)
    (decExactSweepsStep M k hk m)

private theorem exactSweepsIsEmpty_eq_true_iff (M : TranslucentNFA Q α) (k : ℕ) (hk : 1 ≤ k)
    (m : ℕ)
    [∀ q a, Decidable (a ∈ M.translucent q)]
    [∀ q a q', Decidable (q' ∈ M.step q a)]
    [∀ q r, Decidable (M.canReturn q r)] :
    exactSweepsIsEmpty M k hk m = true ↔ ((M.toNIUFST k hk).toExactSweepsNFA m).accepts = 0 :=
  @nfaIsEmpty_eq_true_iff _ _ _ _ _ ((M.toNIUFST k hk).toExactSweepsNFA m)
    (decExactSweepsStart M k hk m)
    (decExactSweepsAccept M k hk m)
    (decExactSweepsStep M k hk m)

/-- Computable emptiness decision procedure for any finite `nrNFAwtl` (or `nrDFAwtl`) `M`:
checks emptiness of the `m`-sweep simulating NFA of `M.toNIUFST |Q|` for every `m < |Q|`. -/
def TranslucentNFA.nrIsEmpty (M : TranslucentNFA Q α)
    [∀ q a, Decidable (a ∈ M.translucent q)]
    [∀ q a q', Decidable (q' ∈ M.step q a)]
    [∀ q r, Decidable (M.canReturn q r)] : Bool :=
  let k := Fintype.card Q
  let hk : 1 ≤ k := Fintype.card_pos_iff.2 ⟨M.start⟩
  decide (∀ m : Fin k, exactSweepsIsEmpty M k hk m.val = true)

/-- **Theorem 12** (`theo:empty-dec`): The computable decision procedure `M.nrIsEmpty` returns
`true` if and only if `M.nrLanguage = 0`. -/
theorem TranslucentNFA.nrIsEmpty_eq_true_iff (M : TranslucentNFA Q α)
    [∀ q a, Decidable (a ∈ M.translucent q)]
    [∀ q a q', Decidable (q' ∈ M.step q a)]
    [∀ q r, Decidable (M.canReturn q r)] :
    M.nrIsEmpty = true ↔ M.nrLanguage = 0 := by
  rw [M.nrLanguage_eq_zero_iff_bounded]
  set k := Fintype.card Q
  have hk : 1 ≤ k := Fintype.card_pos_iff.2 ⟨M.start⟩
  set T := M.toNIUFST k hk
  rw [← M.toNIUFST_language_eq_bounded k hk]
  dsimp only [TranslucentNFA.nrIsEmpty]
  rw [decide_eq_true_iff]
  have heq : (∀ m : Fin k, (T.toExactSweepsNFA m.val).accepts = 0) ↔ T.language = 0 := by
    constructor
    · intro h
      ext w
      change w ∈ T.language ↔ False
      simp only [iff_false, NIUFST.mem_language_iff, NIUFST.acceptsInSweeps_iff]
      rintro ⟨r, q₁, out₁, q_f, out_f, hfirst, hiter, hacc⟩
      have hrk : r < k :=
        (NIUFST.makesAtMostSweeps_iff.1 (M.toNIUFST_makesAtMostSweeps k hk))
          w r q₁ q_f out₁ out_f hfirst hiter
      have hmem : w ∈ (T.toExactSweepsNFA r).accepts := by
        rw [T.toExactSweepsNFA_accepts r]
        exact NIUFST.acceptsInSweeps_iff.2 ⟨q₁, out₁, q_f, out_f, hfirst, hiter, hacc⟩
      rw [h ⟨r, hrk⟩] at hmem
      exact hmem
    · intro h0 m
      ext w
      change w ∈ (T.toExactSweepsNFA m.val).accepts ↔ False
      simp only [iff_false]
      intro hw
      rw [T.toExactSweepsNFA_accepts m.val] at hw
      have hmem : w ∈ T.language := NIUFST.mem_language_iff.2 ⟨m.val, hw⟩
      rw [h0] at hmem
      exact hmem
  rw [← heq]
  exact forall_congr' (fun m => exactSweepsIsEmpty_eq_true_iff M k hk m.val)

/-- **Theorem 12** (`theo:empty-dec`, computable `Decidable` instance): Emptiness `M.nrLanguage = 0`
is decidable for every finite `nrNFAwtl` (and in particular every finite `nrDFAwtl`). -/
def TranslucentNFA.decidableNrLanguageEmpty (M : TranslucentNFA Q α)
    [∀ q a, Decidable (a ∈ M.translucent q)]
    [∀ q a q', Decidable (q' ∈ M.step q a)]
    [∀ q r, Decidable (M.canReturn q r)] :
    Decidable (M.nrLanguage = 0) :=
  decidable_of_iff (M.nrIsEmpty = true) M.nrIsEmpty_eq_true_iff

end ComputableDecidability

/-! ### Concrete non-vacuity witnesses for Theorem 12 -/

private def emptyUnitAut : TranslucentNFA Unit Bool where
  start := ()
  translucent _ := ∅
  step _ _ := ∅
  endStep _ := .returnTo ∅

private def acceptNilUnitAut : TranslucentNFA Unit Bool where
  start := ()
  translucent _ := ∅
  step _ _ := ∅
  endStep _ := .accept

/-- Non-vacuity witness: an explicit `nrDFAwtl` with empty language on which `nrIsEmpty` evaluates
to `true`. -/
theorem witness_empty_nrDFAwtl :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : TranslucentNFA Q Bool)
      (_ : ∀ q a, Decidable (a ∈ M.translucent q))
      (_ : ∀ q a q', Decidable (q' ∈ M.step q a))
      (_ : ∀ q r, Decidable (M.canReturn q r)),
      M.IsDeterministic ∧ M.nrLanguage = 0 ∧ M.nrIsEmpty = true := by
  refine ⟨Unit, inferInstance, inferInstance, emptyUnitAut,
    (fun _ _ => inferInstanceAs (Decidable (_ ∈ (∅ : Set Bool)))),
    (fun _ _ _ => inferInstanceAs (Decidable (_ ∈ (∅ : Set Unit)))),
    (fun _ _ => inferInstanceAs (Decidable (_ ∈ (∅ : Set Unit)))),
    ?_, ?_, ?_⟩
  · rw [TranslucentNFA.isDeterministic_iff]
    exact ⟨fun _ _ => Set.subsingleton_empty, fun _ => Set.subsingleton_empty⟩
  · ext w
    change w ∈ emptyUnitAut.nrLanguage ↔ False
    simp only [iff_false, TranslucentNFA.mem_nrLanguage_iff]
    intro h
    rcases TranslucentNFA.nrStepsPlus_cases_head h with hs | ⟨_, hs, _⟩
    · rcases TranslucentNFA.nrStep_running_cases hs with
        ⟨_, _, _, _, _, hc, _, _, _⟩ | ⟨_, _, hc, _, _, _⟩ | ⟨_, _, hend⟩
      · cases hc
      · cases hc
      · simp [emptyUnitAut] at hend
    · rcases TranslucentNFA.nrStep_running_cases hs with
        ⟨_, _, _, _, _, _, _, _, hq⟩ | ⟨_, _, _, _, hend, hr⟩ | ⟨_, _, hend⟩
      · exact hq
      · simp only [emptyUnitAut, EndTransition.returnTo.injEq] at hend
        subst hend; exact hr
      · simp [emptyUnitAut] at hend
  · rw [TranslucentNFA.nrIsEmpty_eq_true_iff]
    ext w
    change w ∈ emptyUnitAut.nrLanguage ↔ False
    simp only [iff_false, TranslucentNFA.mem_nrLanguage_iff]
    intro h
    rcases TranslucentNFA.nrStepsPlus_cases_head h with hs | ⟨_, hs, _⟩
    · rcases TranslucentNFA.nrStep_running_cases hs with
        ⟨_, _, _, _, _, hc, _, _, _⟩ | ⟨_, _, hc, _, _, _⟩ | ⟨_, _, hend⟩
      · cases hc
      · cases hc
      · simp [emptyUnitAut] at hend
    · rcases TranslucentNFA.nrStep_running_cases hs with
        ⟨_, _, _, _, _, _, _, _, hq⟩ | ⟨_, _, _, _, hend, hr⟩ | ⟨_, _, hend⟩
      · exact hq
      · simp only [emptyUnitAut, EndTransition.returnTo.injEq] at hend
        subst hend; exact hr
      · simp [emptyUnitAut] at hend

/-- Non-vacuity witness: an explicit `nrDFAwtl` with nonempty language (`[] ∈ L(M)`) on which
`nrIsEmpty` evaluates to `false`. -/
theorem witness_nonempty_nrDFAwtl :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : TranslucentNFA Q Bool)
      (_ : ∀ q a, Decidable (a ∈ M.translucent q))
      (_ : ∀ q a q', Decidable (q' ∈ M.step q a))
      (_ : ∀ q r, Decidable (M.canReturn q r)),
      M.IsDeterministic ∧ M.nrLanguage ≠ 0 ∧ M.nrIsEmpty = false := by
  have hne : acceptNilUnitAut.nrLanguage ≠ 0 := by
    intro h0
    have hnil : ([] : List Bool) ∈ acceptNilUnitAut.nrLanguage := by
      rw [TranslucentNFA.mem_nrLanguage_iff]
      exact Relation.TransGen.single
        (NRStep.acceptEnd (M := acceptNilUnitAut) [] () [] (fun _ h => by cases h) rfl)
    rw [h0] at hnil
    exact hnil
  have htr : ∀ q a, Decidable (a ∈ acceptNilUnitAut.translucent q) :=
    fun _ _ => inferInstanceAs (Decidable (_ ∈ (∅ : Set Bool)))
  have hst : ∀ q a q', Decidable (q' ∈ acceptNilUnitAut.step q a) :=
    fun _ _ _ => inferInstanceAs (Decidable (_ ∈ (∅ : Set Unit)))
  have hret : ∀ q r, Decidable (acceptNilUnitAut.canReturn q r) :=
    fun _ _ => inferInstanceAs (Decidable False)
  refine ⟨Unit, inferInstance, inferInstance, acceptNilUnitAut, htr, hst, hret, ?_, hne, ?_⟩
  · rw [TranslucentNFA.isDeterministic_iff]
    exact ⟨fun _ _ => Set.subsingleton_empty, fun _ => trivial⟩
  · cases h : acceptNilUnitAut.nrIsEmpty with
    | false => rfl
    | true => exact absurd ((TranslucentNFA.nrIsEmpty_eq_true_iff acceptNilUnitAut).1 h) hne

end

end Papers.arxiv_2606_26683
