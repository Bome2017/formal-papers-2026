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

public import Cslib.Computability.Languages.OmegaLanguage
public import Mathlib.Computability.RegularExpressions
public import Papers.arxiv_2607_08181.Words

import Cslib.Computability.Automata.Acceptors.OmegaAcceptor
import Cslib.Computability.Automata.NA.Basic
import Cslib.Computability.Languages.OmegaRegularLanguage
import Cslib.Computability.Languages.RegularLanguage
import Cslib.Foundations.Data.OmegaSequence.Flatten
import Cslib.Foundations.Data.OmegaSequence.Init
import Cslib.Foundations.Semantics.LTS.OmegaExecution
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Papers.arxiv_2607_08181.MuCalculus
import Papers.arxiv_2607_08181.ParityGames

/-!
# Normal Form for ω-Regular Expressions on Almost-Periodic Words (Remark `rem:nf`)

Formalizes Remark `rem:nf` (`main.tex:608-611`) of Lehr and Bruse,
*Finite Convergence of the Modal μ-Calculus on Almost-Periodic Words* (`arXiv:2607.08181`).

As stated literally in `main.tex:608-611`, Remark `rem:nf` asserts that any ω-regular expression
`⋃_{i=0}^{n-1} r_i s_i^ω` can be rewritten into a single expression `r Σ^ω` agreeing with it on
*all* almost-periodic words simultaneously. This uniform form is false (`remark_nf_literal_false`),
since `false^ω` is almost periodic while every `r Σ^ω` containing `false^ω` also accepts an
ultimately periodic (hence almost-periodic) word `false^k true^ω`. Fixing an almost-periodic word
`w`, however, yields a finite-word regular expression `e` such that `e Σ^ω` agrees with the
ω-regular expression on `w` and all its suffixes (`remark_nf_per_word`), proved by translating a
finite Büchi automaton for the ω-regular expression into `L_μ` and applying finite convergence.

## Main definitions

* `omegaRegexLang`: the ω-language `⨆ i : Fin n, (r i).matches' * (s i).matches'^ω`.
* `prefixOmegaLang`: the prefix-defined ω-language `e.matches' * ⊤`.

## Main results

* `remark_nf_literal_false`: refutation of the uniform literal reading of Remark `rem:nf`
  (`main.tex:608-611`) on `α = Bool`.
* `remark_nf_per_word`: repaired per-word normal form for any almost-periodic word `w` over a
  finite alphabet.
-/

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Cslib.LTS Filter
open scoped Computability

universe u

section Helpers

variable {α : Type u}

/-! ### Finite Paths Inside a Subset of States -/

private inductive PathIn {K : ℕ} (B : NA.Buchi (Fin K) α) (w : ωSequence α)
    (S : Set (Fin K)) : ℕ → Fin K → ℕ → Fin K → Prop
  | nil (i : ℕ) (q : Fin K) : PathIn B w S i q 0 q
  | cons {i : ℕ} {q q' r : Fin K} {m : ℕ} :
      q ∈ S → B.Tr q (w i) q' → PathIn B w S (i + 1) q' m r → PathIn B w S i q (m + 1) r

private lemma PathIn.mono {K : ℕ} {B : NA.Buchi (Fin K) α} {w : ωSequence α}
    {S₁ S₂ : Set (Fin K)} (hS : S₁ ⊆ S₂) {i m : ℕ} {q r : Fin K}
    (hp : PathIn B w S₁ i q m r) : PathIn B w S₂ i q m r := by
  induction hp with
  | nil i q => exact .nil i q
  | cons hq htr _ ih => exact .cons (hS hq) htr ih

private lemma PathIn.trans {K : ℕ} {B : NA.Buchi (Fin K) α} {w : ωSequence α}
    {S : Set (Fin K)} {i m₁ m₂ : ℕ} {q r s : Fin K}
    (hp₁ : PathIn B w S i q m₁ r) (hp₂ : PathIn B w S (i + m₁) r m₂ s) :
    PathIn B w S i q (m₁ + m₂) s := by
  induction hp₁ with
  | nil i q => simpa using hp₂
  | @cons i q q' r m hq htr _ ih =>
    have hidx : i + 1 + m = i + (m + 1) := by omega
    have hp₂' : PathIn B w S (i + 1 + m) r m₂ s := hidx ▸ hp₂
    simpa [Nat.succ_add] using PathIn.cons hq htr (ih hp₂')

private lemma PathIn.toMTr {K : ℕ} {B : NA.Buchi (Fin K) α} {w : ωSequence α}
    {S : Set (Fin K)} {i m : ℕ} {q r : Fin K}
    (hp : PathIn B w S i q m r) : B.MTr q (w.extract i (i + m)) r := by
  induction hp with
  | nil i q =>
    rw [Nat.add_zero, ωSequence.extract_eq_nil_iff.mpr le_rfl]
    exact MTr.refl
  | @cons i q q' r m _ htr _ ih =>
    have hex : w.extract i (i + (m + 1)) = w i :: w.extract (i + 1) (i + 1 + m) := by
      have h1 : w.extract i (i + 1) = [w i] := by
        apply List.ext_getElem (by simp)
        intro j hj _
        have hj0 : j = 0 := by simpa using hj
        subst hj0
        simp [ωSequence.get_extract]
      have h2 := ωSequence.append_extract_extract (xs := w) (k := i) (m := i + 1)
        (n := i + 1 + m) (by omega) (by omega)
      rw [h1] at h2
      have hidx : i + (m + 1) = i + 1 + m := by omega
      simpa [hidx] using h2.symm
    rw [hex]
    exact MTr.stepL htr ih

private lemma PathIn.of_omegaExecution {K : ℕ} {B : NA.Buchi (Fin K) α} {w : ωSequence α}
    {i : ℕ} {ss : ωSequence (Fin K)} (hex : B.OmegaExecution ss (w.drop i)) :
    ∀ m : ℕ, PathIn B w Set.univ i (ss 0) m (ss m) := by
  intro m
  induction m generalizing i ss with
  | zero => exact .nil i (ss 0)
  | succ m ih =>
    have htr0 : B.Tr (ss 0) (w i) (ss 1) := by
      simpa [ωSequence.get_drop] using hex 0
    have hex' : B.OmegaExecution (ss.drop 1) (w.drop (i + 1)) := by
      intro k
      have hk := hex (k + 1)
      have h1 : (ss.drop 1) k = ss (k + 1) := by
        simp [ωSequence.get_drop, Nat.add_comm]
      have h2 : (ss.drop 1) (k + 1) = ss (k + 1 + 1) := by
        simp [ωSequence.get_drop, Nat.add_comm]
      have h3 : (w.drop (i + 1)) k = (w.drop i) (k + 1) := by
        simp only [ωSequence.get_drop]
        exact congrArg w (by omega)
      rw [h1, h2, h3]
      exact hk
    have htail := ih hex'
    have h0 : (ss.drop 1) 0 = ss 1 := by simp [ωSequence.get_drop]
    have hm : (ss.drop 1) m = ss (m + 1) := by simp [ωSequence.get_drop, Nat.add_comm]
    rw [h0, hm] at htail
    exact .cons trivial htr0 htail

private lemma PathIn.split_first {K : ℕ} {B : NA.Buchi (Fin K) α} {w : ωSequence α}
    {r : Fin K} {S' : Set (Fin K)} {i m : ℕ} {q s : Fin K}
    (hp : PathIn B w (insert r S') i q m s) :
    (PathIn B w S' i q m s ∧ s ≠ r) ∨
      ∃ m₁ m₂, m₁ + m₂ = m ∧ PathIn B w S' i q m₁ r ∧
        PathIn B w (insert r S') (i + m₁) r m₂ s := by
  induction hp with
  | nil i q =>
    by_cases hqr : q = r
    · subst hqr
      exact Or.inr ⟨0, 0, rfl, .nil i q, by simpa using PathIn.nil i q⟩
    · exact Or.inl ⟨.nil i q, hqr⟩
  | @cons i q q' s m hq htr hp ih =>
    by_cases hqr : q = r
    · subst hqr
      exact Or.inr ⟨0, m + 1, by omega, .nil i q, by simpa using PathIn.cons hq htr hp⟩
    · have hq' : q ∈ S' := by
        rcases hq with rfl | hmem
        · exact False.elim (hqr rfl)
        · exact hmem
      rcases ih with ⟨hp', hsne⟩ | ⟨m₁, m₂, hm, hp₁, hp₂⟩
      · exact Or.inl ⟨.cons hq' htr hp', hsne⟩
      · refine Or.inr ⟨m₁ + 1, m₂, by omega, .cons hq' htr hp₁, ?_⟩
        have hidx : i + 1 + m₁ = i + (m₁ + 1) := by omega
        exact hidx ▸ hp₂

/-! ### Semantics of Reachability and Büchi Acceptance -/

private def ReachSet {K : ℕ} (B : NA.Buchi (Fin K) α) (w : ωSequence α)
    (S : Set (Fin K)) (T : Fin K → Set ℕ) (q : Fin K) : Set ℕ :=
  {i : ℕ | ∃ m p, PathIn B w S i q m p ∧ i + m ∈ T p}

private def BuchiSet {K : ℕ} (B : NA.Buchi (Fin K) α) (w : ωSequence α)
    (A : Set (Fin K)) (U : Fin K → Set ℕ) (q : Fin K) : Set ℕ :=
  {i : ℕ |
    (∃ ss : ωSequence (Fin K), ss 0 = q ∧ B.OmegaExecution ss (w.drop i) ∧
      ∃ᶠ m in atTop, ss m ∈ A) ∨
    (∃ m p, PathIn B w Set.univ i q m p ∧ i + m ∈ U p)}

private lemma reachSet_empty {K : ℕ} (B : NA.Buchi (Fin K) α) (w : ωSequence α)
    (T : Fin K → Set ℕ) (q : Fin K) :
    ReachSet B w ∅ T q = T q := by
  ext i
  constructor
  · rintro ⟨m, p, hp, hi⟩
    cases hp with
    | nil => simpa using hi
    | cons hq => exact False.elim hq
  · intro hi
    exact ⟨0, q, .nil i q, by simpa using hi⟩

private lemma buchiSet_empty {K : ℕ} (B : NA.Buchi (Fin K) α) (w : ωSequence α)
    (U : Fin K → Set ℕ) (q : Fin K) :
    BuchiSet B w ∅ U q = ReachSet B w Set.univ U q := by
  ext i
  simp [BuchiSet, ReachSet]

private lemma reachSet_insert_eq {K : ℕ} (B : NA.Buchi (Fin K) α) (w : ωSequence α)
    (r : Fin K) (S' : Set (Fin K)) (T : Fin K → Set ℕ) (q : Fin K) :
    ReachSet B w S' (Function.update T r (ReachSet B w (insert r S') T r)) q =
      ReachSet B w (insert r S') T q := by
  ext i
  constructor
  · rintro ⟨m, p, hp, hi⟩
    by_cases hpr : p = r
    · subst hpr
      simp only [Function.update_self] at hi
      obtain ⟨m₂, p₂, hp₂, hi₂⟩ := hi
      refine ⟨m + m₂, p₂, (hp.mono (Set.subset_insert p S')).trans hp₂, ?_⟩
      simpa [Nat.add_assoc] using hi₂
    · simp only [Function.update_of_ne hpr] at hi
      exact ⟨m, p, hp.mono (Set.subset_insert r S'), hi⟩
  · rintro ⟨m, p, hp, hi⟩
    rcases hp.split_first with ⟨hp', hpne⟩ | ⟨m₁, m₂, hm, hp₁, hp₂⟩
    · exact ⟨m, p, hp', by simpa [Function.update_of_ne hpne] using hi⟩
    · refine ⟨m₁, r, hp₁, ?_⟩
      simp only [Function.update_self]
      refine ⟨m₂, p, hp₂, ?_⟩
      have hidx : i + m₁ + m₂ = i + m := by omega
      exact hidx ▸ hi

private lemma reachSet_insert_lfp {K : ℕ} (B : NA.Buchi (Fin K) α) (w : ωSequence α)
    (r : Fin K) (S' : Set (Fin K)) (T : Fin K → Set ℕ) :
    sInf {X : Set ℕ |
      T r ∪ {i : ℕ | ∃ q', B.Tr r (w i) q' ∧
        i + 1 ∈ ReachSet B w S' (Function.update T r X) q'} ⊆ X} =
      ReachSet B w (insert r S') T r := by
  apply Set.Subset.antisymm
  · apply sInf_le
    intro i hi
    rcases hi with hiT | ⟨q', htr, m, p, hp, him⟩
    · exact ⟨0, r, .nil i r, by simpa using hiT⟩
    · by_cases hpr : p = r
      · subst hpr
        simp only [Function.update_self] at him
        obtain ⟨m₂, p₂, hp₂, him₂⟩ := him
        have hp1 : PathIn B w (insert p S') i p (m + 1) p :=
          .cons (Set.mem_insert p S') htr (hp.mono (Set.subset_insert p S'))
        have hidx : i + (m + 1) = i + 1 + m := by omega
        refine ⟨m + 1 + m₂, p₂, hp1.trans (hidx ▸ hp₂), ?_⟩
        have hidx2 : i + (m + 1 + m₂) = i + 1 + m + m₂ := by omega
        exact hidx2 ▸ him₂
      · simp only [Function.update_of_ne hpr] at him
        refine ⟨m + 1, p, .cons (Set.mem_insert r S') htr (hp.mono (Set.subset_insert r S')), ?_⟩
        have hidx : i + (m + 1) = i + 1 + m := by omega
        exact hidx ▸ him
  · apply le_sInf
    intro X hX j hj
    obtain ⟨m, p, hp, hjm⟩ := hj
    induction m using Nat.strong_induction_on generalizing j p with
    | ind m ih =>
      cases hp with
      | nil =>
        exact hX (Or.inl (by simpa using hjm))
      | @cons _ _ q' _ m' _ htr hp' =>
        apply hX
        refine Or.inr ⟨q', htr, ?_⟩
        rcases hp'.split_first with ⟨hp'', hpne⟩ | ⟨m₁, m₂, hm, hp₁, hp₂⟩
        · refine ⟨m', p, hp'', ?_⟩
          simp only [Function.update_of_ne hpne]
          have hidx : j + 1 + m' = j + (m' + 1) := by omega
          exact hidx ▸ hjm
        · refine ⟨m₁, r, hp₁, ?_⟩
          simp only [Function.update_self]
          have hm₂_lt : m₂ < m' + 1 := by omega
          have hjm₂ : j + 1 + m₁ + m₂ ∈ T p := by
            have hidx : j + 1 + m₁ + m₂ = j + (m' + 1) := by omega
            exact hidx ▸ hjm
          exact ih m₂ hm₂_lt p hp₂ hjm₂

private lemma buchiSet_insert_eq {K : ℕ} (B : NA.Buchi (Fin K) α) (w : ωSequence α)
    (r : Fin K) (A' : Set (Fin K)) (U : Fin K → Set ℕ) (q : Fin K) :
    BuchiSet B w A' (Function.update U r (BuchiSet B w (insert r A') U r)) q =
      BuchiSet B w (insert r A') U q := by
  ext i
  constructor
  · rintro (⟨ss, hss0, hex, hinf⟩ | ⟨m, p, hp, him⟩)
    · exact Or.inl ⟨ss, hss0, hex, hinf.mono fun k hk ↦ Set.subset_insert r A' hk⟩
    · by_cases hpr : p = r
      · subst hpr
        simp only [Function.update_self] at him
        rcases him with ⟨ss, hss0, hex, hinf⟩ | ⟨m₂, p₂, hp₂, him₂⟩
        · obtain ⟨ss', hex', hss'0, _, hdrop⟩ :=
            OmegaExecution.append hp.toMTr hex hss0
          have hlen : (w.extract i (i + m)).length = m := by simp
          have hcat : w.extract i (i + m) ++ω w.drop (i + m) = w.drop i := by
            ext k
            by_cases hk : k < m
            · rw [ωSequence.get_append_left k _ _ (by omega), ωSequence.get_extract (by omega),
                ωSequence.get_drop]
            · rw [ωSequence.get_append_right' (by omega), hlen, ωSequence.get_drop,
                ωSequence.get_drop]
              have hidx : i + m + (k - m) = i + k := by omega
              rw [hidx]
          rw [hcat] at hex'
          refine Or.inl ⟨ss', hss'0, hex', ?_⟩
          rw [Filter.frequently_atTop] at hinf ⊢
          intro N
          obtain ⟨k, hkN, hkin⟩ := hinf N
          refine ⟨m + k, by omega, ?_⟩
          have hget : ss' (m + k) = ss k := by
            have := congrArg (fun s : ωSequence (Fin K) ↦ s k) hdrop
            simpa [hlen, ωSequence.get_drop] using this
          rwa [hget]
        · refine Or.inr ⟨m + m₂, p₂, hp.trans hp₂, ?_⟩
          simpa [Nat.add_assoc] using him₂
      · simp only [Function.update_of_ne hpr] at him
        exact Or.inr ⟨m, p, hp, him⟩
  · rintro (⟨ss, hss0, hex, hinf⟩ | ⟨m, p, hp, him⟩)
    · by_cases hhit : ∃ m : ℕ, ss m = r
      · obtain ⟨m, hm⟩ := hhit
        refine Or.inr ⟨m, r, hss0 ▸ hm ▸ PathIn.of_omegaExecution hex m, ?_⟩
        simp only [Function.update_self]
        refine Or.inl ⟨ss.drop m, by simpa [ωSequence.get_drop] using hm, ?_, ?_⟩
        · intro k
          have hk := hex (m + k)
          have h1 : (ss.drop m) k = ss (m + k) := by simp [ωSequence.get_drop]
          have h2 : (ss.drop m) (k + 1) = ss (m + k + 1) := by
            simp [ωSequence.get_drop, Nat.add_assoc]
          have h3 : (w.drop (i + m)) k = (w.drop i) (m + k) := by
            simp [ωSequence.get_drop, Nat.add_assoc]
          rw [h1, h2, h3]
          exact hk
        · rw [Filter.frequently_atTop] at hinf ⊢
          intro N
          obtain ⟨k, hk, hkin⟩ := hinf (m + N)
          refine ⟨k - m, by omega, ?_⟩
          have hidx : m + (k - m) = k := by omega
          simpa [ωSequence.get_drop, hidx] using hkin
      · push Not at hhit
        refine Or.inl ⟨ss, hss0, hex, hinf.mono fun k hk ↦ ?_⟩
        rcases hk with hkr | hkA'
        · exact False.elim (hhit k hkr)
        · exact hkA'
    · by_cases hpr : p = r
      · subst hpr
        refine Or.inr ⟨m, p, hp, ?_⟩
        simp only [Function.update_self]
        exact Or.inr ⟨0, p, .nil (i + m) p, by simpa using him⟩
      · exact Or.inr ⟨m, p, hp, by simpa [Function.update_of_ne hpr] using him⟩

private lemma buchiSet_insert_gfp [Inhabited α] {K : ℕ} (B : NA.Buchi (Fin K) α) (w : ωSequence α)
    (r : Fin K) (A' : Set (Fin K)) (U : Fin K → Set ℕ) :
    sSup {X : Set ℕ |
      X ⊆ U r ∪ {i : ℕ | ∃ q', B.Tr r (w i) q' ∧
        i + 1 ∈ BuchiSet B w A' (Function.update U r X) q'}} =
      BuchiSet B w (insert r A') U r := by
  let G : Set ℕ → Set ℕ := fun X ↦
    U r ∪ {i : ℕ | ∃ q', B.Tr r (w i) q' ∧ i + 1 ∈ BuchiSet B w A' (Function.update U r X) q'}
  have hG_mono : Monotone G := by
    intro X₁ X₂ hX i hi
    rcases hi with hiU | ⟨q', htr, hmem⟩
    · exact Or.inl hiU
    · refine Or.inr ⟨q', htr, ?_⟩
      rcases hmem with hinf | ⟨m, p, hp, him⟩
      · exact Or.inl hinf
      · refine Or.inr ⟨m, p, hp, ?_⟩
        by_cases hpr : p = r
        · subst hpr; simpa using hX (by simpa using him)
        · simpa [Function.update_of_ne hpr] using him
  apply Set.Subset.antisymm
  · let Y := sSup {X : Set ℕ | X ⊆ G X}
    have hY_post : Y ⊆ G Y := by
      intro i hi
      dsimp only [Y] at hi
      rw [Set.sSup_eq_sUnion] at hi
      obtain ⟨X, hX, hiX⟩ := Set.mem_sUnion.mp hi
      exact hG_mono (le_sSup hX) (hX hiX)
    intro i₀ hi₀
    by_contra hnot
    have hstep : ∀ j, j ∈ Y ∧ j ∉ BuchiSet B w (insert r A') U r →
        ∃ j', j < j' ∧ B.MTr r (w.extract j j') r ∧
          j' ∈ Y ∧ j' ∉ BuchiSet B w (insert r A') U r := by
      intro j ⟨hjY, hjnot⟩
      rcases hY_post hjY with hjU | ⟨q', htr, hmem⟩
      · exact False.elim (hjnot (Or.inr ⟨0, r, .nil j r, by simpa using hjU⟩))
      · rcases hmem with ⟨ss, hss0, hex, hinf⟩ | ⟨m, p, hp, him⟩
        · have hex' : B.OmegaExecution (r ::ω ss) (w.drop j) := by
            have hcons : w j ::ω w.drop (j + 1) = w.drop j := by
              ext k
              cases k with
              | zero => simp [ωSequence.get_drop]
              | succ k =>
                change (w.drop (j + 1)) k = (w.drop j) (k + 1)
                simp only [ωSequence.get_drop]
                exact congrArg w (by omega)
            rw [← hcons]
            exact OmegaExecution.cons htr hex hss0
          refine False.elim (hjnot (Or.inl ⟨r ::ω ss, rfl, hex', ?_⟩))
          rw [Filter.frequently_atTop] at hinf ⊢
          intro N
          obtain ⟨k, hk, hkin⟩ := hinf N
          exact ⟨k + 1, by omega, Or.inr hkin⟩
        · by_cases hpr : p = r
          · subst hpr
            simp only [Function.update_self] at him
            have hp_full : PathIn B w Set.univ j p (m + 1) p := .cons trivial htr hp
            have hj'_not : j + 1 + m ∉ BuchiSet B w (insert p A') U p := by
              intro hmem'
              have h1 : j + 1 + m ∈
                  Function.update U p (BuchiSet B w (insert p A') U p) p := by
                simpa using hmem'
              have h2 : j ∈ BuchiSet B w A'
                  (Function.update U p (BuchiSet B w (insert p A') U p)) p := by
                refine Or.inr ⟨m + 1, p, hp_full, ?_⟩
                have hidx : j + (m + 1) = j + 1 + m := by omega
                exact hidx ▸ h1
              rw [buchiSet_insert_eq] at h2
              exact hjnot h2
            refine ⟨j + 1 + m, by omega, ?_, him, hj'_not⟩
            have hidx : j + (m + 1) = j + 1 + m := by omega
            exact hidx ▸ hp_full.toMTr
          · simp only [Function.update_of_ne hpr] at him
            have hidx : j + (m + 1) = j + 1 + m := by omega
            exact False.elim (hjnot (Or.inr ⟨m + 1, p, .cons trivial htr hp, hidx ▸ him⟩))
    let S_bad := {j : ℕ | j ∈ Y ∧ j ∉ BuchiSet B w (insert r A') U r}
    have hstep_sub : ∀ x : S_bad, ∃ y : S_bad, x.1 < y.1 ∧ B.MTr r (w.extract x.1 y.1) r := by
      intro x
      obtain ⟨j', hlt, hmtr, hjY, hjnot⟩ := hstep x.1 x.2
      exact ⟨⟨j', hjY, hjnot⟩, hlt, hmtr⟩
    let nextBad : S_bad → S_bad := fun x ↦ Classical.choose (hstep_sub x)
    have hnextBad : ∀ x : S_bad, x.1 < (nextBad x).1 ∧ B.MTr r (w.extract x.1 (nextBad x).1) r :=
      fun x ↦ Classical.choose_spec (hstep_sub x)
    let seq : ℕ → S_bad := fun n ↦ Nat.rec ⟨i₀, hi₀, hnot⟩ (fun _ cur ↦ nextBad cur) n
    have hseq_lt : ∀ n, (seq n).1 < (seq (n + 1)).1 := fun n ↦ (hnextBad (seq n)).1
    have hseq_mtr : ∀ n, B.MTr r (w.extract (seq n).1 (seq (n + 1)).1) r :=
      fun n ↦ (hnextBad (seq n)).2
    have hseq_strict : StrictMono (fun n ↦ (seq n).1) := strictMono_nat_of_lt_succ hseq_lt
    let f : ℕ → ℕ := fun n ↦ (seq n).1 - i₀
    have hf_ge : ∀ n, i₀ ≤ (seq n).1 := fun n ↦ hseq_strict.monotone (Nat.zero_le n)
    have hf_strict : StrictMono f := by
      apply strictMono_nat_of_lt_succ
      intro n
      have h1 := hseq_lt n
      have h2 := hf_ge n
      dsimp only [f]
      omega
    have hf0 : f 0 = 0 := by simp [f, seq]
    let μls : ωSequence (List α) := (w.drop i₀).toSegs f
    have hμls_eq : ∀ n, μls n = w.extract (seq n).1 (seq (n + 1)).1 := by
      intro n
      have h1 := hf_ge n
      have h2 := hf_ge (n + 1)
      simp only [μls, ωSequence.toSegs_def, ωSequence.extract_drop, f]
      have ha : i₀ + ((seq n).1 - i₀) = (seq n).1 := by omega
      have hb : i₀ + ((seq (n + 1)).1 - i₀) = (seq (n + 1)).1 := by omega
      rw [ha, hb]
    have hμls_pos : ∀ n, 0 < (μls n).length := by
      intro n
      rw [hμls_eq n, ωSequence.length_extract]
      have := hseq_lt n
      omega
    have hμls_mtr : ∀ n, B.MTr ((ωSequence.const r) n) (μls n) ((ωSequence.const r) (n + 1)) := by
      intro n
      rw [hμls_eq n]
      exact hseq_mtr n
    obtain ⟨ss, hex, hss_pts⟩ := OmegaExecution.flatten_mTr hμls_mtr hμls_pos
    have hflat : μls.flatten = w.drop i₀ := ωSequence.strictMono_flatten hf_strict hf0 (w.drop i₀)
    have hcum : μls.cumLen = f := ωSequence.segment_toSegs_cumLen hf_strict hf0 (w.drop i₀)
    rw [hflat] at hex
    have hss0 : ss 0 = r := by
      have := hss_pts 0
      simpa [hcum, hf0] using this
    have hinf : ∃ᶠ m in atTop, ss m ∈ insert r A' := by
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨f N, hf_strict.id_le N, ?_⟩
      have := hss_pts N
      rw [hcum] at this
      rw [this]
      exact Set.mem_insert r A'
    exact hnot (Or.inl ⟨ss, hss0, hex, hinf⟩)
  · apply le_sSup
    intro i hi
    rcases hi with ⟨ss, hss0, hex, hinf⟩ | ⟨m, p, hp, him⟩
    · refine Or.inr ⟨ss 1, ?_, ?_⟩
      · simpa [hss0, ωSequence.get_drop] using hex 0
      · by_cases hhit : ∃ m : ℕ, 0 < m ∧ ss m = r
        · obtain ⟨m, hmpos, hmr⟩ := hhit
          have hhex1 : B.OmegaExecution (ss.drop 1) (w.drop (i + 1)) := by
            intro k
            have hk := hex (k + 1)
            have h1 : (ss.drop 1) k = ss (k + 1) := by simp [ωSequence.get_drop, Nat.add_comm]
            have h2 : (ss.drop 1) (k + 1) = ss (k + 1 + 1) := by
              simp [ωSequence.get_drop, Nat.add_comm]
            have h3 : (w.drop (i + 1)) k = (w.drop i) (k + 1) := by
              simp only [ωSequence.get_drop]
              exact congrArg w (by omega)
            rw [h1, h2, h3]
            exact hk
          have hp := PathIn.of_omegaExecution hhex1 (m - 1)
          have h0 : (ss.drop 1) 0 = ss 1 := by simp [ωSequence.get_drop]
          have hm' : (ss.drop 1) (m - 1) = r := by
            have hidx : 1 + (m - 1) = m := by omega
            simpa [ωSequence.get_drop, hidx] using hmr
          rw [h0, hm'] at hp
          refine Or.inr ⟨m - 1, r, hp, ?_⟩
          simp only [Function.update_self]
          have hidx : i + 1 + (m - 1) = i + m := by omega
          rw [hidx]
          refine Or.inl ⟨ss.drop m, by simpa [ωSequence.get_drop] using hmr, ?_, ?_⟩
          · intro k
            have hk := hex (m + k)
            have h1 : (ss.drop m) k = ss (m + k) := by simp [ωSequence.get_drop]
            have h2 : (ss.drop m) (k + 1) = ss (m + k + 1) := by
              simp [ωSequence.get_drop, Nat.add_assoc]
            have h3 : (w.drop (i + m)) k = (w.drop i) (m + k) := by
              simp [ωSequence.get_drop, Nat.add_assoc]
            rw [h1, h2, h3]
            exact hk
          · rw [Filter.frequently_atTop] at hinf ⊢
            intro N
            obtain ⟨k, hk, hkin⟩ := hinf (m + N)
            refine ⟨k - m, by omega, ?_⟩
            have hidx2 : m + (k - m) = k := by omega
            simpa [ωSequence.get_drop, hidx2] using hkin
        · push Not at hhit
          refine Or.inl ⟨ss.drop 1, by simp [ωSequence.get_drop], ?_, ?_⟩
          · intro k
            have hk := hex (k + 1)
            have h1 : (ss.drop 1) k = ss (k + 1) := by simp [ωSequence.get_drop, Nat.add_comm]
            have h2 : (ss.drop 1) (k + 1) = ss (k + 1 + 1) := by
              simp [ωSequence.get_drop, Nat.add_comm]
            have h3 : (w.drop (i + 1)) k = (w.drop i) (k + 1) := by
              simp only [ωSequence.get_drop]
              exact congrArg w (by omega)
            rw [h1, h2, h3]
            exact hk
          · rw [Filter.frequently_atTop] at hinf ⊢
            intro N
            obtain ⟨k, hk, hkin⟩ := hinf (N + 1)
            refine ⟨k - 1, by omega, ?_⟩
            have hidx : 1 + (k - 1) = k := by omega
            have hne : ss k ≠ r := hhit k (by omega)
            rcases hkin with hkr | hkA'
            · exact False.elim (hne hkr)
            · simpa [ωSequence.get_drop, hidx] using hkA'
    · cases hp with
      | nil => exact Or.inl (by simpa using him)
      | @cons _ _ q' _ m' _ htr hp' =>
        refine Or.inr ⟨q', htr, Or.inr ⟨m', p, hp', ?_⟩⟩
        have hidx : i + 1 + m' = i + (m' + 1) := by omega
        rw [hidx]
        by_cases hpr : p = r
        · subst hpr
          simp only [Function.update_self]
          exact Or.inr ⟨0, p, .nil (i + (m' + 1)) p, by simpa using him⟩
        · simpa [Function.update_of_ne hpr] using him

/-! ### Translation of Finite Büchi Automata into `L_μ` -/

private noncomputable def finDisj {ι : Type*} [Fintype ι] (f : ι → Formula α ℕ) : Formula α ℕ :=
  (Finset.univ : Finset ι).toList.foldr (fun x acc ↦ .or (f x) acc) .bot

private lemma finDisj_isNegFree {ι : Type*} [Fintype ι] {f : ι → Formula α ℕ}
    (hf : ∀ x, (f x).IsNegFree) : (finDisj f).IsNegFree := by
  unfold finDisj
  induction (Finset.univ : Finset ι).toList with
  | nil => exact Formula.isNegFree_bot
  | cons x xs ih => exact Formula.isNegFree_or_iff.mpr ⟨hf x, ih⟩

private lemma finDisj_freeVars_subset {ι : Type*} [Fintype ι] {f : ι → Formula α ℕ} {V : Set ℕ}
    (hf : ∀ x, (f x).freeVars ⊆ V) : (finDisj f).freeVars ⊆ V := by
  unfold finDisj
  induction (Finset.univ : Finset ι).toList with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons, Formula.freeVars_or]
    exact Set.union_subset (hf x) ih

private lemma mem_sem_finDisj {ι : Type*} [Fintype ι] (w : ωSequence α) (env : ℕ → Set ℕ)
    (f : ι → Formula α ℕ) (i : ℕ) :
    i ∈ Formula.sem w env (finDisj f) ↔ ∃ x : ι, i ∈ Formula.sem w env (f x) := by
  unfold finDisj
  have hlist : ∀ l : List ι,
      i ∈ Formula.sem w env (l.foldr (fun x acc ↦ .or (f x) acc) .bot) ↔
        ∃ x ∈ l, i ∈ Formula.sem w env (f x) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, Formula.sem_or, Set.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hx | ⟨y, hy, hfy⟩)
        · exact ⟨x, Or.inl rfl, hx⟩
        · exact ⟨y, Or.inr hy, hfy⟩
      · rintro ⟨y, rfl | hy, hfy⟩
        · exact Or.inl hfy
        · exact Or.inr ⟨y, hy, hfy⟩
  rw [hlist]
  simp

private noncomputable def stepForm [Fintype α] {K : ℕ} (B : NA.Buchi (Fin K) α)
    (f : Fin K → Formula α ℕ) (q : Fin K) : Formula α ℕ :=
  finDisj (ι := α × Fin K) fun p ↦
    if @decide (B.Tr q p.1 p.2) (Classical.propDecidable _) then
      .and (.atom p.1) (.next (f p.2))
    else .bot

private lemma stepForm_isNegFree [Fintype α] {K : ℕ} (B : NA.Buchi (Fin K) α)
    {f : Fin K → Formula α ℕ} (hf : ∀ q, (f q).IsNegFree) (q : Fin K) :
    (stepForm B f q).IsNegFree := by
  unfold stepForm
  apply finDisj_isNegFree
  intro p
  by_cases h : B.Tr q p.1 p.2
  · simp [h, Formula.isNegFree_and_iff, Formula.isNegFree_atom, Formula.isNegFree_next_iff, hf p.2]
  · simp [h]

private lemma stepForm_freeVars_subset [Fintype α] {K : ℕ} (B : NA.Buchi (Fin K) α)
    {f : Fin K → Formula α ℕ} {V : Set ℕ} (hf : ∀ q, (f q).freeVars ⊆ V) (q : Fin K) :
    (stepForm B f q).freeVars ⊆ V := by
  unfold stepForm
  apply finDisj_freeVars_subset
  intro p
  by_cases h : B.Tr q p.1 p.2
  · simp only [h, decide_true, ↓reduceIte, Formula.freeVars_and, Formula.freeVars_atom,
      Formula.freeVars_next, Set.empty_union]
    exact hf p.2
  · simp [h]

private lemma mem_sem_stepForm [Fintype α] {K : ℕ} (B : NA.Buchi (Fin K) α) (w : ωSequence α)
    (env : ℕ → Set ℕ) (f : Fin K → Formula α ℕ) (q : Fin K) (i : ℕ) :
    i ∈ Formula.sem w env (stepForm B f q) ↔
      ∃ q', B.Tr q (w i) q' ∧ i + 1 ∈ Formula.sem w env (f q') := by
  unfold stepForm
  rw [mem_sem_finDisj]
  constructor
  · rintro ⟨⟨a, q'⟩, h⟩
    by_cases htr : B.Tr q a q'
    · simp only [htr, decide_true, ↓reduceIte, Formula.sem_and, Formula.sem_atom,
        Formula.sem_next, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
      exact ⟨q', h.1 ▸ htr, h.2⟩
    · simp [htr] at h
  · rintro ⟨q', htr, hf⟩
    refine ⟨(w i, q'), ?_⟩
    simp [htr, hf]

private noncomputable def reachForm [Fintype α] {K : ℕ} (B : NA.Buchi (Fin K) α) :
    List (Fin K) → (Fin K → Formula α ℕ) → Fin K → Formula α ℕ
  | [], t, q => t q
  | r :: rs, t, q =>
    let X : ℕ := K + r.val
    let recR : Formula α ℕ :=
      .fp .mu X (.or (t r) (stepForm B (reachForm B rs (Function.update t r (.var X))) r))
    reachForm B rs (Function.update t r recR) q

private lemma reachForm_isNegFree [Fintype α] {K : ℕ} (B : NA.Buchi (Fin K) α)
    (ls : List (Fin K)) :
    ∀ (t : Fin K → Formula α ℕ), (∀ q, (t q).IsNegFree) →
      ∀ q, (reachForm B ls t q).IsNegFree := by
  induction ls with
  | nil => intro t ht q; exact ht q
  | cons r rs ih =>
    intro t ht q
    dsimp only [reachForm]
    apply ih
    intro p
    by_cases hpr : p = r
    · subst hpr
      simp only [Function.update_self]
      rw [Formula.isNegFree_fp_iff, Formula.isNegFree_or_iff]
      refine ⟨ht p, stepForm_isNegFree B (ih _ fun x ↦ ?_) p⟩
      by_cases hxp : x = p
      · subst hxp; simp
      · simpa [Function.update_of_ne hxp] using ht x
    · simpa [Function.update_of_ne hpr] using ht p

private lemma reachForm_freeVars_subset [Fintype α] {K : ℕ} (B : NA.Buchi (Fin K) α)
    (ls : List (Fin K)) :
    ∀ (t : Fin K → Formula α ℕ) (V : Set ℕ), (∀ q, (t q).freeVars ⊆ V) →
      ∀ q, (reachForm B ls t q).freeVars ⊆ V := by
  induction ls with
  | nil => intro t V ht q; exact ht q
  | cons r rs ih =>
    intro t V ht q
    dsimp only [reachForm]
    apply ih _ V
    intro p
    by_cases hpr : p = r
    · subst hpr
      simp only [Function.update_self, Formula.freeVars_fp, Formula.freeVars_or]
      intro Z ⟨hZ, hZne⟩
      rcases hZ with hZ | hZ
      · exact ht p hZ
      · have hsub := stepForm_freeVars_subset B (V := insert (K + p.val) V)
          (ih _ (insert (K + p.val) V) fun x ↦ by
            by_cases hxp : x = p
            · subst hxp; simp
            · simp only [Function.update_of_ne hxp]
              exact (ht x).trans (Set.subset_insert _ _)) p hZ
        rcases hsub with rfl | hZV
        · exact False.elim (hZne rfl)
        · exact hZV
    · simpa [Function.update_of_ne hpr] using ht p

private lemma reachForm_sem [Fintype α] {K : ℕ} (B : NA.Buchi (Fin K) α) (w : ωSequence α)
    (ls : List (Fin K)) (hnd : ls.Nodup) :
    ∀ (env : ℕ → Set ℕ) (t : Fin K → Formula α ℕ),
      (∀ q x, x ∈ ls → K + x.val ∉ (t q).freeVars) →
      ∀ q, Formula.sem w env (reachForm B ls t q) =
        ReachSet B w {x | x ∈ ls} (fun p ↦ Formula.sem w env (t p)) q := by
  induction ls with
  | nil =>
    intro env t _ q
    dsimp only [reachForm]
    have hempty : ({x : Fin K | x ∈ ([] : List (Fin K))}) = ∅ := by ext x; simp
    rw [hempty, reachSet_empty]
  | cons r rs ih =>
    intro env t hfresh q
    obtain ⟨hr_not, hnd_rs⟩ := List.nodup_cons.mp hnd
    have hset_eq : ({x : Fin K | x ∈ r :: rs}) = insert r {x : Fin K | x ∈ rs} := by
      ext x; simp
    dsimp only [reachForm]
    let X : ℕ := K + r.val
    let recR : Formula α ℕ :=
      .fp .mu X (.or (t r) (stepForm B (reachForm B rs (Function.update t r (.var X))) r))
    have hfresh_recR : ∀ x, x ∈ rs → K + x.val ∉ recR.freeVars := by
      intro x hx hmem
      have hsub := reachForm_freeVars_subset B rs (Function.update t r (.var X))
        (V := insert X (⋃ p, (t p).freeVars)) (fun p ↦ by
          by_cases hpr : p = r
          · subst hpr; simp
          · simp only [Function.update_of_ne hpr]
            exact (Set.subset_iUnion (fun p ↦ (t p).freeVars) p).trans (Set.subset_insert _ _))
      rw [Formula.freeVars_fp, Formula.freeVars_or] at hmem
      rcases hmem.1 with h1 | h2
      · exact hfresh r x (List.mem_cons_of_mem r hx) h1
      · have h3 := stepForm_freeVars_subset B hsub r h2
        rcases h3 with heq | h3
        · exact hmem.2 heq
        · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp h3
          exact hfresh p x (List.mem_cons_of_mem r hx) hp
    have hih_outer := ih hnd_rs env (Function.update t r recR) (fun p x hx ↦ by
      by_cases hpr : p = r
      · subst hpr; simpa using hfresh_recR x hx
      · simpa [Function.update_of_ne hpr] using hfresh p x (List.mem_cons_of_mem r hx)) q
    rw [hih_outer]
    have hrecR_sem : Formula.sem w env recR =
        ReachSet B w (insert r {x | x ∈ rs}) (fun p ↦ Formula.sem w env (t p)) r := by
      rw [show recR = .fp .mu X
        (.or (t r) (stepForm B (reachForm B rs (Function.update t r (.var X))) r)) from rfl]
      rw [Formula.sem_fp_mu]
      have hbody : ∀ S : Set ℕ,
          Formula.sem w (updateEnv env X S)
            (.or (t r) (stepForm B (reachForm B rs (Function.update t r (.var X))) r)) =
            Formula.sem w env (t r) ∪
              {i : ℕ | ∃ q', B.Tr r (w i) q' ∧
                i + 1 ∈ ReachSet B w {x | x ∈ rs}
                  (Function.update (fun p ↦ Formula.sem w env (t p)) r S) q'} := by
        intro S
        have htr_eq : Formula.sem w (updateEnv env X S) (t r) = Formula.sem w env (t r) := by
          apply Formula.sem_congr_env
          intro Z hZ
          have hZX : Z ≠ X := by
            rintro rfl
            exact hfresh r r (List.mem_cons_self ..) hZ
          exact updateEnv_of_ne env S hZX
        have hih_inner : ∀ q',
            Formula.sem w (updateEnv env X S) (reachForm B rs (Function.update t r (.var X)) q') =
              ReachSet B w {x | x ∈ rs}
                (Function.update (fun p ↦ Formula.sem w env (t p)) r S) q' := by
          intro q'
          rw [ih hnd_rs (updateEnv env X S) (Function.update t r (.var X)) (fun p x hx ↦ by
            by_cases hpr : p = r
            · subst hpr
              simp only [Function.update_self, Formula.freeVars_var, Set.mem_singleton_iff]
              intro heq
              have hxr : x = p := Fin.ext (by omega)
              exact hr_not (hxr ▸ hx)
            · simpa [Function.update_of_ne hpr] using hfresh p x (List.mem_cons_of_mem r hx))]
          congr 1
          funext p
          by_cases hpr : p = r
          · subst hpr; simp
          · simp only [Function.update_of_ne hpr]
            apply Formula.sem_congr_env
            intro Z hZ
            have hZX : Z ≠ X := by
              rintro rfl
              exact hfresh p r (List.mem_cons_self ..) hZ
            exact updateEnv_of_ne env S hZX
        ext i
        simp only [Formula.sem_or, Set.mem_union, htr_eq, mem_sem_stepForm, hih_inner,
          Set.mem_ofPred_eq]
      simp_rw [hbody]
      exact reachSet_insert_lfp B w r {x | x ∈ rs} (fun p ↦ Formula.sem w env (t p))
    have hupd : (fun p ↦ Formula.sem w env (Function.update t r recR p)) =
        Function.update (fun p ↦ Formula.sem w env (t p)) r
          (ReachSet B w (insert r {x | x ∈ rs}) (fun p ↦ Formula.sem w env (t p)) r) := by
      funext p
      by_cases hpr : p = r
      · subst hpr; simp [hrecR_sem]
      · simp [Function.update_of_ne hpr]
    rw [hupd, hset_eq, reachSet_insert_eq]

private noncomputable def buchiForm [Fintype α] {K : ℕ} (B : NA.Buchi (Fin K) α) :
    List (Fin K) → (Fin K → Formula α ℕ) → Fin K → Formula α ℕ
  | [], u, q => reachForm B (List.finRange K) u q
  | r :: rs, u, q =>
    let X : ℕ := r.val
    let recR : Formula α ℕ :=
      .fp .nu X (.or (u r) (stepForm B (buchiForm B rs (Function.update u r (.var X))) r))
    buchiForm B rs (Function.update u r recR) q

private lemma buchiForm_isNegFree [Fintype α] {K : ℕ} (B : NA.Buchi (Fin K) α)
    (ls : List (Fin K)) :
    ∀ (u : Fin K → Formula α ℕ), (∀ q, (u q).IsNegFree) →
      ∀ q, (buchiForm B ls u q).IsNegFree := by
  induction ls with
  | nil => intro u hu q; exact reachForm_isNegFree B (List.finRange K) u hu q
  | cons r rs ih =>
    intro u hu q
    dsimp only [buchiForm]
    apply ih
    intro p
    by_cases hpr : p = r
    · subst hpr
      simp only [Function.update_self]
      rw [Formula.isNegFree_fp_iff, Formula.isNegFree_or_iff]
      refine ⟨hu p, stepForm_isNegFree B (ih _ fun x ↦ ?_) p⟩
      by_cases hxp : x = p
      · subst hxp; simp
      · simpa [Function.update_of_ne hxp] using hu x
    · simpa [Function.update_of_ne hpr] using hu p

private lemma buchiForm_freeVars_subset [Fintype α] {K : ℕ} (B : NA.Buchi (Fin K) α)
    (ls : List (Fin K)) :
    ∀ (u : Fin K → Formula α ℕ) (V : Set ℕ), (∀ q, (u q).freeVars ⊆ V) →
      ∀ q, (buchiForm B ls u q).freeVars ⊆ V := by
  induction ls with
  | nil => intro u V hu q; exact reachForm_freeVars_subset B (List.finRange K) u V hu q
  | cons r rs ih =>
    intro u V hu q
    dsimp only [buchiForm]
    apply ih _ V
    intro p
    by_cases hpr : p = r
    · subst hpr
      simp only [Function.update_self, Formula.freeVars_fp, Formula.freeVars_or]
      intro Z ⟨hZ, hZne⟩
      rcases hZ with hZ | hZ
      · exact hu p hZ
      · have hsub := stepForm_freeVars_subset B (V := insert p.val V)
          (ih _ (insert p.val V) fun x ↦ by
            by_cases hxp : x = p
            · subst hxp; simp
            · simp only [Function.update_of_ne hxp]
              exact (hu x).trans (Set.subset_insert _ _)) p hZ
        rcases hsub with rfl | hZV
        · exact False.elim (hZne rfl)
        · exact hZV
    · simpa [Function.update_of_ne hpr] using hu p

private lemma buchiForm_sem [Fintype α] [Inhabited α] {K : ℕ} (B : NA.Buchi (Fin K) α)
    (w : ωSequence α) (ls : List (Fin K)) (hnd : ls.Nodup) :
    ∀ (env : ℕ → Set ℕ) (u : Fin K → Formula α ℕ),
      (∀ q Z, Z ∈ (u q).freeVars → Z < K) →
      (∀ q x, x ∈ ls → x.val ∉ (u q).freeVars) →
      ∀ q, Formula.sem w env (buchiForm B ls u q) =
        BuchiSet B w {x | x ∈ ls} (fun p ↦ Formula.sem w env (u p)) q := by
  induction ls with
  | nil =>
    intro env u hlt _ q
    dsimp only [buchiForm]
    have hfresh : ∀ p (x : Fin K), x ∈ List.finRange K → K + x.val ∉ (u p).freeVars := by
      intro p x _ hmem
      have := hlt p (K + x.val) hmem
      omega
    rw [reachForm_sem B w (List.finRange K) (List.nodup_finRange K) env u hfresh q]
    have huniv : ({x : Fin K | x ∈ List.finRange K}) = Set.univ := by ext x; simp
    have hempty : ({x : Fin K | x ∈ ([] : List (Fin K))}) = ∅ := by ext x; simp
    rw [huniv, hempty, buchiSet_empty]
  | cons r rs ih =>
    intro env u hlt hfresh q
    obtain ⟨hr_not, hnd_rs⟩ := List.nodup_cons.mp hnd
    have hset_eq : ({x : Fin K | x ∈ r :: rs}) = insert r {x : Fin K | x ∈ rs} := by
      ext x; simp
    dsimp only [buchiForm]
    let X : ℕ := r.val
    let recR : Formula α ℕ :=
      .fp .nu X (.or (u r) (stepForm B (buchiForm B rs (Function.update u r (.var X))) r))
    have hrecR_sub : recR.freeVars ⊆ ⋃ p, (u p).freeVars := by
      rw [Formula.freeVars_fp, Formula.freeVars_or]
      intro Z ⟨hZ, hZne⟩
      rcases hZ with h1 | h2
      · exact Set.mem_iUnion.mpr ⟨r, h1⟩
      · have hsub := stepForm_freeVars_subset B (V := insert X (⋃ p, (u p).freeVars))
          (buchiForm_freeVars_subset B rs _ _ fun p ↦ by
            by_cases hpr : p = r
            · subst hpr; simp
            · simp only [Function.update_of_ne hpr]
              exact (Set.subset_iUnion (fun p ↦ (u p).freeVars) p).trans (Set.subset_insert _ _))
          r h2
        rcases hsub with rfl | h3
        · exact False.elim (hZne rfl)
        · exact h3
    have hih_outer := ih hnd_rs env (Function.update u r recR)
      (fun p Z hZ ↦ by
        by_cases hpr : p = r
        · subst hpr
          simp only [Function.update_self] at hZ
          obtain ⟨p', hp'⟩ := Set.mem_iUnion.mp (hrecR_sub hZ)
          exact hlt p' Z hp'
        · simp only [Function.update_of_ne hpr] at hZ
          exact hlt p Z hZ)
      (fun p x hx hmem ↦ by
        by_cases hpr : p = r
        · subst hpr
          simp only [Function.update_self] at hmem
          obtain ⟨p', hp'⟩ := Set.mem_iUnion.mp (hrecR_sub hmem)
          exact hfresh p' x (List.mem_cons_of_mem p hx) hp'
        · simp only [Function.update_of_ne hpr] at hmem
          exact hfresh p x (List.mem_cons_of_mem r hx) hmem) q
    rw [hih_outer]
    have hrecR_sem : Formula.sem w env recR =
        BuchiSet B w (insert r {x | x ∈ rs}) (fun p ↦ Formula.sem w env (u p)) r := by
      rw [show recR = .fp .nu X
        (.or (u r) (stepForm B (buchiForm B rs (Function.update u r (.var X))) r)) from rfl]
      rw [Formula.sem_fp_nu]
      have hbody : ∀ S : Set ℕ,
          Formula.sem w (updateEnv env X S)
            (.or (u r) (stepForm B (buchiForm B rs (Function.update u r (.var X))) r)) =
            Formula.sem w env (u r) ∪
              {i : ℕ | ∃ q', B.Tr r (w i) q' ∧
                i + 1 ∈ BuchiSet B w {x | x ∈ rs}
                  (Function.update (fun p ↦ Formula.sem w env (u p)) r S) q'} := by
        intro S
        have hur_eq : Formula.sem w (updateEnv env X S) (u r) = Formula.sem w env (u r) := by
          apply Formula.sem_congr_env
          intro Z hZ
          have hZX : Z ≠ X := by
            rintro rfl
            exact hfresh r r (List.mem_cons_self ..) hZ
          exact updateEnv_of_ne env S hZX
        have hih_inner : ∀ q',
            Formula.sem w (updateEnv env X S) (buchiForm B rs (Function.update u r (.var X)) q') =
              BuchiSet B w {x | x ∈ rs}
                (Function.update (fun p ↦ Formula.sem w env (u p)) r S) q' := by
          intro q'
          rw [ih hnd_rs (updateEnv env X S) (Function.update u r (.var X))
            (fun p Z hZ ↦ by
              by_cases hpr : p = r
              · subst hpr
                simp only [Function.update_self, Formula.freeVars_var, Set.mem_singleton_iff] at hZ
                subst hZ
                exact p.isLt
              · simp only [Function.update_of_ne hpr] at hZ
                exact hlt p Z hZ)
            (fun p x hx hmem ↦ by
              by_cases hpr : p = r
              · subst hpr
                simp only [Function.update_self, Formula.freeVars_var,
                  Set.mem_singleton_iff] at hmem
                have hxr : x = p := Fin.ext hmem
                exact hr_not (hxr ▸ hx)
              · simp only [Function.update_of_ne hpr] at hmem
                exact hfresh p x (List.mem_cons_of_mem r hx) hmem)]
          congr 1
          funext p
          by_cases hpr : p = r
          · subst hpr; simp
          · simp only [Function.update_of_ne hpr]
            apply Formula.sem_congr_env
            intro Z hZ
            have hZX : Z ≠ X := by
              rintro rfl
              exact hfresh p r (List.mem_cons_self ..) hZ
            exact updateEnv_of_ne env S hZX
        ext i
        simp only [Formula.sem_or, Set.mem_union, hur_eq, mem_sem_stepForm, hih_inner,
          Set.mem_ofPred_eq]
      simp_rw [hbody]
      exact buchiSet_insert_gfp B w r {x | x ∈ rs} (fun p ↦ Formula.sem w env (u p))
    have hupd : (fun p ↦ Formula.sem w env (Function.update u r recR p)) =
        Function.update (fun p ↦ Formula.sem w env (u p)) r
          (BuchiSet B w (insert r {x | x ∈ rs}) (fun p ↦ Formula.sem w env (u p)) r) := by
      funext p
      by_cases hpr : p = r
      · subst hpr; simp [hrecR_sem]
      · simp [Function.update_of_ne hpr]
    rw [hupd, hset_eq, buchiSet_insert_eq]

private lemma exists_formula_of_buchi [Finite α] [Inhabited α] {K : ℕ} (B : NA.Buchi (Fin K) α) :
    ∃ φ : Formula α ℕ, φ.WellFormed ∧ φ.IsClosed ∧
      ∀ (w : ωSequence α) (k : ℕ),
        k ∈ Formula.semClosed w φ ↔ w.drop k ∈ ωAcceptor.language B := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let accList : List (Fin K) := (Finset.univ.filter fun q ↦ q ∈ B.accept).toList
  have hacc_nd : accList.Nodup := Finset.nodup_toList _
  have hacc_set : ({x : Fin K | x ∈ accList}) = B.accept := by
    ext x
    simp [accList]
  let φ : Formula α ℕ :=
    finDisj (ι := Fin K) fun q ↦
      if q ∈ B.start then buchiForm B accList (fun _ ↦ .bot) q else .bot
  refine ⟨φ, ?_, ?_, ?_⟩
  · apply Formula.wellFormed_of_isNegFree
    apply finDisj_isNegFree
    intro q
    by_cases hq : q ∈ B.start
    · simp only [hq, ↓reduceIte]
      exact buchiForm_isNegFree B accList _ (fun _ ↦ Formula.isNegFree_bot) q
    · simp [hq]
  · rw [Formula.isClosed_iff]
    refine Set.Subset.antisymm ?_ (Set.empty_subset _)
    apply finDisj_freeVars_subset
    intro q
    by_cases hq : q ∈ B.start
    · simp only [hq, ↓reduceIte]
      exact buchiForm_freeVars_subset B accList _ ∅ (fun _ ↦ by simp) q
    · simp [hq]
  · intro w k
    rw [Formula.semClosed_eq, mem_sem_finDisj]
    constructor
    · rintro ⟨q, hq⟩
      by_cases hst : q ∈ B.start
      · simp only [hst, ↓reduceIte] at hq
        rw [buchiForm_sem B w accList hacc_nd _ _ (by simp) (by simp) q, hacc_set] at hq
        rcases hq with ⟨ss, hss0, hex, hinf⟩ | ⟨_, _, _, hbot⟩
        · rw [ωAcceptor.mem_language]
          exact ⟨ss, ⟨hss0 ▸ hst, hex⟩, hinf⟩
        · simp at hbot
      · simp [hst] at hq
    · intro hacc
      rw [ωAcceptor.mem_language] at hacc
      obtain ⟨ss, ⟨hstart, hex⟩, hinf⟩ := hacc
      refine ⟨ss 0, ?_⟩
      simp only [hstart, ↓reduceIte]
      rw [buchiForm_sem B w accList hacc_nd _ _ (by simp) (by simp) (ss 0), hacc_set]
      exact Or.inl ⟨ss, rfl, hex, hinf⟩

/-! ### Modal Depth Evaluation and Finite-Window Regular Expressions -/

private def modalDepth : Formula α ℕ → ℕ
  | .bot | .top | .atom _ | .var _ => 0
  | .or φ ψ | .and φ ψ => max (modalDepth φ) (modalDepth ψ)
  | .neg φ | .fp _ _ φ => modalDepth φ
  | .next φ => modalDepth φ + 1

private def evalModal [DecidableEq α] : Formula α ℕ → List α → Bool
  | .bot, _ => false
  | .top, _ => true
  | .atom a, u => match u with | b :: _ => decide (b = a) | [] => false
  | .or φ ψ, u => evalModal φ u || evalModal ψ u
  | .and φ ψ, u => evalModal φ u && evalModal ψ u
  | .neg φ, u => !evalModal φ u
  | .next φ, u => evalModal φ u.tail
  | .var _, _ => false
  | .fp _ _ _, _ => false

private lemma evalModal_extract_iff [DecidableEq α] (w : ωSequence α) :
    ∀ {ψ : Formula α ℕ}, ψ.IsFixpointFree → ψ.IsClosed →
      ∀ (k m : ℕ), modalDepth ψ < m →
        (evalModal ψ (w.extract k (k + m)) = true ↔ k ∈ Formula.semClosed w ψ) := by
  intro ψ
  induction ψ with
  | bot => intro _ _ k m _; simp [evalModal, Formula.semClosed_eq]
  | top => intro _ _ k m _; simp [evalModal, Formula.semClosed_eq]
  | atom a =>
    intro _ _ k m hm
    cases m with
    | zero => simp [modalDepth] at hm
    | succ m' =>
      have hex : w.extract k (k + (m' + 1)) = w k :: w.extract (k + 1) (k + 1 + m') := by
        have h1 : w.extract k (k + 1) = [w k] := by
          apply List.ext_getElem (by simp)
          intro j hj _
          have hj0 : j = 0 := by simpa using hj
          subst hj0
          simp [ωSequence.get_extract]
        have h2 := ωSequence.append_extract_extract (xs := w) (k := k) (m := k + 1)
          (n := k + 1 + m') (by omega) (by omega)
        rw [h1] at h2
        have hidx : k + (m' + 1) = k + 1 + m' := by omega
        simpa [hidx] using h2.symm
      simp [evalModal, hex, Formula.semClosed_eq]
  | or φ ψ ih₁ ih₂ =>
    intro hff hcl k m hm
    obtain ⟨hff1, hff2⟩ := Formula.isFixpointFree_or_iff.mp hff
    rw [Formula.isClosed_iff, Formula.freeVars_or, Set.union_empty_iff] at hcl
    simp only [modalDepth, max_lt_iff] at hm
    simp only [evalModal, Bool.or_eq_true, Formula.semClosed_eq, Formula.sem_or, Set.mem_union]
    rw [← Formula.semClosed_eq, ← Formula.semClosed_eq,
      ih₁ hff1 (Formula.isClosed_iff.mpr hcl.1) k m hm.1,
      ih₂ hff2 (Formula.isClosed_iff.mpr hcl.2) k m hm.2]
  | and φ ψ ih₁ ih₂ =>
    intro hff hcl k m hm
    obtain ⟨hff1, hff2⟩ := Formula.isFixpointFree_and_iff.mp hff
    rw [Formula.isClosed_iff, Formula.freeVars_and, Set.union_empty_iff] at hcl
    simp only [modalDepth, max_lt_iff] at hm
    simp only [evalModal, Bool.and_eq_true, Formula.semClosed_eq, Formula.sem_and,
      Set.mem_inter_iff]
    rw [← Formula.semClosed_eq, ← Formula.semClosed_eq,
      ih₁ hff1 (Formula.isClosed_iff.mpr hcl.1) k m hm.1,
      ih₂ hff2 (Formula.isClosed_iff.mpr hcl.2) k m hm.2]
  | neg φ ih =>
    intro hff hcl k m hm
    have hff' := (Formula.isFixpointFree_neg_iff φ).mp hff
    rw [Formula.isClosed_iff, Formula.freeVars_neg] at hcl
    simp only [modalDepth] at hm
    simp only [evalModal, Bool.not_eq_true', Bool.eq_false_iff, Formula.semClosed_eq,
      Formula.sem_neg, Set.mem_compl_iff]
    rw [← Formula.semClosed_eq]
    exact not_congr (ih hff' (Formula.isClosed_iff.mpr hcl) k m hm)
  | next φ ih =>
    intro hff hcl k m hm
    have hff' := (Formula.isFixpointFree_next_iff φ).mp hff
    rw [Formula.isClosed_iff, Formula.freeVars_next] at hcl
    simp only [modalDepth] at hm
    cases m with
    | zero => omega
    | succ m' =>
      have htail : (w.extract k (k + (m' + 1))).tail = w.extract (k + 1) (k + 1 + m') := by
        have h1 : w.extract k (k + 1) = [w k] := by
          apply List.ext_getElem (by simp)
          intro j hj _
          have hj0 : j = 0 := by simpa using hj
          subst hj0
          simp [ωSequence.get_extract]
        have h2 := ωSequence.append_extract_extract (xs := w) (k := k) (m := k + 1)
          (n := k + 1 + m') (by omega) (by omega)
        rw [h1] at h2
        have hidx : k + (m' + 1) = k + 1 + m' := by omega
        rw [hidx, ← h2]
        rfl
      simp only [evalModal, htail, Formula.semClosed_eq, Formula.sem_next, Set.mem_ofPred_eq]
      rw [← Formula.semClosed_eq, ih hff' (Formula.isClosed_iff.mpr hcl) (k + 1) m' (by omega)]
  | var X =>
    intro _ hcl _ _ _
    rw [Formula.isClosed_iff, Formula.freeVars_var] at hcl
    exact False.elim (Set.singleton_ne_empty X hcl)
  | fp σ X φ =>
    intro hff _ _ _ _
    exact False.elim (Formula.not_isFixpointFree_fp σ X φ hff)

private def wordRegex : List α → RegularExpression α
  | [] => 1
  | a :: u => RegularExpression.char a * wordRegex u

private lemma wordRegex_matches' (u : List α) : (wordRegex u).matches' = {u} := by
  induction u with
  | nil =>
    rw [wordRegex, RegularExpression.matches'_epsilon, Language.one_def]
    rfl
  | cons a u ih =>
    rw [wordRegex, RegularExpression.matches'_mul, RegularExpression.matches'_char, ih]
    ext x
    simp [Language.mem_mul, eq_comm]

private def listUnionRegex : List (List α) → RegularExpression α
  | [] => 0
  | u :: us => wordRegex u + listUnionRegex us

private lemma mem_listUnionRegex_matches' (us : List (List α)) (x : List α) :
    x ∈ (listUnionRegex us).matches' ↔ x ∈ us := by
  induction us with
  | nil => simp [listUnionRegex, RegularExpression.matches'_zero]
  | cons u us ih =>
    rw [listUnionRegex, RegularExpression.matches'_add, wordRegex_matches']
    change x = u ∨ x ∈ (listUnionRegex us).matches' ↔ x ∈ u :: us
    rw [List.mem_cons, ih]

end Helpers

public section

variable {α : Type u}

/-- The ω-language `⋃_{i=0}^{n-1} r_i s_i^ω` denoted by an ω-regular expression
(`rem:nf`, `main.tex:608-611`). -/
def omegaRegexLang [Inhabited α] {n : ℕ} (r s : Fin n → RegularExpression α) :
    Cslib.ωLanguage α :=
  ⨆ i : Fin n, (r i).matches' * (s i).matches'^ω

theorem mem_omegaRegexLang_iff [Inhabited α] {n : ℕ} {r s : Fin n → RegularExpression α}
    {w : ωSequence α} :
    w ∈ omegaRegexLang r s ↔ ∃ i : Fin n, w ∈ (r i).matches' * (s i).matches'^ω := by
  simp [omegaRegexLang, Cslib.ωLanguage.mem_iSup]

/-- The prefix-defined ω-language `r Σ^ω` (`rem:nf`, `main.tex:610`). -/
def prefixOmegaLang (r : RegularExpression α) : Cslib.ωLanguage α :=
  r.matches' * (⊤ : Cslib.ωLanguage α)

theorem mem_prefixOmegaLang_iff {r : RegularExpression α} {w : ωSequence α} :
    w ∈ prefixOmegaLang r ↔ ∃ k : ℕ, w.take k ∈ r.matches' := by
  simp [prefixOmegaLang, Cslib.ωLanguage.hmul_seq_prop, Cslib.ωLanguage.mem_def,
    Cslib.ωLanguage.top_def]

/-- **Refutation of the literal uniform Remark `rem:nf`** (`main.tex:608-611`): there is an
ω-regular expression `⋃_{i < n} r_i s_i^ω` (namely `ε · false^ω` over `Bool`) for which *no*
single finite-word regular expression `e` satisfies `w ∈ ⋃ r_i s_i^ω ↔ w ∈ e Σ^ω` for all
almost-periodic words `w`. -/
theorem remark_nf_literal_false :
    ∃ (n : ℕ) (r s : Fin n → RegularExpression Bool),
      ∀ e : RegularExpression Bool,
        ∃ w : ωSequence Bool, IsAlmostPeriodic w ∧
          ¬ (w ∈ omegaRegexLang r s ↔ w ∈ prefixOmegaLang e) := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ RegularExpression.char false, fun e ↦ ?_⟩
  by_cases hconst : ωSequence.const false ∈ prefixOmegaLang e
  · rw [mem_prefixOmegaLang_iff] at hconst
    obtain ⟨k, hk⟩ := hconst
    let w : ωSequence Bool := List.replicate k false ++ω ωSequence.const true
    have hup : IsUltimatelyPeriodic w := by
      rw [isUltimatelyPeriodic_iff_shift]
      refine ⟨1, Nat.zero_lt_one, k, fun i hi ↦ ?_⟩
      have hlen : (List.replicate k false).length = k := List.length_replicate
      rw [ωSequence.get_append_right' (by omega), ωSequence.get_append_right' (by omega)]
      rfl
    refine ⟨w, isAlmostPeriodic_of_isUltimatelyPeriodic hup, fun hiff ↦ ?_⟩
    have hw_pref : w ∈ prefixOmegaLang e := by
      rw [mem_prefixOmegaLang_iff]
      refine ⟨k, ?_⟩
      have htake_w : w.take k = List.replicate k false := by
        simpa [w] using ωSequence.take_append_of_le_length k (List.replicate k false)
          (ωSequence.const true) (by simp)
      have htake_c : (ωSequence.const false).take k = List.replicate k false := by
        rw [← ωSequence.extract_eq_take]
        apply List.ext_getElem (by simp)
        intro j hj _
        rw [ωSequence.get_extract (by simp at hj; omega)]
        simp
      rw [htake_w, ← htake_c]
      exact hk
    have hw_om : w ∈ omegaRegexLang (n := 1) (fun _ ↦ 1) (fun _ ↦ RegularExpression.char false) :=
      hiff.mpr hw_pref
    rw [mem_omegaRegexLang_iff] at hw_om
    obtain ⟨_, hw_om⟩ := hw_om
    rw [RegularExpression.matches'_epsilon, Cslib.ωLanguage.one_hmul,
      RegularExpression.matches'_char, Cslib.ωLanguage.omegaPow_seq_prop,
      Cslib.ωLanguage.mem_def] at hw_om
    obtain ⟨f, hstrict, _, hex⟩ := hw_om
    have hfk_ge : k ≤ f k := hstrict.id_le k
    have hfk_lt : f k < f (k + 1) := hstrict (Nat.lt_succ_self k)
    have hseg : w.extract (f k) (f (k + 1)) = [false] := hex k
    have hw_fk_false : w (f k) = false := by
      have h0 : 0 < (w.extract (f k) (f (k + 1))).length := by rw [hseg]; simp
      have hg := ωSequence.get_extract (xs := w) (m := f k) (n := f (k + 1)) (k := 0) (by omega)
      have hget : (w.extract (f k) (f (k + 1)))[0]'h0 = false := by simp [hseg]
      simpa using hg.symm.trans hget
    have hw_fk_true : w (f k) = true := by
      have hlen : (List.replicate k false).length = k := List.length_replicate
      dsimp only [w]
      rw [ωSequence.get_append_right' (by omega)]
      rfl
    exact Bool.false_ne_true (hw_fk_false.symm.trans hw_fk_true)
  · have hup : IsUltimatelyPeriodic (ωSequence.const false) := by
      rw [isUltimatelyPeriodic_iff_shift]
      exact ⟨1, Nat.zero_lt_one, 0, fun _ _ ↦ rfl⟩
    refine ⟨ωSequence.const false, isAlmostPeriodic_of_isUltimatelyPeriodic hup, fun hiff ↦ ?_⟩
    apply hconst
    apply hiff.mp
    rw [mem_omegaRegexLang_iff]
    refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
    rw [RegularExpression.matches'_epsilon, Cslib.ωLanguage.one_hmul,
      RegularExpression.matches'_char, Cslib.ωLanguage.omegaPow_seq_prop,
      Cslib.ωLanguage.mem_def]
    refine ⟨id, strictMono_id, rfl, fun m ↦ ?_⟩
    change (ωSequence.const false).extract m (m + 1) = [false]
    apply List.ext_getElem (by simp)
    intro j hj _
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp [ωSequence.get_extract]

/-- **Repaired Per-Word Normal Form (Remark `rem:nf`)** (`main.tex:608-611`): for any fixed
almost-periodic word `w` over a finite alphabet and any ω-regular expression
`⋃_{i=0}^{n-1} r_i s_i^ω`, there exists a finite-word regular expression `e` such that `e Σ^ω`
agrees with `⋃_{i=0}^{n-1} r_i s_i^ω` on `w` and all of its suffixes `w.drop k`. -/
theorem remark_nf_per_word [Finite α] [Inhabited α] {w : ωSequence α} (hw : IsAlmostPeriodic w)
    {n : ℕ} (r s : Fin n → RegularExpression α) :
    ∃ e : RegularExpression α, ∀ k : ℕ,
      w.drop k ∈ omegaRegexLang r s ↔ w.drop k ∈ prefixOmegaLang e := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hreg : (omegaRegexLang r s).IsRegular := by
    have hcomp : ∀ i : Fin n, ((r i).matches' * (s i).matches'^ω).IsRegular := fun i ↦
      Cslib.ωLanguage.IsRegular.hmul (Cslib.Language.IsRegular.regex (r i))
        (Cslib.ωLanguage.IsRegular.omegaPow (Cslib.Language.IsRegular.regex (s i)))
    have heq : omegaRegexLang r s = ⨆ (i : Fin n) (_ : i ∈ (Set.univ : Set (Fin n))),
        (r i).matches' * (s i).matches'^ω := by
      simp [omegaRegexLang]
    rw [heq]
    exact Cslib.ωLanguage.IsRegular.iSup (fun i _ ↦ hcomp i)
  obtain ⟨State, hfinS, B₀, hB₀⟩ := hreg
  have _ : Finite State := hfinS
  let eFin : State ≃ Fin (Nat.card State) := Finite.equivFin State
  let B : NA.Buchi (Fin (Nat.card State)) α := B₀.reindex eFin
  have hB : ωAcceptor.language B = omegaRegexLang r s := by
    rw [NA.Buchi.reindex_language_eq, hB₀]
  obtain ⟨φ, hwf, hcl, hφ⟩ := exists_formula_of_buchi B
  obtain ⟨N, hN⟩ := (hasFiniteConvergence_iff.mp (hasFiniteConvergence_of_isAlmostPeriodic hw))
    φ hwf hcl
  have hconv : Formula.semClosed w (φ.unfold N) = Formula.semClosed w φ :=
    (equivToUnfolding_iff.mp hN) N le_rfl
  let ψ : Formula α ℕ := φ.unfold N
  have hψ_ff : ψ.IsFixpointFree := Formula.isFixpointFree_unfold N φ
  have hψ_cl : ψ.IsClosed := by
    rw [Formula.isClosed_iff]
    refine Set.Subset.antisymm ?_ (Set.empty_subset _)
    rw [← Formula.isClosed_iff.mp hcl]
    exact Formula.freeVars_unfold_subset N φ
  let D : ℕ := modalDepth ψ + 1
  let goodWords : List (List α) :=
    ((Finset.univ : Finset (Fin D → α)).filter fun v ↦ evalModal ψ (List.ofFn v) = true).toList.map
      List.ofFn
  refine ⟨listUnionRegex goodWords, fun k ↦ ?_⟩
  rw [← hB, ← hφ w k, ← hconv, mem_prefixOmegaLang_iff]
  have hex_eq : w.extract k (k + D) = (w.drop k).take D := by
    rw [← ωSequence.extract_eq_take, ωSequence.extract_drop, Nat.add_zero]
  constructor
  · intro hk
    have heval : evalModal ψ (w.extract k (k + D)) = true :=
      (evalModal_extract_iff w hψ_ff hψ_cl k D (Nat.lt_succ_self _)).mpr hk
    refine ⟨D, ?_⟩
    rw [mem_listUnionRegex_matches']
    let v : Fin D → α := fun j ↦ w (k + j.val)
    have hofFn : List.ofFn v = w.extract k (k + D) := by
      apply List.ext_getElem (by simp [D])
      intro j hj _
      rw [List.getElem_ofFn, ωSequence.get_extract (by simp at hj; omega)]
    rw [← hex_eq, ← hofFn]
    refine List.mem_map.mpr ⟨v, ?_, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ v, by rwa [hofFn]⟩
  · rintro ⟨m, hm⟩
    rw [mem_listUnionRegex_matches'] at hm
    obtain ⟨v, hv, hveq⟩ := List.mem_map.mp hm
    rw [Finset.mem_toList, Finset.mem_filter] at hv
    have hmD : m = D := by
      have := congrArg List.length hveq
      simpa using this.symm
    subst hmD
    rw [← evalModal_extract_iff w hψ_ff hψ_cl k D (Nat.lt_succ_self _), hex_eq, ← hveq]
    exact hv.2

end

end Papers.arxiv_2607_08181
