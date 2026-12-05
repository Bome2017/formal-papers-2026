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
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2607_08181.MuCalculus
public import Papers.arxiv_2607_08181.TrivialAutomata
public import Papers.arxiv_2607_08181.Words

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Lattice.Order

/-!
# Lemmas `lem:closure-trivial` and `lem:conf-tra` and Bekić's Lemma

Formalizes Lemma `lem:closure-trivial` (`main.tex:308-320`), Bekić's Lemma (`main.tex:341`),
and Lemma `lem:conf-tra` (`main.tex:331-345`) of Lehr and Bruse,
*Finite Convergence of the Modal μ-Calculus on Almost-Periodic Words* (`arXiv:2607.08181`).

## Main definitions

* `wordFormula`: basic modal formula matching a finite word at the current position.

## Main results

* `bekic_lfp`: Bekić's Lemma for simultaneous least fixpoints on products of complete lattices.
* `isUltimatelyPeriodic_of_uniformFiniteConvergence` and
  `exists_uniformFiniteConvergence_of_isUltimatelyPeriodic` (**Lemma `lem:closure-trivial`**):
  uniform finite convergence holds iff `w` is ultimately periodic (over a finite alphabet).
* `wordHasBoundedRuns_of_hasFiniteConvergence` (**Lemma `lem:conf-tra`**): finite convergence
  implies all finite-state trivial automata have bounded runs on `w`.
-/

public section

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence

universe u

variable {α : Type u}

/-! ### Lemma `lem:closure-trivial` (`main.tex:308-320`) -/

/-- Formula matching a finite word `v = v₀ v₁ ⋯ v_{k-1}` starting at the current position:
`v₀ ∧ ○ (v₁ ∧ ○ (⋯ ∧ ○ ⊤))`. -/
def wordFormula : List α → Formula α ℕ
  | [] => .top
  | a :: v => .and (.atom a) (.next (wordFormula v))

private lemma wordFormula_isNegFree (v : List α) : (wordFormula v).IsNegFree := by
  induction v with
  | nil => simp [wordFormula]
  | cons _ _ ih =>
    exact Formula.isNegFree_and_iff.mpr
      ⟨Formula.isNegFree_atom _, (Formula.isNegFree_next_iff _).mpr ih⟩

private lemma wordFormula_isFixpointFree (v : List α) : (wordFormula v).IsFixpointFree := by
  induction v with
  | nil => simp [wordFormula]
  | cons _ _ ih =>
    exact Formula.isFixpointFree_and_iff.mpr
      ⟨Formula.isFixpointFree_atom _, (Formula.isFixpointFree_next_iff _).mpr ih⟩

private lemma wordFormula_isClosed (v : List α) : (wordFormula v).IsClosed := by
  induction v with
  | nil => rw [Formula.isClosed_iff]; simp [wordFormula]
  | cons _ _ ih =>
    rw [Formula.isClosed_iff] at ih ⊢
    simp [wordFormula, ih]

private lemma wordFormula_unfold (n : ℕ) (v : List α) :
    (wordFormula v).unfold n = wordFormula v :=
  Formula.unfold_eq_self_of_isFixpointFree (wordFormula_isFixpointFree v)

private lemma mem_sem_wordFormula_iff (w : ωSequence α) (env : ℕ → Set ℕ) (v : List α) (i : ℕ) :
    i ∈ Formula.sem w env (wordFormula v) ↔ w.extract i (i + v.length) = v := by
  induction v generalizing i with
  | nil => simp [wordFormula]
  | cons a v ih =>
    simp only [wordFormula, Formula.sem_and, Formula.sem_atom, Formula.sem_next, Set.mem_inter_iff,
      Set.mem_ofPred_eq, ih, List.length_cons]
    constructor
    · rintro ⟨ha, hv⟩
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      rw [ωSequence.get_extract (by simp at hj; omega)]
      cases j with
      | zero => simpa using ha
      | succ k =>
        have hk : k < v.length := by simp at hj; omega
        have hget : (w.extract (i + 1) (i + 1 + v.length))[k]'(by simp; omega) = v[k] := by
          simp [hv]
        rw [ωSequence.get_extract (by omega)] at hget
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hget
    · intro h
      refine ⟨?_, ?_⟩
      · have h0 : (w.extract i (i + (v.length + 1)))[0]'(by simp) = (a :: v)[0] := by simp [h]
        rw [ωSequence.get_extract (by omega)] at h0
        simpa using h0
      · refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
        have hj' : j < v.length := by simp at hj; omega
        rw [ωSequence.get_extract (by omega)]
        have h1 : (w.extract i (i + (v.length + 1)))[j + 1]'(by simp; omega) =
            (a :: v)[j + 1]'(by simp; omega) := by simp [h]
        rw [ωSequence.get_extract (by omega)] at h1
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1

/-- **Lemma `lem:closure-trivial` (forward direction)** (`main.tex:308-320`): if there is a
uniform bound `n` such that every closed well-formed `L_μ`-formula is equivalent to its `n`-th
unfolding on `w`, then `w` is ultimately periodic. -/
theorem isUltimatelyPeriodic_of_uniformFiniteConvergence [Finite α] {w : ωSequence α} {n : ℕ}
    (hunif : HasUniformFiniteConvergence w n) : IsUltimatelyPeriodic w := by
  classical
  have hreach_iter : ∀ (v : List α) (k : ℕ) (i : ℕ),
      i ∈ (fun S : Set ℕ ↦ Formula.sem w (fun _ ↦ ∅) (wordFormula v) ∪
            {j : ℕ | j + 1 ∈ S})^[k] ∅ ↔
        ∃ d < k, w.extract (i + d) (i + d + v.length) = v := by
    intro v k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply']
      simp only [Set.mem_union, Set.mem_ofPred_eq, mem_sem_wordFormula_iff, ih]
      constructor
      · rintro (h0 | ⟨d, hd, hwd⟩)
        · exact ⟨0, Nat.zero_lt_succ k, by simpa using h0⟩
        · exact ⟨d + 1, Nat.succ_lt_succ hd, by
            have h1 : i + (d + 1) = i + 1 + d := by omega
            rwa [h1]⟩
      · rintro ⟨d, hd, hwd⟩
        cases d with
        | zero => exact Or.inl (by simpa using hwd)
        | succ d =>
          refine Or.inr ⟨d, Nat.lt_of_succ_lt_succ hd, ?_⟩
          have h1 : i + 1 + d = i + (d + 1) := by omega
          rwa [h1]
  have hreach : ∀ (v : List α), v ∈ infFactors w →
      ∀ i : ℕ, ∃ d < n, w.extract (i + d) (i + d + v.length) = v := by
    intro v hv i
    let φ : Formula α ℕ := .fp .mu 0 (.or (wordFormula v) (.next (.var 0)))
    have hwf : φ.WellFormed := Formula.wellFormed_of_isNegFree <| by
      rw [Formula.isNegFree_fp_iff, Formula.isNegFree_or_iff, Formula.isNegFree_next_iff]
      exact ⟨wordFormula_isNegFree v, Formula.isNegFree_var 0⟩
    have hcl : φ.IsClosed := by
      rw [Formula.isClosed_iff]
      have hvw : (wordFormula v).freeVars = ∅ := Formula.isClosed_iff.mp (wordFormula_isClosed v)
      simp [φ, hvw]
    have heq : Formula.semClosed w (φ.unfold n) = Formula.semClosed w φ :=
      equivToUnfolding_iff.mp (hasUniformFiniteConvergence_iff.mp hunif φ hwf hcl) n le_rfl
    have hmem_phi : i ∈ Formula.semClosed w φ := by
      rw [Formula.semClosed_eq, Formula.sem_fp_mu, Set.sInf_eq_sInter, Set.mem_sInter]
      intro S hS
      obtain ⟨p, hpi, hp⟩ := mem_infFactors_iff.mp hv i
      have hback : ∀ d : ℕ, p - d ∈ S := by
        intro d
        induction d with
        | zero =>
          apply hS
          rw [Formula.sem_or]
          exact Or.inl ((mem_sem_wordFormula_iff w _ v p).mpr (by simpa using hp))
        | succ d ihd =>
          by_cases hpd : d < p
          · apply hS
            rw [Formula.sem_or, Formula.sem_next, Formula.sem_var, updateEnv_self]
            refine Or.inr ?_
            change (p - (d + 1)) + 1 ∈ S
            have hstep : p - (d + 1) + 1 = p - d := by omega
            rwa [hstep]
          · have h0 : p - (d + 1) = p - d := by omega
            rwa [h0]
      have hpi_eq : p - (p - i) = i := by omega
      rw [← hpi_eq]
      exact hback (p - i)
    rw [← heq] at hmem_phi
    have hunf : Formula.semClosed w (φ.unfold n) =
        (fun S : Set ℕ ↦ Formula.sem w (fun _ ↦ ∅) (wordFormula v) ∪
          {j : ℕ | j + 1 ∈ S})^[n] ∅ := by
      rw [Formula.semClosed_eq, Formula.sem_unfold_fp]
      simp only [FixpointOp.initSet_mu, Formula.unfold_or, Formula.unfold_next, Formula.unfold_var,
        wordFormula_unfold]
      congr 1
      funext S
      simp only [Formula.sem_or, Formula.sem_next, Formula.sem_var, updateEnv_self]
      rw [Formula.sem_congr_env (env₂ := fun _ ↦ ∅) (fun X hX ↦ by
        rw [Formula.isClosed_iff.mp (wordFormula_isClosed v)] at hX; exact False.elim hX)]
    rw [hunf, hreach_iter] at hmem_phi
    exact hmem_phi
  have hex_v : ∀ m : ℕ, ∃ v : List α, v ∈ infFactors w ∧ v.length = m :=
    fun m ↦ exists_infFactor_of_length w m
  choose v_of hv_inf hv_len using hex_v
  have hpair : ∀ m : ℕ, ∃ rp : Fin n × Fin n,
      w.extract rp.1.1 (rp.1.1 + m) = v_of m ∧
      w.extract (rp.1.1 + (rp.2.1 + 1)) (rp.1.1 + (rp.2.1 + 1) + m) = v_of m := by
    intro m
    obtain ⟨r, hr, hwr⟩ := hreach (v_of m) (hv_inf m) 0
    obtain ⟨d, hd, hwd⟩ := hreach (v_of m) (hv_inf m) (r + 1)
    refine ⟨(⟨r, hr⟩, ⟨d, hd⟩), ?_, ?_⟩
    · simpa [hv_len m] using hwr
    · have h1 : r + 1 + d = r + (d + 1) := by omega
      rw [hv_len m] at hwd
      simpa [h1] using hwd
  choose f hf using hpair
  obtain ⟨⟨r, d⟩, hinf⟩ := Finite.exists_infinite_fiber f
  rw [isUltimatelyPeriodic_iff_shift]
  refine ⟨d.1 + 1, Nat.succ_pos _, r.1, fun i hi ↦ ?_⟩
  have hinfSet : Set.Infinite {m : ℕ | f m = (r, d)} := Set.infinite_coe_iff.mp hinf
  obtain ⟨m, hm, hmgt⟩ := hinfSet.exists_gt (i - r.1)
  have hfm : f m = (r, d) := hm
  obtain ⟨h1, h2⟩ := hf m
  rw [hfm] at h1 h2
  have hj : i - r.1 < m := hmgt
  have heq1 : (w.extract r.1 (r.1 + m))[i - r.1]'(by simp; omega) =
      (v_of m)[i - r.1]'(by rw [hv_len m]; exact hj) := by simp [h1]
  have heq2 : (w.extract (r.1 + (d.1 + 1)) (r.1 + (d.1 + 1) + m))[i - r.1]'(by simp; omega) =
      (v_of m)[i - r.1]'(by rw [hv_len m]; exact hj) := by simp [h2]
  rw [ωSequence.get_extract (by omega)] at heq1 heq2
  have ha1 : r.1 + (i - r.1) = i := by omega
  have ha2 : r.1 + (d.1 + 1) + (i - r.1) = i + (d.1 + 1) := by omega
  rw [ha1] at heq1
  rw [ha2] at heq2
  exact heq2.trans heq1.symm

/-- **Lemma `lem:closure-trivial` (converse)** (`main.tex:315`): every ultimately periodic word
admits a uniform finite unfolding bound `n` for all well-formed closed `L_μ`-formulas. -/
theorem exists_uniformFiniteConvergence_of_isUltimatelyPeriodic {w : ωSequence α}
    (hw : IsUltimatelyPeriodic w) : ∃ n : ℕ, HasUniformFiniteConvergence w n := by
  classical
  obtain ⟨p, hp, N, hper⟩ := isUltimatelyPeriodic_iff_shift.mp hw
  let K := N + p
  let canon : ℕ → Fin K := fun i ↦
    if hi : i < N then ⟨i, by omega⟩ else ⟨N + (i - N) % p, by
      have := Nat.mod_lt (i - N) hp; omega⟩
  have hw_canon : ∀ i : ℕ, w i = w (canon i).1 := by
    intro i
    by_cases hi : i < N
    · simp [canon, hi]
    · simp only [canon, hi, ↓reduceDIte]
      have hmod : ∀ q r : ℕ, r < p → w (N + (q * p + r)) = w (N + r) := by
        intro q r _
        induction q with
        | zero => simp
        | succ q ih =>
          have hstep : N + ((q + 1) * p + r) = (N + (q * p + r)) + p := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [hstep, hper _ (by omega), ih]
      have hdiv : i - N = ((i - N) / p) * p + (i - N) % p := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod (i - N) p).symm
      have hi_eq : i = N + ((i - N) / p * p + (i - N) % p) := by omega
      conv_lhs => rw [hi_eq]
      exact hmod ((i - N) / p) ((i - N) % p) (Nat.mod_lt _ hp)
  have hcanon_succ : ∀ i j : ℕ, canon i = canon j → canon (i + 1) = canon (j + 1) := by
    intro i j hij
    have hval : (canon i).1 = (canon j).1 := congrArg Fin.val hij
    apply Fin.ext
    by_cases hi : i < N
    · by_cases hj : j < N
      · simp only [canon, hi, hj, ↓reduceDIte] at hval
        have : i = j := hval
        subst this; rfl
      · simp only [canon, hi, hj, ↓reduceDIte] at hval
        omega
    · by_cases hj : j < N
      · simp only [canon, hi, hj, ↓reduceDIte] at hval
        omega
      · simp only [canon, hi, hj, ↓reduceDIte] at hval
        have hmod : (i - N) % p = (j - N) % p := by omega
        have hi1 : ¬ i + 1 < N := by omega
        have hj1 : ¬ j + 1 < N := by omega
        simp only [canon, hi1, hj1, ↓reduceDIte]
        have heq1 : i + 1 - N = (i - N) + 1 := by omega
        have heq2 : j + 1 - N = (j - N) + 1 := by omega
        rw [heq1, heq2, Nat.add_mod, hmod, ← Nat.add_mod]
  let Respects (S : Set ℕ) : Prop := ∀ i j : ℕ, canon i = canon j → (i ∈ S ↔ j ∈ S)
  have hresp_sem : ∀ (φ : Formula α ℕ), φ.WellFormed → ∀ (env : ℕ → Set ℕ),
      (∀ X, Respects (env X)) → Respects (Formula.sem w env φ) := by
    intro φ hwf
    induction φ with
    | bot | top => intro _ _ i j _; simp
    | atom a =>
      intro _ _ i j hij
      simp only [Formula.sem_atom, Set.mem_ofPred_eq]
      rw [hw_canon i, hw_canon j, hij]
    | or φ ψ ih1 ih2 =>
      intro env henv i j hij
      obtain ⟨hwf1, hwf2⟩ := Formula.wellFormed_or_iff.mp hwf
      simp only [Formula.sem_or, Set.mem_union]
      rw [ih1 hwf1 env henv i j hij, ih2 hwf2 env henv i j hij]
    | and φ ψ ih1 ih2 =>
      intro env henv i j hij
      obtain ⟨hwf1, hwf2⟩ := Formula.wellFormed_and_iff.mp hwf
      simp only [Formula.sem_and, Set.mem_inter_iff]
      rw [ih1 hwf1 env henv i j hij, ih2 hwf2 env henv i j hij]
    | neg φ ih =>
      intro env henv i j hij
      have hwf1 := (Formula.wellFormed_neg_iff φ).mp hwf
      simp only [Formula.sem_neg, Set.mem_compl_iff]
      rw [ih hwf1 env henv i j hij]
    | next φ ih =>
      intro env henv i j hij
      have hwf1 := (Formula.wellFormed_next_iff φ).mp hwf
      simp only [Formula.sem_next, Set.mem_ofPred_eq]
      exact ih hwf1 env henv (i + 1) (j + 1) (hcanon_succ i j hij)
    | var X =>
      intro env henv
      simp only [Formula.sem_var]
      exact henv X
    | fp σ X φ ih =>
      intro env henv i j hij
      obtain ⟨hpos, hwf1⟩ := Formula.wellFormed_fp_iff.mp hwf
      cases σ
      · rw [Formula.sem_fp_mu, Set.sInf_eq_sInter]
        simp only [Set.mem_sInter, Set.mem_ofPred_eq]
        have himp : ∀ a b : ℕ, canon a = canon b →
            (∀ S : Set ℕ, Formula.sem w (updateEnv env X S) φ ⊆ S → a ∈ S) →
            ∀ S : Set ℕ, Formula.sem w (updateEnv env X S) φ ⊆ S → b ∈ S := by
          intro a b hab ha S hS
          let S' : Set ℕ := {k | ∀ k', canon k' = canon k → k' ∈ S}
          have hS'_sub : S' ⊆ S := fun k hk ↦ hk k rfl
          have hS'_resp : Respects S' := fun x y hxy ↦ by
            simp only [S', Set.mem_ofPred_eq, hxy]
          have hclosed : Formula.sem w (updateEnv env X S') φ ⊆ S' := by
            intro x hx y hyx
            have hy : y ∈ Formula.sem w (updateEnv env X S') φ :=
              (ih hwf1 (updateEnv env X S') (fun Y ↦ by
                by_cases hYX : Y = X
                · subst hYX; simpa using hS'_resp
                · simp [updateEnv_of_ne _ _ hYX, henv Y]) y x hyx).mpr hx
            exact hS (Formula.sem_mono_signed.1 env S' S hS'_sub
              (Formula.isPositiveIn_iff.mp hpos) hy)
          exact ha S' hclosed b hab.symm
        exact ⟨himp i j hij, himp j i hij.symm⟩
      · rw [Formula.sem_fp_nu, Set.sSup_eq_sUnion]
        simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
        have himp : ∀ a b : ℕ, canon a = canon b →
            (∃ S : Set ℕ, S ⊆ Formula.sem w (updateEnv env X S) φ ∧ a ∈ S) →
            ∃ S : Set ℕ, S ⊆ Formula.sem w (updateEnv env X S) φ ∧ b ∈ S := by
          rintro a b hab ⟨S, hS, ha⟩
          let S' : Set ℕ := {k | ∃ k', canon k' = canon k ∧ k' ∈ S}
          have hS_sub : S ⊆ S' := fun k hk ↦ ⟨k, rfl, hk⟩
          have hS'_resp : Respects S' := fun x y hxy ↦ by
            simp only [S', Set.mem_ofPred_eq, hxy]
          have hclosed : S' ⊆ Formula.sem w (updateEnv env X S') φ := by
            rintro x ⟨x', hx', hx'S⟩
            have hx'1 : x' ∈ Formula.sem w (updateEnv env X S') φ :=
              Formula.sem_mono_signed.1 env S S' hS_sub (Formula.isPositiveIn_iff.mp hpos)
                (hS hx'S)
            exact (ih hwf1 (updateEnv env X S') (fun Y ↦ by
              by_cases hYX : Y = X
              · subst hYX; simpa using hS'_resp
              · simp [updateEnv_of_ne _ _ hYX, henv Y]) x' x hx').mp hx'1
          exact ⟨S', hclosed, ⟨a, hab, ha⟩⟩
        exact ⟨himp i j hij, himp j i hij.symm⟩
  have hcanon_self : ∀ c : Fin K, canon c.1 = c := by
    intro c
    apply Fin.ext
    by_cases hc : c.1 < N
    · simp [canon, hc]
    · simp only [canon, hc, ↓reduceDIte]
      have hlt : c.1 - N < p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
  let cardR : Set ℕ → ℕ := fun S ↦ (Finset.univ.filter fun c : Fin K ↦ c.1 ∈ S).card
  have hcardR_le : ∀ S : Set ℕ, cardR S ≤ K := by
    intro S
    calc cardR S ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
      _ = K := Fintype.card_fin K
  have hcardR_lt : ∀ {S₁ S₂ : Set ℕ}, Respects S₁ → Respects S₂ → S₁ ⊆ S₂ → S₁ ≠ S₂ →
      cardR S₁ < cardR S₂ := by
    intro S₁ S₂ hR1 hR2 hsub hne
    refine Finset.card_lt_card ⟨fun c hc ↦ ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hsub hc
    · intro hback
      apply hne
      apply Set.Subset.antisymm hsub
      intro i hi
      have hc2 : (canon i).1 ∈ S₂ := (hR2 (canon i).1 i (hcanon_self (canon i))).mpr hi
      have hc1 : (canon i).1 ∈ S₁ := by
        have hmem := hback (Finset.mem_filter.mpr ⟨Finset.mem_univ (canon i), hc2⟩)
        exact (Finset.mem_filter.mp hmem).2
      exact (hR1 (canon i).1 i (hcanon_self (canon i))).mp hc1
  have hlfp_stab : ∀ (F : Set ℕ →o Set ℕ), (∀ S, Respects S → Respects (F S)) →
      ∀ m ≥ K, F^[m] ∅ = OrderHom.lfp F := by
    intro F hFR m hm
    have hmono_chain : ∀ k : ℕ, F^[k] ∅ ⊆ F^[k + 1] ∅ := by
      intro k
      induction k with
      | zero => exact Set.empty_subset _
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact F.monotone ih
    have hresp_iter : ∀ k : ℕ, Respects (F^[k] ∅) := by
      intro k
      induction k with
      | zero => intro i j _; simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hFR _ ih
    have hstab : ∃ k ≤ K, F^[k] ∅ = F^[k + 1] ∅ := by
      by_contra hno
      push Not at hno
      have hgrow : ∀ k ≤ K + 1, k ≤ cardR (F^[k] ∅) := by
        intro k hk
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hlt := hcardR_lt (hresp_iter k) (hresp_iter (k + 1)) (hmono_chain k)
            (hno k (by omega))
          have hprev := ih (by omega)
          omega
      have h1 := hgrow (K + 1) le_rfl
      have h2 := hcardR_le (F^[K + 1] ∅)
      omega
    obtain ⟨k, hkK, hfix⟩ := hstab
    have hconst : ∀ d : ℕ, F^[k + d] ∅ = F^[k] ∅ := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply' F (k + d), ih,
          ← Function.iterate_succ_apply' F k, ← hfix]
    have hfixed : F (F^[k] ∅) = F^[k] ∅ := by
      rw [← Function.iterate_succ_apply' F k, ← hfix]
    have hlfp_eq : F^[k] ∅ = OrderHom.lfp F := by
      apply le_antisymm
      · have hle : ∀ t : ℕ, F^[t] ∅ ≤ OrderHom.lfp F := by
          intro t
          induction t with
          | zero => exact bot_le
          | succ t ih =>
            rw [Function.iterate_succ_apply', ← OrderHom.map_lfp F]
            exact F.monotone ih
        exact hle k
      · exact OrderHom.lfp_le F (le_of_eq hfixed)
    have hmk : m = k + (m - k) := by omega
    rw [hmk, hconst (m - k), hlfp_eq]
  have hgfp_stab : ∀ (F : Set ℕ →o Set ℕ), (∀ S, Respects S → Respects (F S)) →
      ∀ m ≥ K, F^[m] Set.univ = OrderHom.gfp F := by
    intro F hFR m hm
    have hanti_chain : ∀ k : ℕ, F^[k + 1] Set.univ ⊆ F^[k] Set.univ := by
      intro k
      induction k with
      | zero => exact Set.subset_univ _
      | succ k ih =>
        have hstep := F.monotone ih
        rwa [← Function.iterate_succ_apply' F (k + 1), ← Function.iterate_succ_apply' F k] at hstep
    have hresp_iter : ∀ k : ℕ, Respects (F^[k] Set.univ) := by
      intro k
      induction k with
      | zero => intro i j _; simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hFR _ ih
    have hstab : ∃ k ≤ K, F^[k + 1] Set.univ = F^[k] Set.univ := by
      by_contra hno
      push Not at hno
      have hshrink : ∀ k ≤ K + 1, cardR (F^[k] Set.univ) + k ≤ K := by
        intro k hk
        induction k with
        | zero => simpa using hcardR_le Set.univ
        | succ k ih =>
          have hlt := hcardR_lt (hresp_iter (k + 1)) (hresp_iter k) (hanti_chain k)
            (hno k (by omega))
          have hprev := ih (by omega)
          omega
      have h1 := hshrink (K + 1) le_rfl
      omega
    obtain ⟨k, hkK, hfix⟩ := hstab
    have hconst : ∀ d : ℕ, F^[k + d] Set.univ = F^[k] Set.univ := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply' F (k + d), ih,
          ← Function.iterate_succ_apply' F k, hfix]
    have hfixed : F (F^[k] Set.univ) = F^[k] Set.univ := by
      rw [← Function.iterate_succ_apply' F k, hfix]
    have hgfp_eq : F^[k] Set.univ = OrderHom.gfp F := by
      apply le_antisymm
      · exact OrderHom.le_gfp F (le_of_eq hfixed.symm)
      · have hge : ∀ t : ℕ, OrderHom.gfp F ≤ F^[t] Set.univ := by
          intro t
          induction t with
          | zero => exact le_top
          | succ t ih =>
            rw [Function.iterate_succ_apply', ← OrderHom.map_gfp F]
            exact F.monotone ih
        exact hge k
    have hmk : m = k + (m - k) := by omega
    rw [hmk, hconst (m - k), hgfp_eq]
  have hunfold_eq : ∀ (φ : Formula α ℕ), φ.WellFormed → ∀ m ≥ K, ∀ env : ℕ → Set ℕ,
      (∀ X, Respects (env X)) →
      Formula.sem w env (φ.unfold m) = Formula.sem w env φ := by
    intro φ hwf m hm
    induction φ with
    | bot | top | atom _ | var _ => intro _ _; simp
    | or φ ψ ih1 ih2 =>
      intro env henv
      obtain ⟨hwf1, hwf2⟩ := Formula.wellFormed_or_iff.mp hwf
      simp only [Formula.unfold_or, Formula.sem_or, ih1 hwf1 env henv, ih2 hwf2 env henv]
    | and φ ψ ih1 ih2 =>
      intro env henv
      obtain ⟨hwf1, hwf2⟩ := Formula.wellFormed_and_iff.mp hwf
      simp only [Formula.unfold_and, Formula.sem_and, ih1 hwf1 env henv, ih2 hwf2 env henv]
    | neg φ ih =>
      intro env henv
      have hwf1 := (Formula.wellFormed_neg_iff φ).mp hwf
      simp only [Formula.unfold_neg, Formula.sem_neg, ih hwf1 env henv]
    | next φ ih =>
      intro env henv
      have hwf1 := (Formula.wellFormed_next_iff φ).mp hwf
      simp only [Formula.unfold_next, Formula.sem_next, ih hwf1 env henv]
    | fp σ X φ ih =>
      intro env henv
      obtain ⟨hpos, hwf1⟩ := Formula.wellFormed_fp_iff.mp hwf
      rw [Formula.sem_unfold_fp]
      let F : Set ℕ →o Set ℕ := Formula.semOrderHom w env X φ hpos
      have hFR : ∀ S, Respects S → Respects (F S) := fun S hS ↦ by
        simp only [F, Formula.semOrderHom_apply]
        exact hresp_sem φ hwf1 (updateEnv env X S) (fun Y ↦ by
          by_cases hYX : Y = X
          · subst hYX; simpa using hS
          · simp [updateEnv_of_ne _ _ hYX, henv Y])
      have hstep_eq : ∀ S, Respects S →
          Formula.sem w (updateEnv env X S) (φ.unfold m) = F S := fun S hS ↦ by
        simp only [F, Formula.semOrderHom_apply]
        exact ih hwf1 (updateEnv env X S) (fun Y ↦ by
          by_cases hYX : Y = X
          · subst hYX; simpa using hS
          · simp [updateEnv_of_ne _ _ hYX, henv Y])
      have hiter_eq : ∀ (init : Set ℕ), Respects init → ∀ t : ℕ,
          (fun S ↦ Formula.sem w (updateEnv env X S) (φ.unfold m))^[t] init = F^[t] init := by
        intro init hinit
        have hFtR : ∀ r : ℕ, Respects (F^[r] init) := by
          intro r
          induction r with
          | zero => exact hinit
          | succ r ihr =>
            rw [Function.iterate_succ_apply']
            exact hFR _ ihr
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iht,
            hstep_eq (F^[t] init) (hFtR t)]
      cases σ
      · rw [FixpointOp.initSet_mu, hiter_eq ∅ (fun _ _ _ ↦ Iff.rfl) m, hlfp_stab F hFR m hm,
          Formula.sem_fp_mu_eq_lfp hpos]
      · rw [FixpointOp.initSet_nu, hiter_eq Set.univ (fun _ _ _ ↦ Iff.rfl) m,
          hgfp_stab F hFR m hm, Formula.sem_fp_nu_eq_gfp hpos]
  refine ⟨K, hasUniformFiniteConvergence_iff.mpr fun φ hwf _ ↦
    equivToUnfolding_iff.mpr fun m hm ↦ ?_⟩
  rw [Formula.semClosed_eq, Formula.semClosed_eq]
  exact hunfold_eq φ hwf m hm (fun _ ↦ ∅) (fun _ _ _ _ ↦ Iff.rfl)

/-! ### Bekić's Lemma and Lemma `lem:conf-tra` (`main.tex:331-345`) -/

/-- **Bekić's Lemma** (`main.tex:341`): simultaneous least fixpoint on a product of complete
lattices reduces to nested unary least fixpoints. -/
theorem bekic_lfp {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]
    (f : L₁ × L₂ →o L₁) (g : L₁ × L₂ →o L₂) :
    let g_of : L₁ → (L₂ →o L₂) := fun a ↦
      ⟨fun b ↦ g (a, b), fun _ _ hb ↦ g.monotone ⟨le_rfl, hb⟩⟩
    let g_star : L₁ →o L₂ :=
      ⟨fun a ↦ OrderHom.lfp (g_of a), fun a₁ a₂ ha ↦ by
        have h1 : g (a₁, OrderHom.lfp (g_of a₂)) ≤ g (a₂, OrderHom.lfp (g_of a₂)) :=
          g.monotone ⟨ha, le_rfl⟩
        exact OrderHom.lfp_le (g_of a₁) (h1.trans (le_of_eq (OrderHom.map_lfp (g_of a₂))))⟩
    let f_star : L₁ →o L₁ :=
      ⟨fun a ↦ f (a, g_star a), fun a₁ a₂ ha ↦ f.monotone ⟨ha, g_star.monotone ha⟩⟩
    let h : L₁ × L₂ →o L₁ × L₂ :=
      ⟨fun p ↦ (f p, g p), fun _ _ hp ↦ ⟨f.monotone hp, g.monotone hp⟩⟩
    OrderHom.lfp h = (OrderHom.lfp f_star, g_star (OrderHom.lfp f_star)) := by
  intro g_of g_star f_star h
  set a₀ := OrderHom.lfp f_star
  set b₀ := g_star a₀
  apply le_antisymm
  · apply OrderHom.lfp_le h
    refine ⟨?_, ?_⟩
    · change f_star a₀ ≤ a₀
      exact le_of_eq (OrderHom.map_lfp f_star)
    · change (g_of a₀) b₀ ≤ b₀
      exact le_of_eq (OrderHom.map_lfp (g_of a₀))
  · set p := OrderHom.lfp h
    have hp : h p = p := OrderHom.map_lfp h
    have hfp : f (p.1, p.2) = p.1 := congrArg Prod.fst hp
    have hgp : g (p.1, p.2) = p.2 := congrArg Prod.snd hp
    have hgb : g_star p.1 ≤ p.2 := OrderHom.lfp_le (g_of p.1) (le_of_eq hgp)
    have h1 : f (p.1, g_star p.1) ≤ f (p.1, p.2) := f.monotone ⟨le_rfl, hgb⟩
    have hfa : f_star p.1 ≤ p.1 := h1.trans (le_of_eq hfp)
    have ha0 : a₀ ≤ p.1 := OrderHom.lfp_le f_star hfa
    exact ⟨ha0, (g_star.monotone ha0).trans hgb⟩

/-- Finite disjunction of a list of formulas. -/
private def bigOr : List (Formula α ℕ) → Formula α ℕ
  | [] => .bot
  | φ :: rest => .or φ (bigOr rest)

private lemma bigOr_isNegFree {l : List (Formula α ℕ)} (h : ∀ φ ∈ l, φ.IsNegFree) :
    (bigOr l).IsNegFree := by
  induction l with
  | nil => simp [bigOr]
  | cons φ rest ih =>
    exact Formula.isNegFree_or_iff.mpr
      ⟨h φ List.mem_cons_self, ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ))⟩

private lemma bigOr_isFixpointFree {l : List (Formula α ℕ)} (h : ∀ φ ∈ l, φ.IsFixpointFree) :
    (bigOr l).IsFixpointFree := by
  induction l with
  | nil => simp [bigOr]
  | cons φ rest ih =>
    exact Formula.isFixpointFree_or_iff.mpr
      ⟨h φ List.mem_cons_self, ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ))⟩

private lemma bigOr_freeVars_subset {l : List (Formula α ℕ)} {S : Set ℕ}
    (h : ∀ φ ∈ l, φ.freeVars ⊆ S) : (bigOr l).freeVars ⊆ S := by
  induction l with
  | nil => simp [bigOr]
  | cons φ rest ih =>
    simp only [bigOr, Formula.freeVars_or]
    exact Set.union_subset (h φ List.mem_cons_self)
      (ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)))

private lemma mem_sem_bigOr_iff {w : ωSequence α} {env : ℕ → Set ℕ} {l : List (Formula α ℕ)}
    {i : ℕ} : i ∈ Formula.sem w env (bigOr l) ↔ ∃ φ ∈ l, i ∈ Formula.sem w env φ := by
  induction l with
  | nil => simp [bigOr]
  | cons φ rest ih =>
    simp only [bigOr, Formula.sem_or, Set.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- Update the first `m` variable entries of `env` from `X : Fin m → Set ℕ`. -/
private def updateFin {β : Type*} (m : ℕ) (env : ℕ → β) (X : Fin m → β) (Y : ℕ) : β :=
  if h : Y < m then X ⟨Y, h⟩ else env Y

private lemma updateFin_lt {β : Type*} {m : ℕ} (env : ℕ → β) (X : Fin m → β) {Y : ℕ}
    (h : Y < m) : updateFin m env X Y = X ⟨Y, h⟩ := by
  simp [updateFin, h]

private lemma updateFin_ge {β : Type*} {m : ℕ} (env : ℕ → β) (X : Fin m → β) {Y : ℕ}
    (h : m ≤ Y) : updateFin m env X Y = env Y := by
  have hnot : ¬ Y < m := by omega
  simp [updateFin, hnot]

/-- Recursive Bekić solver turning an `m`-equation negation-free fixpoint system into `m` closed
negation-free `L_μ`-formulas. -/
private noncomputable def bekicSolve : (m : ℕ) → (Fin m → Formula α ℕ) → (Fin m → Formula α ℕ)
  | 0, _ => Fin.elim0
  | m + 1, eqs =>
    let ψ_last : Formula α ℕ := .fp .mu m (eqs ⟨m, Nat.lt_succ_self m⟩)
    let eqs' : Fin m → Formula α ℕ := fun i ↦ Formula.subst m ψ_last (eqs i.castSucc)
    let sol' : Fin m → Formula α ℕ := bekicSolve m eqs'
    let sol_last : Formula α ℕ := Formula.substEnv (updateFin m Formula.var sol') ψ_last
    fun i ↦ if h : i.1 < m then sol' ⟨i.1, h⟩ else sol_last

/-- **Lemma `lem:conf-tra`** (`main.tex:331-345`): if `w` has finite convergence, then every
finite-state trivial automaton has bounded runs on `w`. -/
theorem wordHasBoundedRuns_of_hasFiniteConvergence [Finite α] {w : ωSequence α}
    (hconv : HasFiniteConvergence w) : WordHasBoundedRuns w := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [wordHasBoundedRuns_iff]
  intro k A
  let F_A : (Fin k → Set ℕ) →o (Fin k → Set ℕ) :=
    { toFun := fun X q ↦ if q ∈ A.final then Set.univ else {i : ℕ | i + 1 ∈ X (A.step q (w i))}
      monotone' := fun X Y hXY q ↦ by
        by_cases hq : q ∈ A.final
        · simp [hq]
        · simp only [hq, ↓reduceIte]
          intro i hi
          exact hXY (A.step q (w i)) hi }
  have hFA_apply : ∀ (X : Fin k → Set ℕ) (q : Fin k),
      F_A X q = if q ∈ A.final then Set.univ else {i : ℕ | i + 1 ∈ X (A.step q (w i))} :=
    fun _ _ ↦ rfl
  have hlfp_FA : OrderHom.lfp F_A = fun q ↦ {i : ℕ | A.HasFiniteRunFrom q (w.drop i)} := by
    apply le_antisymm
    · apply OrderHom.lfp_le F_A
      intro q i hi
      rw [hFA_apply] at hi
      by_cases hq : q ∈ A.final
      · exact TrivialAutomaton.hasFiniteRunFrom_iff.mpr
          ⟨0, TrivialAutomaton.stopsAtFrom_iff.mpr
            ⟨fun t ht ↦ False.elim (Nat.not_lt_zero t ht), by simpa using hq⟩⟩
      · simp only [hq, ↓reduceIte, Set.mem_ofPred_eq] at hi
        obtain ⟨j, hj⟩ := TrivialAutomaton.hasFiniteRunFrom_iff.mp hi
        obtain ⟨hj_pre, hj_fin⟩ := TrivialAutomaton.stopsAtFrom_iff.mp hj
        refine TrivialAutomaton.hasFiniteRunFrom_iff.mpr
          ⟨j + 1, TrivialAutomaton.stopsAtFrom_iff.mpr ⟨fun t ht ↦ ?_, ?_⟩⟩
        · cases t with
          | zero => simpa using hq
          | succ t' =>
            have hst := A.stateAt_add q (w.drop i) 1 t'
            simp only [TrivialAutomaton.stateAt_succ, TrivialAutomaton.stateAt_zero,
              ωSequence.get_drop, Nat.add_zero, ωSequence.drop_drop] at hst
            rw [Nat.add_comm] at hst
            rw [hst]
            exact hj_pre t' (Nat.lt_of_succ_lt_succ ht)
        · have hst := A.stateAt_add q (w.drop i) 1 j
          simp only [TrivialAutomaton.stateAt_succ, TrivialAutomaton.stateAt_zero,
            ωSequence.get_drop, Nat.add_zero, ωSequence.drop_drop] at hst
          rw [Nat.add_comm] at hst
          rw [hst]
          exact hj_fin
    · intro q i hrun
      obtain ⟨j, hj⟩ := TrivialAutomaton.hasFiniteRunFrom_iff.mp hrun
      clear hrun
      induction j generalizing q i with
      | zero =>
        rw [← OrderHom.map_lfp F_A, hFA_apply]
        have hqf : q ∈ A.final := by simpa using (TrivialAutomaton.stopsAtFrom_iff.mp hj).2
        simp [hqf]
      | succ j ih =>
        rw [← OrderHom.map_lfp F_A, hFA_apply]
        obtain ⟨hj_pre, hj_fin⟩ := TrivialAutomaton.stopsAtFrom_iff.mp hj
        have hqnf : q ∉ A.final := by simpa using hj_pre 0 (Nat.zero_lt_succ j)
        simp only [hqnf, ↓reduceIte, Set.mem_ofPred_eq]
        refine ih (A.step q (w i)) (i := i + 1)
          (TrivialAutomaton.stopsAtFrom_iff.mpr ⟨fun t ht ↦ ?_, ?_⟩)
        · have hst := A.stateAt_add q (w.drop i) 1 t
          simp only [TrivialAutomaton.stateAt_succ, TrivialAutomaton.stateAt_zero,
            ωSequence.get_drop, Nat.add_zero, ωSequence.drop_drop] at hst
          rw [Nat.add_comm] at hst
          rw [← hst]
          exact hj_pre (t + 1) (Nat.succ_lt_succ ht)
        · have hst := A.stateAt_add q (w.drop i) 1 j
          simp only [TrivialAutomaton.stateAt_succ, TrivialAutomaton.stateAt_zero,
            ωSequence.get_drop, Nat.add_zero, ωSequence.drop_drop] at hst
          rw [Nat.add_comm] at hst
          rw [← hst]
          exact hj_fin
  let S_bdd : ℕ → Fin k → Set ℕ := fun r q ↦
    {i : ℕ | ∃ j ≤ r, A.StopsAtFrom q (w.drop i) j}
  have hS_mono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ q, S_bdd r₁ q ⊆ S_bdd r₂ q :=
    fun hr q i ⟨j, hj, hstop⟩ ↦ ⟨j, hj.trans hr, hstop⟩
  have hFA_S : ∀ (r : ℕ) (X : Fin k → Set ℕ), (∀ q, X q ⊆ S_bdd r q) →
      ∀ q, F_A X q ⊆ S_bdd (r + 1) q := by
    intro r X hX q i hi
    rw [hFA_apply] at hi
    by_cases hq : q ∈ A.final
    · exact ⟨0, Nat.zero_le _, TrivialAutomaton.stopsAtFrom_iff.mpr
        ⟨fun t ht ↦ False.elim (Nat.not_lt_zero t ht), by simpa using hq⟩⟩
    · simp only [hq, ↓reduceIte, Set.mem_ofPred_eq] at hi
      obtain ⟨j, hjr, hj⟩ := hX (A.step q (w i)) hi
      obtain ⟨hj_pre, hj_fin⟩ := TrivialAutomaton.stopsAtFrom_iff.mp hj
      refine ⟨j + 1, Nat.succ_le_succ hjr, TrivialAutomaton.stopsAtFrom_iff.mpr ⟨fun t ht ↦ ?_, ?_⟩⟩
      · cases t with
        | zero => simpa using hq
        | succ t' =>
          have hst := A.stateAt_add q (w.drop i) 1 t'
          simp only [TrivialAutomaton.stateAt_succ, TrivialAutomaton.stateAt_zero,
            ωSequence.get_drop, Nat.add_zero, ωSequence.drop_drop] at hst
          rw [Nat.add_comm] at hst
          rw [hst]
          exact hj_pre t' (Nat.lt_of_succ_lt_succ ht)
      · have hst := A.stateAt_add q (w.drop i) 1 j
        simp only [TrivialAutomaton.stateAt_succ, TrivialAutomaton.stateAt_zero,
          ωSequence.get_drop, Nat.add_zero, ωSequence.drop_drop] at hst
        rw [Nat.add_comm] at hst
        rw [hst]
        exact hj_fin
  let eqA : Fin k → Formula α ℕ := fun q ↦
    if q ∈ A.final then .top
    else bigOr ((Finset.univ : Finset α).toList.map
      fun a ↦ .and (.atom a) (.next (.var (A.step q a).1)))
  have heqA_sem : ∀ (env : ℕ → Set ℕ) (q : Fin k),
      Formula.sem w env (eqA q) = F_A (fun r ↦ env r.1) q := by
    intro env q
    rw [hFA_apply]
    by_cases hq : q ∈ A.final
    · simp [eqA, hq]
    · simp only [eqA, hq, ↓reduceIte]
      ext i
      rw [mem_sem_bigOr_iff]
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, hi⟩
        rw [Formula.sem_and, Formula.sem_atom, Formula.sem_next, Formula.sem_var] at hi
        obtain ⟨ha, hnext⟩ := hi
        have hwa : w i = a := ha
        rw [hwa]
        exact hnext
      · intro hi
        refine ⟨.and (.atom (w i)) (.next (.var (A.step q (w i)).1)), ⟨w i, rfl⟩, ?_⟩
        rw [Formula.sem_and, Formula.sem_atom, Formula.sem_next, Formula.sem_var]
        exact ⟨rfl, hi⟩
  have hsolve_spec : ∀ (m : ℕ) (hm : m ≤ k) (eqs : Fin m → Formula α ℕ)
      (hnf : ∀ i, (eqs i).IsNegFree),
      (∀ i, (eqs i).freeVars ⊆ {Y | Y < m}) →
      (∀ i, (eqs i).boundVars ⊆ {Y | m ≤ Y}) →
      (∀ i, (bekicSolve m eqs i).IsNegFree ∧ (bekicSolve m eqs i).IsClosed ∧
        (bekicSolve m eqs i).boundVars ⊆ {Y | Y < m ∨ m ≤ Y}) ∧
      (let H : (Fin m → Set ℕ) →o (Fin m → Set ℕ) :=
        { toFun := fun X i ↦ Formula.sem w (updateFin m (fun _ ↦ ∅) X) (eqs i)
          monotone' := fun X Y hXY i ↦ by
            have hstep : ∀ (t : ℕ) (env : ℕ → Set ℕ) (φ : Formula α ℕ), φ.IsNegFree →
                (∀ Z < t, env Z ⊆ updateFin m (fun _ ↦ ∅) Y Z) →
                (∀ Z ≥ t, env Z = updateFin m (fun _ ↦ ∅) Y Z) →
                Formula.sem w env φ ⊆ Formula.sem w (updateFin m (fun _ ↦ ∅) Y) φ := by
              intro t
              induction t with
              | zero =>
                intro env φ _ _ hge
                have : env = updateFin m (fun _ ↦ ∅) Y := funext fun Z ↦ hge Z (Nat.zero_le Z)
                rw [this]
              | succ t iht =>
                intro env φ hnf' hlt hge
                let env' := updateEnv env t (updateFin m (fun _ ↦ ∅) Y t)
                have h1 : Formula.sem w env φ ⊆ Formula.sem w env' φ := by
                  have hself : updateEnv env t (env t) = env := by
                    funext Z
                    by_cases hZ : Z = t
                    · subst hZ; simp
                    · simp [updateEnv_of_ne _ _ hZ]
                  conv_lhs => rw [← hself]
                  exact Formula.sem_mono_signed.1 env (env t) (updateFin m (fun _ ↦ ∅) Y t)
                    (hlt t (Nat.lt_succ_self t)) (Formula.not_signedOccurs_false_of_isNegFree hnf')
                have h2 : Formula.sem w env' φ ⊆ Formula.sem w (updateFin m (fun _ ↦ ∅) Y) φ := by
                  apply iht env' φ hnf'
                  · intro Z hZ
                    have hne : Z ≠ t := by omega
                    simpa [env', updateEnv_of_ne _ _ hne] using hlt Z (Nat.lt_succ_of_lt hZ)
                  · intro Z hZ
                    by_cases hZt : Z = t
                    · subst hZt; simp [env']
                    · simp [env', updateEnv_of_ne _ _ hZt, hge Z (by omega)]
                exact h1.trans h2
            exact hstep m (updateFin m (fun _ ↦ ∅) X) (eqs i) (hnf i)
              (fun Z hZ ↦ by simpa [updateFin_lt _ _ hZ] using hXY ⟨Z, hZ⟩)
              (fun Z hZ ↦ by simp [updateFin_ge _ _ hZ]) }
       (fun i ↦ Formula.semClosed w (bekicSolve m eqs i)) = OrderHom.lfp H) ∧
      (∀ (n : ℕ) (D : ℕ),
        (∀ (i : Fin m) (B : ℕ) (env : ℕ → Set ℕ),
          (∀ q : Fin m, env q.1 ⊆ S_bdd B ⟨q.1, by omega⟩) →
          Formula.sem w env ((eqs i).unfold n) ⊆ S_bdd (B + D) ⟨i.1, by omega⟩) →
        ∃ R : ℕ, ∀ i : Fin m, Formula.semClosed w ((bekicSolve m eqs i).unfold n) ⊆
          S_bdd R ⟨i.1, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _ _
      refine ⟨fun i ↦ Fin.elim0 i, funext fun i ↦ Fin.elim0 i, fun _ _ _ ↦ ⟨0, fun i ↦ Fin.elim0 i⟩⟩
    | succ m ih =>
      intro hm eqs hnf hfv hbv
      let ψ_last : Formula α ℕ := .fp .mu m (eqs ⟨m, Nat.lt_succ_self m⟩)
      let eqs' : Fin m → Formula α ℕ := fun i ↦ Formula.subst m ψ_last (eqs i.castSucc)
      let sol' : Fin m → Formula α ℕ := bekicSolve m eqs'
      let sol_last : Formula α ℕ := Formula.substEnv (updateFin m Formula.var sol') ψ_last
      have hψ_nf : ψ_last.IsNegFree :=
        (Formula.isNegFree_fp_iff .mu m _).mpr (hnf ⟨m, Nat.lt_succ_self m⟩)
      have hψ_fv : ψ_last.freeVars ⊆ {Y | Y < m} := by
        intro Z hZ
        rw [Formula.freeVars_fp] at hZ
        obtain ⟨hZ1, hZm⟩ := hZ
        have hlt : Z < m + 1 := hfv ⟨m, Nat.lt_succ_self m⟩ hZ1
        have hne : Z ≠ m := hZm
        change Z < m
        omega
      have hψ_bv : ψ_last.boundVars ⊆ {Y | m ≤ Y} := by
        intro Z hZ
        rw [Formula.boundVars_fp] at hZ
        rcases hZ with rfl | hZ
        · change Z ≤ Z; exact le_rfl
        · have hge : m + 1 ≤ Z := hbv ⟨m, Nat.lt_succ_self m⟩ hZ
          change m ≤ Z
          omega
      have heqs'_nf : ∀ i : Fin m, (eqs' i).IsNegFree := fun i ↦ by
        simp only [eqs', Formula.subst_eq_substEnv]
        refine Formula.isNegFree_substEnv (hnf i.castSucc) fun X _ ↦ ?_
        by_cases hXm : X = m
        · rw [hXm, updateEnv_self]; exact hψ_nf
        · simp [updateEnv_of_ne _ _ hXm]
      have heqs'_fv : ∀ i : Fin m, (eqs' i).freeVars ⊆ {Y | Y < m} := by
        intro i Z hZ
        simp only [eqs', Formula.subst_eq_substEnv] at hZ
        obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp (Formula.freeVars_substEnv_subset hZ)
        by_cases hXm : X = m
        · rw [hXm, updateEnv_self] at hZX
          exact hψ_fv hZX
        · simp only [updateEnv_of_ne _ _ hXm, Formula.freeVars_var, Set.mem_singleton_iff] at hZX
          rw [hZX]
          have hlt : X < m + 1 := hfv i.castSucc hX
          change X < m
          omega
      have heqs'_bv : ∀ i : Fin m, (eqs' i).boundVars ⊆ {Y | m ≤ Y} := by
        intro i Z hZ
        simp only [eqs', Formula.subst_eq_substEnv] at hZ
        rcases Formula.boundVars_substEnv_subset hZ with h1 | h2
        · have hge : m + 1 ≤ Z := hbv i.castSucc h1
          change m ≤ Z
          omega
        · obtain ⟨X, _, hZX⟩ := Set.mem_iUnion₂.mp h2
          by_cases hXm : X = m
          · rw [hXm, updateEnv_self] at hZX
            exact hψ_bv hZX
          · simp [updateEnv_of_ne _ _ hXm] at hZX
      obtain ⟨hsol'_prop, hsol'_lfp, hsol'_bdd⟩ := ih (by omega) eqs' heqs'_nf heqs'_fv heqs'_bv
      have hsol_last_nf : sol_last.IsNegFree :=
        Formula.isNegFree_substEnv hψ_nf fun X hX ↦ by
          have hlt : X < m := hψ_fv hX
          rw [updateFin_lt _ _ hlt]
          exact (hsol'_prop ⟨X, hlt⟩).1
      have hsol_last_cl : sol_last.IsClosed := by
        rw [Formula.isClosed_iff, ← Set.subset_empty_iff]
        intro Z hZ
        obtain ⟨X, hX, hZX⟩ := Set.mem_iUnion₂.mp (Formula.freeVars_substEnv_subset hZ)
        have hlt : X < m := hψ_fv hX
        rw [updateFin_lt _ _ hlt] at hZX
        rw [Formula.isClosed_iff.mp (hsol'_prop ⟨X, hlt⟩).2.1] at hZX
        exact hZX
      have hsubst_avoid_eqs : ∀ i : Fin m,
          ∀ X ∈ (eqs i.castSucc).freeVars, updateEnv Formula.var m ψ_last X ≠ .var X →
            ∀ Y ∈ (eqs i.castSucc).boundVars, Y ∉ (updateEnv Formula.var m ψ_last X).freeVars := by
        intro i X _ hne Y hY hYfv
        by_cases hXm : X = m
        · rw [hXm, updateEnv_self] at hYfv
          have h1 : Y < m := hψ_fv hYfv
          have h2 : m + 1 ≤ Y := hbv i.castSucc hY
          omega
        · simp [updateEnv_of_ne _ _ hXm] at hne
      have hsubst_avoid_last :
          ∀ X ∈ ψ_last.freeVars, updateFin m Formula.var sol' X ≠ .var X →
            ∀ Y ∈ ψ_last.boundVars, Y ∉ (updateFin m Formula.var sol' X).freeVars := by
        intro X hX _ Y _ hYfv
        have hlt : X < m := hψ_fv hX
        rw [updateFin_lt _ _ hlt] at hYfv
        rw [Formula.isClosed_iff.mp (hsol'_prop ⟨X, hlt⟩).2.1] at hYfv
        exact hYfv
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases hi : i.1 < m
        · simp only [bekicSolve, hi, ↓reduceDIte]
          exact ⟨(hsol'_prop ⟨i.1, hi⟩).1, (hsol'_prop ⟨i.1, hi⟩).2.1, fun Y _ ↦ lt_or_ge Y (m + 1)⟩
        · simp only [bekicSolve, hi, ↓reduceDIte]
          exact ⟨hsol_last_nf, hsol_last_cl, fun Y _ ↦ lt_or_ge Y (m + 1)⟩
      · -- Semantics via `bekic_lfp`!
        let e : (Fin (m + 1) → Set ℕ) ≃o ((Fin m → Set ℕ) × Set ℕ) :=
          { toFun := fun X ↦ (fun i ↦ X i.castSucc, X ⟨m, Nat.lt_succ_self m⟩)
            invFun := fun p i ↦ if h : i.1 < m then p.1 ⟨i.1, h⟩ else p.2
            left_inv := fun X ↦ funext fun i ↦ by
              by_cases h : i.1 < m
              · simp [h, Fin.castSucc]
              · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
                subst him; simp
            right_inv := fun ⟨X, S⟩ ↦
              Prod.ext (funext fun i ↦ by simp [Fin.castSucc, i.2]) (by simp)
            map_rel_iff' := by
              intro X Y
              constructor
              · rintro ⟨h1, h2⟩ i
                by_cases h : i.1 < m
                · exact h1 ⟨i.1, h⟩
                · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
                  subst him; exact h2
              · intro h
                exact ⟨fun i ↦ h i.castSucc, h ⟨m, Nat.lt_succ_self m⟩⟩ }
        have hmono_phi : ∀ (φ : Formula α ℕ), φ.IsNegFree →
            Monotone (fun p : (Fin m → Set ℕ) × Set ℕ ↦
              Formula.sem w (updateEnv (updateFin m (fun _ ↦ ∅) p.1) m p.2) φ) := by
          intro φ hφ ⟨X₁, S₁⟩ ⟨X₂, S₂⟩ ⟨hX, hS⟩
          have h1 : Formula.sem w (updateEnv (updateFin m (fun _ ↦ ∅) X₁) m S₁) φ ⊆
              Formula.sem w (updateEnv (updateFin m (fun _ ↦ ∅) X₁) m S₂) φ :=
            Formula.sem_mono_signed.1 _ S₁ S₂ hS (Formula.not_signedOccurs_false_of_isNegFree hφ)
          have h2 : Formula.sem w (updateEnv (updateFin m (fun _ ↦ ∅) X₁) m S₂) φ ⊆
              Formula.sem w (updateEnv (updateFin m (fun _ ↦ ∅) X₂) m S₂) φ := by
            have hstep : ∀ (t : ℕ) (env : ℕ → Set ℕ),
                (∀ Z < t, env Z ⊆ updateEnv (updateFin m (fun _ ↦ ∅) X₂) m S₂ Z) →
                (∀ Z ≥ t, env Z = updateEnv (updateFin m (fun _ ↦ ∅) X₂) m S₂ Z) →
                Formula.sem w env φ ⊆
                  Formula.sem w (updateEnv (updateFin m (fun _ ↦ ∅) X₂) m S₂) φ := by
              intro t
              induction t with
              | zero =>
                intro env _ hge
                have : env = updateEnv (updateFin m (fun _ ↦ ∅) X₂) m S₂ :=
                  funext fun Z ↦ hge Z (Nat.zero_le Z)
                rw [this]
              | succ t iht =>
                intro env hlt hge
                let env' := updateEnv env t (updateEnv (updateFin m (fun _ ↦ ∅) X₂) m S₂ t)
                have ha : Formula.sem w env φ ⊆ Formula.sem w env' φ := by
                  have hself : updateEnv env t (env t) = env := by
                    funext Z
                    by_cases hZ : Z = t
                    · subst hZ; simp
                    · simp [updateEnv_of_ne _ _ hZ]
                  conv_lhs => rw [← hself]
                  exact Formula.sem_mono_signed.1 env (env t) _
                    (hlt t (Nat.lt_succ_self t)) (Formula.not_signedOccurs_false_of_isNegFree hφ)
                have hb : Formula.sem w env' φ ⊆
                    Formula.sem w (updateEnv (updateFin m (fun _ ↦ ∅) X₂) m S₂) φ := by
                  apply iht env'
                  · intro Z hZ
                    have hne : Z ≠ t := by omega
                    simpa [env', updateEnv_of_ne _ _ hne] using hlt Z (Nat.lt_succ_of_lt hZ)
                  · intro Z hZ
                    by_cases hZt : Z = t
                    · subst hZt; simp [env']
                    · simp [env', updateEnv_of_ne _ _ hZt, hge Z (by omega)]
                exact ha.trans hb
            exact hstep m (updateEnv (updateFin m (fun _ ↦ ∅) X₁) m S₂)
              (fun Z hZ ↦ by
                have hne : Z ≠ m := by omega
                simpa [updateEnv_of_ne _ _ hne, updateFin_lt _ _ hZ] using hX ⟨Z, hZ⟩)
              (fun Z hZ ↦ by
                by_cases hZm : Z = m
                · subst hZm; simp
                · simp [updateEnv_of_ne _ _ hZm, updateFin_ge _ _ (by omega : m ≤ Z)])
          exact h1.trans h2
        let f : (Fin m → Set ℕ) × Set ℕ →o (Fin m → Set ℕ) :=
          ⟨fun p i ↦ Formula.sem w (updateEnv (updateFin m (fun _ ↦ ∅) p.1) m p.2) (eqs i.castSucc),
            fun _ _ hp i ↦ hmono_phi (eqs i.castSucc) (hnf i.castSucc) hp⟩
        let g : (Fin m → Set ℕ) × Set ℕ →o Set ℕ :=
          ⟨fun p ↦ Formula.sem w (updateEnv (updateFin m (fun _ ↦ ∅) p.1) m p.2)
              (eqs ⟨m, Nat.lt_succ_self m⟩),
            hmono_phi (eqs ⟨m, Nat.lt_succ_self m⟩) (hnf ⟨m, Nat.lt_succ_self m⟩)⟩
        have hbekic := bekic_lfp f g
        dsimp only at hbekic
        let g_of : (Fin m → Set ℕ) → (Set ℕ →o Set ℕ) := fun a ↦
          ⟨fun b ↦ g (a, b), fun _ _ hb ↦ g.monotone ⟨le_rfl, hb⟩⟩
        let g_star : (Fin m → Set ℕ) →o Set ℕ :=
          ⟨fun a ↦ OrderHom.lfp (g_of a), fun a₁ a₂ ha ↦ by
            have h1 : g (a₁, OrderHom.lfp (g_of a₂)) ≤ g (a₂, OrderHom.lfp (g_of a₂)) :=
              g.monotone ⟨ha, le_rfl⟩
            exact OrderHom.lfp_le (g_of a₁) (h1.trans (le_of_eq (OrderHom.map_lfp (g_of a₂))))⟩
        let f_star : (Fin m → Set ℕ) →o (Fin m → Set ℕ) :=
          ⟨fun a ↦ f (a, g_star a), fun a₁ a₂ ha ↦ f.monotone ⟨ha, g_star.monotone ha⟩⟩
        let hprod : (Fin m → Set ℕ) × Set ℕ →o (Fin m → Set ℕ) × Set ℕ :=
          ⟨fun p ↦ (f p, g p), fun _ _ hp ↦ ⟨f.monotone hp, g.monotone hp⟩⟩
        have hgstar_eq : ∀ X : Fin m → Set ℕ,
            g_star X = Formula.sem w (updateFin m (fun _ ↦ ∅) X) ψ_last := by
          intro X
          have hpos : Formula.IsPositiveIn m (eqs ⟨m, Nat.lt_succ_self m⟩) :=
            Formula.isPositiveIn_iff.mpr
              (Formula.not_signedOccurs_false_of_isNegFree (hnf ⟨m, Nat.lt_succ_self m⟩))
          change OrderHom.lfp (g_of X) = Formula.sem w (updateFin m (fun _ ↦ ∅) X) ψ_last
          rw [Formula.sem_fp_mu_eq_lfp hpos]
          congr 1
          apply OrderHom.ext
          funext S
          simp [g_of, g]
        have hfstar_eq : ∀ (X : Fin m → Set ℕ) (i : Fin m),
            f_star X i = Formula.sem w (updateFin m (fun _ ↦ ∅) X) (eqs' i) := by
          intro X i
          change Formula.sem w (updateEnv (updateFin m (fun _ ↦ ∅) X) m (g_star X))
            (eqs i.castSucc) = Formula.sem w (updateFin m (fun _ ↦ ∅) X)
              (Formula.subst m ψ_last (eqs i.castSucc))
          rw [Formula.subst_eq_substEnv, Formula.sem_substEnv_of_avoid (hsubst_avoid_eqs i),
            hgstar_eq]
          apply Formula.sem_congr_env
          intro Z _
          by_cases hZm : Z = m
          · rw [hZm]; simp
          · simp [updateEnv_of_ne _ _ hZm]
        have hlfp_fstar : (fun i ↦ Formula.semClosed w (sol' i)) = OrderHom.lfp f_star := by
          rw [hsol'_lfp]
          congr 1
          apply OrderHom.ext
          funext X i
          exact (hfstar_eq X i).symm
        have hsol_last_sem : Formula.semClosed w sol_last = g_star (OrderHom.lfp f_star) := by
          rw [Formula.semClosed_eq, Formula.sem_substEnv_of_avoid hsubst_avoid_last, hgstar_eq,
            ← hlfp_fstar]
          apply Formula.sem_congr_env
          intro X hX
          have hlt : X < m := hψ_fv hX
          rw [updateFin_lt _ _ hlt, updateFin_lt _ _ hlt, ← Formula.semClosed_eq]
        have hupd_eq : ∀ X : Fin (m + 1) → Set ℕ,
            updateEnv (updateFin m (fun _ ↦ ∅) (e X).1) m (e X).2 =
              updateFin (m + 1) (fun _ ↦ ∅) X := by
          intro X
          funext Z
          by_cases hZm : Z = m
          · rw [hZm]
            simp [e, updateFin_lt _ _ (Nat.lt_succ_self m)]
          · by_cases hZlt : Z < m
            · simp [e, updateEnv_of_ne _ _ hZm, updateFin_lt _ _ hZlt,
                updateFin_lt _ _ (Nat.lt_succ_of_lt hZlt), Fin.castSucc]
            · have hge : m + 1 ≤ Z := by omega
              simp [updateEnv_of_ne _ _ hZm, updateFin_ge _ _ (by omega : m ≤ Z),
                updateFin_ge _ _ hge]
        intro H
        have hconj : ∀ X : Fin (m + 1) → Set ℕ, e (H X) = hprod (e X) := by
          intro X
          apply Prod.ext
          · funext i
            change Formula.sem w (updateFin (m + 1) (fun _ ↦ ∅) X) (eqs i.castSucc) =
              Formula.sem w (updateEnv (updateFin m (fun _ ↦ ∅) (e X).1) m (e X).2) (eqs i.castSucc)
            rw [hupd_eq X]
          · change Formula.sem w (updateFin (m + 1) (fun _ ↦ ∅) X) (eqs ⟨m, Nat.lt_succ_self m⟩) =
              Formula.sem w (updateEnv (updateFin m (fun _ ↦ ∅) (e X).1) m (e X).2)
                (eqs ⟨m, Nat.lt_succ_self m⟩)
            rw [hupd_eq X]
        have hlfp_e : e (OrderHom.lfp H) = OrderHom.lfp hprod := by
          apply le_antisymm
          · have h1 : H (e.symm (OrderHom.lfp hprod)) ≤ e.symm (OrderHom.lfp hprod) := by
              rw [← e.le_iff_le, e.apply_symm_apply, hconj, e.apply_symm_apply]
              exact le_of_eq (OrderHom.map_lfp hprod)
            have h2 := OrderHom.lfp_le H h1
            exact (e.monotone h2).trans (le_of_eq (e.apply_symm_apply _))
          · apply OrderHom.lfp_le hprod
            rw [← hconj]
            exact e.monotone (le_of_eq (OrderHom.map_lfp H))
        apply e.injective
        rw [hlfp_e, hbekic]
        apply Prod.ext
        · funext i
          change Formula.semClosed w (bekicSolve (m + 1) eqs i.castSucc) = OrderHom.lfp f_star i
          simp only [bekicSolve, Fin.val_castSucc, i.2, ↓reduceDIte]
          exact congrFun hlfp_fstar i
        · change Formula.semClosed w (bekicSolve (m + 1) eqs ⟨m, Nat.lt_succ_self m⟩) = _
          simp only [bekicSolve, lt_irrefl, ↓reduceDIte]
          exact hsol_last_sem
      · -- Unfolding depth bound!
        intro n D hD
        have hψ_bdd : ∀ (B : ℕ) (env : ℕ → Set ℕ),
            (∀ q : Fin m, env q.1 ⊆ S_bdd B ⟨q.1, by omega⟩) →
            Formula.sem w env (ψ_last.unfold n) ⊆ S_bdd (B + n * D) ⟨m, by omega⟩ := by
          intro B env henv
          rw [Formula.sem_unfold_fp, FixpointOp.initSet_mu]
          have hiter : ∀ t : ℕ,
              (fun S ↦ Formula.sem w (updateEnv env m S)
                ((eqs ⟨m, Nat.lt_succ_self m⟩).unfold n))^[t] ∅ ⊆
                S_bdd (B + t * D) ⟨m, by omega⟩ := by
            intro t
            induction t with
            | zero => exact Set.empty_subset _
            | succ t iht =>
              rw [Function.iterate_succ_apply']
              have hstep := hD ⟨m, Nat.lt_succ_self m⟩ (B + t * D)
                (updateEnv env m ((fun S ↦ Formula.sem w (updateEnv env m S)
                  ((eqs ⟨m, Nat.lt_succ_self m⟩).unfold n))^[t] ∅))
                (fun q ↦ by
                  by_cases hqm : q.1 = m
                  · have hfin : (⟨q.1, by omega⟩ : Fin k) = ⟨m, by omega⟩ := Fin.ext hqm
                    rw [hfin]
                    simpa [hqm] using iht
                  · have hlt : q.1 < m := by omega
                    rw [updateEnv_of_ne _ _ hqm]
                    exact (henv ⟨q.1, hlt⟩).trans (hS_mono (Nat.le_add_right B (t * D)) _))
              have heq_idx : B + t * D + D = B + (t + 1) * D := by
                rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
              rwa [heq_idx] at hstep
          exact hiter n
        have heqs'_bdd : ∀ (i : Fin m) (B : ℕ) (env : ℕ → Set ℕ),
            (∀ q : Fin m, env q.1 ⊆ S_bdd B ⟨q.1, by omega⟩) →
            Formula.sem w env ((eqs' i).unfold n) ⊆ S_bdd (B + D * (n + 1)) ⟨i.1, by omega⟩ := by
          intro i B env henv
          simp only [eqs', Formula.subst_eq_substEnv]
          rw [Formula.unfold_substEnv_of_avoid (hsubst_avoid_eqs i)]
          have hbf : ((eqs i.castSucc).unfold n).boundVars = ∅ :=
            Formula.boundVars_eq_empty_of_isFixpointFree (Formula.isFixpointFree_unfold n _)
          rw [Formula.sem_substEnv_of_avoid (by
            intro _ _ _ Y hY; rw [hbf] at hY; exact False.elim hY)]
          have hsub := hD i.castSucc (B + n * D)
            (fun X ↦ Formula.sem w env ((updateEnv Formula.var m ψ_last X).unfold n))
            (fun q ↦ by
              by_cases hqm : q.1 = m
              · have hfin : (⟨q.1, by omega⟩ : Fin k) = ⟨m, by omega⟩ := Fin.ext hqm
                rw [hfin]
                simpa [hqm] using hψ_bdd B env henv
              · have hlt : q.1 < m := by omega
                rw [updateEnv_of_ne _ _ hqm]
                simp only [Formula.unfold_var, Formula.sem_var]
                exact (henv ⟨q.1, hlt⟩).trans (hS_mono (Nat.le_add_right B (n * D)) _))
          have hidx : B + n * D + D = B + D * (n + 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n D, Nat.add_assoc]
          rwa [hidx] at hsub
        obtain ⟨R', hsol'_step⟩ := hsol'_bdd n (D * (n + 1)) heqs'_bdd
        refine ⟨R' + n * D, fun i ↦ ?_⟩
        by_cases hi : i.1 < m
        · simp only [bekicSolve, hi, ↓reduceDIte]
          exact (hsol'_step ⟨i.1, hi⟩).trans (hS_mono (Nat.le_add_right R' (n * D)) _)
        · simp only [bekicSolve, hi, ↓reduceDIte]
          have him : i.1 = m := by omega
          rw [Formula.semClosed_eq, Formula.unfold_substEnv_of_avoid hsubst_avoid_last]
          have hbf : (ψ_last.unfold n).boundVars = ∅ :=
            Formula.boundVars_eq_empty_of_isFixpointFree (Formula.isFixpointFree_unfold n _)
          rw [Formula.sem_substEnv_of_avoid (by
            intro _ _ _ Y hY; rw [hbf] at hY; exact False.elim hY)]
          have h1 := hψ_bdd R'
            (fun X ↦ Formula.sem w (fun _ ↦ ∅) ((updateFin m Formula.var sol' X).unfold n))
            (fun q ↦ by
              rw [updateFin_lt _ _ q.2, ← Formula.semClosed_eq]
              exact hsol'_step q)
          have hfin_eq : (⟨i.1, by omega⟩ : Fin k) = ⟨m, by omega⟩ := Fin.ext him
          rwa [hfin_eq]
  have heqA_nf : ∀ q : Fin k, (eqA q).IsNegFree := fun q ↦ by
    by_cases hq : q ∈ A.final
    · simp [eqA, hq]
    · simp only [eqA, hq, ↓reduceIte]
      refine bigOr_isNegFree fun ψ hψ ↦ ?_
      rw [List.mem_map] at hψ
      obtain ⟨a, _, rfl⟩ := hψ
      exact Formula.isNegFree_and_iff.mpr
        ⟨Formula.isNegFree_atom a, (Formula.isNegFree_next_iff _).mpr (Formula.isNegFree_var _)⟩
  have heqA_fv : ∀ q : Fin k, (eqA q).freeVars ⊆ {Y | Y < k} := fun q ↦ by
    by_cases hq : q ∈ A.final
    · simp [eqA, hq]
    · simp only [eqA, hq, ↓reduceIte]
      refine bigOr_freeVars_subset fun ψ hψ ↦ ?_
      rw [List.mem_map] at hψ
      obtain ⟨a, _, rfl⟩ := hψ
      intro Z hZ
      simp only [Formula.freeVars_and, Formula.freeVars_atom, Formula.freeVars_next,
        Formula.freeVars_var, Set.empty_union, Set.mem_singleton_iff] at hZ
      subst hZ
      exact (A.step q a).2
  have heqA_ff : ∀ q : Fin k, (eqA q).IsFixpointFree := fun q ↦ by
    by_cases hq : q ∈ A.final
    · simp [eqA, hq]
    · simp only [eqA, hq, ↓reduceIte]
      refine bigOr_isFixpointFree fun ψ hψ ↦ ?_
      rw [List.mem_map] at hψ
      obtain ⟨a, _, rfl⟩ := hψ
      exact Formula.isFixpointFree_and_iff.mpr
        ⟨Formula.isFixpointFree_atom a,
          (Formula.isFixpointFree_next_iff _).mpr (Formula.isFixpointFree_var _)⟩
  have heqA_bv : ∀ q : Fin k, (eqA q).boundVars ⊆ {Y | k ≤ Y} := fun q ↦ by
    rw [Formula.boundVars_eq_empty_of_isFixpointFree (heqA_ff q)]
    exact Set.empty_subset _
  obtain ⟨hsol_prop, hsol_lfp, hsol_bdd⟩ := hsolve_spec k le_rfl eqA heqA_nf heqA_fv heqA_bv
  have hsol_sem_eq : (fun q ↦ Formula.semClosed w (bekicSolve k eqA q)) =
      fun q ↦ {i : ℕ | A.HasFiniteRunFrom q (w.drop i)} := by
    rw [hsol_lfp, ← hlfp_FA]
    congr 1
    apply OrderHom.ext
    funext X q
    change Formula.sem w (updateFin k (fun _ ↦ ∅) X) (eqA q) = F_A X q
    rw [heqA_sem]
    have hfun : (fun r : Fin k ↦ updateFin k (fun _ ↦ ∅) X r.1) = X :=
      funext fun r ↦ updateFin_lt _ _ r.2
    rw [hfun]
  let φ_init := bekicSolve k eqA A.init
  have hwf_init : φ_init.WellFormed := Formula.wellFormed_of_isNegFree (hsol_prop A.init).1
  have hcl_init : φ_init.IsClosed := (hsol_prop A.init).2.1
  obtain ⟨n, hn⟩ := hasFiniteConvergence_iff.mp hconv φ_init hwf_init hcl_init
  obtain ⟨R, hR⟩ := hsol_bdd n 1 (fun q B env henv ↦ by
    rw [Formula.unfold_eq_self_of_isFixpointFree (heqA_ff q), heqA_sem]
    exact hFA_S B (fun r ↦ env r.1) henv q)
  rw [TrivialAutomaton.hasBoundedRuns_iff]
  refine ⟨R, fun i j hstop ↦ ?_⟩
  have hstop' := TrivialAutomaton.stopsAt_iff.mp hstop
  have hmem : i ∈ Formula.semClosed w φ_init := by
    have hfun := congrFun hsol_sem_eq A.init
    rw [hfun]
    exact TrivialAutomaton.hasFiniteRunFrom_iff.mpr ⟨j, hstop'⟩
  rw [← equivToUnfolding_iff.mp hn n le_rfl] at hmem
  obtain ⟨j', hj'R, hstop''⟩ := hR A.init hmem
  exact (hstop'.unique hstop'').le.trans hj'R

end Papers.arxiv_2607_08181

