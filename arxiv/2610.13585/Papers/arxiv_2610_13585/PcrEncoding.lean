module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Petrović, "How far is
   Kolmogorov-Loveland randomness from Martin-Löf randomness?", arXiv:2610.13585 (v1),
   https://arxiv.org/abs/2610.13585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13585.PcrRepair

/-!
# No Computable Encoding for Partially Computably Random Sequences (`arXiv:2610.13585v1`)

Formalizes the remainder of Section 3 (`L302-366`) and Theorem 3.1 (`\label{thm_no_E_for_PCR}`,
`L193-195`) of Tomislav Petrović, *"How far is Kolmogorov-Loveland randomness from Martin-Löf
randomness?"* (`arXiv:2610.13585v1`). Using the repaired stopped-martingale recursion
`repairedFQ`, constructs a good sequence `goodSeq E`, limiting Cantor sequences
`(goodAlpha E, goodBeta E)` satisfying `goodBeta E ∈ E.seqImage (goodAlpha E)` and
`IsPartiallyComputablyRandom (goodBeta E)`, and a lower semicomputable semimeasure
`gammaSemimeasure E` whose capital wins on `goodAlpha E`, establishing `thm_no_E_for_PCR`.

## Main declarations

- `goodSeq`, `goodPrefix`, `goodA`, `goodB`, `goodQs`, `goodAlpha`, `goodBeta`: good sequence and
  limiting pair `(α, β)`.
- `goodBeta_mem_encoding`, `goodBeta_isPartiallyComputablyRandom`: `\beta ∈ E(\alpha)` and `\beta`
  is partially computably random (`L311-319`).
- `strSeqWeight`, `gamma`, `gammaSemimeasure`, `gamma_isLowerSemicomputableSemimeasure`: weight
  `w`, lower semicomputable semimeasure `γ` (`L322-355`).
- `goodAlpha_not_isMartinLofRandom`: `\alpha` is non-Martin-Löf random (`L357-363`).
- `thm_no_E_for_PCR`: Theorem 3.1 (`L193-195`).
-/

public section

namespace Papers.arxiv_2610_13585

open Computability
open scoped Topology

section GoodSequenceAndPair

private noncomputable def goodPrefixAux (E : Encoding) :
    (n : ℕ) → { x : List (List Bool) // x.length = n ∧ RepairedAllH E enumRatMeasure x }
  | 0 => ⟨[], rfl, repairedAllH_iff.mpr fun _ hk1 hk2 ↦ by simp at hk2; omega⟩
  | n + 1 =>
    let prev := goodPrefixAux E n
    let s := Classical.choose (repaired_cl_H prev.2.2)
    ⟨prev.1 ++ [s], by simp [prev.2.1], repairedAllH_iff.mpr fun k hk1 hk2 ↦ by
      rw [List.length_append, List.length_singleton] at hk2
      rcases lt_or_eq_of_le hk2 with hlt | heq
      · have hkn : k ≤ prev.1.length := Nat.le_of_lt_succ hlt
        rw [List.take_append_of_le_length hkn]
        exact repairedAllH_iff.mp prev.2.2 k hk1 hkn
      · rw [heq, List.take_of_length_le (by simp [prev.2.1])]
        exact Classical.choose_spec (repaired_cl_H prev.2.2)⟩

/-- `n`-th string `s_n` of the good infinite sequence `χ` (`L304-306`). -/
noncomputable def goodSeq (E : Encoding) (n : ℕ) : List Bool :=
  Classical.choose (repaired_cl_H (goodPrefixAux E n).2.2)

/-- `n`-element prefix `χ[0:n]` of the good sequence (`L305`). -/
noncomputable def goodPrefix (E : Encoding) (n : ℕ) : List (List Bool) :=
  (goodPrefixAux E n).1

@[simp, grind =]
lemma goodPrefix_zero (E : Encoding) : goodPrefix E 0 = [] := by
  rw [goodPrefix, goodPrefixAux]

@[simp, grind =]
lemma goodPrefix_succ (E : Encoding) (n : ℕ) :
    goodPrefix E (n + 1) = goodPrefix E n ++ [goodSeq E n] := by
  rw [goodPrefix, goodPrefixAux, goodSeq]; rfl

@[simp, grind =]
lemma goodPrefix_length (E : Encoding) (n : ℕ) : (goodPrefix E n).length = n :=
  (goodPrefixAux E n).2.1

lemma repairedAllH_goodPrefix (E : Encoding) (n : ℕ) :
    RepairedAllH E enumRatMeasure (goodPrefix E n) :=
  (goodPrefixAux E n).2.2

private lemma goodFQ_dom (E : Encoding) (n : ℕ) :
    (repairedFQ E enumRatMeasure (goodPrefix E n)).Dom := by
  obtain ⟨a, b, qs, hfq, -⟩ := repaired_cl_indstep (repairedAllH_goodPrefix E n)
  exact Part.dom_iff_mem.mpr ⟨((a, b), qs), hfq⟩

private noncomputable def goodState (E : Encoding) (n : ℕ) : (List Bool × List Bool) × List ℚ :=
  (repairedFQ E enumRatMeasure (goodPrefix E n)).get (goodFQ_dom E n)

/-- First output word `a_n` of `repairedFQ` on `goodPrefix E n` (`L307`). -/
noncomputable def goodA (E : Encoding) (n : ℕ) : List Bool := (goodState E n).1.1

/-- Second output word `b_n` of `repairedFQ` on `goodPrefix E n` (`L307`). -/
noncomputable def goodB (E : Encoding) (n : ℕ) : List Bool := (goodState E n).1.2

/-- Weight list `Q(χ[0:n])` of `repairedFQ` on `goodPrefix E n` (`L221`, `L305`). -/
noncomputable def goodQs (E : Encoding) (n : ℕ) : List ℚ := (goodState E n).2

private lemma goodState_mem (E : Encoding) (n : ℕ) :
    ((goodA E n, goodB E n), goodQs E n) ∈ repairedFQ E enumRatMeasure (goodPrefix E n) :=
  Part.get_mem (goodFQ_dom E n)

private lemma goodState_zero (E : Encoding) :
    ((goodA E 0, goodB E 0), goodQs E 0) = (([], []), []) := by
  have h := goodState_mem E 0
  rwa [goodPrefix_zero, repairedFQ_nil, Part.mem_some_iff] at h

@[simp, grind =] lemma goodA_zero (E : Encoding) : goodA E 0 = [] :=
  (Prod.mk.inj (Prod.mk.inj (goodState_zero E)).1).1

@[simp, grind =] lemma goodB_zero (E : Encoding) : goodB E 0 = [] :=
  (Prod.mk.inj (Prod.mk.inj (goodState_zero E)).1).2

@[simp, grind =] lemma goodQs_zero (E : Encoding) : goodQs E 0 = [] :=
  (Prod.mk.inj (goodState_zero E)).2

private lemma goodState_step (E : Encoding) (n : ℕ) :
    ∃ q : ℚ, goodQs E (n + 1) = goodQs E n ++ [q] ∧
      (goodSeq E n ≠ [] → q = 0) ∧ (goodSeq E n = [] → 0 < q) ∧
      goodA E n <+: goodA E (n + 1) ∧
      (goodA E (n + 1)).length = (goodA E n).length + (2 * (goodSeq E n).length + 2) ∧
      goodB E n ++ goodSeq E n <+: goodB E (n + 1) ∧
      (goodB E n).length < (goodB E (n + 1)).length ∧
      PiNat.wordCylinder (goodB E (n + 1)) ⊆ E.set (goodA E (n + 1)) ∧
      ∃ c ∈ repairedWeightedCap enumRatMeasure (goodQs E (n + 1)) (goodB E (n + 1)), c < 2 := by
  have h := goodState_mem E (n + 1); rw [goodPrefix_succ] at h
  obtain ⟨a₀, b₀, qs₀, q, h₀, hqs, hsne, hsem, ha, hal, hb, hbl, hsub, hcap⟩ :=
    repairedFQ_append_singleton_inv h
  rcases Part.mem_unique (goodState_mem E n) h₀ with heq
  rcases Prod.mk.inj heq with ⟨hmk, rfl⟩; rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
  exact ⟨q, hqs, hsne, hsem, ha, hal, hb, hbl, hsub, hcap⟩

private lemma goodA_isPrefix_succ (E : Encoding) (n : ℕ) : goodA E n <+: goodA E (n + 1) :=
  (goodState_step E n).choose_spec.2.2.2.1

private lemma goodA_length_succ (E : Encoding) (n : ℕ) :
    (goodA E (n + 1)).length = (goodA E n).length + (2 * (goodSeq E n).length + 2) :=
  (goodState_step E n).choose_spec.2.2.2.2.1

private lemma goodB_isPrefix_succ (E : Encoding) (n : ℕ) : goodB E n <+: goodB E (n + 1) :=
  (List.prefix_append _ (goodSeq E n)).trans (goodState_step E n).choose_spec.2.2.2.2.2.1

private lemma goodB_length_lt_succ (E : Encoding) (n : ℕ) :
    (goodB E n).length < (goodB E (n + 1)).length :=
  (goodState_step E n).choose_spec.2.2.2.2.2.2.1

private lemma prefix_of_step {α : Type*} (f : ℕ → List α) (hstep : ∀ k, f k <+: f (k + 1))
    {m n : ℕ} (hmn : m ≤ n) : f m <+: f n := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact List.prefix_rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hmn with hlt | rfl
    · exact (ih (Nat.le_of_lt_succ hlt)).trans (hstep n)
    · exact List.prefix_rfl

private lemma goodA_isPrefix_of_le (E : Encoding) {m n : ℕ} (hmn : m ≤ n) :
    goodA E m <+: goodA E n := prefix_of_step (goodA E) (goodA_isPrefix_succ E) hmn

private lemma goodB_isPrefix_of_le (E : Encoding) {m n : ℕ} (hmn : m ≤ n) :
    goodB E m <+: goodB E n := prefix_of_step (goodB E) (goodB_isPrefix_succ E) hmn

private lemma goodQs_isPrefix_of_le (E : Encoding) {m n : ℕ} (hmn : m ≤ n) :
    goodQs E m <+: goodQs E n :=
  prefix_of_step (goodQs E) (fun k ↦ by
    obtain ⟨q, hqs, -⟩ := goodState_step E k; exact hqs ▸ List.prefix_append _ _) hmn

private lemma two_mul_le_goodA_length (E : Encoding) (n : ℕ) : 2 * n ≤ (goodA E n).length := by
  induction n with | zero => simp | succ n ih => rw [goodA_length_succ]; omega

private lemma le_goodB_length (E : Encoding) (n : ℕ) : n ≤ (goodB E n).length := by
  induction n with | zero => simp | succ n ih => have := goodB_length_lt_succ E n; omega

private lemma goodQs_length (E : Encoding) (n : ℕ) : (goodQs E n).length = n := by
  induction n with
  | zero => simp
  | succ n ih => obtain ⟨q, hqs, -⟩ := goodState_step E n; simp [hqs, ih]

private lemma good_ca (E : Encoding) (n : ℕ) :
    (∃ c ∈ repairedWeightedCap enumRatMeasure (goodQs E n) (goodB E n), c < 2) ∧
      PiNat.wordCylinder (goodB E n) ⊆ E.set (goodA E n) := by
  obtain ⟨a, b, qs, hfq, hca⟩ := repaired_cl_indstep (repairedAllH_goodPrefix E n)
  rcases Part.mem_unique (goodState_mem E n) hfq with heq
  rcases Prod.mk.inj heq with ⟨hmk, rfl⟩; rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩; exact hca

/-- Limiting Cantor sequence `α` with `goodA E n <+: α` for all `n` (`L308-309`). -/
noncomputable def goodAlpha (E : Encoding) (k : ℕ) : Bool := (goodA E (k + 1)).getD k false

/-- Limiting Cantor sequence `β` with `goodB E n <+: β` for all `n` (`L308-309`). -/
noncomputable def goodBeta (E : Encoding) (k : ℕ) : Bool := (goodB E (k + 1)).getD k false

lemma goodAlpha_def (E : Encoding) (k : ℕ) :
    goodAlpha E k = (goodA E (k + 1)).getD k false := by rfl

lemma goodBeta_def (E : Encoding) (k : ℕ) :
    goodBeta E k = (goodB E (k + 1)).getD k false := by rfl

private lemma prefixWord_of_prefix_tower (f : ℕ → List Bool)
    (hstep : ∀ k, f k <+: f (k + 1)) (hlen : ∀ k, k ≤ (f k).length) (n : ℕ) :
    prefixWord (fun k ↦ (f (k + 1)).getD k false) (f n).length = f n := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [getElem_prefixWord]
  have hi1 : i < (f (i + 1)).length := by have := hlen (i + 1); omega
  have h1 := (prefix_of_step f hstep (le_max_right n (i + 1))).getElem (i := i) hi1
  have h2 := (prefix_of_step f hstep (le_max_left n (i + 1))).getElem (i := i) (by simpa using hi)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
  exact h1.trans h2.symm

private lemma prefixWord_goodAlpha_eq (E : Encoding) (n : ℕ) :
    prefixWord (goodAlpha E) (goodA E n).length = goodA E n := by
  have heq : goodAlpha E = fun k ↦ (goodA E (k + 1)).getD k false := funext (goodAlpha_def E)
  rw [heq]
  exact prefixWord_of_prefix_tower (goodA E) (goodA_isPrefix_succ E)
    (fun k ↦ by have := two_mul_le_goodA_length E k; omega) n

private lemma prefixWord_goodBeta_eq (E : Encoding) (n : ℕ) :
    prefixWord (goodBeta E) (goodB E n).length = goodB E n := by
  have heq : goodBeta E = fun k ↦ (goodB E (k + 1)).getD k false := funext (goodBeta_def E)
  rw [heq]
  exact prefixWord_of_prefix_tower (goodB E) (goodB_isPrefix_succ E) (le_goodB_length E) n

private lemma prefixWord_isPrefix_of_le (X : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    prefixWord X m <+: prefixWord X n := by
  rw [List.prefix_iff_getElem?]
  intro i hi
  rw [length_prefixWord] at hi
  have hin : i < (prefixWord X n).length := by rw [length_prefixWord]; omega
  rw [List.getElem?_eq_getElem hin, getElem_prefixWord, getElem_prefixWord]

private lemma eq_of_isPrefix_same_length {α : Type*} {a b c : List α}
    (hac : a <+: c) (hbc : b <+: c) (hlen : a.length = b.length) : a = b := by
  obtain ⟨t₁, rfl⟩ := hac
  obtain ⟨t₂, h2⟩ := hbc
  have htake := congr_arg (List.take a.length) h2
  rw [List.take_left, hlen, List.take_left] at htake
  exact htake.symm

/-- **Claim (`L311-319`, part 1)**: `goodBeta E ∈ E.seqImage (goodAlpha E)`. -/
theorem goodBeta_mem_encoding (E : Encoding) : goodBeta E ∈ E.seqImage (goodAlpha E) := by
  rw [Encoding.mem_seqImage_iff]
  intro m
  have hm : m ≤ (goodA E m).length := by have := two_mul_le_goodA_length E m; omega
  have hpref : prefixWord (goodAlpha E) m <+: goodA E m := by
    rw [← prefixWord_goodAlpha_eq E m]
    exact prefixWord_isPrefix_of_le (goodAlpha E) hm
  have hβ : goodBeta E ∈ PiNat.wordCylinder (goodB E m) :=
    mem_wordCylinder_iff_prefixWord.mpr (prefixWord_goodBeta_eq E m)
  exact E.set_subset_of_isPrefix hpref ((good_ca E m).2 hβ)

/-- **Claim (`L311-319`, part 2)**: `goodBeta E` is partially computably random. -/
theorem goodBeta_isPartiallyComputablyRandom (E : Encoding) :
    IsPartiallyComputablyRandom (goodBeta E) := by
  refine isPartiallyComputablyRandom_of_forall_enumRatMeasure_bdd fun e ↦ ?_
  by_cases hs : goodSeq E e = []
  · right
    obtain ⟨q, hqs, _, hsem, _⟩ := goodState_step E e
    have hq_pos : 0 < q := hsem hs
    refine ⟨((2 / q : ℚ) : ℝ), fun n r hr ↦ ?_⟩
    exact_mod_cast (by
      by_contra! hgt
      let m := max (e + 1) n
      have hnm : n ≤ (goodB E m).length :=
        (le_max_right (e + 1) n).trans (le_goodB_length E m)
      have hpref_n : prefixWord (goodBeta E) n <+: goodB E m := by
        rw [← prefixWord_goodBeta_eq E m]
        exact prefixWord_isPrefix_of_le (goodBeta E) hnm
      obtain ⟨sm, hsm, hsm_ge⟩ :=
        le_stoppedCap_of_capital_ge hpref_n hr (le_of_lt hgt)
      obtain ⟨c, hc, hc2⟩ := (good_ca E m).1
      have hqs_pref : goodQs E (e + 1) <+: goodQs E m := goodQs_isPrefix_of_le E (le_max_left _ _)
      have hdom_m : (repairedWeightedCap enumRatMeasure (goodQs E m) (goodB E m)).Dom :=
        Part.dom_iff_mem.mpr ⟨c, hc⟩
      obtain ⟨c₁, hc₁⟩ : ∃ c₁,
          c₁ ∈ repairedWeightedCap enumRatMeasure (goodQs E (e + 1)) (goodB E m) := by
        obtain ⟨t, ht⟩ := hqs_pref
        rw [← ht] at hdom_m
        clear ht
        induction t using List.reverseRecOn with
        | nil => rw [List.append_nil] at hdom_m; exact Part.dom_iff_mem.mp hdom_m
        | append_singleton u q' ih =>
          obtain ⟨c', hc'⟩ := Part.dom_iff_mem.mp hdom_m
          rw [← List.append_assoc, repairedWeightedCap_append_singleton, Part.mem_bind_iff] at hc'
          obtain ⟨acc, hacc, -⟩ := hc'
          exact ih (Part.dom_iff_mem.mpr ⟨acc, hacc⟩)
      have hc₁_lt : c₁ < 2 := (repairedWeightedCap_mono_qs_isPrefix hqs_pref hc₁ hc).trans_lt hc2
      rw [hqs, repairedWeightedCap_append_singleton, goodQs_length, Part.mem_bind_iff] at hc₁
      obtain ⟨acc, hacc, hrest⟩ := hc₁
      simp only [hq_pos, ↓reduceIte, Part.mem_map_iff] at hrest
      obtain ⟨s', hs', rfl⟩ := hrest
      have hs_eq : s' = sm := Part.mem_unique hs' hsm
      subst hs_eq
      have hacc_nn : 0 ≤ acc := repairedWeightedCap_nonneg hacc
      have hmul : 2 ≤ q * s' := by
        have h1 : q * (2 / q) ≤ q * s' := mul_le_mul_of_nonneg_left hsm_ge hq_pos.le
        have h2 : q * (2 / q) = 2 := by field_simp
        linarith
      linarith : r ≤ 2 / q)
  · left
    have hax := repairedAllH_iff.mp (repairedAllH_goodPrefix E (e + 1)) (e + 1) (by omega) (by simp)
    rw [List.take_of_length_le (by simp), goodPrefix_succ, repairedAssumpH_append_singleton] at hax
    obtain ⟨a₀, b₀, qs₀, hfq₀, hcond⟩ := hax
    rcases Part.mem_unique (goodState_mem E e) hfq₀ with heq
    rcases Prod.mk.inj heq with ⟨hmk, _⟩; rcases Prod.mk.inj hmk with ⟨_, rfl⟩
    simp only [hs, ↓reduceIte, goodPrefix_length] at hcond
    have hpref : goodB E e ++ goodSeq E e <+: goodB E (e + 1) :=
      (goodState_step E e).choose_spec.2.2.2.2.2.1
    have hsub := prefixWord_isPrefix_of_le (goodBeta E) hpref.length_le
    rw [prefixWord_goodBeta_eq E (e + 1)] at hsub
    have hpw : prefixWord (goodBeta E) (goodB E e ++ goodSeq E e).length =
        goodB E e ++ goodSeq E e :=
      eq_of_isPrefix_same_length hsub hpref (by simp)
    exact ⟨(goodB E e ++ goodSeq E e).length, by rw [hpw]; exact hcond.1⟩

end GoodSequenceAndPair

section WeightAndSemimeasure

/-- Rational weight `w(s₁, ..., s_n) = ∏_{i < n} 2 ^ (-2|s_i| - 1)` (`L323`). -/
def strSeqWeight (x : List (List Bool)) : ℚ :=
  (x.map fun s ↦ (2 : ℚ)⁻¹ ^ (2 * s.length + 1)).prod

lemma strSeqWeight_def (x : List (List Bool)) :
    strSeqWeight x = (x.map fun s ↦ (2 : ℚ)⁻¹ ^ (2 * s.length + 1)).prod := by rfl

@[simp, grind =]
lemma strSeqWeight_nil : strSeqWeight [] = 1 := by simp [strSeqWeight]

@[simp, grind =]
lemma strSeqWeight_cons (s : List Bool) (x : List (List Bool)) :
    strSeqWeight (s :: x) = (2 : ℚ)⁻¹ ^ (2 * s.length + 1) * strSeqWeight x := by
  simp [strSeqWeight]

@[simp, grind =]
lemma strSeqWeight_append_singleton (x : List (List Bool)) (s : List Bool) :
    strSeqWeight (x ++ [s]) = strSeqWeight x * (2 : ℚ)⁻¹ ^ (2 * s.length + 1) := by
  simp [strSeqWeight]

lemma strSeqWeight_pos (x : List (List Bool)) : 0 < strSeqWeight x := by
  induction x with
  | nil => simp
  | cons s x ih => rw [strSeqWeight_cons]; positivity

lemma strSeqWeight_nonneg (x : List (List Bool)) : 0 ≤ strSeqWeight x :=
  (strSeqWeight_pos x).le

private def strSeqWeightPrefix (x : List (List Bool)) : ℕ → ℚ
  | 0 => 1
  | k + 1 => strSeqWeightPrefix x k * (2 : ℚ)⁻¹ ^ (2 * (x.getD k []).length + 1)

private lemma strSeqWeightPrefix_eq_take (x : List (List Bool)) :
    ∀ k ≤ x.length, strSeqWeightPrefix x k = strSeqWeight (x.take k) := by
  intro k hk
  induction k with
  | zero => simp [strSeqWeightPrefix]
  | succ k ih =>
    have hlt : k < x.length := hk
    rw [strSeqWeightPrefix, ih (Nat.le_of_succ_le hk), List.take_succ_eq_append_getElem hlt,
      strSeqWeight_append_singleton, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]

private lemma computable_strSeqWeight : Computable strSeqWeight := by
  have hf : Computable (List.length (α := List Bool)) := Computable.list_length
  have hg : Computable (fun _ : List (List Bool) ↦ (1 : ℚ)) := Computable.const 1
  have hget : Computable₂ (fun (x : List (List Bool)) (k : ℕ) ↦ x.getD k []) :=
    (Primrec.list_getD ([] : List Bool)).to_comp
  have hexp : Computable fun p : List (List Bool) × (ℕ × ℚ) ↦
      2 * (p.1.getD p.2.1 []).length + 1 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length)
      (Primrec.const 1)).to_comp.comp
      (hget.comp Computable.fst (Computable.fst.comp Computable.snd))
  have hpow : Computable fun p : List (List Bool) × (ℕ × ℚ) ↦
      (2 : ℚ)⁻¹ ^ (2 * (p.1.getD p.2.1 []).length + 1) :=
    computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) hexp
  have hh : Computable₂ fun (x : List (List Bool)) (kr : ℕ × ℚ) ↦
      kr.2 * (2 : ℚ)⁻¹ ^ (2 * (x.getD kr.1 []).length + 1) :=
    Computable₂.mk <| computable_rat_mul.comp (Computable.snd.comp Computable.snd) hpow
  refine (Computable.nat_rec hf hg hh).of_eq fun x ↦ ?_
  have htake : strSeqWeightPrefix x x.length = strSeqWeight x := by
    rw [strSeqWeightPrefix_eq_take x x.length le_rfl, List.take_length]
  rw [← htake]
  suffices ∀ k, Nat.rec (1 : ℚ)
      (fun y IH ↦ (y, IH).2 * (2 : ℚ)⁻¹ ^ (2 * (x.getD (y, IH).1 []).length + 1)) k =
      strSeqWeightPrefix x k from this x.length
  intro k; induction k with | zero => rfl | succ k ih => dsimp only; rw [ih]; rfl

private def listBoolLenEquiv (n : ℕ) : (Fin n → Bool) ≃ { s : List Bool // s.length = n } where
  toFun f := ⟨List.ofFn f, List.length_ofFn⟩
  invFun s i := s.1[i.1]'(by rw [s.2]; exact i.2)
  left_inv f := funext fun i ↦ by simp
  right_inv s := Subtype.ext (List.ext_getElem (by simp [s.2]) fun i hi _ ↦ by simp)

private def listBoolSigmaEquiv : (n : ℕ) × { s : List Bool // s.length = n } ≃ List Bool where
  toFun p := p.2.1
  invFun s := ⟨s.length, ⟨s, rfl⟩⟩
  left_inv p := by rcases p with ⟨n, ⟨s, rfl⟩⟩; rfl
  right_inv _ := rfl

private lemma tsum_len_eq_two_inv (n : ℕ) :
    (∑' s : { s : List Bool // s.length = n }, (2 : ℝ)⁻¹ ^ (2 * s.1.length + 1)) =
      (2 : ℝ)⁻¹ ^ (n + 1) := by
  have : Fintype { s : List Bool // s.length = n } :=
    Fintype.ofEquiv (Fin n → Bool) (listBoolLenEquiv n)
  rw [tsum_fintype]
  calc ∑ s : { s : List Bool // s.length = n }, (2 : ℝ)⁻¹ ^ (2 * s.1.length + 1)
      = ∑ _s : { s : List Bool // s.length = n }, (2 : ℝ)⁻¹ ^ (2 * n + 1) :=
          Finset.sum_congr rfl fun s _ ↦ by rw [s.2]
    _ = (Fintype.card { s : List Bool // s.length = n } : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ (2 * n + 1) := by
          have hc : Fintype.card { s : List Bool // s.length = n } = 2 ^ n := by
            rw [Fintype.card_congr (listBoolLenEquiv n).symm, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin]
          rw [hc]; push_cast; rfl
    _ = (2 : ℝ)⁻¹ ^ (n + 1) := by
          rw [show 2 * n + 1 = n + (n + 1) by omega, pow_add, ← mul_assoc,
            ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]

private lemma summable_two_inv_two_mul_length_add_one :
    Summable fun s : List Bool ↦ (2 : ℝ)⁻¹ ^ (2 * s.length + 1) := by
  rw [← Equiv.summable_iff listBoolSigmaEquiv]
  refine (summable_sigma_of_nonneg (fun _ ↦ pow_nonneg (by norm_num) _)).mpr ⟨fun n ↦ ?_, ?_⟩
  · have : Fintype { s : List Bool // s.length = n } :=
      Fintype.ofEquiv (Fin n → Bool) (listBoolLenEquiv n)
    exact Summable.of_finite
  · have hterm : ∀ n, (∑' s : { s : List Bool // s.length = n },
        (2 : ℝ)⁻¹ ^ (2 * (listBoolSigmaEquiv ⟨n, s⟩).length + 1)) = (2 : ℝ)⁻¹ ^ (n + 1) :=
      tsum_len_eq_two_inv
    simp_rw [hterm]
    have hgeom : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n := by simpa using summable_geometric_two
    simpa [pow_succ'] using hgeom.mul_left (2 : ℝ)⁻¹

private lemma tsum_two_inv_two_mul_length_add_one :
    (∑' s : List Bool, (2 : ℝ)⁻¹ ^ (2 * s.length + 1)) = 1 := by
  have hs := summable_two_inv_two_mul_length_add_one
  rw [← Equiv.tsum_eq listBoolSigmaEquiv]
  have hs_sig : Summable fun p : (n : ℕ) × { s : List Bool // s.length = n } ↦
      (2 : ℝ)⁻¹ ^ (2 * (listBoolSigmaEquiv p).length + 1) :=
    (Equiv.summable_iff listBoolSigmaEquiv).mpr hs
  have h1 : ∀ n : ℕ, Summable fun s : { s : List Bool // s.length = n } ↦
      (2 : ℝ)⁻¹ ^ (2 * (listBoolSigmaEquiv ⟨n, s⟩).length + 1) := fun n ↦ by
    have : Fintype { s : List Bool // s.length = n } :=
      Fintype.ofEquiv (Fin n → Bool) (listBoolLenEquiv n)
    exact Summable.of_finite
  rw [Summable.tsum_sigma' h1 hs_sig]
  have hterm : ∀ n, (∑' s : { s : List Bool // s.length = n },
      (2 : ℝ)⁻¹ ^ (2 * (listBoolSigmaEquiv ⟨n, s⟩).length + 1)) = (2 : ℝ)⁻¹ ^ (n + 1) :=
    tsum_len_eq_two_inv
  simp_rw [hterm, pow_succ', tsum_mul_left]
  have h2 : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) = 2 := by simpa using tsum_geometric_two
  rw [h2]; norm_num

private lemma sum_strSeqWeight_le_one_of_prefixFree :
    ∀ (N : ℕ) (U : Finset (List (List Bool))),
      (∀ x ∈ U, ∀ y ∈ U, x <+: y → x = y) →
      (∀ x ∈ U, x.length ≤ N) →
      ∑ x ∈ U, (strSeqWeight x : ℝ) ≤ 1 := by
  intro N
  induction N with
  | zero =>
    intro U hpf hlen
    by_cases hne : U.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hx0 : x = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp (hlen x hx))
      subst hx0
      have hU : U = {[]} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦
        (hpf [] hx y hy (List.nil_prefix)).symm⟩
      simp [hU]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  | succ N ih =>
    intro U hpf hlen
    by_cases hnil : ([] : List (List Bool)) ∈ U
    · have hU : U = {[]} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hnil, fun y hy ↦
        (hpf [] hnil y hy (List.nil_prefix)).symm⟩
      simp [hU]
    · let H := U.image fun x ↦ x.headD []
      have hpart : ∑ x ∈ U, (strSeqWeight x : ℝ) =
          ∑ s ∈ H, ∑ x ∈ U with x.headD [] = s, (strSeqWeight x : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem _ hx) _).symm
      rw [hpart]
      have hterm : ∀ s ∈ H, ∑ x ∈ U with x.headD [] = s, (strSeqWeight x : ℝ) ≤
          (2 : ℝ)⁻¹ ^ (2 * s.length + 1) := by
        intro s _
        let Fs := U.filter fun x ↦ x.headD [] = s
        let Ts := Fs.image List.tail
        have hcons : ∀ x ∈ Fs, ∃ xt, x = s :: xt := fun x hx ↦ by
          rw [Finset.mem_filter] at hx
          rcases List.exists_cons_of_ne_nil (fun h ↦ hnil (h ▸ hx.1)) with ⟨a, xt, rfl⟩
          simp only [List.headD_cons] at hx
          exact ⟨xt, hx.2 ▸ rfl⟩
        have hinj : Set.InjOn List.tail (Fs : Set (List (List Bool))) := by
          intro x hx y hy hxy
          obtain ⟨xt, rfl⟩ := hcons x hx
          obtain ⟨yt, rfl⟩ := hcons y hy
          simp only [List.tail_cons] at hxy; rw [hxy]
        have hTs_pf : ∀ u ∈ Ts, ∀ v ∈ Ts, u <+: v → u = v := by
          intro u hu v hv huv
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨xt, rfl⟩ := hcons x hx; obtain ⟨yt, rfl⟩ := hcons y hy
          simp only [List.tail_cons] at huv ⊢
          exact List.tail_eq_of_cons_eq (hpf (s :: xt) (Finset.mem_filter.mp hx).1
            (s :: yt) (Finset.mem_filter.mp hy).1 (List.cons_prefix_cons.mpr ⟨rfl, huv⟩))
        have hTs_len : ∀ u ∈ Ts, u.length ≤ N := by
          intro u hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨xt, rfl⟩ := hcons x hx
          have hxl := hlen (s :: xt) (Finset.mem_filter.mp hx).1
          simp at hxl ⊢; omega
        have hsum_Fs : ∑ x ∈ Fs, (strSeqWeight x : ℝ) =
            (2 : ℝ)⁻¹ ^ (2 * s.length + 1) * ∑ u ∈ Ts, (strSeqWeight u : ℝ) := by
          rw [Finset.mul_sum]
          change ∑ x ∈ Fs, (strSeqWeight x : ℝ) =
            ∑ u ∈ Fs.image List.tail, (2 : ℝ)⁻¹ ^ (2 * s.length + 1) * (strSeqWeight u : ℝ)
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          obtain ⟨xt, rfl⟩ := hcons x hx
          rw [strSeqWeight_cons, List.tail_cons]; push_cast; rfl
        rw [show (U.filter fun x ↦ x.headD [] = s) = Fs from rfl, hsum_Fs]
        calc (2 : ℝ)⁻¹ ^ (2 * s.length + 1) * ∑ u ∈ Ts, (strSeqWeight u : ℝ)
            ≤ (2 : ℝ)⁻¹ ^ (2 * s.length + 1) * 1 :=
              mul_le_mul_of_nonneg_left (ih Ts hTs_pf hTs_len) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ (2 * s.length + 1) := mul_one _
      calc ∑ s ∈ H, ∑ x ∈ U with x.headD [] = s, (strSeqWeight x : ℝ)
          ≤ ∑ s ∈ H, (2 : ℝ)⁻¹ ^ (2 * s.length + 1) := Finset.sum_le_sum hterm
        _ ≤ ∑' s : List Bool, (2 : ℝ)⁻¹ ^ (2 * s.length + 1) :=
            Summable.sum_le_tsum H (fun _ _ ↦ by positivity)
              summable_two_inv_two_mul_length_add_one
        _ = 1 := tsum_two_inv_two_mul_length_add_one

end WeightAndSemimeasure

section GammaSemimeasure

private noncomputable def gammaInd (P : List (List Bool) → Prop) (x : List (List Bool)) : ℝ :=
  {y | P y}.indicator (fun y ↦ (strSeqWeight y : ℝ)) x

private lemma gammaInd_nonneg (P : List (List Bool) → Prop) (x : List (List Bool)) :
    0 ≤ gammaInd P x :=
      Set.indicator_nonneg (fun y _ ↦ Rat.cast_nonneg.mpr (strSeqWeight_nonneg y)) x

private lemma gammaInd_of_pos {P : List (List Bool) → Prop} {x : List (List Bool)} (hx : P x) :
    gammaInd P x = (strSeqWeight x : ℝ) := Set.indicator_of_mem hx _

private lemma gammaInd_of_neg {P : List (List Bool) → Prop} {x : List (List Bool)} (hx : ¬ P x) :
    gammaInd P x = 0 := Set.indicator_of_notMem hx _

private lemma gammaInd_ne_zero_mem {P : List (List Bool) → Prop} {x : List (List Bool)}
    (hx : gammaInd P x ≠ 0) : P x := by by_contra h; exact hx (gammaInd_of_neg h)

private def InG (E : Encoding) (a : List Bool) (x : List (List Bool)) : Prop :=
  if a = [] then x = []
  else ∃ x₀ s a' b' qs' a'' b'' qs'', x = x₀ ++ [s] ∧
    ((a', b'), qs') ∈ repairedFQ E enumRatMeasure x₀ ∧
    ((a'', b''), qs'') ∈ repairedFQ E enumRatMeasure (x₀ ++ [s]) ∧
    a' <+: a ∧ a' ≠ a ∧ a <+: a''

private lemma repairedFQ_a_mono_len {E : Encoding} {μ : ℕ → RatPartialMeasure} :
    ∀ {t x₁ : List (List Bool)} {a₁ b₁ : List Bool} {qs₁ : List ℚ}
      {a₂ b₂ : List Bool} {qs₂ : List ℚ},
      ((a₁, b₁), qs₁) ∈ repairedFQ E μ x₁ →
      ((a₂, b₂), qs₂) ∈ repairedFQ E μ (x₁ ++ t) →
      a₁ <+: a₂ ∧ a₁.length + 2 * t.length ≤ a₂.length := by
  intro t
  induction t using List.reverseRecOn with
  | nil =>
    intro x₁ a₁ b₁ qs₁ a₂ b₂ qs₂ h₁ h₂
    rw [List.append_nil] at h₂
    rcases Part.mem_unique h₁ h₂ with heq
    rcases Prod.mk.inj heq with ⟨hmk, _⟩; rcases Prod.mk.inj hmk with ⟨rfl, _⟩
    exact ⟨List.prefix_rfl, by simp⟩
  | append_singleton t s ih =>
    intro x₁ a₁ b₁ qs₁ a₂ b₂ qs₂ h₁ h₂
    rw [← List.append_assoc] at h₂
    obtain ⟨a₀, b₀, qs₀, q, h₀, _, _, _, ha₀, ha₀_len, -⟩ :=
      repairedFQ_append_singleton_inv h₂
    obtain ⟨h10, hlen10⟩ := ih h₁ h₀
    refine ⟨h10.trans ha₀, ?_⟩
    rw [List.length_append, List.length_singleton]
    omega

private lemma inG_prefixFree (E : Encoding) (a : List Bool) :
    ∀ {x y : List (List Bool)}, InG E a x → InG E a y → x <+: y → x = y := by
  intro x y hx hy hxy
  by_cases ha : a = []
  · subst ha; simp only [InG, ↓reduceIte] at hx hy; rw [hx, hy]
  · simp only [InG, ite_eq_right_iff.mpr fun h ↦ False.elim (ha h)] at hx hy
    rcases hx with ⟨x₀, sx, a₁', b₁', qs₁', a₁'', b₁'', qs₁'', rfl, _, hx₁, _, _, ha₁''⟩
    rcases hy with ⟨y₀, sy, a₂', b₂', qs₂', a₂'', b₂'', qs₂'', rfl, hy₀, _, ha₂', hne₂, _⟩
    by_contra hne
    have hlt : (x₀ ++ [sx]).length ≤ y₀.length := by
      have hle := hxy.length_le
      rw [List.length_append, List.length_singleton] at hle
      rcases Nat.eq_or_lt_of_le hle with heq | hlt'
      · exact False.elim (hne (hxy.eq_of_length (by simpa using heq)))
      · exact Nat.le_of_lt_succ (by simpa [List.length_append] using hlt')
    have hxy₀ : x₀ ++ [sx] <+: y₀ := by
      obtain ⟨u, hu⟩ := hxy
      have ht := congr_arg (List.take (x₀ ++ [sx]).length) hu
      rw [List.take_left] at ht
      have htake_y₀ : (y₀ ++ [sy]).take (x₀ ++ [sx]).length = y₀.take (x₀ ++ [sx]).length :=
        List.take_append_of_le_length hlt
      rw [htake_y₀] at ht
      rw [ht]
      exact List.take_prefix _ _
    obtain ⟨t, rfl⟩ := hxy₀
    obtain ⟨ha_sub, _⟩ := repairedFQ_a_mono_len hx₁ hy₀
    have hlen1 := ha₁''.length_le
    have hlen2 := ha_sub.length_le
    have hlen3 := ha₂'.length_le
    exact hne₂ (ha₂'.eq_of_length (by omega))

private lemma summable_gammaInd (E : Encoding) (a : List Bool) :
    Summable (gammaInd (InG E a)) := by
  classical
  refine summable_of_sum_le (c := (1 : ℝ)) (gammaInd_nonneg (InG E a)) fun u ↦ ?_
  let v := u.filter (InG E a)
  have hsum : ∑ x ∈ u, gammaInd (InG E a) x = ∑ x ∈ v, (strSeqWeight x : ℝ) := by
    calc ∑ x ∈ u, gammaInd (InG E a) x
        = ∑ x ∈ u, if InG E a x then (strSeqWeight x : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : InG E a x <;> simp [gammaInd_of_pos, gammaInd_of_neg, hx]
      _ = ∑ x ∈ v, (strSeqWeight x : ℝ) := by rw [Finset.sum_filter]
  rw [hsum]
  exact sum_strSeqWeight_le_one_of_prefixFree (v.sup List.length) v
    (fun x hx y hy hxy ↦ inG_prefixFree E a (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2 hxy)
    (fun x hx ↦ Finset.le_sup hx)

/-- Section 3 semimeasure `γ(a) = ∑_{x ∈ G(a)} w(x)` (`L326`). -/
noncomputable def gamma (E : Encoding) (a : List Bool) : ℝ :=
  ∑' x : List (List Bool), gammaInd (InG E a) x

private lemma gamma_def (E : Encoding) (a : List Bool) :
    gamma E a = ∑' x : List (List Bool), gammaInd (InG E a) x := by rfl

@[simp, grind =] lemma gamma_nil (E : Encoding) : gamma E [] = 1 := by
  classical
  rw [gamma_def]
  have heq : gammaInd (InG E []) = fun x ↦ if x = [] then (1 : ℝ) else 0 := by
    ext x; by_cases hx : x = []
    · subst hx; exact (gammaInd_of_pos (P := InG E []) (by simp [InG])).trans (by simp)
    · have hnot : ¬ InG E [] x := fun h ↦ hx (by simpa [InG] using h)
      simp only [gammaInd_of_neg hnot, hx, ↓reduceIte]
  rw [heq, tsum_ite_eq]

lemma gamma_nonneg (E : Encoding) (a : List Bool) : 0 ≤ gamma E a := by
  rw [gamma_def]; exact tsum_nonneg (gammaInd_nonneg _)

private lemma inG_cons_nil_eq {E : Encoding} {v : Bool} {x : List (List Bool)}
    (hx : InG E [v] x) : ∃ s : List Bool, x = [s] := by
  simp only [InG, List.cons_ne_self, ↓reduceIte] at hx
  rcases hx with ⟨x₀, s, a', b', qs', _, _, _, rfl, hx₀, _, ha', hne, _⟩
  have ha'len : a'.length ≤ 1 := ha'.length_le
  have hx₀nil : x₀ = [] := by
    by_contra hxne
    rw [← List.dropLast_append_getLast hxne] at hx₀
    obtain ⟨_, _, _, _, _, _, _, _, _, ha'len2, -⟩ := repairedFQ_append_singleton_inv hx₀
    omega
  subst hx₀nil; exact ⟨s, rfl⟩

private def InGLt (E : Encoding) (a : List Bool) (x : List (List Bool)) : Prop :=
  ∃ x₀ s a' b' qs' a'' b'' qs'', x = x₀ ++ [s] ∧
    ((a', b'), qs') ∈ repairedFQ E enumRatMeasure x₀ ∧
    ((a'', b''), qs'') ∈ repairedFQ E enumRatMeasure (x₀ ++ [s]) ∧
    a' <+: a ∧ a' ≠ a ∧ a <+: a'' ∧ a ≠ a''

private def InGEq (E : Encoding) (a : List Bool) (x : List (List Bool)) : Prop :=
  ∃ x₀ s a' b' qs' b'' qs'', x = x₀ ++ [s] ∧
    ((a', b'), qs') ∈ repairedFQ E enumRatMeasure x₀ ∧
    ((a, b''), qs'') ∈ repairedFQ E enumRatMeasure (x₀ ++ [s]) ∧
    a' <+: a ∧ a' ≠ a

private noncomputable def tailWeight (g : List (List Bool) → ℝ) (y : List (List Bool)) : ℝ :=
  match y.reverse with
  | [] => 0
  | s :: rx => g rx.reverse * (2 : ℝ)⁻¹ ^ (2 * s.length + 1)

private noncomputable def tailAppPair (p : List (List Bool) × List Bool) : List (List Bool) :=
  p.1 ++ [p.2]

private lemma tailAppPair_injective : Function.Injective tailAppPair := fun p₁ p₂ h ↦ by
  have hlen : p₁.1.length = p₂.1.length := by
    have := congr_arg List.length h
    simp only [tailAppPair, List.length_append, List.length_singleton] at this
    omega
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  exact Prod.ext h1 (by simpa using h2)

private lemma summable_tailProd {g : List (List Bool) → ℝ}
    (hgnn : ∀ x, 0 ≤ g x) (hgs : Summable g) :
    Summable fun p : List (List Bool) × List Bool ↦
      g p.1 * (2 : ℝ)⁻¹ ^ (2 * p.2.length + 1) := by
  have hinner : ∀ x : List (List Bool),
      (∑' s : List Bool, g x * (2 : ℝ)⁻¹ ^ (2 * s.length + 1)) = g x := fun x ↦ by
    rw [tsum_mul_left, tsum_two_inv_two_mul_length_add_one, mul_one]
  refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (hgnn _) (by positivity)).mpr
    ⟨fun x ↦ summable_two_inv_two_mul_length_add_one.mul_left (g x), ?_⟩
  change Summable fun x ↦ ∑' s : List Bool, g x * (2 : ℝ)⁻¹ ^ (2 * s.length + 1)
  simpa only [hinner] using hgs

private lemma summable_tailWeight_and_tsum {g : List (List Bool) → ℝ}
    (hgnn : ∀ x, 0 ≤ g x) (hgs : Summable g) :
    Summable (tailWeight g) ∧ ∑' y, tailWeight g y = ∑' x, g x := by
  have hft_eq : ∀ p : List (List Bool) × List Bool,
      tailWeight g (tailAppPair p) = g p.1 * (2 : ℝ)⁻¹ ^ (2 * p.2.length + 1) := by
    rintro ⟨x, s⟩; simp [tailWeight, tailAppPair]
  have hft_supp : Function.support (tailWeight g) ⊆ Set.range tailAppPair := fun y hy ↦ by
    have hyne : y ≠ [] := fun h ↦ hy (by subst h; simp [tailWeight])
    exact ⟨(y.dropLast, y.getLast hyne), List.dropLast_append_getLast hyne⟩
  have hsProd := summable_tailProd hgnn hgs
  have hsApp : Summable fun p : List (List Bool) × List Bool ↦ tailWeight g (tailAppPair p) := by
    simpa only [hft_eq] using hsProd
  refine ⟨(tailAppPair_injective.summable_iff (Function.support_subset_iff'.mp hft_supp)).mp hsApp,
    ?_⟩
  rw [← tailAppPair_injective.tsum_eq hft_supp]
  have h1 : (∑' p : List (List Bool) × List Bool, tailWeight g (tailAppPair p)) =
      ∑' p : List (List Bool) × List Bool, g p.1 * (2 : ℝ)⁻¹ ^ (2 * p.2.length + 1) :=
    tsum_congr hft_eq
  rw [h1, hsProd.tsum_prod' (fun x ↦ summable_two_inv_two_mul_length_add_one.mul_left (g x))]
  refine tsum_congr fun x ↦ ?_
  dsimp only
  rw [tsum_mul_left, tsum_two_inv_two_mul_length_add_one, mul_one]

private lemma gamma_super_step (E : Encoding) (a : List Bool) :
    gamma E (a ++ [false]) + gamma E (a ++ [true]) ≤ gamma E a := by
  classical
  have hs0 := summable_gammaInd E (a ++ [false])
  have hs1 := summable_gammaInd E (a ++ [true])
  have hdisj : ∀ x, ¬ (InG E (a ++ [false]) x ∧ InG E (a ++ [true]) x) := fun x ⟨h0, h1⟩ ↦ by
    simp only [InG, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ↓reduceIte]
      at h0 h1
    rcases h0 with ⟨x₀, s₀, _, _, _, a₀'', _, _, rfl, _, hx₀, _, _, ha0⟩
    rcases h1 with ⟨x₁, s₁, _, _, _, a₁'', _, _, heq, _, hx₁, _, _, ha1⟩
    rw [← heq] at hx₁
    rcases Part.mem_unique hx₀ hx₁ with hm
    rcases Prod.mk.inj hm with ⟨hm2, _⟩; rcases Prod.mk.inj hm2 with ⟨rfl, _⟩
    obtain ⟨t0, ht0⟩ := ha0; obtain ⟨t1, ht1⟩ := ha1
    have := congr_arg (fun l ↦ l[a.length]?) (ht0.trans ht1.symm)
    simp at this
  by_cases ha : a = []
  · subst ha; simp only [List.nil_append]
    let g : List Bool → List (List Bool) := fun s ↦ [s]
    have hg_inj : Function.Injective g := fun _ _ h ↦ by simpa [g] using h
    have hsupp : ∀ v : Bool, Function.support (gammaInd (InG E [v])) ⊆ Set.range g :=
      fun v _ hx ↦ ⟨_, (inG_cons_nil_eq (gammaInd_ne_zero_mem hx)).choose_spec.symm⟩
    have hts : ∀ v : Bool, gamma E [v] = ∑' s : List Bool, gammaInd (InG E [v]) [s] := fun v ↦ by
      rw [gamma_def, ← hg_inj.tsum_eq (hsupp v)]
    have hsm : ∀ v : Bool, Summable fun s : List Bool ↦ gammaInd (InG E [v]) [s] := fun v ↦
      Summable.of_nonneg_of_le (fun _ ↦ gammaInd_nonneg _ _) (fun s ↦ by
        by_cases hs : InG E [v] [s]
        · rw [gammaInd_of_pos hs]; simp [strSeqWeight]
        · rw [gammaInd_of_neg hs]; positivity) summable_two_inv_two_mul_length_add_one
    rw [hts false, hts true, ← (hsm false).tsum_add (hsm true)]
    calc ∑' s : List Bool, (gammaInd (InG E [false]) [s] + gammaInd (InG E [true]) [s])
        ≤ ∑' s : List Bool, (2 : ℝ)⁻¹ ^ (2 * s.length + 1) := by
          refine ((hsm false).add (hsm true)).tsum_mono summable_two_inv_two_mul_length_add_one
            fun s ↦ ?_
          dsimp only
          by_cases h0 : InG E [false] [s]
          · have h1 : ¬ InG E [true] [s] := fun h1 ↦ hdisj [s] ⟨h0, h1⟩
            rw [gammaInd_of_pos h0, gammaInd_of_neg h1, add_zero]; simp [strSeqWeight]
          · by_cases h1 : InG E [true] [s]
            · rw [gammaInd_of_neg h0, gammaInd_of_pos h1, zero_add]; simp [strSeqWeight]
            · rw [gammaInd_of_neg h0, gammaInd_of_neg h1, add_zero]; positivity
      _ = 1 := tsum_two_inv_two_mul_length_add_one
      _ = gamma E [] := (gamma_nil E).symm
  · have hsplit : ∀ x, gammaInd (InG E a) x =
        gammaInd (InGLt E a) x + gammaInd (InGEq E a) x := by
      intro x
      have h_eq_lt : InG E a x ↔ InGLt E a x ∨ InGEq E a x := by
        simp only [InG, ite_eq_right_iff.mpr fun h ↦ False.elim (ha h), InGLt, InGEq]
        constructor
        · rintro ⟨x₀, s, a', b', qs', a'', b'', qs'', hx, h0, h1, hp, hne, haa⟩
          by_cases hae : a = a''
          · right; subst hae; exact ⟨x₀, s, a', b', qs', b'', qs'', hx, h0, h1, hp, hne⟩
          · left; exact ⟨x₀, s, a', b', qs', a'', b'', qs'', hx, h0, h1, hp, hne, haa, hae⟩
        · rintro (⟨x₀, s, a', b', qs', a'', b'', qs'', hx, h0, h1, hp, hne, haa, _⟩ |
            ⟨x₀, s, a', b', qs', b'', qs'', hx, h0, h1, hp, hne⟩)
          · exact ⟨x₀, s, a', b', qs', a'', b'', qs'', hx, h0, h1, hp, hne, haa⟩
          · exact ⟨x₀, s, a', b', qs', a, b'', qs'', hx, h0, h1, hp, hne, List.prefix_rfl⟩
      have hdisj_lt_eq : ¬ (InGLt E a x ∧ InGEq E a x) := by
        rintro ⟨⟨x₀, s₀, _, _, _, a₁'', _, _, rfl, _, hx₁, _, _, _, hne⟩,
          ⟨y₀, sy, _, _, _, _, _, heq, _, hy₁, _, _⟩⟩
        rw [← heq] at hy₁
        rcases Part.mem_unique hx₁ hy₁ with hm
        rcases Prod.mk.inj hm with ⟨hm2, _⟩; rcases Prod.mk.inj hm2 with ⟨rfl, _⟩
        exact hne rfl
      by_cases hlt : InGLt E a x
      · have hneq : ¬ InGEq E a x := fun h ↦ hdisj_lt_eq ⟨hlt, h⟩
        rw [gammaInd_of_pos (h_eq_lt.mpr (Or.inl hlt)), gammaInd_of_pos hlt,
          gammaInd_of_neg hneq, add_zero]
      · by_cases heq : InGEq E a x
        · rw [gammaInd_of_pos (h_eq_lt.mpr (Or.inr heq)), gammaInd_of_neg hlt,
            gammaInd_of_pos heq, zero_add]
        · rw [gammaInd_of_neg (fun h ↦ (h_eq_lt.mp h).elim hlt heq),
            gammaInd_of_neg hlt, gammaInd_of_neg heq, add_zero]
    have hsG := summable_gammaInd E a
    have hsLt : Summable (gammaInd (InGLt E a)) :=
      Summable.of_nonneg_of_le (gammaInd_nonneg _)
        (fun x ↦ by rw [hsplit x]; linarith [gammaInd_nonneg (InGEq E a) x]) hsG
    have hsEq : Summable (gammaInd (InGEq E a)) :=
      Summable.of_nonneg_of_le (gammaInd_nonneg _)
        (fun x ↦ by rw [hsplit x]; linarith [gammaInd_nonneg (InGLt E a) x]) hsG
    obtain ⟨hsTail, htsum_tail⟩ := summable_tailWeight_and_tsum (gammaInd_nonneg (InGEq E a)) hsEq
    have hptwise : ∀ y, gammaInd (InG E (a ++ [false])) y + gammaInd (InG E (a ++ [true])) y ≤
        gammaInd (InGLt E a) y + tailWeight (gammaInd (InGEq E a)) y := by
      intro y
      have h_single : ∀ v : Bool, InG E (a ++ [v]) y →
          (strSeqWeight y : ℝ) ≤
            gammaInd (InGLt E a) y + tailWeight (gammaInd (InGEq E a)) y := fun v hv ↦ by
        simp only [InG, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ↓reduceIte]
          at hv
        rcases hv with ⟨y₀, sy, a₀, b₀, qs₀, a₁, b₁, qs₁, rfl, hy₀, hy₁, ha₀p, ha₀ne, ha₁p⟩
        have ha₀_le : a₀ <+: a := by
          have hlt : a₀.length < (a ++ [v]).length := lt_of_le_of_ne ha₀p.length_le
            fun heq ↦ ha₀ne (ha₀p.eq_of_length heq)
          have hle : a₀.length ≤ a.length := by simp at hlt; omega
          obtain ⟨t, ht⟩ := ha₀p
          have htake := congr_arg (List.take a₀.length) ht
          rw [List.take_left, List.take_append_of_le_length hle] at htake
          rw [htake]; exact List.take_prefix _ _
        have ha_lt_a₁ : a ≠ a₁ := fun heq ↦ by
          have hle := ha₁p.length_le; rw [← heq] at hle; simp at hle
        have ha_sub_a₁ : a <+: a₁ := (List.prefix_append a [v]).trans ha₁p
        have hft_nn : 0 ≤ tailWeight (gammaInd (InGEq E a)) (y₀ ++ [sy]) := by
          simp only [tailWeight, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.reverse_reverse]
          exact mul_nonneg (gammaInd_nonneg _ _) (by positivity)
        by_cases h0a : a₀ = a
        · have hy₀' : ((a, b₀), qs₀) ∈ repairedFQ E enumRatMeasure y₀ := h0a ▸ hy₀
          have hy₀ne : y₀ ≠ [] := fun hnil ↦ by
            rw [hnil, repairedFQ_nil, Part.mem_some_iff] at hy₀'
            exact ha (Prod.mk.inj (Prod.mk.inj hy₀').1).1
          let x₀ := y₀.dropLast; let s₀ := y₀.getLast hy₀ne
          have hy₀eq : x₀ ++ [s₀] = y₀ := List.dropLast_append_getLast hy₀ne
          rw [← hy₀eq] at hy₀'
          obtain ⟨a', b', qs', _, h₀', _, _, _, ha'p, ha'len, -⟩ :=
            repairedFQ_append_singleton_inv hy₀'
          have heq_y0 : InGEq E a y₀ :=
            ⟨x₀, s₀, a', b', qs', b₀, qs₀, hy₀eq.symm, h₀', hy₀', ha'p,
              fun heq ↦ by rw [heq] at ha'len; omega⟩
          have hft : tailWeight (gammaInd (InGEq E a)) (y₀ ++ [sy]) =
              (strSeqWeight (y₀ ++ [sy]) : ℝ) := by
            simp only [tailWeight, List.reverse_append, List.reverse_singleton,
              List.singleton_append, List.reverse_reverse, gammaInd_of_pos heq_y0,
              strSeqWeight_append_singleton]
            push_cast; rfl
          linarith [gammaInd_nonneg (InGLt E a) (y₀ ++ [sy])]
        · have hlt_y : InGLt E a (y₀ ++ [sy]) :=
            ⟨y₀, sy, a₀, b₀, qs₀, a₁, b₁, qs₁, rfl, hy₀, hy₁, ha₀_le, h0a, ha_sub_a₁, ha_lt_a₁⟩
          rw [gammaInd_of_pos hlt_y]; linarith
      have hft_nn : 0 ≤ tailWeight (gammaInd (InGEq E a)) y := by
        dsimp [tailWeight]; cases y.reverse with
        | nil => exact le_rfl
        | cons s rx => exact mul_nonneg (gammaInd_nonneg _ _) (by positivity)
      by_cases h0 : InG E (a ++ [false]) y
      · have h1 : ¬ InG E (a ++ [true]) y := fun h1 ↦ hdisj y ⟨h0, h1⟩
        rw [gammaInd_of_pos h0, gammaInd_of_neg h1, add_zero]; exact h_single false h0
      · by_cases h1 : InG E (a ++ [true]) y
        · rw [gammaInd_of_neg h0, gammaInd_of_pos h1, zero_add]; exact h_single true h1
        · rw [gammaInd_of_neg h0, gammaInd_of_neg h1, add_zero]
          linarith [gammaInd_nonneg (InGLt E a) y]
    rw [gamma_def, gamma_def, ← hs0.tsum_add hs1]
    calc ∑' y, (gammaInd (InG E (a ++ [false])) y + gammaInd (InG E (a ++ [true])) y)
        ≤ ∑' y, (gammaInd (InGLt E a) y + tailWeight (gammaInd (InGEq E a)) y) :=
          (hs0.add hs1).tsum_mono (hsLt.add hsTail) hptwise
      _ = (∑' y, gammaInd (InGLt E a) y) + (∑' y, tailWeight (gammaInd (InGEq E a)) y) :=
          hsLt.tsum_add hsTail
      _ = (∑' y, gammaInd (InGLt E a) y) + (∑' x, gammaInd (InGEq E a) x) := by rw [htsum_tail]
      _ = ∑' x, (gammaInd (InGLt E a) x + gammaInd (InGEq E a) x) := (hsLt.tsum_add hsEq).symm
      _ = gamma E a := by simp_rw [← hsplit, gamma_def]

/-- The Section 3 semimeasure `gammaSemimeasure E` (`L326-355`). -/
noncomputable def gammaSemimeasure (E : Encoding) : Semimeasure where
  toFun := gamma E
  nil_eq_one := gamma_nil E
  nonneg := gamma_nonneg E
  super_step := gamma_super_step E

@[simp, grind =]
lemma gammaSemimeasure_toFun (E : Encoding) : (gammaSemimeasure E).toFun = gamma E := by rfl

end GammaSemimeasure

section ComputableApproximation

private abbrev FQSt := (List Bool × List Bool) × List ℚ

private def encodeStrSeq (x : List (List Bool)) : ℕ :=
  @Encodable.encode _ Primcodable.toEncodable x
private def decodeStrSeq (m : ℕ) : Option (List (List Bool)) :=
  @Encodable.decode _ Primcodable.toEncodable m
private def encodeFQState (st : FQSt) : ℕ := @Encodable.encode FQSt Primcodable.toEncodable st
private def decodeFQState (v : ℕ) : Option FQSt := @Encodable.decode FQSt Primcodable.toEncodable v

private lemma decodeStrSeq_encodeStrSeq (x : List (List Bool)) :
    decodeStrSeq (encodeStrSeq x) = some x := @Encodable.encodek _ Primcodable.toEncodable x

private lemma encodeStrSeq_injective : Function.Injective encodeStrSeq :=
  @Encodable.encode_injective (List (List Bool)) Primcodable.toEncodable

private lemma decodeFQState_encodeFQState (st : FQSt) :
    decodeFQState (encodeFQState st) = some st := @Encodable.encodek FQSt Primcodable.toEncodable st

private noncomputable def repairedFQCode (E : Encoding) (hE : IsComputableEncoding E) :
    Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.mp (partrec_repairedFQ hE partrec₂_enumRatMeasure))

private lemma eval_repairedFQCode (E : Encoding) (hE : IsComputableEncoding E)
    (x : List (List Bool)) :
    (repairedFQCode E hE).eval (encodeStrSeq x) =
      (repairedFQ E enumRatMeasure x).map encodeFQState := by
  have hcongr := congr_fun (Classical.choose_spec (Nat.Partrec.Code.exists_code.mp
    (partrec_repairedFQ hE partrec₂_enumRatMeasure))) (encodeStrSeq x)
  change (repairedFQCode E hE).eval (encodeStrSeq x) =
    Part.bind (decodeStrSeq (encodeStrSeq x) : Part (List (List Bool)))
      fun a ↦ Part.map encodeFQState (repairedFQ E enumRatMeasure a) at hcongr
  rw [decodeStrSeq_encodeStrSeq x] at hcongr
  simpa only [Part.coe_some, Part.bind_some] using hcongr

private def evalnFQ (c : Nat.Partrec.Code) (n : ℕ) (x : List (List Bool)) : Option FQSt :=
  (Nat.Partrec.Code.evaln n c (encodeStrSeq x)).bind decodeFQState

private def checkStatePair (a : List Bool) (st₀ st₁ : FQSt) : Bool :=
  decide (st₀.1.1 <+: a) && decide (st₀.1.1 ≠ a) && decide (a <+: st₁.1.1)

private def checkCodeNonemptyWith (pairPred : List Bool → FQSt → FQSt → Bool)
    (evalFn : ℕ → List (List Bool) → Option FQSt)
    (a : List Bool) (n : ℕ) (x : List (List Bool)) : Bool :=
  bif decide (x.length = 0) then false
  else (evalFn n (x.take (x.length - 1))).elim false fun st₀ ↦
    (evalFn n x).elim false fun st₁ ↦ pairPred a st₀ st₁

private def checkCodeAtWith (nonemptyPred : List Bool → ℕ → List (List Bool) → Bool)
    (a : List Bool) (n m : ℕ) : Bool :=
  (decodeStrSeq m).elim false fun x ↦
    decide (encodeStrSeq x = m) &&
      (bif decide (a.length = 0) then decide (x.length = 0) else nonemptyPred a n x)

private def termWeightAtWith (codePred : List Bool → ℕ → ℕ → Bool)
    (a : List Bool) (n m : ℕ) : ℚ :=
  bif codePred a n m then (decodeStrSeq m).elim 0 strSeqWeight else 0

private def gammaApproxAuxWith (wtFn : List Bool → ℕ → ℕ → ℚ)
    (a : List Bool) (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => gammaApproxAuxWith wtFn a n m + wtFn a n m

private abbrev checkCodeNonempty (c : Nat.Partrec.Code) :=
  checkCodeNonemptyWith checkStatePair (evalnFQ c)
private abbrev checkCodeAt (c : Nat.Partrec.Code) := checkCodeAtWith (checkCodeNonempty c)
private abbrev termWeightAt (c : Nat.Partrec.Code) := termWeightAtWith (checkCodeAt c)
private abbrev gammaApproxAux (c : Nat.Partrec.Code) := gammaApproxAuxWith (termWeightAt c)

private def gammaApprox (c : Nat.Partrec.Code) (a : List Bool) (n : ℕ) : ℚ :=
  gammaApproxAux c a n n

private lemma computable_option_elim {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {o : α → Option β} {f : α → σ} {g : α → β → σ}
    (ho : Computable o) (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (o a).elim (f a) (g a) :=
  (Computable.option_casesOn ho hf hg).of_eq fun a ↦ by cases o a <;> rfl

private lemma computable_evalnFQ (c : Nat.Partrec.Code) :
    Computable fun p : ℕ × List (List Bool) ↦ evalnFQ c p.1 p.2 := by
  have henc : Computable encodeStrSeq := Computable.encode
  have hv : Computable fun p : ℕ × List (List Bool) ↦
      Nat.Partrec.Code.evaln p.1 c (encodeStrSeq p.2) :=
    Nat.Partrec.Code.primrec_evaln.to_comp.comp
      ((Computable.fst.pair (Computable.const c)).pair (henc.comp Computable.snd))
  have hdec : Computable decodeFQState := Computable.decode
  refine (Computable.option_casesOn hv (Computable.const none)
    (hdec.comp (Computable.snd : Computable fun q : (ℕ × List (List Bool)) × ℕ ↦ q.2)).to₂).of_eq
    fun p ↦ ?_
  dsimp only [evalnFQ]
  cases Nat.Partrec.Code.evaln p.1 c (encodeStrSeq p.2) <;> rfl

private lemma computable_checkStatePair :
    Computable fun r : (List Bool × FQSt) × FQSt ↦ checkStatePair r.1.1 r.1.2 r.2 := by
  have ha : Computable fun r : (List Bool × FQSt) × FQSt ↦ r.1.1 :=
    Computable.fst.comp Computable.fst
  have ha1 : Computable fun r : (List Bool × FQSt) × FQSt ↦ r.1.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
  have ha2 : Computable fun r : (List Bool × FQSt) × FQSt ↦ r.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have h1 := List.primrecRel_isPrefix.decide.to_comp.comp ha1 ha
  have h2 := Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp ha1 ha)
  have h3 := List.primrecRel_isPrefix.decide.to_comp.comp ha ha2
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3).of_eq fun r ↦ by
    simp [checkStatePair]

private lemma computable_checkCodeNonemptyWith
    {pairPred : List Bool → FQSt → FQSt → Bool}
    {evalFn : ℕ → List (List Bool) → Option FQSt}
    (hp : Computable fun r : (List Bool × FQSt) × FQSt ↦ pairPred r.1.1 r.1.2 r.2)
    (hev : Computable₂ evalFn) :
    Computable fun p : (List Bool × ℕ) × List (List Bool) ↦
      checkCodeNonemptyWith pairPred evalFn p.1.1 p.1.2 p.2 := by
  have ha : Computable fun p : (List Bool × ℕ) × List (List Bool) ↦ p.1.1 :=
    Computable.fst.comp Computable.fst
  have hn : Computable fun p : (List Bool × ℕ) × List (List Bool) ↦ p.1.2 :=
    Computable.snd.comp Computable.fst
  have hx : Computable fun p : (List Bool × ℕ) × List (List Bool) ↦ p.2 := Computable.snd
  have hx₀ : Computable fun p : (List Bool × ℕ) × List (List Bool) ↦
      p.2.take (p.2.length - 1) :=
    (Primrec.list_take.comp
      (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 1))
      Primrec.snd).to_comp.of_eq fun _ ↦ rfl
  have hev₀ : Computable fun p : (List Bool × ℕ) × List (List Bool) ↦
      evalFn p.1.2 (p.2.take (p.2.length - 1)) :=
    (hev.comp hn hx₀).of_eq fun _ ↦ rfl
  have hev₁₀ : Computable fun p : (List Bool × ℕ) × List (List Bool) ↦ evalFn p.1.2 p.2 :=
    (hev.comp hn hx).of_eq fun _ ↦ rfl
  have hev₁ : Computable fun q : ((List Bool × ℕ) × List (List Bool)) × FQSt ↦
      evalFn q.1.1.2 q.1.2 :=
    (hev₁₀.comp Computable.fst).of_eq fun _ ↦ rfl
  have harg0 : Computable fun q : ((List Bool × ℕ) × List (List Bool)) × FQSt ↦
      (q.1.1.1, q.2) :=
    ((ha.comp Computable.fst).pair Computable.snd).of_eq fun _ ↦ rfl
  have harg : Computable fun r : (((List Bool × ℕ) × List (List Bool)) × FQSt) × FQSt ↦
      ((r.1.1.1.1, r.1.2), r.2) :=
    (harg0.comp Computable.fst).pair Computable.snd
  have hp₂ : Computable₂ fun (q : ((List Bool × ℕ) × List (List Bool)) × FQSt) (st₁ : FQSt) ↦
      pairPred q.1.1.1 q.2 st₁ :=
    Computable₂.mk <| (hp.comp harg).of_eq fun _ ↦ rfl
  have hstep₁ : Computable₂ fun (p : (List Bool × ℕ) × List (List Bool)) (st₀ : FQSt) ↦
      (evalFn p.1.2 p.2).elim false (fun st₁ ↦ pairPred p.1.1 st₀ st₁) :=
    Computable₂.mk <| (computable_option_elim hev₁ (Computable.const false) hp₂).of_eq fun _ ↦ rfl
  have hstep₀ : Computable fun p : (List Bool × ℕ) × List (List Bool) ↦
      (evalFn p.1.2 (p.2.take (p.2.length - 1))).elim false fun st₀ ↦
        (evalFn p.1.2 p.2).elim false fun st₁ ↦ pairPred p.1.1 st₀ st₁ :=
    (computable_option_elim hev₀ (Computable.const false) hstep₁).of_eq fun _ ↦ rfl
  have hisZero : Computable fun p : (List Bool × ℕ) × List (List Bool) ↦
      decide (p.2.length = 0) :=
    (Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0)).to_comp.of_eq
      fun _ ↦ rfl
  exact (Computable.cond hisZero (Computable.const false) hstep₀).of_eq fun _ ↦ rfl

private lemma computable_checkCodeAtWith
    {nonemptyPred : List Bool → ℕ → List (List Bool) → Bool}
    (hne : Computable fun p : (List Bool × ℕ) × List (List Bool) ↦
      nonemptyPred p.1.1 p.1.2 p.2) :
    Computable fun p : (List Bool × ℕ) × ℕ ↦ checkCodeAtWith nonemptyPred p.1.1 p.1.2 p.2 := by
  have hdec : Computable fun q : (List Bool × ℕ) × ℕ ↦ decodeStrSeq q.2 :=
    (Computable.decode : Computable decodeStrSeq).comp Computable.snd
  have heq : Computable fun r : ((List Bool × ℕ) × ℕ) × List (List Bool) ↦
      decide (encodeStrSeq r.2 = r.1.2) :=
    (Primrec.eq.decide.comp (Primrec.encode.comp Primrec.snd)
      (Primrec.snd.comp Primrec.fst)).to_comp.of_eq fun _ ↦ rfl
  have ha0 : Computable fun r : ((List Bool × ℕ) × ℕ) × List (List Bool) ↦
      decide (r.1.1.1.length = 0) :=
    (Primrec.eq.decide.comp
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const 0)).to_comp.of_eq fun _ ↦ rfl
  have hx0 : Computable fun r : ((List Bool × ℕ) × ℕ) × List (List Bool) ↦
      decide (r.2.length = 0) :=
    (Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0)).to_comp.of_eq
      fun _ ↦ rfl
  have harg : Computable fun r : ((List Bool × ℕ) × ℕ) × List (List Bool) ↦ (r.1.1, r.2) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hne' : Computable fun r : ((List Bool × ℕ) × ℕ) × List (List Bool) ↦
      nonemptyPred r.1.1.1 r.1.1.2 r.2 :=
    (hne.comp harg).of_eq fun _ ↦ rfl
  have hcond : Computable fun r : ((List Bool × ℕ) × ℕ) × List (List Bool) ↦
      bif decide (r.1.1.1.length = 0) then decide (r.2.length = 0)
      else nonemptyPred r.1.1.1 r.1.1.2 r.2 :=
    (Computable.cond ha0 hx0 hne').of_eq fun _ ↦ rfl
  have hbranch₂ : Computable₂ fun (q : (List Bool × ℕ) × ℕ) (x : List (List Bool)) ↦
      decide (encodeStrSeq x = q.2) &&
        (bif decide (q.1.1.length = 0) then decide (x.length =
          0) else nonemptyPred q.1.1 q.1.2 x) :=
    Computable₂.mk <| (Primrec.and.to_comp.comp heq hcond).of_eq fun _ ↦ rfl
  exact (computable_option_elim hdec (Computable.const false) hbranch₂).of_eq fun _ ↦ rfl

private lemma computable_termWeightAtWith {codePred : List Bool → ℕ → ℕ → Bool}
    (hc : Computable fun p : (List Bool × ℕ) × ℕ ↦ codePred p.1.1 p.1.2 p.2) :
    Computable fun p : (List Bool × ℕ) × ℕ ↦ termWeightAtWith codePred p.1.1 p.1.2 p.2 := by
  have hdec : Computable fun q : (List Bool × ℕ) × ℕ ↦ decodeStrSeq q.2 :=
    (Computable.decode : Computable decodeStrSeq).comp Computable.snd
  have hw2 : Computable₂ fun (_ : (List Bool × ℕ) × ℕ) (x : List (List Bool)) ↦ strSeqWeight x :=
    Computable₂.mk <| (computable_strSeqWeight.comp Computable.snd).of_eq fun _ ↦ rfl
  have hw := computable_option_elim hdec (Computable.const (0 : ℚ)) hw2
  exact (Computable.cond hc hw (Computable.const (0 : ℚ))).of_eq fun _ ↦ rfl

private lemma computable₂_gammaApproxWith {wtFn : List Bool → ℕ → ℕ → ℚ}
    (hwt : Computable fun p : (List Bool × ℕ) × ℕ ↦ wtFn p.1.1 p.1.2 p.2) :
    Computable₂ (fun a n ↦ gammaApproxAuxWith wtFn a n n) := by
  have haux : Computable fun q : (List Bool × ℕ) × ℕ ↦ gammaApproxAuxWith wtFn q.1.1 q.1.2 q.2 := by
    have h1 : Computable fun x : ((List Bool × ℕ) × ℕ) × (ℕ × ℚ) ↦ x.2.2 :=
      Computable.snd.comp Computable.snd
    have harg : Computable fun x : ((List Bool × ℕ) × ℕ) × (ℕ × ℚ) ↦ (x.1.1, x.2.1) :=
      (Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd)
    have h2 : Computable fun x : ((List Bool × ℕ) × ℕ) × (ℕ × ℚ) ↦ wtFn x.1.1.1 x.1.1.2 x.2.1 :=
      (hwt.comp harg).of_eq fun _ ↦ rfl
    have hstep : Computable₂ fun (q : (List Bool × ℕ) × ℕ) (mr : ℕ × ℚ) ↦
        mr.2 + wtFn q.1.1 q.1.2 mr.1 :=
      Computable₂.mk <| (computable_rat_add.comp h1 h2).of_eq fun _ ↦ rfl
    refine (Computable.nat_rec (Computable.snd : Computable fun q : (List Bool × ℕ) × ℕ ↦ q.2)
      (Computable.const (0 : ℚ)) hstep).of_eq fun q ↦ ?_
    dsimp only
    suffices ∀ m, Nat.rec (0 : ℚ) (fun y IH ↦ (y, IH).2 + wtFn q.1.1 q.1.2 (y, IH).1) m =
        gammaApproxAuxWith wtFn q.1.1 q.1.2 m from this q.2
    intro m; induction m with | zero => rfl | succ m ih => dsimp only; rw [ih]; rfl
  exact Computable₂.mk <| (haux.comp (Computable.id.pair Computable.snd)).of_eq fun _ ↦ rfl

private lemma computable₂_gammaApprox (c : Nat.Partrec.Code) : Computable₂ (gammaApprox c) :=
  Computable₂.mk <| (computable₂_gammaApproxWith (computable_termWeightAtWith
    (computable_checkCodeAtWith (computable_checkCodeNonemptyWith
      computable_checkStatePair (Computable₂.mk (computable_evalnFQ c)))))).of_eq fun _ ↦ rfl

private lemma evalnFQ_mono {c : Nat.Partrec.Code} {n₁ n₂ : ℕ} {x : List (List Bool)} {st : FQSt}
    (hn : n₁ ≤ n₂) (h : evalnFQ c n₁ x = some st) : evalnFQ c n₂ x = some st := by
  dsimp only [evalnFQ] at h ⊢; rw [Option.bind_eq_some_iff] at h ⊢
  obtain ⟨v, hv, hdv⟩ := h
  exact ⟨v, Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hn (Option.mem_def.mpr hv)), hdv⟩

private lemma checkCodeAt_mono {c : Nat.Partrec.Code} {a : List Bool} {n₁ n₂ m : ℕ}
    (hn : n₁ ≤ n₂) (h : checkCodeAt c a n₁ m = true) : checkCodeAt c a n₂ m = true := by
  dsimp only [checkCodeAt, checkCodeAtWith] at h ⊢
  cases hdec : decodeStrSeq m with
  | none => simp [hdec] at h
  | some x =>
    simp only [hdec, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨h.1, ?_⟩
    by_cases ha : a.length = 0
    · simpa [ha] using h.2
    · simp only [ha, decide_false, Bool.cond_false] at h ⊢
      have hne := h.2
      dsimp only [checkCodeNonempty, checkCodeNonemptyWith] at hne ⊢
      by_cases hx : x.length = 0
      · simp [hx] at hne
      · simp only [hx, decide_false, Bool.cond_false] at hne ⊢
        cases h0 : evalnFQ c n₁ (x.take (x.length - 1)) with
        | none => simp [h0] at hne
        | some st₀ =>
          cases h1 : evalnFQ c n₁ x with
          | none => simp [h0, h1] at hne
          | some st₁ =>
            rw [evalnFQ_mono hn h0, evalnFQ_mono hn h1]
            simpa [h0, h1] using hne

private lemma termWeightAt_nonneg (c : Nat.Partrec.Code) (a : List Bool) (n m : ℕ) :
    0 ≤ termWeightAt c a n m := by
  dsimp only [termWeightAt, termWeightAtWith]
  cases checkCodeAt c a n m with
  | false => exact le_rfl
  | true =>
    cases decodeStrSeq m with | none => exact le_rfl | some x => exact strSeqWeight_nonneg x

private lemma termWeightAt_mono {c : Nat.Partrec.Code} {a : List Bool} {n₁ n₂ m : ℕ}
    (hn : n₁ ≤ n₂) : termWeightAt c a n₁ m ≤ termWeightAt c a n₂ m := by
  dsimp only [termWeightAt, termWeightAtWith]
  by_cases h1 : checkCodeAt c a n₁ m = true
  · rw [h1, checkCodeAt_mono hn h1]
  · rw [Bool.eq_false_iff.mpr h1, Bool.cond_false]
    cases checkCodeAt c a n₂ m with
    | false => exact le_rfl
    | true =>
      cases decodeStrSeq m with | none => exact le_rfl | some x => exact strSeqWeight_nonneg x

private lemma gammaApproxAux_mono_step {c : Nat.Partrec.Code} {a : List Bool} {n₁ n₂ : ℕ}
    (hn : n₁ ≤ n₂) : ∀ m : ℕ, gammaApproxAux c a n₁ m ≤ gammaApproxAux c a n₂ m
  | 0 => le_rfl
  | m + 1 => add_le_add (gammaApproxAux_mono_step hn m) (termWeightAt_mono hn)

private lemma gammaApprox_mono (c : Nat.Partrec.Code) (a : List Bool) (n : ℕ) :
    gammaApprox c a n ≤ gammaApprox c a (n + 1) := by
  dsimp only [gammaApprox]
  exact (gammaApproxAux_mono_step (Nat.le_succ n) n).trans
    (le_add_of_nonneg_right (termWeightAt_nonneg c a (n + 1) n))

private lemma gammaApproxAux_eq_sum (c : Nat.Partrec.Code) (a : List Bool) (n m : ℕ) :
    (gammaApproxAux c a n m : ℝ) = ∑ k ∈ Finset.range m, (termWeightAt c a n k : ℝ) := by
  induction m with
  | zero => simp [gammaApproxAux, gammaApproxAuxWith]
  | succ m ih => simp [gammaApproxAux, gammaApproxAuxWith, Finset.sum_range_succ, ih]

private lemma evalnFQ_sound {E : Encoding} {hE : IsComputableEncoding E}
    {n : ℕ} {x : List (List Bool)} {st : FQSt}
    (h : evalnFQ (repairedFQCode E hE) n x = some st) :
    st ∈ repairedFQ E enumRatMeasure x := by
  dsimp only [evalnFQ] at h; obtain ⟨v, hv, hdv⟩ := Option.bind_eq_some_iff.mp h
  have hev : v ∈ (repairedFQCode E hE).eval (encodeStrSeq x) :=
    Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hv)
  rw [eval_repairedFQCode, Part.mem_map_iff] at hev
  obtain ⟨st', hst', rfl⟩ := hev
  rw [decodeFQState_encodeFQState, Option.some.injEq] at hdv; exact hdv ▸ hst'

private lemma evalnFQ_complete {E : Encoding} {hE : IsComputableEncoding E}
    {x : List (List Bool)} {st : FQSt} (h : st ∈ repairedFQ E enumRatMeasure x) :
    ∃ N : ℕ, ∀ n ≥ N, evalnFQ (repairedFQCode E hE) n x = some st := by
  have hev : encodeFQState st ∈ (repairedFQCode E hE).eval (encodeStrSeq x) := by
    rw [eval_repairedFQCode]; exact Part.mem_map _ h
  obtain ⟨N, hN⟩ := Nat.Partrec.Code.evaln_complete.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  dsimp only [evalnFQ]
  rw [Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hn hN), Option.bind_some,
    decodeFQState_encodeFQState]

private lemma checkCodeAt_sound {E : Encoding} {hE : IsComputableEncoding E}
    {a : List Bool} {n m : ℕ} (h : checkCodeAt (repairedFQCode E hE) a n m = true) :
    ∃ x : List (List Bool), decodeStrSeq m = some x ∧ encodeStrSeq x = m ∧ InG E a x := by
  dsimp only [checkCodeAt, checkCodeAtWith] at h
  cases hdec : decodeStrSeq m with
  | none => simp [hdec] at h
  | some x =>
    simp only [hdec, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨x, rfl, h.1, ?_⟩
    by_cases ha : a.length = 0
    · have ha0 : a = [] := List.length_eq_zero_iff.mp ha
      have hx0 : x = [] := by
        simp only [ha, decide_true, Bool.cond_true, decide_eq_true_eq] at h
        exact List.length_eq_zero_iff.mp h.2
      subst ha0 hx0; simp [InG]
    · have hane : a ≠ [] := fun h0 ↦ ha (by simp [h0])
      simp only [ha, decide_false, Bool.cond_false] at h
      have hne := h.2
      dsimp only [checkCodeNonempty, checkCodeNonemptyWith] at hne
      by_cases hx : x.length = 0
      · simp [hx] at hne
      · have hxne : x ≠ [] := fun h0 ↦ hx (by simp [h0])
        simp only [hx, decide_false, Bool.cond_false] at hne
        cases h0 : evalnFQ (repairedFQCode E hE) n (x.take (x.length - 1)) with
        | none => simp [h0] at hne
        | some st₀ =>
          cases h1 : evalnFQ (repairedFQCode E hE) n x with
          | none => simp [h0, h1] at hne
          | some st₁ =>
            rw [h0, h1] at hne
            rcases st₀ with ⟨⟨a', b'⟩, qs'⟩; rcases st₁ with ⟨⟨a'', b''⟩, qs''⟩
            simp only [Option.elim_some, checkStatePair, Bool.and_eq_true, decide_eq_true_eq] at hne
            have hx_eq : x.take (x.length - 1) ++ [x.getLast hxne] = x := by
              rw [← List.dropLast_eq_take]; exact List.dropLast_append_getLast hxne
            simp only [InG, ite_eq_right_iff.mpr fun hnil ↦ False.elim (hane hnil)]
            exact ⟨x.take (x.length - 1), x.getLast hxne, a', b', qs', a'', b'', qs'',
              hx_eq.symm, evalnFQ_sound h0, hx_eq.symm ▸ evalnFQ_sound h1,
              hne.1.1, hne.1.2, hne.2⟩

private lemma checkCodeAt_complete {E : Encoding} {hE : IsComputableEncoding E}
    {a : List Bool} {x : List (List Bool)} (hx : InG E a x) :
    ∃ N : ℕ, ∀ n ≥ N, checkCodeAt (repairedFQCode E hE) a n (encodeStrSeq x) = true := by
  by_cases ha : a = []
  · subst ha; simp only [InG, ↓reduceIte] at hx; subst hx
    exact ⟨0, fun n _ ↦ by simp [checkCodeAt, checkCodeAtWith, decodeStrSeq_encodeStrSeq]⟩
  · simp only [InG, ite_eq_right_iff.mpr fun h0 ↦ False.elim (ha h0)] at hx
    rcases hx with ⟨x₀, s, a', b', qs', a'', b'', qs'', rfl, h0, h1, ha', hne, ha''⟩
    obtain ⟨n₀, hn₀⟩ := evalnFQ_complete (hE := hE) h0
    obtain ⟨n₁, hn₁⟩ := evalnFQ_complete (hE := hE) h1
    refine ⟨max n₀ n₁, fun n hn ↦ ?_⟩
    have htake : (x₀ ++ [s]).take ((x₀ ++ [s]).length - 1) = x₀ := by
      rw [List.length_append, List.length_singleton]; simp
    have hal : a.length ≠ 0 := fun hlen ↦ ha (List.length_eq_zero_iff.mp hlen)
    have hxl : (x₀ ++ [s]).length ≠ 0 := by simp
    simp only [checkCodeAt, checkCodeAtWith, decodeStrSeq_encodeStrSeq, Option.elim_some,
      hal, decide_false, Bool.cond_false, decide_true, Bool.true_and,
      checkCodeNonempty, checkCodeNonemptyWith, hxl, htake,
      hn₀ n ((le_max_left _ _).trans hn), hn₁ n ((le_max_right _ _).trans hn)]
    simp [checkStatePair, ha', hne, ha'']

private lemma tendsto_gammaApprox (E : Encoding) (hE : IsComputableEncoding E) (a : List Bool) :
    Filter.Tendsto (fun n ↦ (gammaApprox (repairedFQCode E hE) a n : ℝ))
      Filter.atTop (𝓝 (gamma E a)) := by
  classical
  let c := repairedFQCode E hE
  let S : ℕ → ℝ := fun k ↦
    match decodeStrSeq k with
    | none => 0
    | some x => if encodeStrSeq x = k ∧ InG E a x then (strSeqWeight x : ℝ) else 0
  have hS_nn : ∀ k : ℕ, 0 ≤ S k := fun k ↦ by
    dsimp only [S]; cases decodeStrSeq k with
    | none => exact le_rfl
    | some x =>
      dsimp only; split_ifs
      · exact Rat.cast_nonneg.mpr (strSeqWeight_nonneg x)
      · exact le_rfl
  have hsG := summable_gammaInd E a
  have hS_enc : ∀ x, S (encodeStrSeq x) = gammaInd (InG E a) x := fun x ↦ by
    dsimp only [S]; rw [decodeStrSeq_encodeStrSeq]
    by_cases hx : InG E a x <;> simp [gammaInd_of_pos, gammaInd_of_neg, hx]
  have hS_nz : ∀ k, S k ≠ 0 → ∃ x : List (List Bool), encodeStrSeq x = k ∧ InG E a x := by
    intro k hk; dsimp only [S] at hk
    cases hdec : decodeStrSeq k with
    | none => simp [hdec] at hk
    | some x =>
      simp only [hdec] at hk
      split_ifs at hk with hcond
      · exact ⟨x, hcond.1, hcond.2⟩
      · contradiction
  have hS_supp : Function.support S ⊆ Set.range encodeStrSeq := fun k hk ↦ by
    obtain ⟨x, hx, _⟩ := hS_nz k hk; exact ⟨x, hx⟩
  have htsum_eq : ∑' k : ℕ, S k = gamma E a := by
    rw [← encodeStrSeq_injective.tsum_eq hS_supp]; simp_rw [hS_enc, gamma_def]
  have hsS : Summable S :=
    (encodeStrSeq_injective.summable_iff (Function.support_subset_iff'.mp hS_supp)).mp (by
      simpa only [Function.comp_def, hS_enc] using hsG)
  have hterm_le : ∀ n k : ℕ, (termWeightAt c a n k : ℝ) ≤ S k := fun n k ↦ by
    by_cases hck : checkCodeAt c a n k = true
    · obtain ⟨x, hdec, henc, hmem⟩ := checkCodeAt_sound (hE := hE) hck
      dsimp only [termWeightAt, termWeightAtWith, S]; simp [hck, hdec, henc, hmem]
    · have hckf : checkCodeAt c a n k = false := Bool.eq_false_iff.mpr hck
      dsimp only [termWeightAt, termWeightAtWith]; simp [hckf, hS_nn k]
  have hle_gamma : ∀ n : ℕ, (gammaApprox c a n : ℝ) ≤ gamma E a := fun n ↦ by
    dsimp only [gammaApprox]; rw [gammaApproxAux_eq_sum]
    calc ∑ k ∈ Finset.range n, (termWeightAt c a n k : ℝ)
        ≤ ∑ k ∈ Finset.range n, S k := Finset.sum_le_sum fun k _ ↦ hterm_le n k
      _ ≤ ∑' k : ℕ, S k := hsS.sum_le_tsum (Finset.range n) (fun k _ ↦ hS_nn k)
      _ = gamma E a := htsum_eq
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsS.hasSum.tendsto_sum_nat (ε / 2) (by linarith)
  have hK_low : gamma E a - ε / 2 < ∑ k ∈ Finset.range K, S k := by
    have := abs_sub_lt_iff.mp (hK K le_rfl); rw [htsum_eq] at this; linarith
  let F := (Finset.range K).filter (fun k ↦ S k ≠ 0)
  let Nfn : ℕ → ℕ := fun k ↦
    if h : ∃ x : List (List Bool), encodeStrSeq x = k ∧ InG E a x then
      Classical.choose (checkCodeAt_complete (hE := hE) h.choose_spec.2)
    else 0
  refine ⟨max K (F.sup Nfn), fun n hn ↦ ?_⟩
  have hKn : K ≤ n := (le_max_left _ _).trans hn
  have hFn : F.sup Nfn ≤ n := (le_max_right _ _).trans hn
  have hsum_F : ∑ k ∈ Finset.range K, S k = ∑ k ∈ F, (termWeightAt c a n k : ℝ) := by
    have h1 : ∑ k ∈ Finset.range K, S k = ∑ k ∈ F, S k := by
      dsimp only [F]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : S k = 0 <;> simp [hk]
    rw [h1]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hex := hS_nz k (Finset.mem_filter.mp hk).2
    have hNk : Nfn k ≤ n := (Finset.le_sup hk).trans hFn
    dsimp only [Nfn] at hNk; simp only [hex, ↓reduceDIte] at hNk
    let x := hex.choose
    have hx_enc : encodeStrSeq x = k := hex.choose_spec.1
    have hx_inG : InG E a x := hex.choose_spec.2
    have hspec := Classical.choose_spec (checkCodeAt_complete (hE := hE) hx_inG) n hNk
    rw [hx_enc] at hspec
    have hdec : decodeStrSeq k = some x := by rw [← hx_enc, decodeStrSeq_encodeStrSeq]
    dsimp only [termWeightAt, termWeightAtWith, S]
    simp [c, hspec, hdec, hx_enc, hx_inG]
  have hF_sub : F ⊆ Finset.range n := (Finset.filter_subset _ _).trans (Finset.range_mono hKn)
  have hlow : gamma E a - ε / 2 < (gammaApprox c a n : ℝ) := by
    dsimp only [gammaApprox]
    rw [gammaApproxAux_eq_sum]
    have hle_sum : ∑ k ∈ F, (termWeightAt c a n k : ℝ) ≤
        ∑ k ∈ Finset.range n, (termWeightAt c a n k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun k _ _ ↦
        Rat.cast_nonneg.mpr (termWeightAt_nonneg c a n k)
    linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hle_gamma n]

/-- **Claim (`L328-355`)**: For any computable encoding `E`, `gammaSemimeasure E` is a lower
semicomputable semimeasure, and its capital is a left-c.e. supermartingale. -/
theorem gamma_isLowerSemicomputableSemimeasure (E : Encoding) (hE : IsComputableEncoding E) :
    IsLowerSemicomputableSemimeasure (gammaSemimeasure E) ∧
      IsCESupermartingale (gammaSemimeasure E).capital := by
  have hsem : IsLowerSemicomputableSemimeasure (gammaSemimeasure E) := by
    rw [isLowerSemicomputableSemimeasure_iff, isLowerSemicomputable_iff]
    exact ⟨gammaApprox (repairedFQCode E hE), computable₂_gammaApprox (repairedFQCode E hE),
      gammaApprox_mono (repairedFQCode E hE), tendsto_gammaApprox E hE⟩
  exact ⟨hsem, hsem.isCESupermartingale_capital⟩

end ComputableApproximation

section MainTheorem

private lemma two_pow_goodA_mul_strSeqWeight (E : Encoding) (n : ℕ) :
    (2 : ℝ) ^ (goodA E n).length * (strSeqWeight (goodPrefix E n) : ℝ) = (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [goodPrefix_succ, strSeqWeight_append_singleton, goodA_length_succ]
    push_cast
    have hinv : (2 : ℝ) ^ (2 * (goodSeq E n).length + 2) *
        (2 : ℝ)⁻¹ ^ (2 * (goodSeq E n).length + 1) = 2 := by
      rw [show 2 * (goodSeq E n).length + 2 = (2 * (goodSeq E n).length + 1) + 1 by omega,
        pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    calc (2 : ℝ) ^ ((goodA E n).length + (2 * (goodSeq E n).length + 2)) *
          ((strSeqWeight (goodPrefix E n) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * (goodSeq E n).length + 1))
        = ((2 : ℝ) ^ (goodA E n).length * (strSeqWeight (goodPrefix E n) : ℝ)) *
            ((2 : ℝ) ^ (2 * (goodSeq E n).length + 2) *
              (2 : ℝ)⁻¹ ^ (2 * (goodSeq E n).length + 1)) := by rw [pow_add]; ring
      _ = (2 : ℝ) ^ (n + 1) := by rw [ih, hinv, pow_succ]

private lemma inG_goodPrefix (E : Encoding) {n : ℕ} (hn : 1 ≤ n) :
    InG E (goodA E n) (goodPrefix E n) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  have hlen : (goodA E m).length < (goodA E (m + 1)).length := by rw [goodA_length_succ]; omega
  have hane : goodA E (m + 1) ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hne' : goodA E m ≠ goodA E (m + 1) := fun h0 ↦ by rw [h0] at hlen; exact hlen.false
  simp only [InG, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hane h0)]
  exact ⟨goodPrefix E m, goodSeq E m, goodA E m, goodB E m, goodQs E m,
    goodA E (m + 1), goodB E (m + 1), goodQs E (m + 1), goodPrefix_succ E m,
    goodState_mem E m, goodPrefix_succ E m ▸ goodState_mem E (m + 1),
    goodA_isPrefix_succ E m, hne', List.prefix_rfl⟩

private lemma gamma_goodA_ge (E : Encoding) (n : ℕ) :
    (strSeqWeight (goodPrefix E n) : ℝ) ≤ gamma E (goodA E n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [gamma_def]
    have hle := (summable_gammaInd E (goodA E (n + 1))).le_tsum (goodPrefix E (n + 1))
      (fun x _ ↦ gammaInd_nonneg _ x)
    rwa [gammaInd_of_pos (inG_goodPrefix E (Nat.succ_pos n))] at hle

/-- **Claim (`L357-363`)**: If `E` is a computable encoding, then `goodAlpha E` is not Martin-Löf
random. -/
theorem goodAlpha_not_isMartinLofRandom (E : Encoding) (hE : IsComputableEncoding E) :
    ¬ IsMartinLofRandom (goodAlpha E) := by
  refine (gamma_isLowerSemicomputableSemimeasure E hE).1.not_isMartinLofRandom_of_winsOn ?_
  rw [Semimeasure.winsOn_iff, succeedsOn_def]
  intro B
  have hpow_ge : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast; have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt B
  refine ⟨(goodA E k).length, ?_⟩
  rw [Semimeasure.capital_def, prefixWord_goodAlpha_eq, gammaSemimeasure_toFun]
  calc B ≤ (2 : ℝ) ^ k := hk.le.trans (hpow_ge k)
    _ = (2 : ℝ) ^ (goodA E k).length * (strSeqWeight (goodPrefix E k) : ℝ) :=
        (two_pow_goodA_mul_strSeqWeight E k).symm
    _ ≤ (2 : ℝ) ^ (goodA E k).length * gamma E (goodA E k) :=
        mul_le_mul_of_nonneg_left (gamma_goodA_ge E k) (by positivity)

/-- **Theorem 3.1 (`\label{thm_no_E_for_PCR}`, `L193-195`)**: There is no computable encoding
`E` sending every non-Martin-Löf random sequence `α` solely to non-partially-computably-random
sequences. -/
theorem thm_no_E_for_PCR :
    ¬ ∃ E : Encoding, IsComputableEncoding E ∧
      ∀ α : ℕ → Bool, ¬ IsMartinLofRandom α →
        ∀ β ∈ E.seqImage α, ¬ IsPartiallyComputablyRandom β := by
  rintro ⟨E, hE, hno⟩
  exact hno (goodAlpha E) (goodAlpha_not_isMartinLofRandom E hE) (goodBeta E)
    (goodBeta_mem_encoding E) (goodBeta_isPartiallyComputablyRandom E)

end MainTheorem

end Papers.arxiv_2610_13585
