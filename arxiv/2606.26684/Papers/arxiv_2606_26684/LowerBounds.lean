module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Schulz, "Parallel Communicating Finite
   Automata: The Non-Forgetting Model", arXiv:2606.26684, https://arxiv.org/abs/2606.26684, DOI:
   https://doi.org/10.4204/EPTCS.446.6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26684.LowerBoundsTwoHead
public import Papers.arxiv_2606_26684.WitnessLrc
public import Papers.arxiv_2606_26684.WitnessLrcc

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 7 Negative Part and Strict Hierarchy Separations

Formalizes the negative part of Theorem 7 (`\label{Th-nfDCPCFAsinDRPCFA}`, `main.tex:547-655`)
of Jana Schulz, *"Parallel Communicating Finite Automata: The Non-Forgetting Model"*
(`arXiv:2606.26684`): for every `k ≥ 1`, `L_rcc ∉ ℒ(nfDCPCFA(k))` (and hence
`L_rcc ∉ ℒ(DCPCFA(k))`), together with the strict inclusion hierarchy (`main.tex:544, 679`,
Figure 1) for all `k ≥ 2`.

## Main results

* `lrcc_not_mem_nfDCPCFA`: for all `k ≥ 1`, `L_rcc ∉ ℒ(nfDCPCFA(k))`.
* `lrcc_not_mem_dcpcfa`: for all `k ≥ 1`, `L_rcc ∉ ℒ(DCPCFA(k))`.
* `nfDCPCFALang_ssubset_kDFALang`, `dcpcfaLang_ssubset_kDFALang`,
  `nfDCPCFALang_ssubset_nfDRCPCFALang`, `nfDCPCFALang_ssubset_nfDPCFALang`,
  `nfDCPCFALang_ssubset_nfDRPCFALang`: strict inclusions for all `k ≥ 2` (witnessed by `L_rc` at
  `k = 2` and `L_rcc` at `k ≥ 3`).
-/

public section

namespace Papers.arxiv_2606_26684

/-! ### Speed-score helper and `L_rcc` block coordinates -/

private theorem speed_score_cmp {M p₁ d₁ p₂ d₂ : ℕ}
    (hd1_pos : 1 ≤ d₁) (hd1_le : d₁ ≤ M) (hd2_pos : 1 ≤ d₂) (hd2_le : d₂ ≤ M) :
    (p₁ * (M.factorial / d₁) = p₂ * (M.factorial / d₂) ↔ p₁ * d₂ = p₂ * d₁) ∧
    (p₁ * (M.factorial / d₁) < p₂ * (M.factorial / d₂) ↔ p₁ * d₂ < p₂ * d₁) := by
  have hdvd1 : d₁ ∣ M.factorial := Nat.dvd_factorial hd1_pos hd1_le
  have hdvd2 : d₂ ∣ M.factorial := Nat.dvd_factorial hd2_pos hd2_le
  have h1 : d₁ * (M.factorial / d₁) = M.factorial := Nat.mul_div_cancel' hdvd1
  have h2 : d₂ * (M.factorial / d₂) = M.factorial := Nat.mul_div_cancel' hdvd2
  have hfact_pos : 0 < M.factorial := Nat.factorial_pos M
  have hmul_eq : d₁ * d₂ * (p₁ * (M.factorial / d₁)) = (p₁ * d₂) * M.factorial := by
    calc d₁ * d₂ * (p₁ * (M.factorial / d₁))
        = (p₁ * d₂) * (d₁ * (M.factorial / d₁)) := by ring
      _ = (p₁ * d₂) * M.factorial := by rw [h1]
  have hmul_eq2 : d₁ * d₂ * (p₂ * (M.factorial / d₂)) = (p₂ * d₁) * M.factorial := by
    calc d₁ * d₂ * (p₂ * (M.factorial / d₂))
        = (p₂ * d₁) * (d₂ * (M.factorial / d₂)) := by ring
      _ = (p₂ * d₁) * M.factorial := by rw [h2]
  have hd12_pos : 0 < d₁ * d₂ := Nat.mul_pos (by omega) (by omega)
  constructor
  · constructor
    · intro h
      have h' := congrArg (fun x => d₁ * d₂ * x) h
      rw [hmul_eq, hmul_eq2] at h'
      exact Nat.eq_of_mul_eq_mul_right hfact_pos h'
    · intro h
      have h' : d₁ * d₂ * (p₁ * (M.factorial / d₁)) = d₁ * d₂ * (p₂ * (M.factorial / d₂)) := by
        rw [hmul_eq, hmul_eq2, h]
      exact Nat.eq_of_mul_eq_mul_left hd12_pos h'
  · constructor
    · intro h
      have h' : d₁ * d₂ * (p₁ * (M.factorial / d₁)) < d₁ * d₂ * (p₂ * (M.factorial / d₂)) :=
        Nat.mul_lt_mul_of_pos_left h hd12_pos
      rw [hmul_eq, hmul_eq2] at h'
      exact Nat.lt_of_mul_lt_mul_right h'
    · intro h
      have h' : d₁ * d₂ * (p₁ * (M.factorial / d₁)) < d₁ * d₂ * (p₂ * (M.factorial / d₂)) := by
        rw [hmul_eq, hmul_eq2]
        exact Nat.mul_lt_mul_of_pos_right h hfact_pos
      exact Nat.lt_of_mul_lt_mul_left h'

private theorem card_tapeSymbol_sym5 : Fintype.card (TapeSymbol Sym5) = 6 := by
  have he : TapeSymbol Sym5 ≃ Option Sym5 :=
    { toFun := fun x => match x with | .eoi => none | .sym s => some s
      invFun := fun o => match o with | none => .eoi | some s => .sym s
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun o => by cases o <;> rfl }
  have he5 : Sym5 ≃ Fin 5 :=
    { toFun := fun s => match s with
        | .a => ⟨0, by decide⟩ | .b => ⟨1, by decide⟩ | .c => ⟨2, by decide⟩
        | .hash => ⟨3, by decide⟩ | .dollar => ⟨4, by decide⟩
      invFun := fun i => match i.val with
        | 0 => .a | 1 => .b | 2 => .c | 3 => .hash | _ => .dollar
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  rw [Fintype.card_congr he, Fintype.card_option, Fintype.card_congr he5, Fintype.card_fin]

private def lPv1 (n : ℕ) : ℕ := n + 1 + n ^ 3
private def lPv1End (n : ℕ) : ℕ := 2 * n + 1 + n ^ 3
private def lPdol (n : ℕ) : ℕ := n ^ 3 + n ^ 2 + 2 * n + 1
private def lPv2 (n : ℕ) : ℕ := lPdol n + 1
private def lPv2End (n : ℕ) : ℕ := lPdol n + 1 + n
private def lPa2End (n : ℕ) : ℕ := lPv2End n + n ^ 2
private def lPh2 (n : ℕ) : ℕ := lPa2End n + n ^ 4
private def lPu2 (n : ℕ) : ℕ := lPh2 n + 1
private def lLen (n : ℕ) : ℕ := lPu2 n + n

private def lPadV (n : ℕ) (v : Fin n → Bool) : List Sym5 :=
  ofFnBoolWord v ++ List.replicate (n ^ 2) .a

private theorem lPadV_ab (n : ℕ) (v : Fin n → Bool) : IsABWord (lPadV n v) := by
  refine isABWord_append.2 ⟨isABWord_ofFnBoolWord v, (isABWord_iff _).2 fun s hs => ?_⟩
  rw [List.mem_replicate] at hs
  exact Or.inl hs.2

private theorem lPadV_len (n : ℕ) (v : Fin n → Bool) : (lPadV n v).length = n + n ^ 2 := by
  simp [lPadV, length_ofFnBoolWord]

private theorem lPadV_inj (n : ℕ) : Function.Injective (lPadV n) := by
  intro v₁ v₂ h
  have hpref : ofFnBoolWord v₁ = ofFnBoolWord v₂ :=
    (List.append_left_inj (List.replicate (n ^ 2) Sym5.a)).1 h
  exact ofFnBoolWord_injective hpref

private def lWGen (n : ℕ) (u v₁ v₂ u' : Fin n → Bool) : List Sym5 :=
  wordLrccGen (ofFnBoolWord u) (lPadV n v₁) (n ^ 3) (lPadV n v₂) (n ^ 4) (ofFnBoolWord u')

private abbrev lW (n : ℕ) (u v : Fin n → Bool) : List Sym5 := lWGen n u v v u

private theorem lWGen_len (n : ℕ) (u v₁ v₂ u' : Fin n → Bool) :
    (lWGen n u v₁ v₂ u').length = lLen n := by
  simp only [lWGen, length_wordLrccGen, length_ofFnBoolWord, lPadV_len, lLen, lPu2, lPh2,
    lPa2End, lPv2End, lPdol]
  omega

private theorem lLen_succ_le (n : ℕ) : lLen n + 1 ≤ 12 * (n + 1) ^ 4 := by
  simp only [lLen, lPu2, lPh2, lPa2End, lPv2End, lPdol]
  have h1 : n ^ 3 ≤ (n + 1) ^ 4 :=
    calc n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ n) 3
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have h2 : n ^ 2 ≤ (n + 1) ^ 4 :=
    calc n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have h3 : n ≤ (n + 1) ^ 4 :=
    calc n ≤ n + 1 := Nat.le_succ n
      _ = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have h4 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow 4 (n + 1) (Nat.succ_pos n)
  have h5 : n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ n) 4
  omega

private theorem lW_eq_u2 {n : ℕ} (u v₁ v₂ u₁ u₂ : Fin n → Bool) {p : ℕ} (hp : p < lPu2 n) :
    headSym ((lWGen n u v₁ v₂ u₁).drop p) = headSym ((lWGen n u v₁ v₂ u₂).drop p) := by
  let pref := ofFnBoolWord u ++ [.hash] ++ List.replicate (n ^ 3) .c ++ lPadV n v₁ ++ [.dollar] ++
    lPadV n v₂ ++ List.replicate (n ^ 4) .c ++ [.hash]
  have h1 : lWGen n u v₁ v₂ u₁ = pref ++ ofFnBoolWord u₁ ++ [] := by
    simp [lWGen, pref, wordLrccGen_split_u', List.append_assoc]
  have h2 : lWGen n u v₁ v₂ u₂ = pref ++ ofFnBoolWord u₂ ++ [] := by
    simp [lWGen, pref, wordLrccGen_split_u', List.append_assoc]
  rw [h1, h2]
  refine headSym_drop_mid_eq (by simp [length_ofFnBoolWord]) (Or.inl ?_)
  simp only [pref, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    length_ofFnBoolWord, lPadV_len]
  simp only [lPu2, lPh2, lPa2End, lPv2End, lPdol] at hp
  omega

private theorem lW_eq_u1 {n : ℕ} (u₁ u₂ v₁ v₂ u' : Fin n → Bool) {p : ℕ} (hp : n ≤ p) :
    headSym ((lWGen n u₁ v₁ v₂ u').drop p) = headSym ((lWGen n u₂ v₁ v₂ u').drop p) := by
  let suf := [.hash] ++ List.replicate (n ^ 3) .c ++ lPadV n v₁ ++ [.dollar] ++ lPadV n v₂ ++
    List.replicate (n ^ 4) .c ++ [.hash] ++ ofFnBoolWord u'
  have h1 : lWGen n u₁ v₁ v₂ u' = [] ++ ofFnBoolWord u₁ ++ suf := by
    simp [lWGen, suf, wordLrccGen_split_u, List.append_assoc]
  have h2 : lWGen n u₂ v₁ v₂ u' = [] ++ ofFnBoolWord u₂ ++ suf := by
    simp [lWGen, suf, wordLrccGen_split_u, List.append_assoc]
  rw [h1, h2]
  refine headSym_drop_mid_eq (by simp [length_ofFnBoolWord]) (Or.inr ?_)
  simp [length_ofFnBoolWord]; omega

private theorem lW_eq_v2 {n : ℕ} (u v₁ v₂a v₂b u' : Fin n → Bool) {p : ℕ}
    (hp : p < lPv2 n ∨ lPv2End n ≤ p) :
    headSym ((lWGen n u v₁ v₂a u').drop p) = headSym ((lWGen n u v₁ v₂b u').drop p) := by
  let A0 := ofFnBoolWord u ++ [.hash] ++ List.replicate (n ^ 3) .c ++ lPadV n v₁ ++ [.dollar]
  let B0 := List.replicate (n ^ 2) .a ++ List.replicate (n ^ 4) .c ++ [.hash] ++ ofFnBoolWord u'
  have h1 : lWGen n u v₁ v₂a u' = A0 ++ ofFnBoolWord v₂a ++ B0 := by
    simp [lWGen, A0, B0, lPadV, wordLrccGen_split_v', List.append_assoc]
  have h2 : lWGen n u v₁ v₂b u' = A0 ++ ofFnBoolWord v₂b ++ B0 := by
    simp [lWGen, A0, B0, lPadV, wordLrccGen_split_v', List.append_assoc]
  rw [h1, h2]
  refine headSym_drop_mid_eq (by simp [length_ofFnBoolWord]) ?_
  rcases hp with h | h
  · left
    simp only [A0, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      length_ofFnBoolWord, lPadV_len]
    simp only [lPv2, lPdol] at h; omega
  · right
    simp only [A0, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      length_ofFnBoolWord, lPadV_len]
    simp only [lPv2End, lPdol] at h; omega

private theorem lW_eq_v1 {n : ℕ} (u v₁a v₁b v₂ u' : Fin n → Bool) {p : ℕ}
    (hp : p < lPv1 n ∨ lPv1End n ≤ p) :
    headSym ((lWGen n u v₁a v₂ u').drop p) = headSym ((lWGen n u v₁b v₂ u').drop p) := by
  let A0 := ofFnBoolWord u ++ [.hash] ++ List.replicate (n ^ 3) .c
  let B0 := List.replicate (n ^ 2) .a ++ [.dollar] ++ lPadV n v₂ ++
    List.replicate (n ^ 4) .c ++ [.hash] ++ ofFnBoolWord u'
  have h1 : lWGen n u v₁a v₂ u' = A0 ++ ofFnBoolWord v₁a ++ B0 := by
    simp [lWGen, A0, B0, lPadV, wordLrccGen_split_v, List.append_assoc]
  have h2 : lWGen n u v₁b v₂ u' = A0 ++ ofFnBoolWord v₁b ++ B0 := by
    simp [lWGen, A0, B0, lPadV, wordLrccGen_split_v, List.append_assoc]
  rw [h1, h2]
  refine headSym_drop_mid_eq (by simp [length_ofFnBoolWord]) ?_
  rcases hp with h | h
  · left
    simp only [A0, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      length_ofFnBoolWord]
    simp only [lPv1] at h; omega
  · right
    simp only [A0, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      length_ofFnBoolWord]
    simp only [lPv1End] at h; omega

private theorem lW_c1_block {n : ℕ} (u v₁ v₂ u' : Fin n → Bool) {p : ℕ}
    (h1 : n + 1 ≤ p) (h2 : p < lPv1 n) :
    headSym ((lWGen n u v₁ v₂ u').drop p) = .sym .c := by
  let A0 := ofFnBoolWord u ++ [.hash]
  let B0 := lPadV n v₁ ++ [.dollar] ++ lPadV n v₂ ++ List.replicate (n ^ 4) .c ++ [.hash] ++
    ofFnBoolWord u'
  have heq : lWGen n u v₁ v₂ u' = A0 ++ List.replicate (n ^ 3) .c ++ B0 := by
    simp [lWGen, A0, B0, wordLrccGen_split_c1, List.append_assoc]
  rw [heq]
  refine headSym_drop_replicate_mid A0 B0 .c (n ^ 3) p ?_ ?_
  · simp [A0, length_ofFnBoolWord]; omega
  · simp [A0, length_ofFnBoolWord]; simp only [lPv1] at h2; omega

private theorem lW_pref_agree {n : ℕ} (u₀ v₁ v₂ : Fin n → Bool) {p : ℕ} (hp : p < lPv1 n) :
    headSym ((lW n u₀ v₁).drop p) = headSym ((lW n u₀ v₂).drop p) := by
  have h1 := lW_eq_v1 u₀ v₁ v₂ v₁ u₀ (Or.inl hp)
  have hp2 : p < lPv2 n := by simp only [lPv1, lPv2, lPdol] at hp ⊢; omega
  have h2 := lW_eq_v2 u₀ v₂ v₁ v₂ u₀ (Or.inl hp2)
  exact h1.trans h2

/-! ### Component speed extraction and speed-group partition -/

private theorem lrcc_component_speed {k n M : ℕ} {S : Fin k → Type} [∀ i, Fintype (S i)]
    {A : NfPCFA k Sym5 S} {c₀ : Fin k} (hdet : A.IsDeterministic)
    (u₀ : Fin n → Bool) (run : (v : Fin n → Bool) → NfDcpcfaRun A c₀ (lW n u₀ v))
    (hn1 : 1 ≤ n) (hMn : M + 1 ≤ n) {j : Fin k} (hj : j ≠ c₀)
    (hMj : Fintype.card (S j) ≤ M)
    (hreach : ∃ t s p, A.compTrace j (lW n u₀ (fun _ => false)) t = some (s, p) ∧ lPv1 n ≤ p) :
    ∃ d : ℕ × ℕ × ℕ,
      (∀ v, d.1 ≤ (run v).T → (run v).pos d.1 j = lPv1 n ∧ ∀ t < d.1, (run v).pos t j < lPv1 n) ∧
      1 ≤ d.2.1 ∧ d.2.1 ≤ M ∧ 1 ≤ d.2.2 ∧ d.2.2 ≤ d.2.1 ∧
      d.2.1 * n ^ 3 ≤ d.2.2 * d.1 + 2 * M ^ 2 ∧
      d.2.2 * d.1 ≤ d.2.1 * n ^ 3 + M ^ 2 * (n + 3) := by
  let vRef : Fin n → Bool := fun _ => false
  let wRef := lW n u₀ vRef
  rcases hreach with ⟨t0, s0, p0, htr0, hp0⟩
  have hdef0 : ∀ t ≤ t0, (A.compTrace j wRef t).isSome :=
    A.compTrace_defined_of_le j wRef (by rw [htr0]; rfl)
  let posR : ℕ → ℕ := fun t => (Option.getD (A.compTrace j wRef t) (A.init j, 0)).2
  have htrR : ∀ t ≤ t0, ∃ s, A.compTrace j wRef t = some (s, posR t) := by
    intro t ht
    rcases Option.isSome_iff_exists.1 (hdef0 t ht) with ⟨⟨s, p⟩, hsp⟩
    exact ⟨s, by simp [posR, hsp]⟩
  have hstepR : ∀ t < t0, posR t ≤ posR (t + 1) ∧ posR (t + 1) ≤ posR t + 1 := by
    intro t ht
    rcases htrR (t + 1) (by omega) with ⟨s1, hs1⟩
    rcases htrR t (by omega) with ⟨s0', hs0'⟩
    rcases A.compTrace_pred j wRef hs1 with ⟨sa, pa, d, hpa, _, hsp⟩
    rw [hs0'] at hpa
    rcases Prod.mk.inj (Option.some.inj hpa) with ⟨rfl, rfl⟩
    rw [hsp]
    exact ⟨le_stepPos wRef.length _ d (A.compTrace_pos_le j wRef t _ _ hs0'),
      stepPos_le_succ wRef.length _ d⟩
  have hposR0 : posR 0 = 0 := by
    have h0 := (run vRef).compTrace_eq hdet hj (Nat.zero_le _)
    rw [(run vRef).pos_zero j] at h0
    simp [posR, wRef, h0]
  have hposRt0 : lPv1 n ≤ posR t0 := by
    dsimp only [posR, wRef]
    rw [htr0]
    exact hp0
  rcases first_reach_nat hposR0 hstepR hposRt0 with ⟨Tj, hTj_le, hposTj, hltTj, _⟩
  rcases htrR Tj hTj_le with ⟨sTj, hsTj⟩
  rw [hposTj] at hsTj
  have hfirst : ∀ t < Tj, ∃ s p, A.compTrace j wRef t = some (s, p) ∧ p < lPv1 n := by
    intro t ht
    rcases htrR t (by omega) with ⟨s, hs⟩
    exact ⟨s, posR t, hs, hltTj t ht⟩
  have hM_lt_n3 : Fintype.card (S j) + 1 ≤ n ^ 3 := by
    have hn3 : n ≤ n ^ 3 :=
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 3 := Nat.pow_le_pow_right hn1 (by decide)
    omega
  rcases A.compTrace_unary_block_speed j (a_blk := .c) (P₀ := n + 1) (N := n ^ 3)
      (by rw [lWGen_len]; simp only [lLen, lPu2, lPh2, lPa2End, lPv2End, lPdol]; omega)
      hM_lt_n3 (fun p h1 h2 => lW_c1_block u₀ vRef vRef u₀ h1 h2)
      hsTj hfirst with
    ⟨pj, dj, hp1, hpM, hd1, hdp, hlo, hhi⟩
  have hMj_sq : Fintype.card (S j) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hMj 2
  refine ⟨(Tj, pj, dj), ?_, hp1, le_trans hpM hMj, hd1, hdp, ?_, ?_⟩
  · intro v hTj_T
    have hagree_v : ∀ t ≤ Tj, A.compTrace j wRef t = A.compTrace j (lW n u₀ v) t := by
      intro t ht
      refine A.compTrace_eq_of_prefix_agree j (by rw [lWGen_len, lWGen_len])
        (fun p hp => lW_pref_agree u₀ vRef v hp) t ?_
      intro t' ht' s' p' htr'
      rcases hfirst t' (by omega) with ⟨s'', p'', htr'', hp''⟩
      rw [htr'] at htr''
      exact (Prod.mk.inj (Option.some.inj htr'')).2 ▸ hp''
    have hAtTj := hagree_v Tj le_rfl
    rw [hsTj, (run v).compTrace_eq hdet hj hTj_T] at hAtTj
    refine ⟨(Prod.mk.inj (Option.some.inj hAtTj)).2.symm, fun t ht => ?_⟩
    have hAt := hagree_v t (Nat.le_of_lt ht)
    rw [(run v).compTrace_eq hdet hj (by omega)] at hAt
    rcases hfirst t ht with ⟨s'', p'', htr'', hp''⟩
    rw [hAt] at htr''
    exact (Prod.mk.inj (Option.some.inj htr'')).2 ▸ hp''
  · dsimp only
    have h2sq : 2 * Fintype.card (S j) ^ 2 ≤ 2 * M ^ 2 := Nat.mul_le_mul_left 2 hMj_sq
    omega
  · dsimp only
    have hsqn : Fintype.card (S j) ^ 2 * (n + 1 + 2) ≤ M ^ 2 * (n + 3) := by
      rw [show n + 1 + 2 = n + 3 by omega]
      exact Nat.mul_le_mul_right (n + 3) hMj_sq
    omega

/-- Bundled rational-speed partition of the non-querying components reaching `lPv1 n`. -/
private structure LrccSpeedGroups {k n M : ℕ} {S : Fin k → Type}
    {A : NfPCFA k Sym5 S} {c₀ : Fin k} (u₀ : Fin n → Bool)
    (run : (v : Fin n → Bool) → NfDcpcfaRun A c₀ (lW n u₀ v)) where
  reachSet : Set (Fin k)
  T_j : Fin k → ℕ
  g : ℕ
  hg_le : g ≤ k
  group : Fin g → Finset (Fin k)
  hgroup_ne : ∀ idx, (group idx).Nonempty
  hgroup_reach : ∀ {idx j}, j ∈ group idx → j ∈ reachSet
  hgroup_ne_c0 : ∀ {idx j}, j ∈ group idx → j ≠ c₀
  hex_group : ∀ j, j ∈ reachSet → ∃ idx, j ∈ group idx
  hnever_lt : ∀ j, j ≠ c₀ → j ∉ reachSet → ∀ v, ∀ t ≤ (run v).T, (run v).pos t j < lPv1 n
  hTj_spec : ∀ {idx j}, j ∈ group idx → ∀ v, T_j j ≤ (run v).T →
    (run v).pos (T_j j) j = lPv1 n ∧ ∀ t < T_j j, (run v).pos t j < lPv1 n
  Tmax : Fin g → ℕ
  B : Fin g → ℕ
  Ck : Fin g → ℕ
  hTj_le_Tmax : ∀ idx j, j ∈ group idx → T_j j ≤ Tmax idx
  hB_def : ∀ idx, B idx = Tmax idx + M * n
  hCk_def : ∀ idx, Ck idx = Tmax idx + M * (n ^ 2 + 2 * n + 2)
  hdiff_speed_gap : ∀ idx₁ idx₂ : Fin g, idx₁.val < idx₂.val →
    ∀ j₂ ∈ group idx₂, Ck idx₁ < T_j j₂
  hCk_lt_Ph2 : ∀ idx : Fin g, Ck idx < lPh2 n
  hB_lt_C : ∀ idx : Fin g, B idx < Ck idx
  hB_before_v2 : ∀ idx j, j ∈ group idx → lPv1 n + (B idx - T_j j) < lPv2 n

private theorem lrcc_build_speed_groups {k n M : ℕ} {S : Fin k → Type} [∀ i, Fintype (S i)]
    {A : NfPCFA k Sym5 S} {c₀ : Fin k} (hdet : A.IsDeterministic)
    (hM_pos : 1 ≤ M) (hMi_le : ∀ i, Fintype.card (S i) ≤ M)
    (hnN0 : 2 * M ^ 3 + 10 ≤ n)
    (u₀ : Fin n → Bool) (run : (v : Fin n → Bool) → NfDcpcfaRun A c₀ (lW n u₀ v)) :
    Nonempty (LrccSpeedGroups (M := M) u₀ run) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hM_le_M3 : M ≤ M ^ 3 :=
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 3 := Nat.pow_le_pow_right hM_pos (by decide)
  have hM2_le_M3 : M ^ 2 ≤ M ^ 3 :=
    calc M ^ 2 ≤ M ^ 2 * M := Nat.le_mul_of_pos_right _ hM_pos
      _ = M ^ 3 := by ring
  let vRef : Fin n → Bool := fun _ => false
  let wRef := lW n u₀ vRef
  let ReachesPv1 (j : Fin k) : Prop :=
    j ≠ c₀ ∧ ∃ t s p, A.compTrace j wRef t = some (s, p) ∧ lPv1 n ≤ p
  have hnever_lt : ∀ j, j ≠ c₀ → ¬ ReachesPv1 j → ∀ v, ∀ t ≤ (run v).T,
      (run v).pos t j < lPv1 n := by
    intro j hj hnot v t ht
    have htr_eq : A.compTrace j wRef t = A.compTrace j (lW n u₀ v) t := by
      refine A.compTrace_eq_of_prefix_agree j (by rw [lWGen_len, lWGen_len])
        (fun p hp => lW_pref_agree u₀ vRef v hp) t ?_
      intro t' _ s' p' htr'
      by_contra hge; push Not at hge
      exact hnot ⟨hj, t', s', p', htr', hge⟩
    rw [(run v).compTrace_eq hdet hj ht] at htr_eq
    by_contra hge; push Not at hge
    exact hnot ⟨hj, t, (run v).st t j, (run v).pos t j, htr_eq, hge⟩
  have hreach_data : ∀ j, ReachesPv1 j →
      ∃ d : ℕ × ℕ × ℕ,
        (∀ v, d.1 ≤ (run v).T → (run v).pos d.1 j = lPv1 n ∧
          ∀ t < d.1, (run v).pos t j < lPv1 n) ∧
        1 ≤ d.2.1 ∧ d.2.1 ≤ M ∧ 1 ≤ d.2.2 ∧ d.2.2 ≤ d.2.1 ∧
        d.2.1 * n ^ 3 ≤ d.2.2 * d.1 + 2 * M ^ 2 ∧
        d.2.2 * d.1 ≤ d.2.1 * n ^ 3 + M ^ 2 * (n + 3) :=
    fun j ⟨hj, htr⟩ => lrcc_component_speed hdet u₀ run hn1 (by omega) hj (hMi_le j) htr
  let reachSet : Finset (Fin k) := Finset.univ.filter ReachesPv1
  let T_j : Fin k → ℕ :=
    fun j => if h : ReachesPv1 j then (Classical.choose (hreach_data j h)).1 else 0
  let p_j : Fin k → ℕ :=
    fun j => if h : ReachesPv1 j then (Classical.choose (hreach_data j h)).2.1 else 1
  let d_j : Fin k → ℕ :=
    fun j => if h : ReachesPv1 j then (Classical.choose (hreach_data j h)).2.2 else 1
  have hTpd_spec : ∀ j (h : ReachesPv1 j),
      (∀ v, T_j j ≤ (run v).T → (run v).pos (T_j j) j = lPv1 n ∧
        ∀ t < T_j j, (run v).pos t j < lPv1 n) ∧
      1 ≤ p_j j ∧ p_j j ≤ M ∧ 1 ≤ d_j j ∧ d_j j ≤ p_j j ∧
      p_j j * n ^ 3 ≤ d_j j * T_j j + 2 * M ^ 2 ∧
      d_j j * T_j j ≤ p_j j * n ^ 3 + M ^ 2 * (n + 3) := by
    intro j h
    simp only [T_j, p_j, d_j, h, ↓reduceDIte]
    exact Classical.choose_spec (hreach_data j h)
  let score : Fin k → ℕ := fun j => p_j j * (M.factorial / d_j j)
  let scoreSet : Finset ℕ := reachSet.image score
  let Lscores : List ℕ := scoreSet.sort (· ≤ ·)
  let g : ℕ := Lscores.length
  have hg_le : g ≤ k := by
    calc g = scoreSet.card := Finset.length_sort (· ≤ ·)
      _ ≤ reachSet.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := Fintype.card_fin k
  have hLscores_mem : ∀ x, x ∈ Lscores ↔ x ∈ scoreSet := fun x => Finset.mem_sort (· ≤ ·)
  have hLscores_strict : ∀ (a b : Fin g), a.val < b.val → Lscores[a.val] < Lscores[b.val] := by
    intro a b hab
    have hpw : Lscores.Pairwise (· < ·) := by
      have hle := Finset.pairwise_sort scoreSet (· ≤ ·)
      have hnd := scoreSet.sort_nodup (· ≤ ·)
      exact List.Pairwise.imp_of_mem (fun {x y} _ _ hxy => lt_of_le_of_ne hxy.1 hxy.2)
        (List.Pairwise.and hle hnd)
    exact (List.pairwise_iff_getElem.1 hpw) a.val b.val a.isLt b.isLt hab
  let group (idx : Fin g) : Finset (Fin k) :=
    reachSet.filter fun j => score j = Lscores[idx.val]
  have hgroup_reach : ∀ {idx j}, j ∈ group idx → ReachesPv1 j :=
    fun hj => (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2
  have hgroup_ne : ∀ idx : Fin g, (group idx).Nonempty := by
    intro idx
    have hmem' : Lscores[idx.val] ∈ scoreSet := (hLscores_mem _).1 (List.getElem_mem idx.isLt)
    rcases Finset.mem_image.1 hmem' with ⟨j, hj, hsc⟩
    exact ⟨j, Finset.mem_filter.2 ⟨hj, hsc⟩⟩
  let Tmax (idx : Fin g) : ℕ := ((group idx).image T_j).max' ((hgroup_ne idx).image T_j)
  have hTmax_mem : ∀ idx : Fin g, ∃ j ∈ group idx, Tmax idx = T_j j := by
    intro idx
    have hmem' := Finset.max'_mem ((group idx).image T_j) ((hgroup_ne idx).image T_j)
    rcases Finset.mem_image.1 hmem' with ⟨j, hj, heq⟩
    exact ⟨j, hj, heq.symm⟩
  have hTj_le_Tmax : ∀ idx : Fin g, ∀ j ∈ group idx, T_j j ≤ Tmax idx := by
    intro idx j hj
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem T_j hj)
  let B (idx : Fin g) : ℕ := Tmax idx + M * n
  let Ck (idx : Fin g) : ℕ := Tmax idx + M * (n ^ 2 + 2 * n + 2)
  have hsame_speed_diff : ∀ j₁ j₂, ReachesPv1 j₁ → ReachesPv1 j₂ → score j₁ = score j₂ →
      T_j j₁ ≤ T_j j₂ + M ^ 3 * (n + 5) := by
    intro j₁ j₂ h1 h2 hsc
    rcases hTpd_spec j₁ h1 with ⟨_, _, hp1M, hd1p, hd1p1, _, hhi1⟩
    rcases hTpd_spec j₂ h2 with ⟨_, _, hp2M, hd2p, hd2p2, hlo2, _⟩
    have hpd : p_j j₁ * d_j j₂ = p_j j₂ * d_j j₁ :=
      (speed_score_cmp hd1p (le_trans hd1p1 hp1M) hd2p (le_trans hd2p2 hp2M)).1.1 hsc
    have hd1_le_M : d_j j₁ ≤ M := le_trans hd1p1 hp1M
    have hd2_le_M : d_j j₂ ≤ M := le_trans hd2p2 hp2M
    have ha : d_j j₁ * d_j j₂ * T_j j₁ ≤ p_j j₁ * d_j j₂ * n ^ 3 + M ^ 3 * (n + 3) := by
      have hd2M : d_j j₂ * M ^ 2 ≤ M ^ 3 :=
        calc d_j j₂ * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ hd2_le_M
          _ = M ^ 3 := by ring
      calc d_j j₁ * d_j j₂ * T_j j₁ = d_j j₂ * (d_j j₁ * T_j j₁) := by ring
        _ ≤ d_j j₂ * (p_j j₁ * n ^ 3 + M ^ 2 * (n + 3)) := Nat.mul_le_mul_left _ hhi1
        _ = p_j j₁ * d_j j₂ * n ^ 3 + (d_j j₂ * M ^ 2) * (n + 3) := by ring
        _ ≤ p_j j₁ * d_j j₂ * n ^ 3 + M ^ 3 * (n + 3) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hd2M) _
    have hb : p_j j₂ * d_j j₁ * n ^ 3 ≤ d_j j₁ * d_j j₂ * T_j j₂ + 2 * M ^ 3 := by
      have hd1M : d_j j₁ * M ^ 2 ≤ M ^ 3 :=
        calc d_j j₁ * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ hd1_le_M
          _ = M ^ 3 := by ring
      calc p_j j₂ * d_j j₁ * n ^ 3 = d_j j₁ * (p_j j₂ * n ^ 3) := by ring
        _ ≤ d_j j₁ * (d_j j₂ * T_j j₂ + 2 * M ^ 2) := Nat.mul_le_mul_left _ hlo2
        _ = d_j j₁ * d_j j₂ * T_j j₂ + 2 * (d_j j₁ * M ^ 2) := by ring
        _ ≤ d_j j₁ * d_j j₂ * T_j j₂ + 2 * M ^ 3 :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 2 hd1M) _
    have hc : d_j j₁ * d_j j₂ * T_j j₁ ≤ d_j j₁ * d_j j₂ * T_j j₂ + M ^ 3 * (n + 5) := by
      rw [hpd] at ha
      have h5 : M ^ 3 * (n + 3) + 2 * M ^ 3 = M ^ 3 * (n + 5) := by ring
      omega
    have hd12 : 0 < d_j j₁ * d_j j₂ := Nat.mul_pos (by omega) (by omega)
    have hmul : d_j j₁ * d_j j₂ * T_j j₁ ≤ d_j j₁ * d_j j₂ * (T_j j₂ + M ^ 3 * (n + 5)) := by
      have hle_rem : M ^ 3 * (n + 5) ≤ (d_j j₁ * d_j j₂) * (M ^ 3 * (n + 5)) :=
        Nat.le_mul_of_pos_left _ hd12
      calc d_j j₁ * d_j j₂ * T_j j₁
          ≤ d_j j₁ * d_j j₂ * T_j j₂ + M ^ 3 * (n + 5) := hc
        _ ≤ d_j j₁ * d_j j₂ * T_j j₂ + (d_j j₁ * d_j j₂) * (M ^ 3 * (n + 5)) :=
            Nat.add_le_add_left hle_rem _
        _ = d_j j₁ * d_j j₂ * (T_j j₂ + M ^ 3 * (n + 5)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hd12
  have hdiff_speed_gap : ∀ (idx₁ idx₂ : Fin g), idx₁.val < idx₂.val →
      ∀ j₂ ∈ group idx₂, Ck idx₁ < T_j j₂ := by
    intro idx₁ idx₂ hlt j₂ hj2
    rcases hTmax_mem idx₁ with ⟨j₁, hj1, hTmax1⟩
    have h1 : ReachesPv1 j₁ := hgroup_reach hj1
    have h2 : ReachesPv1 j₂ := hgroup_reach hj2
    have hsc_lt : score j₁ < score j₂ := by
      rw [(Finset.mem_filter.1 hj1).2, (Finset.mem_filter.1 hj2).2]
      exact hLscores_strict idx₁ idx₂ hlt
    rcases hTpd_spec j₁ h1 with ⟨_, _, hp1M, hd1p, hd1p1, _, hhi1⟩
    rcases hTpd_spec j₂ h2 with ⟨_, _, hp2M, hd2p, hd2p2, hlo2, _⟩
    have hpd_lt : p_j j₁ * d_j j₂ < p_j j₂ * d_j j₁ :=
      (speed_score_cmp hd1p (le_trans hd1p1 hp1M) hd2p (le_trans hd2p2 hp2M)).2.1 hsc_lt
    have hd1_le_M : d_j j₁ ≤ M := le_trans hd1p1 hp1M
    have hd2_le_M : d_j j₂ ≤ M := le_trans hd2p2 hp2M
    have ha : d_j j₁ * d_j j₂ * T_j j₁ ≤ p_j j₁ * d_j j₂ * n ^ 3 + M ^ 3 * (n + 3) := by
      have hd2M : d_j j₂ * M ^ 2 ≤ M ^ 3 :=
        calc d_j j₂ * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ hd2_le_M
          _ = M ^ 3 := by ring
      calc d_j j₁ * d_j j₂ * T_j j₁ = d_j j₂ * (d_j j₁ * T_j j₁) := by ring
        _ ≤ d_j j₂ * (p_j j₁ * n ^ 3 + M ^ 2 * (n + 3)) := Nat.mul_le_mul_left _ hhi1
        _ = p_j j₁ * d_j j₂ * n ^ 3 + (d_j j₂ * M ^ 2) * (n + 3) := by ring
        _ ≤ p_j j₁ * d_j j₂ * n ^ 3 + M ^ 3 * (n + 3) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hd2M) _
    have hb : p_j j₂ * d_j j₁ * n ^ 3 ≤ d_j j₁ * d_j j₂ * T_j j₂ + 2 * M ^ 3 := by
      have hd1M : d_j j₁ * M ^ 2 ≤ M ^ 3 :=
        calc d_j j₁ * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ hd1_le_M
          _ = M ^ 3 := by ring
      calc p_j j₂ * d_j j₁ * n ^ 3 = d_j j₁ * (p_j j₂ * n ^ 3) := by ring
        _ ≤ d_j j₁ * (d_j j₂ * T_j j₂ + 2 * M ^ 2) := Nat.mul_le_mul_left _ hlo2
        _ = d_j j₁ * d_j j₂ * T_j j₂ + 2 * (d_j j₁ * M ^ 2) := by ring
        _ ≤ d_j j₁ * d_j j₂ * T_j j₂ + 2 * M ^ 3 :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 2 hd1M) _
    have hstep : p_j j₁ * d_j j₂ * n ^ 3 + n ^ 3 ≤ p_j j₂ * d_j j₁ * n ^ 3 :=
      calc p_j j₁ * d_j j₂ * n ^ 3 + n ^ 3 = (p_j j₁ * d_j j₂ + 1) * n ^ 3 := by ring
        _ ≤ p_j j₂ * d_j j₁ * n ^ 3 := Nat.mul_le_mul_right _ hpd_lt
    have hgap : d_j j₁ * d_j j₂ * T_j j₁ + n ^ 3 ≤
        d_j j₁ * d_j j₂ * T_j j₂ + M ^ 3 * (n + 5) := by
      have h5 : M ^ 3 * (n + 3) + 2 * M ^ 3 = M ^ 3 * (n + 5) := by ring
      omega
    have hd12_le : d_j j₁ * d_j j₂ ≤ M ^ 2 :=
      calc d_j j₁ * d_j j₂ ≤ M * M := Nat.mul_le_mul hd1_le_M hd2_le_M
        _ = M ^ 2 := (sq M).symm
    have hCk_mul : d_j j₁ * d_j j₂ * (M * (n ^ 2 + 2 * n + 2)) ≤ M ^ 3 * (n ^ 2 + 2 * n + 2) :=
      calc d_j j₁ * d_j j₂ * (M * (n ^ 2 + 2 * n + 2))
          ≤ M ^ 2 * (M * (n ^ 2 + 2 * n + 2)) := Nat.mul_le_mul_right _ hd12_le
        _ = M ^ 3 * (n ^ 2 + 2 * n + 2) := by ring
    have hM3n : M ^ 3 * (n ^ 2 + 3 * n + 7) < n ^ 3 := by
      have hlin : n ^ 2 + 3 * n + 7 ≤ 2 * n ^ 2 := by nlinarith
      have hmul : M ^ 3 * (n ^ 2 + 3 * n + 7) ≤ (2 * M ^ 3) * n ^ 2 :=
        calc M ^ 3 * (n ^ 2 + 3 * n + 7) ≤ M ^ 3 * (2 * n ^ 2) := Nat.mul_le_mul_left _ hlin
          _ = (2 * M ^ 3) * n ^ 2 := by ring
      have hn2_pos : 0 < n ^ 2 := Nat.pow_pos hn1
      have hlt3 : (2 * M ^ 3) * n ^ 2 < n ^ 3 :=
        calc (2 * M ^ 3) * n ^ 2 < n * n ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) hn2_pos
          _ = n ^ 3 := by ring
      omega
    have hlt_mul : d_j j₁ * d_j j₂ * Ck idx₁ < d_j j₁ * d_j j₂ * T_j j₂ := by
      dsimp only [Ck]; rw [hTmax1]
      have hdistr : d_j j₁ * d_j j₂ * (T_j j₁ + M * (n ^ 2 + 2 * n + 2)) =
          d_j j₁ * d_j j₂ * T_j j₁ + d_j j₁ * d_j j₂ * (M * (n ^ 2 + 2 * n + 2)) := by ring
      have hsum : M ^ 3 * (n + 5) + M ^ 3 * (n ^ 2 + 2 * n + 2) =
          M ^ 3 * (n ^ 2 + 3 * n + 7) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hCk_lt_Ph2 : ∀ idx : Fin g, Ck idx < lPh2 n := by
    intro idx
    rcases hTmax_mem idx with ⟨j, hj, hTmax_eq⟩
    rcases hTpd_spec j (hgroup_reach hj) with ⟨_, _, hpM, hd1, _, _, hhi⟩
    have hTj_le : T_j j ≤ M * n ^ 3 + M ^ 2 * (n + 3) := by
      have h1 : T_j j ≤ d_j j * T_j j := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : p_j j * n ^ 3 ≤ M * n ^ 3 := Nat.mul_le_mul_right _ hpM
      omega
    have hM3n3 : (2 * M ^ 3 + 10) * n ^ 3 ≤ n ^ 4 :=
      calc (2 * M ^ 3 + 10) * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hnN0
        _ = n ^ 4 := by ring
    have hM_n3 : M * n ^ 3 ≤ M ^ 3 * n ^ 3 := Nat.mul_le_mul_right _ hM_le_M3
    have hrem : M ^ 2 * (n + 3) + M * (n ^ 2 + 2 * n + 2) ≤ M ^ 3 * n ^ 3 := by
      have hquad : (n + 3) + (n ^ 2 + 2 * n + 2) ≤ n ^ 3 := by
        have h3n5 : 3 * n + 5 ≤ n ^ 2 := by nlinarith
        have h2n2 : 2 * n ^ 2 ≤ n ^ 3 :=
          calc 2 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
            _ = n ^ 3 := by ring
        omega
      calc M ^ 2 * (n + 3) + M * (n ^ 2 + 2 * n + 2)
          ≤ M ^ 3 * (n + 3) + M ^ 3 * (n ^ 2 + 2 * n + 2) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hM2_le_M3) (Nat.mul_le_mul_right _ hM_le_M3)
        _ = M ^ 3 * ((n + 3) + (n ^ 2 + 2 * n + 2)) := by ring
        _ ≤ M ^ 3 * n ^ 3 := Nat.mul_le_mul_left _ hquad
    have h2M3n3 : 2 * M ^ 3 * n ^ 3 < n ^ 4 := by
      have hn3_pos : 0 < n ^ 3 := Nat.pow_pos hn1
      have hdist : (2 * M ^ 3 + 10) * n ^ 3 = 2 * M ^ 3 * n ^ 3 + 10 * n ^ 3 := by ring
      omega
    have h2eq : M ^ 3 * n ^ 3 + M ^ 3 * n ^ 3 = 2 * M ^ 3 * n ^ 3 := by ring
    simp only [Ck, lPh2, lPa2End, lPv2End, lPdol]; rw [hTmax_eq]
    omega
  have hB_lt_C : ∀ idx : Fin g, B idx < Ck idx := by
    intro idx; dsimp only [B, Ck]; nlinarith
  have hB_before_v2 : ∀ (idx : Fin g) (j : Fin k), j ∈ group idx →
      lPv1 n + (B idx - T_j j) < lPv2 n := by
    intro idx j hj
    rcases hTmax_mem idx with ⟨jM, hjM, hTmax_eq⟩
    have hdiff := hsame_speed_diff jM j (hgroup_reach hjM) (hgroup_reach hj)
      ((Finset.mem_filter.1 hjM).2.trans (Finset.mem_filter.1 hj).2.symm)
    have hle := hTj_le_Tmax idx j hj
    simp only [B, lPv1, lPv2, lPdol]; rw [hTmax_eq] at hle ⊢
    have hM3_bound : M ^ 3 * (n + 5) + M * n < n ^ 2 + n + 1 := by
      have h1 : M * n ≤ M ^ 3 * n := Nat.mul_le_mul_right n hM_le_M3
      have h2 : M ^ 3 * (n + 5) + M ^ 3 * n = M ^ 3 * (2 * n + 5) := by ring
      have h3 : (2 * M ^ 3 + 10) * n ≤ n * n := Nat.mul_le_mul_right n hnN0
      have h4 : n * n = n ^ 2 := (sq n).symm
      have h5 : M ^ 3 * (2 * n + 5) ≤ (2 * M ^ 3 + 10) * n := by nlinarith
      omega
    omega
  exact ⟨{
    reachSet := { j | ReachesPv1 j }
    T_j := T_j
    g := g
    hg_le := hg_le
    group := group
    hgroup_ne := hgroup_ne
    hgroup_reach := hgroup_reach
    hgroup_ne_c0 := fun hj => (hgroup_reach hj).1
    hex_group := fun j hrj => by
      have hmem' : score j ∈ Lscores := (hLscores_mem _).2
        (Finset.mem_image_of_mem score (Finset.mem_filter.2 ⟨Finset.mem_univ j, hrj⟩))
      rcases List.mem_iff_getElem.1 hmem' with ⟨idx, hidx, heq⟩
      exact ⟨⟨idx, hidx⟩, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ j, hrj⟩,
        heq.symm⟩⟩
    hnever_lt := hnever_lt
    hTj_spec := fun hj => (hTpd_spec _ (hgroup_reach hj)).1
    Tmax := Tmax
    B := B
    Ck := Ck
    hTj_le_Tmax := hTj_le_Tmax
    hB_def := fun _ => rfl
    hCk_def := fun _ => rfl
    hdiff_speed_gap := hdiff_speed_gap
    hCk_lt_Ph2 := hCk_lt_Ph2
    hB_lt_C := hB_lt_C
    hB_before_v2 := hB_before_v2
  }⟩

/-! ### Case A: querying component `c₀` reaches `≥ n` before `tStar` -/

private theorem lrcc_caseA {k n M : ℕ} {S : Fin k → Type} [∀ i, Fintype (S i)]
    {A : NfPCFA k Sym5 S} {c₀ : Fin k} (hdet : A.IsDeterministic)
    (hn1 : 1 ≤ n) (hM_le_n : M ≤ n) (hMi_le : ∀ i, Fintype.card (S i) ≤ M)
    (hWGen_not_acc : ∀ u v₁ v₂ u', (u ≠ u' ∨ v₁ ≠ v₂) → ¬ A.Accepts false (lWGen n u v₁ v₂ u'))
    (run : (u v : Fin n → Bool) → NfDcpcfaRun A c₀ (lW n u v))
    (tStar : (Fin n → Bool) → (Fin n → Bool) → ℕ)
    (htStar_spec : ∀ u v, tStar u v ≤ (run u v).T ∧
      (∃ i, (run u v).pos (tStar u v) i = lPh2 n) ∧
      (∀ s < tStar u v, ∀ i, (run u v).pos s i < lPh2 n) ∧ lPh2 n ≤ tStar u v)
    (hbig : 2 * (2 * ((Fintype.card ((i : Fin k) → S i) + 1) * 12 ^ k * 6 ^ k) ^ (2 * k + 1)) *
      (n + 1) ^ (4 * k * (2 * k + 1)) < 2 ^ n)
    (v₀ : Fin n → Bool)
    (hv₀ : Fintype.card (Fin n → Bool) ≤
      2 * (Finset.univ.filter fun u : Fin n → Bool => n ≤ (run u v₀).pos (tStar u v₀) c₀).card) :
    False := by
  classical
  let MS := Fintype.card ((i : Fin k) → S i)
  let E := 2 * k + 1
  let D := 4 * k * E
  let Prof := ((i : Fin k) → S i) × (Fin k → Fin (lLen n + 1)) × (Fin k → TapeSymbol Sym5)
  have hcard_prof : Fintype.card Prof = MS * (lLen n + 1) ^ k * 6 ^ k := by
    simp only [Prof, MS, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, card_tapeSymbol_sym5]
    ring
  have hprof_bound : Fintype.card Prof ≤ (MS + 1) * 12 ^ k * 6 ^ k * (n + 1) ^ (4 * k) := by
    rw [hcard_prof]
    have hLp : (lLen n + 1) ^ k ≤ 12 ^ k * (n + 1) ^ (4 * k) := by
      calc (lLen n + 1) ^ k ≤ (12 * (n + 1) ^ 4) ^ k := Nat.pow_le_pow_left (lLen_succ_le n) k
        _ = 12 ^ k * ((n + 1) ^ 4) ^ k := mul_pow _ _ _
        _ = 12 ^ k * (n + 1) ^ (4 * k) := by rw [← Nat.pow_mul]
    calc MS * (lLen n + 1) ^ k * 6 ^ k
        ≤ (MS + 1) * (12 ^ k * (n + 1) ^ (4 * k)) * 6 ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) hLp)
      _ = (MS + 1) * 12 ^ k * 6 ^ k * (n + 1) ^ (4 * k) := by ring
  let SA := Finset.univ.filter fun u : Fin n → Bool => n ≤ (run u v₀).pos (tStar u v₀) c₀
  let sigA : (Fin n → Bool) → Prof := fun u =>
    ((run u v₀).st (tStar u v₀),
     fun i => ⟨min ((run u v₀).pos (tStar u v₀) i) (lLen n),
       Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
     fun i => headSym ((lW n u v₀).drop ((run u v₀).pos (tStar u v₀) i)))
  have hlt_card : Fintype.card Prof < SA.card := by
    have h1 : 2 * Fintype.card Prof < 2 ^ n := by
      have hE1 : 1 ≤ E := by dsimp only [E]; omega
      have hbase_pos : 0 < (MS + 1) * 12 ^ k * 6 ^ k :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos MS) (Nat.pow_pos (by decide)))
          (Nat.pow_pos (by decide))
      have hpow1 : (MS + 1) * 12 ^ k * 6 ^ k ≤ ((MS + 1) * 12 ^ k * 6 ^ k) ^ E := by
        calc (MS + 1) * 12 ^ k * 6 ^ k
            = ((MS + 1) * 12 ^ k * 6 ^ k) ^ 1 := (pow_one _).symm
          _ ≤ ((MS + 1) * 12 ^ k * 6 ^ k) ^ E := Nat.pow_le_pow_right hbase_pos hE1
      have hpow2 : (n + 1) ^ (4 * k) ≤ (n + 1) ^ D :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [D, E]; nlinarith)
      have h2 : Fintype.card Prof ≤ 2 * ((MS + 1) * 12 ^ k * 6 ^ k) ^ E * (n + 1) ^ D := by
        calc Fintype.card Prof
            ≤ (MS + 1) * 12 ^ k * 6 ^ k * (n + 1) ^ (4 * k) := hprof_bound
          _ ≤ ((MS + 1) * 12 ^ k * 6 ^ k) ^ E * (n + 1) ^ D := Nat.mul_le_mul hpow1 hpow2
          _ ≤ 2 * (((MS + 1) * 12 ^ k * 6 ^ k) ^ E * (n + 1) ^ D) := by omega
          _ = 2 * ((MS + 1) * 12 ^ k * 6 ^ k) ^ E * (n + 1) ^ D := by ring
      have hbig' : 2 * (2 * ((MS + 1) * 12 ^ k * 6 ^ k) ^ E * (n + 1) ^ D) < 2 ^ n := by
        rw [← mul_assoc]; exact hbig
      omega
    have hcard_fn : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    rw [hcard_fn] at hv₀
    dsimp only [SA]
    omega
  rcases exists_ne_of_card_lt sigA hlt_card with ⟨u₁, hu₁, u₂, hu₂, hne, hsig⟩
  have hP2 : n ≤ (run u₂ v₀).pos (tStar u₂ v₀) c₀ := (Finset.mem_filter.1 hu₂).2
  have hst_eq : (run u₁ v₀).st (tStar u₁ v₀) = (run u₂ v₀).st (tStar u₂ v₀) :=
    congrArg Prod.fst hsig
  have hpos_eq : (run u₁ v₀).pos (tStar u₁ v₀) = (run u₂ v₀).pos (tStar u₂ v₀) := by
    funext i
    have hv := congrArg Fin.val (congrFun (congrArg (fun x => x.2.1) hsig) i)
    dsimp only [sigA] at hv
    have h1 := (run u₁ v₀).pos_le _ (htStar_spec u₁ v₀).1 i; rw [lWGen_len] at h1
    have h2 := (run u₂ v₀).pos_le _ (htStar_spec u₂ v₀).1 i; rw [lWGen_len] at h2
    rw [Nat.min_eq_left h1, Nat.min_eq_left h2] at hv
    exact hv
  have hsym_eq : ∀ i, headSym ((lW n u₁ v₀).drop ((run u₁ v₀).pos (tStar u₁ v₀) i)) =
      headSym ((lW n u₂ v₀).drop ((run u₂ v₀).pos (tStar u₂ v₀) i)) :=
    fun i => congrFun (congrArg (fun x => x.2.2) hsig) i
  let wStar := lWGen n u₁ v₀ v₀ u₂
  have hseg1 := (run u₁ v₀).transfer_segment (w₂ := wStar)
    (by rw [lWGen_len, lWGen_len]) (Nat.zero_le _) (htStar_spec u₁ v₀).1
    (fun t _ ht i => (lW_eq_u2 u₁ v₀ v₀ u₁ u₂ (by
      have := (htStar_spec u₁ v₀).2.2.1 t ht i; simp only [lPu2] at *; omega)).symm)
  have hagree2 : ∀ t, tStar u₂ v₀ ≤ t → t ≤ (run u₂ v₀).T → ∀ i,
      headSym (wStar.drop ((run u₂ v₀).pos t i)) =
        headSym ((lW n u₂ v₀).drop ((run u₂ v₀).pos t i)) := by
    intro t ht htT i
    by_cases hi : i = c₀
    · subst hi
      exact (lW_eq_u1 u₂ u₁ v₀ v₀ u₂ (le_trans hP2 ((run u₂ v₀).pos_mono ht htT i))).symm
    · by_cases hge : n ≤ (run u₂ v₀).pos (tStar u₂ v₀) i
      · exact (lW_eq_u1 u₂ u₁ v₀ v₀ u₂ (le_trans hge ((run u₂ v₀).pos_mono ht htT i))).symm
      · have hplt : (run u₂ v₀).pos (tStar u₂ v₀) i < (lW n u₂ v₀).length := by
          rw [lWGen_len]; simp only [lLen, lPu2, lPh2, lPa2End, lPv2End, lPdol]; omega
        have hst_i := ((run u₂ v₀).stuck_of_bounded hdet hi (t_a := 0) (t_b := tStar u₂ v₀)
          (m := n) (Nat.zero_le _) (htStar_spec u₂ v₀).1 hplt
          (by rw [(run u₂ v₀).pos_zero]; omega)
          (by
            have htS := (htStar_spec u₂ v₀).2.2.2
            have hMi := hMi_le i
            have hMn : M * n ≤ n ^ 2 := by nlinarith
            have hn24 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by decide)
            simp only [lPh2, lPa2End, lPv2End, lPdol] at htS
            rw [Nat.sub_zero]
            nlinarith)).1
        rw [hst_i t ht htT]
        have hlt_u2 : (run u₂ v₀).pos (tStar u₂ v₀) i < lPu2 n := by
          simp only [lPu2, lPh2, lPa2End, lPv2End, lPdol]; omega
        have hdich : headSym (wStar.drop ((run u₂ v₀).pos (tStar u₂ v₀) i)) =
            headSym ((lW n u₁ v₀).drop ((run u₂ v₀).pos (tStar u₂ v₀) i)) :=
          (lW_eq_u2 u₁ v₀ v₀ u₁ u₂ hlt_u2).symm
        have hsym_i := hsym_eq i
        rw [hpos_eq] at hsym_i
        exact (headSym_drop_eq_of_dichotomy (Or.inl hdich) hsym_i).2
  have hseg2 := (run u₂ v₀).transfer_segment (w₂ := wStar)
    (by rw [lWGen_len, lWGen_len]) (htStar_spec u₂ v₀).1 le_rfl
    (fun t ht htT i => hagree2 t ht (Nat.le_of_lt htT) i)
  have haccStar := (run u₂ v₀).transfer_accepting (w₂ := wStar)
    (fun i => hagree2 (run u₂ v₀).T (htStar_spec u₂ v₀).1 le_rfl i)
  have hinit : NfPCFA.mkInnateCfg (S := S) wStar ((run u₁ v₀).st 0) ((run u₁ v₀).pos 0) =
      A.initConfig wStar := by
    rw [(run u₁ v₀).st_zero, show (run u₁ v₀).pos 0 = fun _ => 0 from funext (run u₁ v₀).pos_zero]
    exact NfPCFA.mkInnateCfg_init A _
  have hglue : NfPCFA.mkInnateCfg (S := S) wStar ((run u₁ v₀).st (tStar u₁ v₀))
      ((run u₁ v₀).pos (tStar u₁ v₀)) =
      NfPCFA.mkInnateCfg (S := S) wStar ((run u₂ v₀).st (tStar u₂ v₀))
      ((run u₂ v₀).pos (tStar u₂ v₀)) := by
    rw [hst_eq, hpos_eq]
  exact hWGen_not_acc u₁ v₀ v₀ u₂ (Or.inl hne)
    ((NfPCFA.accepts_iff _ _ _).2 ⟨_, (hinit ▸ hseg1).trans (hglue ▸ hseg2), haccStar⟩)

/-! ### Case B: speed-group crossing-sequence pasting on `v` -/

private theorem lrcc_caseB {k n M : ℕ} {S : Fin k → Type} [∀ i, Fintype (S i)]
    {A : NfPCFA k Sym5 S} {c₀ : Fin k} (hdet : A.IsDeterministic)
    (hM_pos : 1 ≤ M) (hMi_le : ∀ i, Fintype.card (S i) ≤ M)
    (hnN0 : 2 * M ^ 3 + 10 ≤ n)
    (hWGen_not_acc : ∀ u v₁ v₂ u', (u ≠ u' ∨ v₁ ≠ v₂) → ¬ A.Accepts false (lWGen n u v₁ v₂ u'))
    (u₀ : Fin n → Bool)
    (run : (v : Fin n → Bool) → NfDcpcfaRun A c₀ (lW n u₀ v))
    (tStar : (Fin n → Bool) → ℕ)
    (htStar_spec : ∀ v, tStar v ≤ (run v).T ∧
      (∃ i, (run v).pos (tStar v) i = lPh2 n) ∧
      (∀ s < tStar v, ∀ i, (run v).pos s i < lPh2 n) ∧ lPh2 n ≤ tStar v)
    (hbig : 2 * (2 * ((Fintype.card ((i : Fin k) → S i) + 1) * 12 ^ k * 6 ^ k) ^ (2 * k + 1)) *
      (n + 1) ^ (4 * k * (2 * k + 1)) < 2 ^ n)
    (hu₀ : Fintype.card (Fin n → Bool) ≤
      2 * (Finset.univ.filter fun v : Fin n → Bool => ¬ (n ≤ (run v).pos (tStar v) c₀)).card) :
    False := by
  classical
  rcases lrcc_build_speed_groups hdet hM_pos hMi_le hnN0 u₀ run with ⟨G⟩
  let MS := Fintype.card ((i : Fin k) → S i)
  let E := 2 * k + 1
  let D := 4 * k * E
  let Prof := ((i : Fin k) → S i) × (Fin k → Fin (lLen n + 1)) × (Fin k → TapeSymbol Sym5)
  have hcard_prof : Fintype.card Prof = MS * (lLen n + 1) ^ k * 6 ^ k := by
    simp only [Prof, MS, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, card_tapeSymbol_sym5]
    ring
  have hprof_bound : Fintype.card Prof ≤ (MS + 1) * 12 ^ k * 6 ^ k * (n + 1) ^ (4 * k) := by
    rw [hcard_prof]
    have hLp : (lLen n + 1) ^ k ≤ 12 ^ k * (n + 1) ^ (4 * k) := by
      calc (lLen n + 1) ^ k ≤ (12 * (n + 1) ^ 4) ^ k := Nat.pow_le_pow_left (lLen_succ_le n) k
        _ = 12 ^ k * ((n + 1) ^ 4) ^ k := mul_pow _ _ _
        _ = 12 ^ k * (n + 1) ^ (4 * k) := by rw [← Nat.pow_mul]
    calc MS * (lLen n + 1) ^ k * 6 ^ k
        ≤ (MS + 1) * (12 ^ k * (n + 1) ^ (4 * k)) * 6 ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) hLp)
      _ = (MS + 1) * 12 ^ k * 6 ^ k * (n + 1) ^ (4 * k) := by ring
  let mkProf : (Fin n → Bool) → ℕ → Prof := fun v t =>
    ((run v).st t,
     fun i => ⟨min ((run v).pos t i) (lLen n), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
     fun i => headSym ((lW n u₀ v).drop ((run v).pos t i)))
  have hmkProf_eq : ∀ {v₁ v₂ ta tb}, ta ≤ (run v₁).T → tb ≤ (run v₂).T →
      mkProf v₁ ta = mkProf v₂ tb →
      (run v₁).st ta = (run v₂).st tb ∧
      (run v₁).pos ta = (run v₂).pos tb ∧
      (∀ i, headSym ((lW n u₀ v₁).drop ((run v₁).pos ta i)) =
        headSym ((lW n u₀ v₂).drop ((run v₂).pos tb i))) := by
    intro v₁ v₂ ta tb hta htb heq
    have hst := congrArg Prod.fst heq
    have hrest := congrArg Prod.snd heq
    have hpos : (run v₁).pos ta = (run v₂).pos tb := by
      funext i
      have hv := congrArg Fin.val (congrFun (congrArg Prod.fst hrest) i)
      dsimp only [mkProf] at hv
      have h1 := (run v₁).pos_le ta hta i; rw [lWGen_len] at h1
      have h2 := (run v₂).pos_le tb htb i; rw [lWGen_len] at h2
      rw [Nat.min_eq_left h1, Nat.min_eq_left h2] at hv
      exact hv
    exact ⟨hst, hpos, fun i => congrFun (congrArg Prod.snd hrest) i⟩
  let SB := Finset.univ.filter fun v : Fin n → Bool => ¬ (n ≤ (run v).pos (tStar v) c₀)
  let chkB (r : Fin k) : ℕ := if h : r.val < G.g then G.B ⟨r.val, h⟩ else 0
  let chkC (r : Fin k) : ℕ := if h : r.val < G.g then G.Ck ⟨r.val, h⟩ else 0
  have hchkB_lt : ∀ r v, chkB r < (run v).T := by
    intro r v
    dsimp only [chkB]
    split_ifs with hr
    · exact lt_of_lt_of_le (lt_trans (G.hB_lt_C ⟨r.val, hr⟩) (G.hCk_lt_Ph2 ⟨r.val, hr⟩))
        (le_trans (htStar_spec v).2.2.2 (htStar_spec v).1)
    · have hPh2_pos : 0 < lPh2 n := by simp only [lPh2, lPa2End, lPv2End, lPdol]; omega
      exact lt_of_lt_of_le hPh2_pos (le_trans (htStar_spec v).2.2.2 (htStar_spec v).1)
  have hchkC_lt : ∀ r v, chkC r < (run v).T := by
    intro r v
    dsimp only [chkC]
    split_ifs with hr
    · exact lt_of_lt_of_le (G.hCk_lt_Ph2 ⟨r.val, hr⟩)
        (le_trans (htStar_spec v).2.2.2 (htStar_spec v).1)
    · have hPh2_pos : 0 < lPh2 n := by simp only [lPh2, lPa2End, lPv2End, lPdol]; omega
      exact lt_of_lt_of_le hPh2_pos (le_trans (htStar_spec v).2.2.2 (htStar_spec v).1)
  have hdol_data : ∀ v, ¬ (n ≤ (run v).pos (tStar v) c₀) →
      ∃ d : Bool × ℕ,
        tStar v ≤ d.2 ∧ d.2 ≤ (run v).T ∧
        (d.1 = true → (run v).pos d.2 c₀ = lPdol n ∧
          ∀ s < d.2, (run v).pos s c₀ < lPdol n) ∧
        (d.1 = false → d.2 = (run v).T ∧
          ∀ s ≤ (run v).T, (run v).pos s c₀ < lPdol n) := by
    intro v hnotP
    have hc0_lt : (run v).pos (tStar v) c₀ < n := Nat.lt_of_not_ge hnotP
    by_cases hd : lPdol n ≤ (run v).pos (run v).T c₀
    · rcases first_reach_nat ((run v).pos_zero c₀)
          (fun t ht => (run v).pos_step_bounds ht c₀) hd with
        ⟨tdol, htdol_T, hpos_tdol, hlt_tdol, _⟩
      have htS_le : tStar v ≤ tdol := by
        by_contra hlt; push Not at hlt
        have := (run v).pos_mono (Nat.le_of_lt hlt) (htStar_spec v).1 c₀
        simp only [lPdol] at hpos_tdol; omega
      exact ⟨(true, tdol), htS_le, htdol_T, fun _ => ⟨hpos_tdol, hlt_tdol⟩,
        fun hc => Bool.noConfusion hc⟩
    · refine ⟨(false, (run v).T), (htStar_spec v).1, le_rfl,
        fun hc => Bool.noConfusion hc, fun _ => ⟨rfl, fun s hs => ?_⟩⟩
      have := (run v).pos_mono hs le_rfl c₀; omega
  let SigB := Bool × Prof × (Fin k → Prof) × (Fin k → Prof)
  have hcard_sigB : Fintype.card SigB = 2 * (Fintype.card Prof) ^ E := by
    simp only [SigB, E, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  let sigB : (Fin n → Bool) → SigB := fun v =>
    if hv : ¬ (n ≤ (run v).pos (tStar v) c₀) then
      let d := Classical.choose (hdol_data v hv)
      (d.1, mkProf v d.2, fun r => mkProf v (chkB r), fun r => mkProf v (chkC r))
    else
      (false, mkProf v 0, fun _ => mkProf v 0, fun _ => mkProf v 0)
  have hlt_card : Fintype.card SigB < SB.card := by
    have h1 : 2 * Fintype.card SigB < 2 ^ n := by
      have h2 : Fintype.card SigB ≤ 2 * ((MS + 1) * 12 ^ k * 6 ^ k) ^ E * (n + 1) ^ D := by
        rw [hcard_sigB]
        have hpow : (Fintype.card Prof) ^ E ≤
            ((MS + 1) * 12 ^ k * 6 ^ k) ^ E * (n + 1) ^ D := by
          calc (Fintype.card Prof) ^ E
              ≤ ((MS + 1) * 12 ^ k * 6 ^ k * (n + 1) ^ (4 * k)) ^ E :=
                Nat.pow_le_pow_left hprof_bound E
            _ = ((MS + 1) * 12 ^ k * 6 ^ k) ^ E * ((n + 1) ^ (4 * k)) ^ E := mul_pow _ _ _
            _ = ((MS + 1) * 12 ^ k * 6 ^ k) ^ E * (n + 1) ^ D := by rw [← Nat.pow_mul]
        calc 2 * (Fintype.card Prof) ^ E
            ≤ 2 * (((MS + 1) * 12 ^ k * 6 ^ k) ^ E * (n + 1) ^ D) :=
              Nat.mul_le_mul_left 2 hpow
          _ = 2 * ((MS + 1) * 12 ^ k * 6 ^ k) ^ E * (n + 1) ^ D := by ring
      have hbig' : 2 * (2 * ((MS + 1) * 12 ^ k * 6 ^ k) ^ E * (n + 1) ^ D) < 2 ^ n := by
        rw [← mul_assoc]; exact hbig
      omega
    have hcard_fn : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    rw [hcard_fn] at hu₀
    dsimp only [SB]
    omega
  rcases exists_ne_of_card_lt sigB hlt_card with ⟨v₁, hv₁, v₂, hv₂, hne, hsig⟩
  have hnP1 : ¬ (n ≤ (run v₁).pos (tStar v₁) c₀) := (Finset.mem_filter.1 hv₁).2
  have hnP2 : ¬ (n ≤ (run v₂).pos (tStar v₂) c₀) := (Finset.mem_filter.1 hv₂).2
  simp only [sigB, hnP1, hnP2, not_false_eq_true, ↓reduceDIte] at hsig
  have hdol1 := Classical.choose_spec (hdol_data v₁ hnP1)
  have hdol2 := Classical.choose_spec (hdol_data v₂ hnP2)
  generalize Classical.choose (hdol_data v₁ hnP1) = d₁ at hsig hdol1
  generalize Classical.choose (hdol_data v₂ hnP2) = d₂ at hsig hdol2
  rcases d₁ with ⟨rdol₁, tdol₁⟩
  rcases d₂ with ⟨rdol₂, tdol₂⟩
  dsimp only at hsig hdol1 hdol2
  have hrdol_eq : rdol₁ = rdol₂ := congrArg Prod.fst hsig
  have hpdol_eq : mkProf v₁ tdol₁ = mkProf v₂ tdol₂ := congrArg (fun x => x.2.1) hsig
  have hpB_eq : (fun r => mkProf v₁ (chkB r)) = (fun r => mkProf v₂ (chkB r)) :=
    congrArg (fun x => x.2.2.1) hsig
  have hpC_eq : (fun r => mkProf v₁ (chkC r)) = (fun r => mkProf v₂ (chkC r)) :=
    congrArg (fun x => x.2.2.2) hsig
  rcases hdol1 with ⟨h1_tSdol, h1_dolT, h1_dt, h1_df⟩
  rcases hdol2 with ⟨h2_tSdol, h2_dolT, h2_dt, h2_df⟩
  let wStar := lWGen n u₀ v₁ v₂ u₀
  have hwStar_dich : ∀ p, headSym (wStar.drop p) = headSym ((lW n u₀ v₁).drop p) ∨
      headSym (wStar.drop p) = headSym ((lW n u₀ v₂).drop p) := by
    intro p
    by_cases h1 : p < lPv2 n ∨ lPv2End n ≤ p
    · exact Or.inl (lW_eq_v2 u₀ v₁ v₂ v₁ u₀ h1)
    · exact Or.inr (lW_eq_v1 u₀ v₁ v₂ v₂ u₀ (Or.inr (by
        simp only [lPv1End, lPv2, lPdol] at *; omega)))
  have hglue : ∀ {ta tb}, ta ≤ (run v₁).T → tb ≤ (run v₂).T →
      mkProf v₁ ta = mkProf v₂ tb →
      NfPCFA.mkInnateCfg (S := S) wStar ((run v₁).st ta) ((run v₁).pos ta) =
      NfPCFA.mkInnateCfg (S := S) wStar ((run v₂).st tb) ((run v₂).pos tb) := by
    intro ta tb hta htb heq
    rcases hmkProf_eq hta htb heq with ⟨hs, hp, _⟩
    rw [hs, hp]
  have hj_after_C : ∀ (idx : Fin G.g) (j : Fin k), j ∈ G.group idx →
      (∀ t, G.Ck idx ≤ t → t ≤ (run v₁).T →
        headSym (wStar.drop ((run v₁).pos t j)) = headSym ((lW n u₀ v₁).drop ((run v₁).pos t j))) ∧
      (∀ t, G.Ck idx ≤ t → t ≤ (run v₂).T →
        headSym (wStar.drop ((run v₂).pos t j)) =
          headSym ((lW n u₀ v₂).drop ((run v₂).pos t j))) := by
    intro idx j hj
    have hj_ne : j ≠ c₀ := G.hgroup_ne_c0 hj
    have hidx_k : idx.val < k := lt_of_lt_of_le idx.isLt G.hg_le
    have hC_eq : chkC ⟨idx.val, hidx_k⟩ = G.Ck idx := by simp [chkC, idx.isLt]
    have hC1_le : G.Ck idx ≤ (run v₁).T :=
      Nat.le_of_lt (hC_eq ▸ hchkC_lt ⟨idx.val, hidx_k⟩ v₁)
    have hC2_le : G.Ck idx ≤ (run v₂).T :=
      Nat.le_of_lt (hC_eq ▸ hchkC_lt ⟨idx.val, hidx_k⟩ v₂)
    have hpC_idx : mkProf v₁ (G.Ck idx) = mkProf v₂ (G.Ck idx) := by
      simpa [hC_eq] using congrFun hpC_eq ⟨idx.val, hidx_k⟩
    rcases hmkProf_eq hC1_le hC2_le hpC_idx with ⟨_, hposC_eq, hsymC_eq⟩
    have hTj_le_C : G.T_j j ≤ G.Ck idx := by
      rw [G.hCk_def idx]; exact le_trans (G.hTj_le_Tmax idx j hj) (Nat.le_add_right _ _)
    have hsteps_C : Fintype.card (S j) * (n ^ 2 + 2 * n + 2) ≤ G.Ck idx - G.T_j j := by
      have hle := G.hTj_le_Tmax idx j hj
      have hsub : M * (n ^ 2 + 2 * n + 2) ≤ G.Ck idx - G.T_j j := by rw [G.hCk_def idx]; omega
      exact le_trans (Nat.mul_le_mul_right _ (hMi_le j)) hsub
    constructor
    · intro t ht htT
      by_cases hge : lPv2End n ≤ (run v₁).pos (G.Ck idx) j
      · exact (lW_eq_v2 u₀ v₁ v₁ v₂ u₀ (Or.inr (le_trans hge ((run v₁).pos_mono ht htT j)))).symm
      · have hplt : (run v₁).pos (G.Ck idx) j < (lW n u₀ v₁).length := by
          rw [lWGen_len]; simp only [lLen, lPu2, lPh2, lPa2End, lPv2End, lPdol] at hge ⊢; omega
        have hposTj := (G.hTj_spec hj v₁ (le_trans hTj_le_C hC1_le)).1
        have hst := ((run v₁).stuck_of_bounded hdet hj_ne (t_a := G.T_j j) (t_b := G.Ck idx)
          (m := n ^ 2 + 2 * n + 2) hTj_le_C hC1_le hplt
          (by rw [hposTj]; simp only [lPv1, lPv2End, lPdol] at *; omega) hsteps_C).1
        rw [hst t ht htT]
        have hsymj := hsymC_eq j; rw [← hposC_eq] at hsymj
        exact (headSym_drop_eq_of_dichotomy (hwStar_dich _) hsymj).1
    · intro t ht htT
      by_cases hge : lPv2End n ≤ (run v₂).pos (G.Ck idx) j
      · exact (lW_eq_v1 u₀ v₂ v₁ v₂ u₀ (Or.inr (le_trans
          (show lPv1End n ≤ lPv2End n by simp only [lPv1End, lPv2End, lPdol]; omega)
          (le_trans hge ((run v₂).pos_mono ht htT j))))).symm
      · have hplt : (run v₂).pos (G.Ck idx) j < (lW n u₀ v₂).length := by
          rw [lWGen_len]; simp only [lLen, lPu2, lPh2, lPa2End, lPv2End, lPdol] at hge ⊢; omega
        have hposTj := (G.hTj_spec hj v₂ (le_trans hTj_le_C hC2_le)).1
        have hst := ((run v₂).stuck_of_bounded hdet hj_ne (t_a := G.T_j j) (t_b := G.Ck idx)
          (m := n ^ 2 + 2 * n + 2) hTj_le_C hC2_le hplt
          (by rw [hposTj]; simp only [lPv1, lPv2End, lPdol] at *; omega) hsteps_C).1
        rw [hst t ht htT]
        have hsymj := hsymC_eq j; rw [hposC_eq] at hsymj
        exact (headSym_drop_eq_of_dichotomy (hwStar_dich _) hsymj).2
  have hj_after_B2 : ∀ (idx : Fin G.g) (j : Fin k), j ∈ G.group idx →
      ∀ t, G.B idx ≤ t → t ≤ (run v₂).T →
        headSym (wStar.drop ((run v₂).pos t j)) =
          headSym ((lW n u₀ v₂).drop ((run v₂).pos t j)) := by
    intro idx j hj t ht htT
    have hj_ne : j ≠ c₀ := G.hgroup_ne_c0 hj
    have hidx_k : idx.val < k := lt_of_lt_of_le idx.isLt G.hg_le
    have hB_eq : chkB ⟨idx.val, hidx_k⟩ = G.B idx := by simp [chkB, idx.isLt]
    have hB1_le : G.B idx ≤ (run v₁).T :=
      Nat.le_of_lt (hB_eq ▸ hchkB_lt ⟨idx.val, hidx_k⟩ v₁)
    have hB2_le : G.B idx ≤ (run v₂).T :=
      Nat.le_of_lt (hB_eq ▸ hchkB_lt ⟨idx.val, hidx_k⟩ v₂)
    have hpB_idx : mkProf v₁ (G.B idx) = mkProf v₂ (G.B idx) := by
      simpa [hB_eq] using congrFun hpB_eq ⟨idx.val, hidx_k⟩
    rcases hmkProf_eq hB1_le hB2_le hpB_idx with ⟨_, hposB_eq, hsymB_eq⟩
    by_cases hge : lPv1End n ≤ (run v₂).pos (G.B idx) j
    · exact (lW_eq_v1 u₀ v₂ v₁ v₂ u₀ (Or.inr (le_trans hge ((run v₂).pos_mono ht htT j)))).symm
    · have hTj_le_B : G.T_j j ≤ G.B idx := by
        rw [G.hB_def idx]; exact le_trans (G.hTj_le_Tmax idx j hj) (Nat.le_add_right _ _)
      have hplt : (run v₂).pos (G.B idx) j < (lW n u₀ v₂).length := by
        rw [lWGen_len]
        simp only [lLen, lPu2, lPh2, lPa2End, lPv2End, lPdol, lPv1End] at hge ⊢
        omega
      have hposTj := (G.hTj_spec hj v₂ (le_trans hTj_le_B hB2_le)).1
      have hsteps_B : Fintype.card (S j) * n ≤ G.B idx - G.T_j j := by
        have hle := G.hTj_le_Tmax idx j hj
        have hsub : M * n ≤ G.B idx - G.T_j j := by rw [G.hB_def idx]; omega
        exact le_trans (Nat.mul_le_mul_right _ (hMi_le j)) hsub
      have hst := ((run v₂).stuck_of_bounded hdet hj_ne (t_a := G.T_j j) (t_b := G.B idx)
        (m := n) hTj_le_B hB2_le hplt
        (by rw [hposTj]; simp only [lPv1, lPv1End] at *; omega) hsteps_B).1
      rw [hst t ht htT]
      have hsymj := hsymB_eq j; rw [hposB_eq] at hsymj
      exact (headSym_drop_eq_of_dichotomy (hwStar_dich _) hsymj).2
  let endC : ℕ → ℕ := fun r =>
    match r with
    | 0 => 0
    | r' + 1 => if h : r' < G.g then G.Ck ⟨r', h⟩ else 0
  have hgroup_paste : ∀ r ≤ G.g,
      Relation.ReflTransGen (A.Step false) (A.initConfig wStar)
        (NfPCFA.mkInnateCfg wStar ((run v₁).st (endC r)) ((run v₁).pos (endC r))) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hinit : NfPCFA.mkInnateCfg (S := S) wStar ((run v₁).st 0) ((run v₁).pos 0) =
          A.initConfig wStar := by
        rw [(run v₁).st_zero, show (run v₁).pos 0 = fun _ => 0 from funext (run v₁).pos_zero]
        exact NfPCFA.mkInnateCfg_init A _
      exact hinit ▸ .refl
    | succ r' ih =>
      intro hr
      have hr' : r' < G.g := by omega
      let idx : Fin G.g := ⟨r', hr'⟩
      have hr_reach := ih (by omega)
      have hend_le_B : endC r' ≤ G.B idx := by
        cases r' with
        | zero => exact Nat.zero_le _
        | succ r'' =>
          have hr'' : r'' < G.g := by omega
          simp only [endC, hr'', ↓reduceDIte]
          rcases G.hgroup_ne idx with ⟨j0, hj0⟩
          have hlt := G.hdiff_speed_gap ⟨r'', hr''⟩ idx (Nat.lt_succ_self r'') j0 hj0
          have hle := G.hTj_le_Tmax idx j0 hj0
          rw [G.hB_def idx]; omega
      have hB1_le : G.B idx ≤ (run v₁).T :=
        Nat.le_of_lt (by simpa [chkB, hr'] using hchkB_lt ⟨r', lt_of_lt_of_le hr' G.hg_le⟩ v₁)
      have hB2_le : G.B idx ≤ (run v₂).T :=
        Nat.le_of_lt (by simpa [chkB, hr'] using hchkB_lt ⟨r', lt_of_lt_of_le hr' G.hg_le⟩ v₂)
      have hC2_le : G.Ck idx ≤ (run v₂).T :=
        Nat.le_of_lt (by simpa [chkC, hr'] using hchkC_lt ⟨r', lt_of_lt_of_le hr' G.hg_le⟩ v₂)
      have hC1_le : G.Ck idx ≤ (run v₁).T :=
        Nat.le_of_lt (by simpa [chkC, hr'] using hchkC_lt ⟨r', lt_of_lt_of_le hr' G.hg_le⟩ v₁)
      have hsegA := (run v₁).transfer_segment (w₂ := wStar)
        (by rw [lWGen_len, lWGen_len]) hend_le_B hB1_le (fun t hlo hhi i => by
          by_cases hi : i = c₀
          · subst hi
            have ht_lt_tS : t < tStar v₁ :=
              lt_of_lt_of_le (lt_trans hhi (lt_trans (G.hB_lt_C idx) (G.hCk_lt_Ph2 idx)))
                (htStar_spec v₁).2.2.2
            have hc0_pos : (run v₁).pos t i < n :=
              lt_of_le_of_lt ((run v₁).pos_mono (Nat.le_of_lt ht_lt_tS) (htStar_spec v₁).1 i)
                (Nat.lt_of_not_ge hnP1)
            exact (lW_eq_v2 u₀ v₁ v₁ v₂ u₀ (Or.inl (by simp only [lPv2, lPdol]; omega))).symm
          · by_cases hr_i : i ∈ G.reachSet
            · rcases G.hex_group i hr_i with ⟨idx_i, hj_i⟩
              rcases lt_trichotomy idx_i.val r' with hlt | heq | hgt
              · have hCi_le : G.Ck idx_i ≤ t := by
                  cases r' with
                  | zero => omega
                  | succ r'' =>
                    have hr'' : r'' < G.g := by omega
                    simp only [endC, hr'', ↓reduceDIte] at hlo
                    by_cases he : idx_i.val = r''
                    · have hfin : idx_i = ⟨r'', hr''⟩ := Fin.ext he
                      rw [hfin]; exact hlo
                    · have hlt2 : idx_i.val < r'' := by omega
                      rcases G.hgroup_ne ⟨r'', hr''⟩ with ⟨j0, hj0⟩
                      have hg1 := G.hdiff_speed_gap idx_i ⟨r'', hr''⟩ hlt2 j0 hj0
                      have hg2 := G.hTj_le_Tmax ⟨r'', hr''⟩ j0 hj0
                      have hg3 : G.Tmax ⟨r'', hr''⟩ ≤ G.Ck ⟨r'', hr''⟩ := by
                        rw [G.hCk_def]; exact Nat.le_add_right _ _
                      omega
                exact (hj_after_C idx_i i hj_i).1 t hCi_le (le_trans (Nat.le_of_lt hhi) hB1_le)
              · have hidx_eq : idx_i = idx := Fin.ext heq
                subst hidx_eq
                have hpos_lt : (run v₁).pos t i < lPv2 n := by
                  have hTi_le_B : G.T_j i ≤ G.B idx := by
                    rw [G.hB_def idx]
                    exact le_trans (G.hTj_le_Tmax idx i hj_i) (Nat.le_add_right _ _)
                  by_cases ht_Tj : t < G.T_j i
                  · have h1 := (G.hTj_spec hj_i v₁ (le_trans hTi_le_B hB1_le)).2 t ht_Tj
                    simp only [lPv1, lPv2, lPdol] at *; omega
                  · have hTj_le : G.T_j i ≤ t := Nat.le_of_not_lt ht_Tj
                    have hposTj := (G.hTj_spec hj_i v₁ (le_trans hTi_le_B hB1_le)).1
                    have hadd : ∀ u, G.T_j i + u ≤ (run v₁).T →
                        (run v₁).pos (G.T_j i + u) i ≤ (run v₁).pos (G.T_j i) i + u := by
                      intro u
                      induction u with
                      | zero => intro _; simp
                      | succ u ihu =>
                        intro hu
                        have hst := ((run v₁).pos_step_bounds (t := G.T_j i + u) (by omega) i).2
                        have hih := ihu (by omega)
                        rw [← Nat.add_assoc]
                        omega
                    have h1 := hadd (t - G.T_j i) (by omega)
                    rw [show G.T_j i + (t - G.T_j i) = t by omega, hposTj] at h1
                    have h2 := G.hB_before_v2 idx i hj_i
                    omega
                exact (lW_eq_v2 u₀ v₁ v₁ v₂ u₀ (Or.inl hpos_lt)).symm
              · have ht_lt : t < G.T_j i :=
                  lt_trans hhi (lt_trans (G.hB_lt_C idx) (G.hdiff_speed_gap idx idx_i hgt i hj_i))
                have hTj_T : G.T_j i ≤ (run v₁).T := by
                  have h1 := G.hTj_le_Tmax idx_i i hj_i
                  have h2 := G.hCk_lt_Ph2 idx_i
                  have h3 := le_trans (htStar_spec v₁).2.2.2 (htStar_spec v₁).1
                  rw [G.hCk_def idx_i] at h2; omega
                have hp := (G.hTj_spec hj_i v₁ hTj_T).2 t ht_lt
                exact (lW_eq_v2 u₀ v₁ v₁ v₂ u₀ (Or.inl (by
                  simp only [lPv1, lPv2, lPdol] at *; omega))).symm
            · have hp := G.hnever_lt i hi hr_i v₁ t (le_trans (Nat.le_of_lt hhi) hB1_le)
              exact (lW_eq_v2 u₀ v₁ v₁ v₂ u₀ (Or.inl (by
                simp only [lPv1, lPv2, lPdol] at *; omega))).symm)
      have hsegB := (run v₂).transfer_segment (w₂ := wStar)
        (by rw [lWGen_len, lWGen_len]) (Nat.le_of_lt (G.hB_lt_C idx)) hC2_le (fun t hlo hhi i => by
          by_cases hi : i = c₀
          · subst hi
            have ht_lt_tS : t < tStar v₂ :=
              lt_of_lt_of_le (lt_trans hhi (G.hCk_lt_Ph2 idx)) (htStar_spec v₂).2.2.2
            have hc0_pos : (run v₂).pos t i < n :=
              lt_of_le_of_lt ((run v₂).pos_mono (Nat.le_of_lt ht_lt_tS) (htStar_spec v₂).1 i)
                (Nat.lt_of_not_ge hnP2)
            exact (lW_eq_v1 u₀ v₂ v₁ v₂ u₀ (Or.inl (by simp only [lPv1]; omega))).symm
          · by_cases hr_i : i ∈ G.reachSet
            · rcases G.hex_group i hr_i with ⟨idx_i, hj_i⟩
              rcases lt_trichotomy idx_i.val r' with hlt | heq | hgt
              · rcases G.hgroup_ne idx with ⟨j0, hj0⟩
                have hCi_le : G.Ck idx_i ≤ t := by
                  have hg1 := G.hdiff_speed_gap idx_i idx hlt j0 hj0
                  have hg2 := G.hTj_le_Tmax idx j0 hj0
                  rw [G.hB_def idx] at hlo; omega
                exact (hj_after_C idx_i i hj_i).2 t hCi_le (le_trans (Nat.le_of_lt hhi) hC2_le)
              · have hidx_eq : idx_i = idx := Fin.ext heq
                subst hidx_eq
                exact hj_after_B2 idx i hj_i t hlo (le_trans (Nat.le_of_lt hhi) hC2_le)
              · have ht_lt : t < G.T_j i := lt_trans hhi (G.hdiff_speed_gap idx idx_i hgt i hj_i)
                have hTj_T : G.T_j i ≤ (run v₂).T := by
                  have h1 := G.hTj_le_Tmax idx_i i hj_i
                  have h2 := G.hCk_lt_Ph2 idx_i
                  have h3 := le_trans (htStar_spec v₂).2.2.2 (htStar_spec v₂).1
                  rw [G.hCk_def idx_i] at h2; omega
                have hp := (G.hTj_spec hj_i v₂ hTj_T).2 t ht_lt
                exact (lW_eq_v1 u₀ v₂ v₁ v₂ u₀ (Or.inl hp)).symm
            · have hp := G.hnever_lt i hi hr_i v₂ t (le_trans (Nat.le_of_lt hhi) hC2_le)
              exact (lW_eq_v1 u₀ v₂ v₁ v₂ u₀ (Or.inl hp)).symm)
      have hpB_idx : mkProf v₁ (G.B idx) = mkProf v₂ (G.B idx) := by
        simpa [chkB, hr'] using congrFun hpB_eq ⟨r', lt_of_lt_of_le hr' G.hg_le⟩
      have hpC_idx : mkProf v₁ (G.Ck idx) = mkProf v₂ (G.Ck idx) := by
        simpa [chkC, hr'] using congrFun hpC_eq ⟨r', lt_of_lt_of_le hr' G.hg_le⟩
      have hgB := hglue hB1_le hB2_le hpB_idx
      have hgC := hglue hC1_le hC2_le hpC_idx
      have hstep := ((hr_reach.trans hsegA).trans (hgB ▸ hsegB))
      rw [show endC (r' + 1) = G.Ck idx by simp [endC, hr', idx]]
      exact hgC.symm ▸ hstep
  have hendCg_le_tS : ∀ v, endC G.g ≤ tStar v := by
    intro v
    cases hg0 : G.g with
    | zero => exact Nat.zero_le _
    | succ g' =>
      have hg' : g' < G.g := by omega
      simp only [endC, hg', ↓reduceDIte]
      exact Nat.le_of_lt (lt_of_lt_of_le (G.hCk_lt_Ph2 ⟨g', hg'⟩) (htStar_spec v).2.2.2)
  have hCi_le_endCg : ∀ idx : Fin G.g, G.Ck idx ≤ endC G.g := by
    intro idx
    cases hg0 : G.g with
    | zero => exact absurd idx.isLt (by omega)
    | succ g' =>
      have hg' : g' < G.g := by omega
      simp only [endC, hg', ↓reduceDIte]
      by_cases he : idx.val = g'
      · have hfin : idx = ⟨g', hg'⟩ := Fin.ext he
        rw [hfin]
      · have hlt : idx.val < g' := by omega
        rcases G.hgroup_ne ⟨g', hg'⟩ with ⟨j0, hj0⟩
        have hg1 := G.hdiff_speed_gap idx ⟨g', hg'⟩ hlt j0 hj0
        have hg2 := G.hTj_le_Tmax ⟨g', hg'⟩ j0 hj0
        have hg3 : G.Tmax ⟨g', hg'⟩ ≤ G.Ck ⟨g', hg'⟩ := by
          rw [G.hCk_def]; exact Nat.le_add_right _ _
        omega
  have hagree_after_Cg1 : ∀ t, endC G.g ≤ t → t ≤ (run v₁).T →
      ((run v₁).pos t c₀ < lPdol n) → ∀ i,
      headSym (wStar.drop ((run v₁).pos t i)) =
        headSym ((lW n u₀ v₁).drop ((run v₁).pos t i)) := by
    intro t ht htT hc0 i
    by_cases hi : i = c₀
    · subst hi
      exact (lW_eq_v2 u₀ v₁ v₁ v₂ u₀ (Or.inl (by simp only [lPv2]; omega))).symm
    · by_cases hr_i : i ∈ G.reachSet
      · rcases G.hex_group i hr_i with ⟨idx_i, hj_i⟩
        exact (hj_after_C idx_i i hj_i).1 t (le_trans (hCi_le_endCg idx_i) ht) htT
      · have hp := G.hnever_lt i hi hr_i v₁ t htT
        exact (lW_eq_v2 u₀ v₁ v₁ v₂ u₀ (Or.inl (by
          simp only [lPv1, lPv2, lPdol] at *; omega))).symm
  have hseg_tail1 := (run v₁).transfer_segment (w₂ := wStar)
    (by rw [lWGen_len, lWGen_len]) (le_trans (hendCg_le_tS v₁) h1_tSdol) h1_dolT
    (fun t hlo hhi i => hagree_after_Cg1 t hlo (le_trans (Nat.le_of_lt hhi) h1_dolT) (by
      cases hrd : rdol₁ with
      | true => exact (h1_dt hrd).2 t hhi
      | false => exact (h1_df hrd).2 t (le_trans (Nat.le_of_lt hhi) h1_dolT)) i)
  have hreach_dol1 : Relation.ReflTransGen (A.Step false) (A.initConfig wStar)
      (NfPCFA.mkInnateCfg wStar ((run v₁).st tdol₁) ((run v₁).pos tdol₁)) :=
    (hgroup_paste G.g le_rfl).trans hseg_tail1
  cases hrd : rdol₁ with
  | false =>
    have hteq : tdol₁ = (run v₁).T := (h1_df hrd).1
    have haccStar := (run v₁).transfer_accepting (w₂ := wStar) (fun i =>
      hagree_after_Cg1 (run v₁).T (le_trans (hendCg_le_tS v₁) (htStar_spec v₁).1)
        le_rfl ((h1_df hrd).2 (run v₁).T le_rfl) i)
    exact hWGen_not_acc u₀ v₁ v₂ u₀ (Or.inr hne)
      ((NfPCFA.accepts_iff _ _ _).2 ⟨_, hteq ▸ hreach_dol1, haccStar⟩)
  | true =>
    have hrd2 : rdol₂ = true := hrdol_eq.symm.trans hrd
    have h2_pdol : (run v₂).pos tdol₂ c₀ = lPdol n := (h2_dt hrd2).1
    have hagree_after_dol2 : ∀ t, tdol₂ ≤ t → t ≤ (run v₂).T → ∀ i,
        headSym (wStar.drop ((run v₂).pos t i)) =
          headSym ((lW n u₀ v₂).drop ((run v₂).pos t i)) := by
      intro t ht htT i
      by_cases hi : i = c₀
      · subst hi
        have hge : lPdol n ≤ (run v₂).pos t i := h2_pdol ▸ (run v₂).pos_mono ht htT i
        exact (lW_eq_v1 u₀ v₂ v₁ v₂ u₀ (Or.inr (by
          simp only [lPv1End, lPdol] at *; omega))).symm
      · by_cases hr_i : i ∈ G.reachSet
        · rcases G.hex_group i hr_i with ⟨idx_i, hj_i⟩
          have hCi_le : G.Ck idx_i ≤ t :=
            le_trans (hCi_le_endCg idx_i) (le_trans (hendCg_le_tS v₂) (le_trans h2_tSdol ht))
          exact (hj_after_C idx_i i hj_i).2 t hCi_le htT
        · have hp := G.hnever_lt i hi hr_i v₂ t htT
          exact (lW_eq_v1 u₀ v₂ v₁ v₂ u₀ (Or.inl hp)).symm
    have hseg_tail2 := (run v₂).transfer_segment (w₂ := wStar)
      (by rw [lWGen_len, lWGen_len]) h2_dolT le_rfl
      (fun t hlo hhi i => hagree_after_dol2 t hlo (Nat.le_of_lt hhi) i)
    have haccStar := (run v₂).transfer_accepting (w₂ := wStar)
      (fun i => hagree_after_dol2 (run v₂).T h2_dolT le_rfl i)
    have hg_dol := hglue h1_dolT h2_dolT hpdol_eq
    exact hWGen_not_acc u₀ v₁ v₂ u₀ (Or.inr hne)
      ((NfPCFA.accepts_iff _ _ _).2 ⟨_, hreach_dol1.trans (hg_dol ▸ hseg_tail2), haccStar⟩)

/-! ### Theorem 7 negative part: `L_rcc ∉ ℒ(nfDCPCFA(k))` for all `k ≥ 1` -/

/-- **Theorem 7 negative part** (`\label{Th-nfDCPCFAsinDRPCFA}`, `main.tex:547-655`):
for every `k ≥ 1`, `L_rcc ∉ ℒ(nfDCPCFA(k))`. -/
theorem lrcc_not_mem_nfDCPCFA {k : ℕ} (hk : 1 ≤ k) : langLrcc ∉ nfDCPCFALang k Sym5 := by
  classical
  rintro hmem
  rw [mem_nfPCFAFamily_iff] at hmem
  rcases hmem with ⟨S, hfin, A, hdet', hcent', hL⟩
  have hdet : A.IsDeterministic := hdet' rfl
  rcases (NfPCFA.isCentralized_iff _).1 (hcent' rfl) with ⟨c₀, hcent⟩
  have : ∀ i, Fintype (S i) := fun i => Fintype.ofFinite (S i)
  let M : ℕ := ∑ i : Fin k, Fintype.card (S i)
  have hMi_pos : ∀ i, 1 ≤ Fintype.card (S i) := fun i => Fintype.card_pos_iff.2 ⟨A.init i⟩
  have hMi_le : ∀ i, Fintype.card (S i) ≤ M := fun i =>
    Finset.single_le_sum (f := fun j => Fintype.card (S j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hM_pos : 1 ≤ M := le_trans (hMi_pos ⟨0, hk⟩) (hMi_le ⟨0, hk⟩)
  let MS : ℕ := Fintype.card ((i : Fin k) → S i)
  let N₀ : ℕ := 2 * M ^ 3 + 10
  let C : ℕ := 2 * (2 * ((MS + 1) * 12 ^ k * 6 ^ k) ^ (2 * k + 1))
  let D : ℕ := 4 * k * (2 * k + 1)
  rcases exists_nat_ge_mul_pow_lt_two_pow N₀ C D with ⟨n, hnN0, hbig⟩
  have hn1 : 1 ≤ n := by omega
  have hM_le_n : M ≤ n := by
    have hM3 : M ≤ M ^ 3 :=
      calc M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ 3 := Nat.pow_le_pow_right hM_pos (by decide)
    omega
  have hW_acc : ∀ u v : Fin n → Bool, A.Accepts false (lW n u v) := by
    intro u v
    have hmem' : lW n u v ∈ A.language false := by
      rw [hL, mem_langLrcc_iff]
      exact ⟨ofFnBoolWord u, lPadV n v, n ^ 3, n ^ 4, isABWord_ofFnBoolWord u, lPadV_ab n v, rfl⟩
    exact (NfPCFA.mem_language_iff A false _).1 hmem'
  have hWGen_not_acc : ∀ u v₁ v₂ u' : Fin n → Bool,
      (u ≠ u' ∨ v₁ ≠ v₂) → ¬ A.Accepts false (lWGen n u v₁ v₂ u') := by
    intro u v₁ v₂ u' hne hacc
    have hmem' : lWGen n u v₁ v₂ u' ∈ langLrcc := hL ▸ (NfPCFA.mem_language_iff A false _).2 hacc
    dsimp only [lWGen] at hmem'
    rw [wordLrccGen_mem_langLrcc_iff (isABWord_ofFnBoolWord u) (lPadV_ab n v₁)
      (lPadV_ab n v₂) (isABWord_ofFnBoolWord u')] at hmem'
    rcases hne with hu | hv
    · exact hu (ofFnBoolWord_injective hmem'.1)
    · exact hv (lPadV_inj n hmem'.2)
  let run : (u v : Fin n → Bool) → NfDcpcfaRun A c₀ (lW n u v) :=
    fun u v => Classical.choice (A.exists_dcpcfaRun_of_accepts hcent (hW_acc u v))
  have hreach_h2 : ∀ u v, ∃ t ≤ (run u v).T, ∃ i, lPh2 n ≤ (run u v).pos t i := by
    intro u v
    by_contra hno
    push Not at hno
    rcases exists_ne_boolFn hn1 u with ⟨u', hu'⟩
    have hseg := (run u v).transfer_segment (w₂ := lWGen n u v v u')
      (by rw [lWGen_len, lWGen_len]) (Nat.zero_le _) le_rfl
      (fun t _ ht i => (lW_eq_u2 u v v u u' (by
        have := hno t (Nat.le_of_lt ht) i; simp only [lPu2] at *; omega)).symm)
    have hacc' := (run u v).transfer_accepting (w₂ := lWGen n u v v u')
      (fun i => (lW_eq_u2 u v v u u' (by
        have := hno (run u v).T le_rfl i; simp only [lPu2] at *; omega)).symm)
    have hinit : NfPCFA.mkInnateCfg (S := S) (lWGen n u v v u') ((run u v).st 0)
        ((run u v).pos 0) = A.initConfig (lWGen n u v v u') := by
      rw [(run u v).st_zero, show (run u v).pos 0 = fun _ => 0 from funext (run u v).pos_zero]
      exact NfPCFA.mkInnateCfg_init A _
    exact hWGen_not_acc u v v u' (Or.inl hu'.symm)
      ((NfPCFA.accepts_iff _ _ _).2 ⟨_, hinit ▸ hseg, hacc'⟩)
  have htStar_ex : ∀ u v, ∃ t ≤ (run u v).T,
      (∃ i, (run u v).pos t i = lPh2 n) ∧ (∀ s < t, ∀ i, (run u v).pos s i < lPh2 n) ∧
        lPh2 n ≤ t := by
    intro u v
    rcases hreach_h2 u v with ⟨t0, ht0, i0, hi0⟩
    have hT : ∃ i, lPh2 n ≤ (run u v).pos (run u v).T i :=
      ⟨i0, le_trans hi0 ((run u v).pos_mono ht0 le_rfl i0)⟩
    exact first_reach_any (run u v).pos_zero (fun t ht => (run u v).pos_step_bounds ht) hT
  let tStar : (Fin n → Bool) → (Fin n → Bool) → ℕ := fun u v => Classical.choose (htStar_ex u v)
  have htStar_spec : ∀ u v, tStar u v ≤ (run u v).T ∧
      (∃ i, (run u v).pos (tStar u v) i = lPh2 n) ∧
      (∀ s < tStar u v, ∀ i, (run u v).pos s i < lPh2 n) ∧ lPh2 n ≤ tStar u v :=
    fun u v => Classical.choose_spec (htStar_ex u v)
  let P : (Fin n → Bool) → (Fin n → Bool) → Prop :=
    fun u v => n ≤ (run u v).pos (tStar u v) c₀
  have hsplit := exists_fiber_split (α := Fin n → Bool) (β := Fin n → Bool) rfl (by simp) P
  rcases hsplit with ⟨v₀, hv₀⟩ | ⟨u₀, hu₀⟩
  · exact lrcc_caseA hdet hn1 hM_le_n hMi_le hWGen_not_acc run tStar htStar_spec hbig v₀ hv₀
  · exact lrcc_caseB hdet hM_pos hMi_le hnN0 hWGen_not_acc u₀ (run u₀) (tStar u₀)
      (htStar_spec u₀) hbig hu₀

/-- Classical `DCPCFA(k)` corollary (`main.tex:548`): for all `k ≥ 1`, `L_rcc ∉ ℒ(DCPCFA(k))`. -/
theorem lrcc_not_mem_dcpcfa {k : ℕ} (hk : 1 ≤ k) : langLrcc ∉ dcpcfaLang k Sym5 :=
  fun h => lrcc_not_mem_nfDCPCFA hk (dcpcfaLang_subset_nfDCPCFALang k Sym5 h)

/-! ### Strict Inclusion Hierarchy Summary (`main.tex:544, 679`, Figure 1) -/

/-- For every `k ≥ 2`, `ℒ(nfDCPCFA(k)) ⊂ ℒ(k-DFA)` (strict inclusion; witnessed by `L_rc` at
`k = 2` and `L_rcc` at `k ≥ 3`). -/
theorem nfDCPCFALang_ssubset_kDFALang {k : ℕ} (hk : 2 ≤ k) :
    nfDCPCFALang k Sym5 ⊂ kDFALang k Sym5 := by
  refine Set.ssubset_iff_subset_ne.2
    ⟨nfPCFAFamily_det_subset_kDFALang true false k Sym5, fun heq => ?_⟩
  by_cases h2 : k = 2
  · subst h2
    exact lrc_not_mem_nfDCPCFA_two (heq ▸ lrc_mem_twoDFA)
  · have h3 : 3 ≤ k := by omega
    exact lrcc_not_mem_nfDCPCFA (by omega) (heq ▸ lrcc_mem_kDFA h3)

/-- For every `k ≥ 2`, `ℒ(DCPCFA(k)) ⊂ ℒ(k-DFA)` (strict inclusion). -/
theorem dcpcfaLang_ssubset_kDFALang {k : ℕ} (hk : 2 ≤ k) :
    dcpcfaLang k Sym5 ⊂ kDFALang k Sym5 := by
  refine Set.ssubset_iff_subset_ne.2
    ⟨pcfaFamily_det_subset_kDFALang true false k Sym5, fun heq => ?_⟩
  by_cases h2 : k = 2
  · subst h2
    exact lrc_not_mem_dcpcfa_two (heq ▸ lrc_mem_twoDFA)
  · have h3 : 3 ≤ k := by omega
    exact lrcc_not_mem_dcpcfa (by omega) (heq ▸ lrcc_mem_kDFA h3)

/-- For every `k ≥ 2`, `ℒ(nfDCPCFA(k)) ⊂ ℒ(nfDRCPCFA(k))` (Figure 1, `main.tex:679`). -/
theorem nfDCPCFALang_ssubset_nfDRCPCFALang {k : ℕ} (hk : 2 ≤ k) :
    nfDCPCFALang k Sym5 ⊂ nfDRCPCFALang k Sym5 := by
  rw [nfDRCPCFALang_eq_kDFALang (by omega) Sym5]
  exact nfDCPCFALang_ssubset_kDFALang hk

/-- For every `k ≥ 2`, `ℒ(nfDCPCFA(k)) ⊂ ℒ(nfDPCFA(k))` (Figure 1, `main.tex:679`). -/
theorem nfDCPCFALang_ssubset_nfDPCFALang {k : ℕ} (hk : 2 ≤ k) :
    nfDCPCFALang k Sym5 ⊂ nfDPCFALang k Sym5 := by
  rw [(nfPCFA_family_equalities (by omega) Sym5).2.1]
  exact nfDCPCFALang_ssubset_kDFALang hk

/-- For every `k ≥ 2`, `ℒ(nfDCPCFA(k)) ⊂ ℒ(nfDRPCFA(k))` (Figure 1, `main.tex:679`). -/
theorem nfDCPCFALang_ssubset_nfDRPCFALang {k : ℕ} (hk : 2 ≤ k) :
    nfDCPCFALang k Sym5 ⊂ nfDRPCFALang k Sym5 := by
  rw [(nfPCFA_family_equalities (by omega) Sym5).2.2]
  exact nfDCPCFALang_ssubset_kDFALang hk

end Papers.arxiv_2606_26684
