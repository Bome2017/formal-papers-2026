module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicklas Nidhögg, "Certified Split Windows
   for Parallel Lexing: Recovering Boundaries Where No Byte Certifies", arXiv:2608.09761,
   https://arxiv.org/abs/2608.09761. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09761.Defs
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Soundness of the Conservative Cloud Model

This module formalizes Section 4 of Nicklas Nidhögg, *Certified Split Windows for Parallel
Lexing: Recovering Boundaries Where No Byte Certifies* (`arXiv:2608.09761`).

## Main definitions

- `tokenOriginAt`: the origin $\omega_j$ of the covering token at window position $j$ relative to
  the window start offset $t$ (`Origin.before` if $\sigma_j < t$, else `Origin.offset (σ_j - t)`).
- `tokenPrefixState`: the DFA prefix state $\rho_j = \delta^*(q_0, x[\sigma_j .. t + j))$ of the
  covering token after consuming through byte $t + j - 1$.

## Main results

- `representation` (Lemma 1, `lem:representation`): for every $j \in 1..k$, the actual
  maximal-munch token-prefix pair $(\rho_j, \omega_j)$ lies in $C_j$.
- `soundness` (Theorem 1, `thm:soundness`): if $C_k \neq \varnothing$ and every pair in $C_k$
  carries the same in-window origin `Origin.offset o`, then `(W, o)` is a certified split window.
- `soundness_of_modelCertifies`: direct wrapper from `ModelCertifies M W o` to
  `IsCertifiedSplitWindow M W o`.
-/

public section

namespace Papers.arxiv_2608_09761

universe u v

variable {α : Type u} {σ : Type v}

/-- Relative origin $\omega_j$ of the token covering byte `t + j - 1` in tokenization `ts`,
measured against a window starting at offset `t`. -/
@[expose]
def tokenOriginAt (ts : List (List α)) (t j : ℕ) : Origin :=
  let s := coveringTokenStart ts (t + j - 1)
  if s < t then Origin.before else Origin.offset (s - t)

/-- Token-prefix DFA state $\rho_j = \delta^*(q_0, x[\sigma_j .. t + j))$ after consuming through
byte `t + j - 1`. -/
@[expose]
def tokenPrefixState (M : DFA α σ) (x : List α) (ts : List (List α)) (t j : ℕ) : σ :=
  M.eval (x.extract (coveringTokenStart ts (t + j - 1)) (t + j))

private theorem list_extract_append_extract {x : List α} {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    x.extract a b ++ x.extract b c = x.extract a c := by
  simp only [List.extract_eq_take_drop]
  have hdrop : x.drop b = (x.drop a).drop (b - a) := by
    rw [List.drop_drop, Nat.add_sub_cancel' hab]
  rw [hdrop]
  have h1 : (x.drop a).take (b - a) ++ ((x.drop a).drop (b - a)).take (c - b) =
      (x.drop a).take ((b - a) + (c - b)) := by
    rw [List.take_add]
  rw [h1]
  congr 1
  omega

private theorem list_extract_succ {x : List α} {a b : ℕ} (hab : a ≤ b) (hb : b < x.length) :
    x.extract a (b + 1) = x.extract a b ++ [x[b]] := by
  have hsplit := list_extract_append_extract (x := x) hab (Nat.le_succ b)
  rw [← hsplit]
  congr 1
  rw [List.extract_eq_take_drop]
  have h1 : b + 1 - b = 1 := by omega
  rw [h1, List.take_one_drop_eq_of_lt_length hb]
  rfl

private theorem list_extract_self_succ {x : List α} {b : ℕ} (hb : b < x.length) :
    x.extract b (b + 1) = [x[b]] := by
  have h := list_extract_succ (x := x) (le_refl b) hb
  simpa [List.extract_eq_take_drop] using h

private theorem list_extract_ne_nil {x : List α} {a b : ℕ} (hab : a < b) (hb : b ≤ x.length) :
    x.extract a b ≠ [] := by
  intro hnil
  have hlen := congrArg List.length hnil
  rw [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_nil] at hlen
  omega

/-- **Lemma 1 (`lem:representation`, Representation)**: for every non-nullable DFA `M`, every
completely tokenizable input `x` with maximal-munch tokenization `ts` containing `W` at offset `t`,
and every $j \in \{1, \dots, |W|\}$, the actual token-prefix hypothesis $(\rho_j, \omega_j)$
belongs to $C_j = \mathrm{runCloud}\;M\;(W.\mathrm{take}\;j)$. -/
theorem representation {M : DFA α σ} (hnn : IsNonNullable M)
    {x W : List α} {ts : List (List α)} {t : ℕ}
    (htok : IsMaximalMunchTokenization M x ts) (hocc : ContainsAt x W t) :
    ∀ j : ℕ, 1 ≤ j → j ≤ W.length →
      (tokenPrefixState M x ts t j, tokenOriginAt ts t j) ∈ runCloud M (W.take j) := by
  intro j hj1 hjle
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  induction m with
  | zero =>
    -- Base case: j = 1 (byte at offset t).
    have hWpos : 0 < W.length := by omega
    have ht_lt : t < x.length := by have := hocc.length_le; omega
    have htake1 : W.take 1 = [W[0]] := by
      simpa using List.take_one_drop_eq_of_lt_length hWpos
    have hcloud1 : runCloud M (W.take 1) = cloudStep M (initCloud M) W[0] 0 := by
      rw [htake1, runCloud_singleton]
    rw [Nat.zero_add, hcloud1]
    have hx0 : x[t] = W[0] := by simpa using getElem_of_containsAt hocc hWpos
    obtain ⟨e, hs_le, ht_lt_e, he_le, hacc, _, _⟩ := exists_covering_span hnn htok ht_lt
    set s := coveringTokenStart ts t with hs_def
    have hρ1_live : IsLive M (M.eval (x.extract s (t + 1))) := by
      have hsplit := list_extract_append_extract (x := x)
        (by omega : s ≤ t + 1) (by omega : t + 1 ≤ e)
      exact isLive_eval_prefix_of_accepts (hsplit.symm ▸ hacc)
    by_cases hst : s < t
    · -- Token began strictly before the window (σ_1 < t).
      have hp_live : IsLive M (M.eval (x.extract s t)) := by
        have hsplit := list_extract_append_extract (x := x) (le_of_lt hst) (by omega : t ≤ e)
        exact isLive_eval_prefix_of_accepts (hsplit.symm ▸ hacc)
      have hρ1_eq : M.eval (x.extract s (t + 1)) = M.step (M.eval (x.extract s t)) W[0] := by
        rw [list_extract_succ (le_of_lt hst) ht_lt, DFA.eval_append_singleton, hx0]
      have hkeep : IsReentrant M ∨ M.eval (x.extract s t) ≠ M.start := by
        by_cases hstart : M.eval (x.extract s t) = M.start
        · left
          rw [isReentrant_iff_nonempty_live_cycle]
          exact ⟨x.extract s t, list_extract_ne_nil hst (by omega), hstart,
            isLive_start_of_isLive hp_live⟩
        · exact Or.inr hstart
      have hmem : (M.step (M.eval (x.extract s t)) W[0],
          directOrigin M (M.eval (x.extract s t)) Origin.before 0) ∈
          cloudStep M (initCloud M) W[0] 0 :=
        mem_cloudStep_of_direct (mem_initCloud.mpr ⟨hp_live, rfl⟩) hp_live (hρ1_eq ▸ hρ1_live)
      simpa only [tokenPrefixState, tokenOriginAt, Nat.add_sub_cancel, ← hs_def, hst, ↓reduceIte,
        directOrigin_eq_self hkeep, hρ1_eq] using hmem
    · -- Token begins at offset t (σ_1 = t).
      have hseq : s = t := by omega
      have hρ1_eq : M.eval (x.extract s (t + 1)) = M.step M.start W[0] := by
        rw [hseq, list_extract_self_succ ht_lt, DFA.eval_singleton, hx0]
      have hx_ne : x ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨qacc, hqacc_live, hqacc_mem⟩ :=
        exists_live_accepting_of_isLive_start
          (isLive_start_of_isMaximalMunchTokenization_ne_nil htok hx_ne)
      have hmem : (M.step M.start W[0], Origin.offset 0) ∈ cloudStep M (initCloud M) W[0] 0 :=
        mem_cloudStep_of_seed (mem_initCloud.mpr ⟨hqacc_live, rfl⟩) hqacc_live hqacc_mem
          (hρ1_eq ▸ hρ1_live)
      have hstate : tokenPrefixState M x ts t 1 = M.step M.start W[0] := by
        simpa [tokenPrefixState, ← hs_def] using hρ1_eq
      have horig : tokenOriginAt ts t 1 = Origin.offset 0 := by
        simp [tokenOriginAt, ← hs_def, hseq]
      rwa [hstate, horig]
  | succ m' ih =>
    -- Inductive step: from j = m' + 1 to j + 1 = m' + 2.
    have hm'_lt : m' + 1 < W.length := by omega
    have hih := ih (by omega) (by omega)
    have htake_succ : W.take (m' + 1 + 1) = W.take (m' + 1) ++ [W[m' + 1]] :=
      List.take_succ_eq_append_getElem hm'_lt
    have hlen_take : (W.take (m' + 1)).length = m' + 1 := List.length_take_of_le (by omega)
    rw [htake_succ, runCloud_append_singleton, hlen_take]
    have hprev_lt : t + m' < x.length := by have := hocc.length_le; omega
    have hcurr_lt : t + (m' + 1) < x.length := by have := hocc.length_le; omega
    have hx_curr : x[t + (m' + 1)] = W[m' + 1] := getElem_of_containsAt hocc hm'_lt
    obtain ⟨e_prev, hs_prev_le, hlt_e_prev, he_prev_le, hacc_prev, hconst_prev, hnext_prev⟩ :=
      exists_covering_span hnn htok hprev_lt
    set s_prev := coveringTokenStart ts (t + m') with hs_prev_def
    have hprev_eq : t + (m' + 1) - 1 = t + m' := by omega
    have hcurr_eq : t + (m' + 1 + 1) - 1 = t + (m' + 1) := by omega
    have hρ_prev_live : IsLive M (tokenPrefixState M x ts t (m' + 1)) :=
      allLive_runCloud M (W.take (m' + 1)) _ hih
    rcases Nat.lt_or_eq_of_le (show t + (m' + 1) ≤ e_prev by omega) with hcont | hend
    · -- Case 1: byte at t + m' + 1 continues the same token.
      have hs_curr : coveringTokenStart ts (t + (m' + 1)) = s_prev :=
        hconst_prev (t + (m' + 1)) (by omega) hcont
      have hρ_next_eq :
          tokenPrefixState M x ts t (m' + 1 + 1) =
            M.step (tokenPrefixState M x ts t (m' + 1)) W[m' + 1] := by
        simp only [tokenPrefixState, hcurr_eq, hprev_eq, hs_curr, ← hs_prev_def]
        have hstep_idx : t + (m' + 1 + 1) = (t + (m' + 1)) + 1 := by omega
        rw [hstep_idx, list_extract_succ (by omega : s_prev ≤ t + (m' + 1)) hcurr_lt,
          DFA.eval_append_singleton, hx_curr]
      have hρ_next_live : IsLive M (tokenPrefixState M x ts t (m' + 1 + 1)) := by
        simp only [tokenPrefixState, hcurr_eq, hs_curr]
        have hsplit := list_extract_append_extract (x := x)
          (by omega : s_prev ≤ t + (m' + 1 + 1)) (by omega : t + (m' + 1 + 1) ≤ e_prev)
        exact isLive_eval_prefix_of_accepts (hsplit.symm ▸ hacc_prev)
      have hω_eq : tokenOriginAt ts t (m' + 1 + 1) = tokenOriginAt ts t (m' + 1) := by
        simp only [tokenOriginAt, hcurr_eq, hprev_eq, hs_curr, ← hs_prev_def]
      have hkeep : IsReentrant M ∨ tokenPrefixState M x ts t (m' + 1) ≠ M.start := by
        by_cases hstart : tokenPrefixState M x ts t (m' + 1) = M.start
        · left
          rw [isReentrant_iff_nonempty_live_cycle]
          refine ⟨x.extract s_prev (t + (m' + 1)),
            list_extract_ne_nil (by omega) (by omega), ?_,
            isLive_start_of_isLive hρ_prev_live⟩
          simpa [tokenPrefixState, hprev_eq, ← hs_prev_def] using hstart
        · exact Or.inr hstart
      have hmem := mem_cloudStep_of_direct (b := W[m' + 1]) (j := m' + 1) hih hρ_prev_live
        (hρ_next_eq ▸ hρ_next_live)
      rwa [directOrigin_eq_self hkeep, ← hω_eq, ← hρ_next_eq] at hmem
    · -- Case 2: previous token ended at t + m' + 1, so byte at t + m' + 1 begins a new token.
      have hs_curr : coveringTokenStart ts (t + (m' + 1)) = t + (m' + 1) := by
        have h := hnext_prev (by omega)
        simpa [hend] using h
      have hρ_prev_acc : tokenPrefixState M x ts t (m' + 1) ∈ M.accept := by
        simp only [tokenPrefixState, hprev_eq]
        rw [← hs_prev_def, hend]
        exact hacc_prev
      obtain ⟨e_curr, _, hlt_e_curr, _, hacc_curr, _, _⟩ :=
        exists_covering_span hnn htok hcurr_lt
      have hρ_next_eq : tokenPrefixState M x ts t (m' + 1 + 1) = M.step M.start W[m' + 1] := by
        simp only [tokenPrefixState, hcurr_eq, hs_curr]
        have hstep_idx : t + (m' + 1 + 1) = (t + (m' + 1)) + 1 := by omega
        rw [hstep_idx, list_extract_self_succ hcurr_lt, DFA.eval_singleton, hx_curr]
      have hρ_next_live : IsLive M (M.step M.start W[m' + 1]) := by
        rw [← hρ_next_eq]
        simp only [tokenPrefixState, hcurr_eq]
        have hsplit := list_extract_append_extract (x := x)
          (by rw [hs_curr]; omega : coveringTokenStart ts (t + (m' + 1)) ≤ t + (m' + 1 + 1))
          (by omega : t + (m' + 1 + 1) ≤ e_curr)
        exact isLive_eval_prefix_of_accepts (hsplit.symm ▸ hacc_curr)
      have hω_next : tokenOriginAt ts t (m' + 1 + 1) = Origin.offset (m' + 1) := by
        simp only [tokenOriginAt, hcurr_eq, hs_curr]
        have hnotlt : ¬ t + (m' + 1) < t := by omega
        simp [hnotlt]
      have hmem := mem_cloudStep_of_seed (b := W[m' + 1]) (j := m' + 1) hih hρ_prev_live
        hρ_prev_acc hρ_next_live
      rwa [← hρ_next_eq, ← hω_next] at hmem

/-- **Theorem 1 (`thm:soundness`, Soundness)**: for a non-nullable DFA `M`, if
$C_k \neq \varnothing$ and every pair in $C_k$ carries the same in-window origin `Origin.offset o`,
then `(W, o)` is a certified split window. -/
theorem soundness {M : DFA α σ} (hnn : IsNonNullable M) {W : List α} {o : ℕ}
    (hne : (runCloud M W).Nonempty) (huniv : ∀ p ∈ runCloud M W, p.2 = Origin.offset o) :
    IsCertifiedSplitWindow M W o := by
  obtain ⟨⟨q, ω⟩, hp⟩ := hne
  have hω : ω = Origin.offset o := huniv _ hp
  subst hω
  have ho_lt : o < W.length := origin_lt_length_of_mem_runCloud hp
  have hW_ne : W ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [isCertifiedSplitWindow_iff]
  refine ⟨hW_ne, ho_lt, ?_⟩
  intro x ts t htok hocc
  have hrep := representation hnn htok hocc W.length (by omega) (le_refl _)
  rw [List.take_length] at hrep
  have horg : tokenOriginAt ts t W.length = Origin.offset o := huniv _ hrep
  simp only [tokenOriginAt] at horg
  by_cases hlt : coveringTokenStart ts (t + W.length - 1) < t
  · simp [hlt] at horg
  · simp only [hlt, ↓reduceIte, Origin.offset.injEq] at horg
    omega

/-- Direct soundness corollary from `ModelCertifies`. -/
theorem soundness_of_modelCertifies {M : DFA α σ} (hnn : IsNonNullable M)
    {W : List α} {o : ℕ} (hcert : ModelCertifies M W o) :
    IsCertifiedSplitWindow M W o := by
  rw [modelCertifies_iff] at hcert
  exact soundness hnn hcert.2.2.1 hcert.2.2.2

end Papers.arxiv_2608_09761

end
