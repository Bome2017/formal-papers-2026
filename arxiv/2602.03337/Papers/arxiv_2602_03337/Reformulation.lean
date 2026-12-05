module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03337.AntemerPostmerDecomp
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Card

/-!
# Forbidden Configurations and Tight Truncation Reformulation of $\pi_k^\gamma(w)$

This module formalizes the second half of Section 2.3 of Florian Ingels, Antoine Limasset, Camille
Marchet, and Mikaël Salson, *Vigemers: on the number of $k$-mers sharing the same XOR-based
minimizer* (`arXiv:2602.03337v1`):

1. **Forbidden configurations (`vigemer.tex` lines 89–91)**: vanishing of $A_i(\alpha)$
   ($\alpha \ge i$) and $P_i(\beta)$ ($\beta \ge m + j - 1$) whenever $\mathbf{R}_{i,j}^< = 1$
   ($2 \le j \le i \le m$).
2. **Tight truncation bounds $i_{\max}, \beta_{\max}$ (`\eqref{eq:i_beta_max}`) and Proposition
   `\label{prop:reformulation}`**:
   $$\pi_k^\gamma(w) = \sum_{\beta=0}^{\beta_{\max}} A(k - m - \beta) \cdot P_m(\beta + m)$$
   with $A(\alpha) = \sum_{i=0}^{i_{\max}} A_i(\alpha)$.

## Main declarations

- `Papers.arxiv_2602_03337.antemerCountPrefix_eq_zero_of_autocorrLt`,
  `Papers.arxiv_2602_03337.postmerCountPrefix_eq_zero_of_autocorrLt`: forbidden configurations
  lemma.
- `Papers.arxiv_2602_03337.iMax`, `Papers.arxiv_2602_03337.betaMax`,
  `Papers.arxiv_2602_03337.antemerCount_eq_sum_iMax`,
  `Papers.arxiv_2602_03337.piCount_eq_sum_betaMax`: tight upper bounds and Proposition
  `\label{prop:reformulation}`.

## Source correspondence

- `vigemer.tex` (Section 2.3, lines 87–108):
  - Forbidden configurations lemma (lines 89–91):
    `antemerCountPrefix_eq_zero_of_autocorrLt`, `postmerCountPrefix_eq_zero_of_autocorrLt`.
  - Equations `\eqref{eq:i_beta_max}` and Proposition `\label{prop:reformulation}`:
    `iMax`, `betaMax`, `antemerCount_eq_sum_iMax`, `piCount_eq_sum_betaMax`.
-/

@[expose] public section

namespace Papers.arxiv_2602_03337

open scoped BigOperators

/-! ### 1. Forbidden Configurations Lemma -/

section ForbiddenConfigurations

variable {α : Type*} {m : ℕ} [Add α] [LinearOrder α]

private theorem factorAt_xor_lt_of_take_eq_of_autocorrLt
    (w γ : List.Vector α m) {i j : ℕ} (hj : 2 ≤ j) (hij : j ≤ i) (him : i ≤ m)
    (hlt : autocorrLt w γ i j = 1) (x : List α)
    (htake : x.take i = w.toList.take i) :
    wordXor (factorAt x (j - 1) m) γ.toList < wordXor w.toList γ.toList := by
  rw [autocorrLt_eq_one_iff] at hlt
  apply list_lt_of_take_lt (n := i + 1 - j)
  rw [wordXor_take, wordXor_take]
  have hsub : (factorAt x (j - 1) m).take (i + 1 - j) =
      (w.toList.drop (j - 1)).take (i + 1 - j) := by
    rw [take_factorAt x (j - 1) m (i + 1 - j) (by omega), factorAt_def]
    have hdrop1 : (x.drop (j - 1)).take (i + 1 - j) =
        ((x.take i).drop (j - 1)).take (i + 1 - j) := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have hdrop2 : (w.toList.drop (j - 1)).take (i + 1 - j) =
        ((w.toList.take i).drop (j - 1)).take (i + 1 - j) := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hdrop1, htake, ← hdrop2]
  rw [hsub]
  exact hlt

/-- Forbidden configurations lemma, part (i): if there exist `2 ≤ j ≤ i ≤ m` such that
$\mathbf{R}_{i,j}^< = 1$, then $A_i(\alpha) = 0$ for all `αlen ≥ i`. -/
theorem antemerCountPrefix_eq_zero_of_autocorrLt [Fintype α]
    (w γ : List.Vector α m) {i j : ℕ} (hj : 2 ≤ j) (hij : j ≤ i) (him : i ≤ m)
    (hlt : autocorrLt w γ i j = 1) {αlen : ℕ} (hiα : i ≤ αlen) :
    antemerCountPrefix w γ i αlen = 0 := by
  rw [antemerCountPrefix_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ ⟨hant, hlcp⟩
  have hylen : y.toList.length = αlen := y.2
  have htake : (y.toList ++ w.toList).take i = w.toList.take i := by
    rw [List.take_append_of_le_length (by omega)]
    have ht := take_lcp_eq y.toList w.toList
    rwa [hlcp] at ht
  have hlt_fac := factorAt_xor_lt_of_take_eq_of_autocorrLt w γ hj hij him hlt
    (y.toList ++ w.toList) htake
  have hlt_ant := hant (j - 1) (by omega)
  exact lt_asymm hlt_fac hlt_ant

/-- Forbidden configurations lemma, part (ii): if there exist `2 ≤ j ≤ i ≤ m` such that
$\mathbf{R}_{i,j}^< = 1$, then $P_i(\beta) = 0$ for all `β ≥ m + j - 1`. -/
theorem postmerCountPrefix_eq_zero_of_autocorrLt [Fintype α]
    (w γ : List.Vector α m) {i j : ℕ} (hj : 2 ≤ j) (hij : j ≤ i) (him : i ≤ m)
    (hlt : autocorrLt w γ i j = 1) {β : ℕ} (hβ : m + j - 1 ≤ β) :
    postmerCountPrefix w γ i β = 0 := by
  rw [postmerCountPrefix_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ ⟨hpost, hlcp⟩
  have hzlen : z.toList.length = β := z.2
  have htake : z.toList.take i = w.toList.take i := by
    have ht := take_lcp_eq z.toList w.toList
    rwa [hlcp] at ht
  have hlt_fac := factorAt_xor_lt_of_take_eq_of_autocorrLt w γ hj hij him hlt z.toList htake
  have hle_post := hpost (j - 1) (by omega)
  exact not_le_of_gt hlt_fac hle_post

end ForbiddenConfigurations

/-! ### 2. Tight Truncation Bounds $i_{\max}, \beta_{\max}$ and Proposition `prop:reformulation` -/

section TightReformulation

variable {α : Type*} {m : ℕ} [Add α] [LinearOrder α]

/-- Maximum index $i_{\max} = \min(\{m\} \cup \{2 \le i \le m - 1 : \exists 2 \le j \le i :
\mathbf{R}_{i,j}^< = 1\}) - 1$ for which $A_i(\alpha)$ can be nonzero. -/
def iMax (w γ : List.Vector α m) : ℕ :=
  (insert m ((Finset.range m).filter fun i ↦
    2 ≤ i ∧ ((Finset.Icc 2 i).filter fun j ↦ autocorrLt w γ i j = 1).Nonempty)).min'
    (Finset.insert_nonempty _ _) - 1

/-- Definitional unfolding of `iMax`. -/
theorem iMax_def (w γ : List.Vector α m) :
    iMax w γ =
      (insert m ((Finset.range m).filter fun i ↦
        2 ≤ i ∧ ((Finset.Icc 2 i).filter fun j ↦ autocorrLt w γ i j = 1).Nonempty)).min'
        (Finset.insert_nonempty _ _) - 1 :=
  rfl

/-- Maximum postmer extension $\beta_{\max} = \min(\{k - m + 2\} \cup \{2 \le j \le m :
\mathbf{R}_{m,j}^< = 1\}) - 2$ for which $P_m(\beta + m)$ can be nonzero. -/
def betaMax (w γ : List.Vector α m) (k : ℕ) : ℕ :=
  (insert (k - m + 2) ((Finset.Icc 2 m).filter fun j ↦ autocorrLt w γ m j = 1)).min'
    (Finset.insert_nonempty _ _) - 2

/-- Definitional unfolding of `betaMax`. -/
theorem betaMax_def (w γ : List.Vector α m) (k : ℕ) :
    betaMax w γ k =
      (insert (k - m + 2) ((Finset.Icc 2 m).filter fun j ↦ autocorrLt w γ m j = 1)).min'
        (Finset.insert_nonempty _ _) - 2 :=
  rfl

private theorem one_le_mem_iMaxSet (w γ : List.Vector α m) (hm : 1 ≤ m)
    (S : Finset ℕ) (hS : S = insert m ((Finset.range m).filter fun i ↦
      2 ≤ i ∧ ((Finset.Icc 2 i).filter fun j ↦ autocorrLt w γ i j = 1).Nonempty))
    {x : ℕ} (hx : x ∈ S) : 1 ≤ x := by
  subst hS
  rw [Finset.mem_insert, Finset.mem_filter] at hx
  rcases hx with rfl | ⟨_, hi2, _⟩
  · exact hm
  · omega

/-- When `1 ≤ m`, `iMax w γ + 1` equals the minimum of
`{m} ∪ {2 ≤ i < m : ∃ 2 ≤ j ≤ i, R_{i,j}^< = 1}`. -/
theorem iMax_add_one_eq_min' (w γ : List.Vector α m) (hm : 1 ≤ m) :
    iMax w γ + 1 =
      (insert m ((Finset.range m).filter fun i ↦
        2 ≤ i ∧ ((Finset.Icc 2 i).filter fun j ↦ autocorrLt w γ i j = 1).Nonempty)).min'
        (Finset.insert_nonempty _ _) := by
  have h1 := one_le_mem_iMaxSet w γ hm _ rfl (Finset.min'_mem _ (Finset.insert_nonempty m _))
  rw [iMax_def]
  omega

/-- When `1 ≤ m`, `iMax w γ < m` (equivalently `iMax w γ ≤ m - 1`). -/
theorem iMax_lt_of_pos (w γ : List.Vector α m) (hm : 1 ≤ m) : iMax w γ < m := by
  have hmin := Finset.min'_le
    (insert m ((Finset.range m).filter fun i ↦
      2 ≤ i ∧ ((Finset.Icc 2 i).filter fun j ↦ autocorrLt w γ i j = 1).Nonempty))
    m (Finset.mem_insert_self m _)
  have h1 := one_le_mem_iMaxSet w γ hm _ rfl (Finset.min'_mem _ (Finset.insert_nonempty m _))
  rw [iMax_def]
  omega

private theorem two_le_mem_betaMaxSet (w γ : List.Vector α m) (k : ℕ)
    (S : Finset ℕ) (hS : S = insert (k - m + 2)
      ((Finset.Icc 2 m).filter fun j ↦ autocorrLt w γ m j = 1))
    {x : ℕ} (hx : x ∈ S) : 2 ≤ x := by
  subst hS
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hx
  rcases hx with rfl | ⟨⟨hj2, _⟩, _⟩
  · omega
  · exact hj2

/-- `betaMax w γ k + 2` equals the minimum of `{k - m + 2} ∪ {2 ≤ j ≤ m : R_{m,j}^< = 1}`. -/
theorem betaMax_add_two_eq_min' (w γ : List.Vector α m) (k : ℕ) :
    betaMax w γ k + 2 =
      (insert (k - m + 2) ((Finset.Icc 2 m).filter fun j ↦ autocorrLt w γ m j = 1)).min'
        (Finset.insert_nonempty _ _) := by
  have h2 := two_le_mem_betaMaxSet w γ k _ rfl
    (Finset.min'_mem _ (Finset.insert_nonempty (k - m + 2) _))
  rw [betaMax_def]
  omega

/-- Always `betaMax w γ k ≤ k - m`. -/
theorem betaMax_le_sub (w γ : List.Vector α m) (k : ℕ) : betaMax w γ k ≤ k - m := by
  have hmin := Finset.min'_le
    (insert (k - m + 2) ((Finset.Icc 2 m).filter fun j ↦ autocorrLt w γ m j = 1))
    (k - m + 2) (Finset.mem_insert_self (k - m + 2) _)
  rw [betaMax_def]
  omega

/-- For any `2 ≤ j ≤ i ≤ iMax w γ` (with `1 ≤ m`), we never have $\mathbf{R}_{i,j}^< = 1$. -/
theorem autocorrLt_eq_zero_of_le_iMax (w γ : List.Vector α m) (hm : 1 ≤ m)
    {i j : ℕ} (hj : 2 ≤ j) (hij : j ≤ i) (hi : i ≤ iMax w γ) :
    autocorrLt w γ i j ≠ 1 := by
  intro hlt
  have him : i < m := lt_of_le_of_lt hi (iMax_lt_of_pos w γ hm)
  have hmem : i ∈ insert m ((Finset.range m).filter fun i ↦
      2 ≤ i ∧ ((Finset.Icc 2 i).filter fun j ↦ autocorrLt w γ i j = 1).Nonempty) := by
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    exact Or.inr ⟨him, by omega, ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, hij⟩, hlt⟩⟩⟩
  have hle := Finset.min'_le _ i hmem
  have h1 := iMax_add_one_eq_min' w γ hm
  omega

/-- Whenever `β ≤ m + betaMax w γ k` and `2 ≤ j ≤ i ≤ m` satisfies $\mathbf{R}_{i,j}^< = 1$,
we have `β < m - 1 + j` (so no `m`-mer at offset `j - 1` exists in a postmer of length `β`). -/
theorem lt_add_sub_one_of_le_add_betaMax (w γ : List.Vector α m) (k : ℕ)
    {β i j : ℕ} (hβ : β ≤ m + betaMax w γ k) (hj : 2 ≤ j) (hij : j ≤ i) (him : i ≤ m)
    (hlt : autocorrLt w γ i j = 1) :
    β < m - 1 + j := by
  have hmj : autocorrLt w γ m j = 1 := autocorrLt_m_of_le w γ hij him hlt
  have hmem : j ∈ insert (k - m + 2) ((Finset.Icc 2 m).filter fun j ↦ autocorrLt w γ m j = 1) := by
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    exact Or.inr ⟨⟨hj, le_trans hij him⟩, hmj⟩
  have hle := Finset.min'_le _ j hmem
  have h2 := betaMax_add_two_eq_min' w γ k
  omega

/-- For `1 ≤ m` and any `i > iMax w γ`, $A_i(\alpha) = 0$ for all `αlen : ℕ`. -/
theorem antemerCountPrefix_eq_zero_of_iMax_lt [Fintype α]
    (w γ : List.Vector α m) (hm : 1 ≤ m) {i : ℕ} (hi : iMax w γ < i) (αlen : ℕ) :
    antemerCountPrefix w γ i αlen = 0 := by
  by_cases hiα : αlen < i
  · exact antemerCountPrefix_eq_zero_of_lt w γ hiα
  · rw [not_lt] at hiα
    rcases lt_trichotomy i m with him | rfl | hmi
    · let S := insert m ((Finset.range m).filter fun i ↦
        2 ≤ i ∧ ((Finset.Icc 2 i).filter fun j ↦ autocorrLt w γ i j = 1).Nonempty)
      have hmin_lt : S.min' (Finset.insert_nonempty _ _) < m := by
        dsimp only [S]
        rw [← iMax_add_one_eq_min' w γ hm]
        omega
      have hmem := Finset.min'_mem S (Finset.insert_nonempty _ _)
      set i₀ := S.min' (Finset.insert_nonempty _ _)
      have hi₀_le : i₀ ≤ i := by
        have h1 := iMax_add_one_eq_min' w γ hm
        dsimp only [i₀, S] at *
        omega
      simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hmem
      rcases hmem with hi₀m | ⟨hi₀m, _, ⟨j, hj_mem⟩⟩
      · exact (ne_of_lt hmin_lt hi₀m).elim
      · rw [Finset.mem_filter, Finset.mem_Icc] at hj_mem
        rw [antemerCountPrefix_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ ⟨hant, hlcp⟩
        have hylen : y.toList.length = αlen := y.2
        have htake : (y.toList ++ w.toList).take i₀ = w.toList.take i₀ := by
          rw [List.take_append_of_le_length (by omega)]
          exact take_eq_of_le_lcp y.toList w.toList i₀ (by omega)
        have hlt_fac := factorAt_xor_lt_of_take_eq_of_autocorrLt w γ hj_mem.1.1 hj_mem.1.2
          (le_of_lt hi₀m) hj_mem.2 (y.toList ++ w.toList) htake
        have hlt_ant := hant (j - 1) (by omega)
        exact lt_asymm hlt_fac hlt_ant
    · exact antemerCountPrefix_m_eq_zero w γ hm αlen
    · rw [antemerCountPrefix_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ ⟨_, hlcp⟩
      have hr := lcp_le_right y.toList w.toList
      rw [hlcp, vec_len w] at hr
      omega

/-- For any `β` with `betaMax w γ k < β ≤ k - m`, $P_m(\beta + m) = 0$. -/
theorem postmerCountPrefix_m_eq_zero_of_betaMax_lt [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) {β : ℕ}
    (h1 : betaMax w γ k < β) (h2 : β ≤ k - m) :
    postmerCountPrefix w γ m (β + m) = 0 := by
  let S := insert (k - m + 2) ((Finset.Icc 2 m).filter fun j ↦ autocorrLt w γ m j = 1)
  have hmin_lt : S.min' (Finset.insert_nonempty _ _) < k - m + 2 := by
    dsimp only [S]
    rw [← betaMax_add_two_eq_min' w γ k]
    omega
  have hmem := Finset.min'_mem S (Finset.insert_nonempty _ _)
  set j₀ := S.min' (Finset.insert_nonempty _ _)
  have hj₀_le : j₀ ≤ β + 1 := by
    have hadd := betaMax_add_two_eq_min' w γ k
    dsimp only [j₀, S] at *
    omega
  simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hmem
  rcases hmem with hj₀_eq | ⟨⟨hj₀_2, hj₀_m⟩, hlt⟩
  · exact (ne_of_lt hmin_lt hj₀_eq).elim
  · exact postmerCountPrefix_eq_zero_of_autocorrLt w γ hj₀_2 hj₀_m le_rfl hlt (by omega)

/-- Truncated sum for antemers (for `1 ≤ m`):
$A(\alpha) = \sum_{i=0}^{i_{\max}} A_i(\alpha)$. -/
theorem antemerCount_eq_sum_iMax [Fintype α]
    (w γ : List.Vector α m) (hm : 1 ≤ m) (αlen : ℕ) :
    antemerCount w γ αlen =
      ∑ i ∈ Finset.range (iMax w γ + 1), antemerCountPrefix w γ i αlen := by
  rw [antemerCount_eq_sum w γ hm αlen]
  have himax : iMax w γ + 1 ≤ m := iMax_lt_of_pos w γ hm
  symm
  apply Finset.sum_subset (Finset.range_mono himax)
  intro i _ hnot
  rw [Finset.mem_range, not_lt] at hnot
  exact antemerCountPrefix_eq_zero_of_iMax_lt w γ hm hnot αlen

/-- Truncated reformulation of `piCount k γ w` up to `betaMax w γ k`: for `m ≤ k`,
$\pi_k^\gamma(w) = \sum_{\beta=0}^{\beta_{\max}} A(k - m - \beta) \cdot P_m(\beta + m)$. -/
theorem piCount_eq_sum_betaMax [Fintype α]
    (k : ℕ) (hmk : m ≤ k) (γ w : List.Vector α m) :
    piCount k γ w =
      ∑ β ∈ Finset.range (betaMax w γ k + 1),
        antemerCount w γ (k - m - β) * postmerCountPrefix w γ m (β + m) := by
  rw [piCount_eq_sum_antemer_postmer k hmk γ w]
  have hbmax : betaMax w γ k + 1 ≤ k - m + 1 := Nat.succ_le_succ (betaMax_le_sub w γ k)
  symm
  apply Finset.sum_subset (Finset.range_mono hbmax)
  intro β hβ hnot
  rw [Finset.mem_range, Nat.lt_succ_iff] at hβ
  rw [Finset.mem_range, not_lt] at hnot
  rw [postmerCountPrefix_m_eq_zero_of_betaMax_lt w γ k hnot hβ, mul_zero]

end TightReformulation

end Papers.arxiv_2602_03337
