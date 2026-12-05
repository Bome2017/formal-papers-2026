module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Pan, Mark Skandera, Jiayuan Wang,
   "From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
   Bruhat-Increasing Bijections", arXiv:2610.04809, https://arxiv.org/abs/2610.04809. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TotalPositivity.BruhatPairing
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Papers.arxiv_2610_04809.BalancedRank

import Mathlib.Tactic.FinCases

/-!
# Quadrant Rank Comparisons, Balanced Bruhat Dominance, and TNN Permanental Inequalities

This module completes the quadrant rank comparison for $A_k(\sigma, \tau)$ and
$B_k(F_k(\sigma, \tau))$, proves the Bruhat dominance inequalities $w \le f_n(w)$ and
$w \le \tilde{f}_n(w)$ for all $n \in \mathbb{N}$, establishes the complementary principal-submatrix
permanent product decomposition, and deduces the balanced totally nonnegative permanental
inequality for $h \in \{\lfloor n / 2 \rfloor, \lceil n / 2 \rceil\}$ from Section 8 of S. Pan,
M. Skandera, and J. Wang, *From Unit Interval Orders to Totally Nonnegative Matrices: Permanental
Inequalities and Bruhat-Increasing Bijections* (`arXiv:2610.04809`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2610_04809.rankFn_paramB_le_paramA_nw`,
  `Papers.arxiv_2610_04809.rankFn_paramB_le_paramA_mixed`,
  `Papers.arxiv_2610_04809.rankFn_add_eq_mapRU`,
  `Papers.arxiv_2610_04809.rankFn_paramB_le_paramA_se`,
  `Papers.arxiv_2610_04809.rankFn_paramB_le_paramA`: quadrant and global rank comparisons
  $r_{B_k(\alpha, \beta)}(a, b) \le r_{A_k(\sigma, \tau)}(a, b)$ when $F_k(\sigma, \tau) =
  (\alpha, \beta)$.
* `Papers.arxiv_2610_04809.bruhatLE_fMap_even`, `Papers.arxiv_2610_04809.bruhatLE_fMap_odd`,
  `Papers.arxiv_2610_04809.bruhatLE_fMap`, `Papers.arxiv_2610_04809.bruhatLE_fTildeMap`:
  strong Bruhat dominance $w \le f_n(w)$ for all $w \in \mathfrak{A}_n$ and
  $w \le \tilde{f}_n(w)$ for all $w \in \tilde{\mathfrak{A}}_n$.
* `Papers.arxiv_2610_04809.prefixFinset`, `Papers.arxiv_2610_04809.evenOneBasedFinset`,
  `Papers.arxiv_2610_04809.permanent_submatrix_mul_compl`: general complementary
  principal-submatrix permanent product formula.
* `Papers.arxiv_2610_04809.permanent_even_odd_le_balanced_floor`,
  `Papers.arxiv_2610_04809.permanent_even_odd_le_balanced_ceil`,
  `Papers.arxiv_2610_04809.permanent_even_odd_le_balanced`: balanced totally nonnegative
  permanental inequalities, together with
  `Papers.arxiv_2610_04809.example_balanced_permanent_four`.
-/

public section

namespace Papers.arxiv_2610_04809

/-! ### Section 1: Quadrant Rank Comparisons and the `RU` Rank Identity -/

/-- Northwest-quadrant rank comparison: for $a, b \le k$,
$r_{B_k(\alpha, \beta)}(a, b) \le r_{A_k(\sigma, \tau)}(a, b)$ where
$(\alpha, \beta) = F_k(\sigma, \tau)$. -/
theorem rankFn_paramB_le_paramA_nw {k : ℕ} (σ τ : Equiv.Perm (Fin k)) {a b : ℕ}
    (ha : a ≤ k) (hb : b ≤ k) :
    rankFn (paramB k (paramF k σ τ).1 (paramF k σ τ).2) a b ≤ rankFn (paramA k σ τ) a b := by
  rw [rankFn_paramA_nw σ τ ha hb, rankFn_paramB]
  have h := rankFn_paramF_ge σ τ (a := a) (b := b) (p := (a + 1) / 2) ha hb (by omega)
  rw [show a - (a + 1) / 2 = a / 2 by omega] at h
  exact h

/-- Named-output form of `rankFn_paramB_le_paramA_nw` when $F_k(\sigma, \tau) = (\alpha, \beta)$. -/
theorem rankFn_paramB_le_paramA_nw_of_eq {k : ℕ} {σ τ α β : Equiv.Perm (Fin k)}
    (hF : paramF k σ τ = (α, β)) {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) :
    rankFn (paramB k α β) a b ≤ rankFn (paramA k σ τ) a b := by
  have h := rankFn_paramB_le_paramA_nw σ τ ha hb
  rw [hF] at h
  exact h

/-- Mixed-quadrant rank comparison: whenever $a \le k \le b$ or $b \le k \le a$,
$r_{B_k(\alpha, \beta)}(a, b) \le r_{A_k(\sigma, \tau)}(a, b)$ for all
$\sigma, \tau, \alpha, \beta \in \mathfrak{S}_k$. -/
theorem rankFn_paramB_le_paramA_mixed {k : ℕ} (σ τ α β : Equiv.Perm (Fin k)) {a b : ℕ}
    (hmix : (a ≤ k ∧ k ≤ b) ∨ (b ≤ k ∧ k ≤ a)) :
    rankFn (paramB k α β) a b ≤ rankFn (paramA k σ τ) a b := by
  rcases hmix with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · rw [rankFn_paramA_ne σ τ ha hb]
    exact rankFn_le_left _ a b
  · rw [rankFn_paramA_sw σ τ ha hb]
    exact rankFn_le_right _ a b

/-- Named-output form of `rankFn_paramB_le_paramA_mixed` when
$F_k(\sigma, \tau) = (\alpha, \beta)$. -/
theorem rankFn_paramB_le_paramA_mixed_of_eq {k : ℕ} {σ τ α β : Equiv.Perm (Fin k)}
    (_ : paramF k σ τ = (α, β)) {a b : ℕ} (hmix : (a ≤ k ∧ k ≤ b) ∨ (b ≤ k ∧ k ≤ a)) :
    rankFn (paramB k α β) a b ≤ rankFn (paramA k σ τ) a b :=
  rankFn_paramB_le_paramA_mixed σ τ α β hmix

private theorem card_filter_val_ge {n b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ b ≤ j.val).card = n - b := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun j : Fin n ↦ j.val < b)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h
  rw [Fin.card_filter_val_lt, Nat.min_eq_right hb] at h
  omega

/-- General $RU$ rank identity in $\mathbb{N}$: for any $w \in \mathfrak{S}_n$ and $a, b \le n$,
$r_w(a, b) + n = a + b + r_{w^{RU}}(n - a, n - b)$. -/
theorem rankFn_add_eq_mapRU {n : ℕ} (w : Equiv.Perm (Fin n)) {a b : ℕ}
    (ha : a ≤ n) (hb : b ≤ n) :
    rankFn w a b + n = a + b + rankFn (mapRU w) (n - a) (n - b) := by
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < a ∧ b ≤ (w i).val
  let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ b ≤ (w i).val
  have h₁ : rankFn w a b + S₁.card = a := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i : Fin n ↦ i.val < a) (p := fun i : Fin n ↦ (w i).val < b)
    rw [Fin.card_filter_val_lt, Nat.min_eq_right ha] at hsplit
    have hleft : ((Finset.univ.filter fun i : Fin n ↦ i.val < a).filter
        fun i : Fin n ↦ (w i).val < b).card = rankFn w a b := by
      rw [rankFn_def, Finset.filter_filter]
    have hright : ((Finset.univ.filter fun i : Fin n ↦ i.val < a).filter
        fun i : Fin n ↦ ¬ (w i).val < b).card = S₁.card := by
      rw [Finset.filter_filter]
      refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    omega
  have h₂ : S₁.card + S₂.card = n - b := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i : Fin n ↦ b ≤ (w i).val) (p := fun i : Fin n ↦ i.val < a)
    have htot : (Finset.univ.filter fun i : Fin n ↦ b ≤ (w i).val).card = n - b := by
      rw [← card_filter_val_ge hb]
      refine Finset.card_bij (fun i _ ↦ w i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ w.injective h)
        (fun j hj ↦ ⟨w.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, w.apply_symm_apply j⟩)
      simpa using (Finset.mem_filter.mp hj).2
    have hleft : ((Finset.univ.filter fun i : Fin n ↦ b ≤ (w i).val).filter
        fun i : Fin n ↦ i.val < a).card = S₁.card := by
      rw [Finset.filter_filter]
      refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hright : ((Finset.univ.filter fun i : Fin n ↦ b ≤ (w i).val).filter
        fun i : Fin n ↦ ¬ i.val < a).card = S₂.card := by
      rw [Finset.filter_filter]
      refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      tauto
    omega
  have h₃ : S₂.card = rankFn (mapRU w) (n - a) (n - b) := by
    rw [rankFn_def]
    refine Finset.card_bij (fun i _ ↦ Fin.rev i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun j hj ↦ ?_)
    · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hilt := i.isLt
      have hwlt := (w i).isLt
      simp only [mapRU_apply, Fin.rev_rev, Fin.val_rev]
      omega
    · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
      have hjlt := j.isLt
      have hmaplt := (mapRU w j).isLt
      simp only [mapRU_apply, Fin.val_rev] at hj hmaplt ⊢
      omega
  omega

/-- Integer form of the $RU$ rank identity:
$r_w(a, b) = a + b - n + r_{w^{RU}}(n - a, n - b)$ for all $a, b \le n$. -/
theorem rankFn_eq_mapRU_int {n : ℕ} (w : Equiv.Perm (Fin n)) {a b : ℕ}
    (ha : a ≤ n) (hb : b ≤ n) :
    (rankFn w a b : ℤ) = (a : ℤ) + b - n + rankFn (mapRU w) (n - a) (n - b) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (rankFn_add_eq_mapRU w ha hb)
  push_cast at h
  omega

/-- Even-size specialization of the $RU$ rank identity when $2k \le a + b$:
$r_w(a, b) = a + b - 2k + r_{w^{RU}}(2k - a, 2k - b)$. -/
theorem rankFn_two_mul_eq_mapRU {k : ℕ} (w : Equiv.Perm (Fin (2 * k))) {a b : ℕ}
    (ha : a ≤ 2 * k) (hb : b ≤ 2 * k) (hab : 2 * k ≤ a + b) :
    rankFn w a b = a + b - 2 * k + rankFn (mapRU w) (2 * k - a) (2 * k - b) := by
  have h := rankFn_add_eq_mapRU w ha hb
  omega

/-- Southeast-quadrant rank comparison: for $k \le a, b \le 2k$,
$r_{B_k(\alpha, \beta)}(a, b) \le r_{A_k(\sigma, \tau)}(a, b)$ where
$(\alpha, \beta) = F_k(\sigma, \tau)$. -/
theorem rankFn_paramB_le_paramA_se {k : ℕ} (σ τ : Equiv.Perm (Fin k)) {a b : ℕ}
    (ha₁ : k ≤ a) (ha₂ : a ≤ 2 * k) (hb₁ : k ≤ b) (hb₂ : b ≤ 2 * k) :
    rankFn (paramB k (paramF k σ τ).1 (paramF k σ τ).2) a b ≤ rankFn (paramA k σ τ) a b := by
  have hA := rankFn_add_eq_mapRU (paramA k σ τ) ha₂ hb₂
  have hB := rankFn_add_eq_mapRU (paramB k (paramF k σ τ).1 (paramF k σ τ).2) ha₂ hb₂
  rw [mapRU_paramA] at hA
  rw [mapRU_paramB] at hB
  have hnw := rankFn_paramB_le_paramA_nw (mapRU τ) (mapRU σ)
    (a := 2 * k - a) (b := 2 * k - b) (by omega) (by omega)
  rw [paramF_mapRU] at hnw
  dsimp only at hnw
  omega

/-- Named-output form of `rankFn_paramB_le_paramA_se` when $F_k(\sigma, \tau) = (\alpha, \beta)$. -/
theorem rankFn_paramB_le_paramA_se_of_eq {k : ℕ} {σ τ α β : Equiv.Perm (Fin k)}
    (hF : paramF k σ τ = (α, β)) {a b : ℕ}
    (ha₁ : k ≤ a) (ha₂ : a ≤ 2 * k) (hb₁ : k ≤ b) (hb₂ : b ≤ 2 * k) :
    rankFn (paramB k α β) a b ≤ rankFn (paramA k σ τ) a b := by
  have h := rankFn_paramB_le_paramA_se σ τ ha₁ ha₂ hb₁ hb₂
  rw [hF] at h
  exact h

/-- Global $[2k] \times [2k]$ rank comparison: for all $a, b \le 2k$,
$r_{B_k(\alpha, \beta)}(a, b) \le r_{A_k(\sigma, \tau)}(a, b)$ where
$(\alpha, \beta) = F_k(\sigma, \tau)$. -/
theorem rankFn_paramB_le_paramA {k : ℕ} (σ τ : Equiv.Perm (Fin k)) {a b : ℕ}
    (ha : a ≤ 2 * k) (hb : b ≤ 2 * k) :
    rankFn (paramB k (paramF k σ τ).1 (paramF k σ τ).2) a b ≤ rankFn (paramA k σ τ) a b := by
  rcases le_or_gt a k with ha' | ha' <;> rcases le_or_gt b k with hb' | hb'
  · exact rankFn_paramB_le_paramA_nw σ τ ha' hb'
  · exact rankFn_paramB_le_paramA_mixed σ τ _ _ (Or.inl ⟨ha', hb'.le⟩)
  · exact rankFn_paramB_le_paramA_mixed σ τ _ _ (Or.inr ⟨hb', ha'.le⟩)
  · exact rankFn_paramB_le_paramA_se σ τ ha'.le ha hb'.le hb

/-- Named-output form of `rankFn_paramB_le_paramA` when $F_k(\sigma, \tau) = (\alpha, \beta)$. -/
theorem rankFn_paramB_le_paramA_of_eq {k : ℕ} {σ τ α β : Equiv.Perm (Fin k)}
    (hF : paramF k σ τ = (α, β)) {a b : ℕ} (ha : a ≤ 2 * k) (hb : b ≤ 2 * k) :
    rankFn (paramB k α β) a b ≤ rankFn (paramA k σ τ) a b := by
  have h := rankFn_paramB_le_paramA σ τ ha hb
  rw [hF] at h
  exact h

/-! ### Section 2: Strong Bruhat Dominance `w ≤ f_n(w)` and `w ≤ \tilde{f}_n(w)` -/

/-- Even-size Bruhat dominance: $w \le f_{2k}(w)$ in strong Bruhat order for every
$w \in \mathfrak{A}_{2k}$. -/
theorem bruhatLE_fMap_even {k : ℕ} {w : Equiv.Perm (Fin (2 * k))} (hw : w ∈ setAn (2 * k)) :
    (TauCeti.permCoxeterSystem (2 * k)).BruhatLE w (fMap (2 * k) w) := by
  obtain ⟨⟨σ, τ⟩, hst⟩ := (paramAEquiv k).surjective ⟨w, hw⟩
  have hw_eq : paramA k σ τ = w := by
    rw [← paramAEquiv_apply_coe k (σ, τ)]
    exact congrArg Subtype.val hst
  subst hw_eq
  rw [← paramB_paramF, bruhatLE_iff_rankFn_ge]
  intro a b ha hb
  exact rankFn_paramB_le_paramA σ τ ha hb

/-- Odd-size Bruhat dominance: $w \le f_{2k+1}(w)$ in strong Bruhat order for every
$w \in \mathfrak{A}_{2k+1}$. -/
theorem bruhatLE_fMap_odd {k : ℕ} {w : Equiv.Perm (Fin (2 * k + 1))}
    (hw : w ∈ setAn (2 * k + 1)) :
    (TauCeti.permCoxeterSystem (2 * k + 1)).BruhatLE w (fMap (2 * k + 1) w) := by
  have hw' : mapRU w ∈ setTildeAn (2 * k + 1) := mapRU_mem_setTildeAn hw
  let q : Fin (2 * k + 2) := Fin.last (2 * k + 1)
  have hq : k + 1 ≤ q.val := by simp [q]; omega
  have hmem : ins q (mapRU w) ∈ setAn (2 * (k + 1)) :=
    mem_setAn_even_iff.mpr ⟨q, mapRU w, hq, hw', rfl⟩
  have heven :
      (TauCeti.permCoxeterSystem (2 * k + 2)).BruhatLE
        (ins q (mapRU w)) (fMap (2 * k + 2) (ins q (mapRU w))) :=
    bruhatLE_fMap_even (k := k + 1) hmem
  rw [fMap_even_ins hq hw'] at heven
  have hidx : (⟨2 * (q.val - (k + 1)) + 1, by have := q.isLt; omega⟩ : Fin (2 * k + 2)) = q := by
    ext; simp [q]; omega
  rw [hidx, inss_last, fTildeMap_def, mapRU_mapRU] at heven
  exact bruhatLE_mapRU_iff.mp
    ((ins_bruhatLE_ins_iff q (mapRU w) (mapRU (fMap (2 * k + 1) w))).mp heven)

/-- **Balanced Bruhat Dominance Theorem**: for every $n \in \mathbb{N}$ and every
$w \in \mathfrak{A}_n$, $w \le f_n(w)$ in strong Bruhat order. -/
theorem bruhatLE_fMap {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setAn n) :
    (TauCeti.permCoxeterSystem n).BruhatLE w (fMap n w) := by
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    exact bruhatLE_fMap_even hw
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    exact bruhatLE_fMap_odd hw

/-- Dual balanced Bruhat dominance: for every $n \in \mathbb{N}$ and every
$w \in \tilde{\mathfrak{A}}_n$, $w \le \tilde{f}_n(w)$ in strong Bruhat order. -/
theorem bruhatLE_fTildeMap {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ∈ setTildeAn n) :
    (TauCeti.permCoxeterSystem n).BruhatLE w (fTildeMap n w) :=
  bruhatLE_fTildeMap_of_forall_setAn (fun _ hv ↦ bruhatLE_fMap hv) hw

/-! ### Section 3: Complementary Principal Permanents and the Balanced TNN Inequality -/

/-- Initial prefix $\{0, \dots, \min(h, n) - 1\}$ in `Fin n` (corresponding to $[1, h]$ in
$1$-based indexing when $h \le n$). -/
def prefixFinset (n h : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val < h

@[simp, grind =]
theorem mem_prefixFinset {n h : ℕ} {i : Fin n} : i ∈ prefixFinset n h ↔ i.val < h := by
  simp [prefixFinset]

theorem prefixFinset_def (n h : ℕ) :
    prefixFinset n h = Finset.univ.filter fun i : Fin n ↦ i.val < h := by
  ext i; simp

/-- Subset of `Fin n` corresponding to $1$-based even indices $[1, n] \cap 2\mathbb{Z}$
(i.e., $0$-based odd indices `i.val % 2 = 1`). -/
def evenOneBasedFinset (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val % 2 = 1

@[simp, grind =]
theorem mem_evenOneBasedFinset {n : ℕ} {i : Fin n} :
    i ∈ evenOneBasedFinset n ↔ i.val % 2 = 1 := by
  simp [evenOneBasedFinset]

theorem evenOneBasedFinset_def (n : ℕ) :
    evenOneBasedFinset n = Finset.univ.filter fun i : Fin n ↦ i.val % 2 = 1 := by
  ext i; simp

@[simp]
theorem compl_evenOneBasedFinset (n : ℕ) :
    (evenOneBasedFinset n)ᶜ = Finset.univ.filter fun i : Fin n ↦ i.val % 2 = 0 := by
  ext i
  simp only [Finset.mem_compl, mem_evenOneBasedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem perm_compl_of_stabilizes {n : ℕ} {S : Finset (Fin n)} {w : Equiv.Perm (Fin n)}
    (hw : ∀ i ∈ S, w i ∈ S) {x : Fin n} (hx : x ∈ Sᶜ) : w x ∈ Sᶜ := by
  have hsub : S.image w ⊆ S := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact hw i hi
  have heq : S.image w = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective S w.injective])
  refine Finset.mem_compl.mpr fun hwx ↦ ?_
  rw [← heq] at hwx
  obtain ⟨i, hi, hiw⟩ := Finset.mem_image.mp hwx
  exact Finset.mem_compl.mp hx (w.injective hiw ▸ hi)

/-- Complementary principal-submatrix permanent product identity: for any $n \times n$ matrix $A$
over a commutative semiring and any $S \subseteq \mathrm{Fin}\,n$,
$\mathrm{perm}(A_{S, S}) \cdot \mathrm{perm}(A_{S^c, S^c}) =
\sum_{w \in \mathfrak{S}_n : w(S) = S} \prod_{i} A_{i, w(i)}$. -/
theorem permanent_submatrix_mul_compl {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) :
    (A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent *
      (A.submatrix (Sᶜ.orderEmbOfFin rfl) (Sᶜ.orderEmbOfFin rfl)).permanent =
    ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ ∀ i ∈ S, w i ∈ S),
      ∏ i : Fin n, A i (w i) := by
  let eCompl : {x : Fin n // x ∈ Sᶜ} ≃ {x : Fin n // ¬ x ∈ S} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl
  let e : Fin S.card ⊕ Fin Sᶜ.card ≃ Fin n :=
    ((S.orderIsoOfFin rfl).toEquiv.sumCongr
        ((Sᶜ.orderIsoOfFin rfl).toEquiv.trans eCompl)).trans
      (Equiv.sumCompl (· ∈ S))
  have he_inl (r : Fin S.card) : e (Sum.inl r) = S.orderEmbOfFin rfl r := by
    simp [e, eCompl, Finset.coe_orderIsoOfFin_apply]
  have he_inr (s : Fin Sᶜ.card) : e (Sum.inr s) = Sᶜ.orderEmbOfFin rfl s := by
    simp [e, eCompl, Finset.coe_orderIsoOfFin_apply]
  have he_mem_inl (r : Fin S.card) : e (Sum.inl r) ∈ S := by
    rw [he_inl]; exact Finset.orderEmbOfFin_mem S rfl r
  have he_mem_inr (s : Fin Sᶜ.card) : e (Sum.inr s) ∈ Sᶜ := by
    rw [he_inr]; exact Finset.orderEmbOfFin_mem Sᶜ rfl s
  let φ (p : Equiv.Perm (Fin S.card) × Equiv.Perm (Fin Sᶜ.card)) : Equiv.Perm (Fin n) :=
    e.permCongr (p.1.sumCongr p.2)
  have hφ_inl (p : Equiv.Perm (Fin S.card) × Equiv.Perm (Fin Sᶜ.card)) (r : Fin S.card) :
      φ p (e (Sum.inl r)) = e (Sum.inl (p.1 r)) := by
    simp [φ, Equiv.permCongr_apply]
  have hφ_inr (p : Equiv.Perm (Fin S.card) × Equiv.Perm (Fin Sᶜ.card)) (s : Fin Sᶜ.card) :
      φ p (e (Sum.inr s)) = e (Sum.inr (p.2 s)) := by
    simp [φ, Equiv.permCongr_apply]
  rw [← Matrix.permanent_transpose (A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)),
    ← Matrix.permanent_transpose (A.submatrix (Sᶜ.orderEmbOfFin rfl) (Sᶜ.orderEmbOfFin rfl))]
  simp only [Matrix.permanent, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_bij (fun p _ ↦ φ p) (fun p _ ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun w hw ↦ ?_) (fun p _ ↦ ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
    rcases hu : e.symm i with r | s
    · have hi' : e (Sum.inl r) = i := by rw [← hu, e.apply_symm_apply]
      rw [← hi', hφ_inl]; exact he_mem_inl (p.1 r)
    · have hi' : e (Sum.inr s) = i := by rw [← hu, e.apply_symm_apply]
      exact absurd (hi' ▸ hi) (Finset.mem_compl.mp (he_mem_inr s))
  · have hsum : p₁.1.sumCongr p₁.2 = p₂.1.sumCongr p₂.2 := e.permCongr.injective h
    refine Prod.ext (Equiv.ext fun r ↦ ?_) (Equiv.ext fun s ↦ ?_)
    · exact Sum.inl.inj (congrArg (fun g ↦ g (Sum.inl r)) hsum)
    · exact Sum.inr.inj (congrArg (fun g ↦ g (Sum.inr s)) hsum)
  · have hwS : ∀ i ∈ S, w i ∈ S := (Finset.mem_filter.mp hw).2
    let f₁ (r : Fin S.card) : Fin S.card :=
      ⟨((S.orderIsoOfFin rfl).symm ⟨w (S.orderEmbOfFin rfl r),
        hwS _ (Finset.orderEmbOfFin_mem S rfl r)⟩).val,
        ((S.orderIsoOfFin rfl).symm _).isLt⟩
    have hf₁_eq (r : Fin S.card) : e (Sum.inl (f₁ r)) = w (e (Sum.inl r)) := by
      have hf₁_fin : f₁ r = (S.orderIsoOfFin rfl).symm
          ⟨w (S.orderEmbOfFin rfl r), hwS _ (Finset.orderEmbOfFin_mem S rfl r)⟩ := by
        ext; rfl
      rw [he_inl, ← Finset.coe_orderIsoOfFin_apply, hf₁_fin, OrderIso.apply_symm_apply, he_inl]
    let f₂ (s : Fin Sᶜ.card) : Fin Sᶜ.card :=
      ⟨((Sᶜ.orderIsoOfFin rfl).symm ⟨w (Sᶜ.orderEmbOfFin rfl s),
        perm_compl_of_stabilizes hwS (Finset.orderEmbOfFin_mem Sᶜ rfl s)⟩).val,
        ((Sᶜ.orderIsoOfFin rfl).symm _).isLt⟩
    have hf₂_eq (s : Fin Sᶜ.card) : e (Sum.inr (f₂ s)) = w (e (Sum.inr s)) := by
      have hf₂_fin : f₂ s = (Sᶜ.orderIsoOfFin rfl).symm
          ⟨w (Sᶜ.orderEmbOfFin rfl s),
            perm_compl_of_stabilizes hwS (Finset.orderEmbOfFin_mem Sᶜ rfl s)⟩ := by
        ext; rfl
      rw [he_inr, ← Finset.coe_orderIsoOfFin_apply, hf₂_fin, OrderIso.apply_symm_apply, he_inr]
    have hf₁_inj : Function.Injective f₁ := fun r₁ r₂ h ↦ by
      have h1 := hf₁_eq r₁
      rw [h, hf₁_eq] at h1
      exact Sum.inl.inj (e.injective (w.injective h1)).symm
    have hf₂_inj : Function.Injective f₂ := fun s₁ s₂ h ↦ by
      have h1 := hf₂_eq s₁
      rw [h, hf₂_eq] at h1
      exact Sum.inr.inj (e.injective (w.injective h1)).symm
    let σ₁ : Equiv.Perm (Fin S.card) :=
      Equiv.ofBijective f₁ ((Fintype.bijective_iff_injective_and_card f₁).mpr ⟨hf₁_inj, rfl⟩)
    let σ₂ : Equiv.Perm (Fin Sᶜ.card) :=
      Equiv.ofBijective f₂ ((Fintype.bijective_iff_injective_and_card f₂).mpr ⟨hf₂_inj, rfl⟩)
    refine ⟨(σ₁, σ₂), Finset.mem_univ _, Equiv.ext fun x ↦ ?_⟩
    obtain ⟨u, rfl⟩ := e.surjective x
    rcases u with r | s
    · rw [hφ_inl]; exact hf₁_eq r
    · rw [hφ_inr]; exact hf₂_eq s
  · rw [← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [hφ_inl, he_inl, he_inl]
    · refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [hφ_inr, he_inr, he_inr]

/-- Specialization of `permanent_submatrix_mul_compl` to `prefixFinset n (n / 2)`, yielding the
sum over $\mathfrak{A}_n$. -/
theorem permanent_prefix_half_mul_compl {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    (A.submatrix ((prefixFinset n (n / 2)).orderEmbOfFin rfl)
        ((prefixFinset n (n / 2)).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((prefixFinset n (n / 2))ᶜ.orderEmbOfFin rfl)
        ((prefixFinset n (n / 2))ᶜ.orderEmbOfFin rfl)).permanent =
    ∑ w ∈ setAn n, ∏ i : Fin n, A i (w i) := by
  rw [permanent_submatrix_mul_compl]
  congr 1
  ext w
  simp [setAn_def]

/-- Specialization of `permanent_submatrix_mul_compl` to `prefixFinset n ((n + 1) / 2)`, yielding
the sum over $\tilde{\mathfrak{A}}_n$. -/
theorem permanent_prefix_ceil_half_mul_compl {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    (A.submatrix ((prefixFinset n ((n + 1) / 2)).orderEmbOfFin rfl)
        ((prefixFinset n ((n + 1) / 2)).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((prefixFinset n ((n + 1) / 2))ᶜ.orderEmbOfFin rfl)
        ((prefixFinset n ((n + 1) / 2))ᶜ.orderEmbOfFin rfl)).permanent =
    ∑ w ∈ setTildeAn n, ∏ i : Fin n, A i (w i) := by
  rw [permanent_submatrix_mul_compl]
  congr 1
  ext w
  simp [setTildeAn_def]

/-- Specialization of `permanent_submatrix_mul_compl` to `evenOneBasedFinset n`, yielding the sum
over $\mathfrak{B}_n$. -/
theorem permanent_evenOneBased_mul_compl {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    (A.submatrix ((evenOneBasedFinset n).orderEmbOfFin rfl)
        ((evenOneBasedFinset n).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)
        ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)).permanent =
    ∑ u ∈ setBn n, ∏ i : Fin n, A i (u i) := by
  rw [permanent_submatrix_mul_compl]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_evenOneBasedFinset, mem_setBn]
  refine ⟨fun h i ↦ ?_, fun h i hi ↦ (h i).trans hi⟩
  rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
  · have hcompl := perm_compl_of_stabilizes (S := evenOneBasedFinset n) (x := i)
      (fun j hj ↦ mem_evenOneBasedFinset.mpr (h j (mem_evenOneBasedFinset.mp hj)))
      (Finset.mem_compl.mpr (by simp [hi0]))
    simp only [compl_evenOneBasedFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hcompl
    omega
  · exact (h i hi1).trans hi1.symm

/-- **Balanced TNN Permanental Inequality (floor case $h = \lfloor n / 2 \rfloor$)**: for every
$n \times n$ totally nonnegative matrix $A$,
$\mathrm{perm}(A_{[1,n]\cap 2\mathbb{Z}, [1,n]\cap 2\mathbb{Z}})
\mathrm{perm}(A_{[1,n]\setminus 2\mathbb{Z}, [1,n]\setminus 2\mathbb{Z}}) \le
\mathrm{perm}(A_{[1,h], [1,h]}) \mathrm{perm}(A_{[h+1,n], [h+1,n]})$. -/
theorem permanent_even_odd_le_balanced_floor {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) :
    (A.submatrix ((evenOneBasedFinset n).orderEmbOfFin rfl)
        ((evenOneBasedFinset n).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)
        ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)).permanent ≤
    (A.submatrix ((prefixFinset n (n / 2)).orderEmbOfFin rfl)
        ((prefixFinset n (n / 2)).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((prefixFinset n (n / 2))ᶜ.orderEmbOfFin rfl)
        ((prefixFinset n (n / 2))ᶜ.orderEmbOfFin rfl)).permanent := by
  rw [permanent_evenOneBased_mul_compl, permanent_prefix_half_mul_compl,
    ← Finset.sum_coe_sort (setBn n), ← Finset.sum_coe_sort (setAn n)]
  rw [← (fEquiv n).sum_comp]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  exact hA.prod_perm_le_of_bruhatLE (bruhatLE_fMap w.2)

/-- **Balanced TNN Permanental Inequality (ceiling case $h = \lceil n / 2 \rceil$)**: for every
$n \times n$ totally nonnegative matrix $A$,
$\mathrm{perm}(A_{[1,n]\cap 2\mathbb{Z}, [1,n]\cap 2\mathbb{Z}})
\mathrm{perm}(A_{[1,n]\setminus 2\mathbb{Z}, [1,n]\setminus 2\mathbb{Z}}) \le
\mathrm{perm}(A_{[1,h], [1,h]}) \mathrm{perm}(A_{[h+1,n], [h+1,n]})$. -/
theorem permanent_even_odd_le_balanced_ceil {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) :
    (A.submatrix ((evenOneBasedFinset n).orderEmbOfFin rfl)
        ((evenOneBasedFinset n).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)
        ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)).permanent ≤
    (A.submatrix ((prefixFinset n ((n + 1) / 2)).orderEmbOfFin rfl)
        ((prefixFinset n ((n + 1) / 2)).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((prefixFinset n ((n + 1) / 2))ᶜ.orderEmbOfFin rfl)
        ((prefixFinset n ((n + 1) / 2))ᶜ.orderEmbOfFin rfl)).permanent := by
  rw [permanent_evenOneBased_mul_compl, permanent_prefix_ceil_half_mul_compl,
    ← Finset.sum_coe_sort (setBn n), ← Finset.sum_coe_sort (setTildeAn n)]
  rw [← (fTildeEquiv n).sum_comp]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  exact hA.prod_perm_le_of_bruhatLE (bruhatLE_fTildeMap w.2)

/-- **Balanced TNN Permanental Inequality Theorem**: for every $n \times n$ totally nonnegative
matrix $A$ and $h \in \{\lfloor n / 2 \rfloor, \lceil n / 2 \rceil\}$,
$\mathrm{perm}(A_{[1,n]\cap 2\mathbb{Z}, [1,n]\cap 2\mathbb{Z}})
\mathrm{perm}(A_{[1,n]\setminus 2\mathbb{Z}, [1,n]\setminus 2\mathbb{Z}}) \le
\mathrm{perm}(A_{[1,h], [1,h]}) \mathrm{perm}(A_{[h+1,n], [h+1,n]})$. -/
theorem permanent_even_odd_le_balanced {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) {h : ℕ}
    (hh : h = n / 2 ∨ h = (n + 1) / 2) :
    (A.submatrix ((evenOneBasedFinset n).orderEmbOfFin rfl)
        ((evenOneBasedFinset n).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)
        ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)).permanent ≤
    (A.submatrix ((prefixFinset n h).orderEmbOfFin rfl)
        ((prefixFinset n h).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)
        ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)).permanent := by
  rcases hh with rfl | rfl
  · exact permanent_even_odd_le_balanced_floor hA
  · exact permanent_even_odd_le_balanced_ceil hA

/-- Non-vacuity witness on $n = 4$: for the $4 \times 4$ totally nonnegative step matrix
$A_{i, j} = 2$ if $i, j \le 1$ else $1$, the even/odd complementary permanent product equals $9$
while the balanced prefix permanent product equals $16$ ($0 < 9 < 16$). -/
theorem example_balanced_permanent_four :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.rankStepMatrix 4 1 1
    A.IsTotallyNonneg ∧
      (A.submatrix ((evenOneBasedFinset 4).orderEmbOfFin rfl)
          ((evenOneBasedFinset 4).orderEmbOfFin rfl)).permanent *
        (A.submatrix ((evenOneBasedFinset 4)ᶜ.orderEmbOfFin rfl)
          ((evenOneBasedFinset 4)ᶜ.orderEmbOfFin rfl)).permanent = 9 ∧
      (A.submatrix ((prefixFinset 4 2).orderEmbOfFin rfl)
          ((prefixFinset 4 2).orderEmbOfFin rfl)).permanent *
        (A.submatrix ((prefixFinset 4 2)ᶜ.orderEmbOfFin rfl)
          ((prefixFinset 4 2)ᶜ.orderEmbOfFin rfl)).permanent = 16 := by
  dsimp only
  have hcard : ∀ u : Equiv.Perm (Fin 4),
      ((Finset.Iic (1 : Fin 4)).filter fun i ↦ u i ≤ 1).card =
        (if (u 0).val < 2 then 1 else 0) + (if (u 1).val < 2 then 1 else 0) := by
    intro u
    rw [show (Finset.Iic (1 : Fin 4)) = {0, 1} by decide]
    simp only [Finset.card_filter, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Fin.le_def]
    split_ifs <;> omega
  refine ⟨Matrix.rankStepMatrix_isTotallyNonneg 4 1 1, ?_, ?_⟩
  · rw [permanent_evenOneBased_mul_compl]
    simp only [Matrix.prod_rankStepMatrix_eq_two_pow]
    have hnat :
        (∑ u ∈ setBn 4, 2 ^ ((if (u 0).val < 2 then 1 else 0) + if (u 1).val < 2 then 1 else 0)) =
          9 := by
      decide
    have hcast :
        (∑ u ∈ setBn 4, (2 : ℝ) ^ ((Finset.Iic (1 : Fin 4)).filter fun i ↦ u i ≤ 1).card) =
          ((∑ u ∈ setBn 4,
              2 ^ ((if (u 0).val < 2 then 1 else 0) + if (u 1).val < 2 then 1 else 0) : ℕ) :
            ℝ) := by
      push_cast
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hcard u]
    rw [hcast, hnat]
    norm_num
  · rw [permanent_prefix_half_mul_compl]
    simp only [Matrix.prod_rankStepMatrix_eq_two_pow]
    have hnat :
        (∑ w ∈ setAn 4, 2 ^ ((if (w 0).val < 2 then 1 else 0) + if (w 1).val < 2 then 1 else 0)) =
          16 := by
      decide
    have hcast :
        (∑ w ∈ setAn 4, (2 : ℝ) ^ ((Finset.Iic (1 : Fin 4)).filter fun i ↦ w i ≤ 1).card) =
          ((∑ w ∈ setAn 4,
              2 ^ ((if (w 0).val < 2 then 1 else 0) + if (w 1).val < 2 then 1 else 0) : ℕ) :
            ℝ) := by
      push_cast
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hcard w]
    rw [hcast, hnat]
    norm_num

end Papers.arxiv_2610_04809
