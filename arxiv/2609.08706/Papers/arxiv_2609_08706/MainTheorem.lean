module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On a
   problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2609.08706, https://arxiv.org/abs/2609.08706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08706.ErdosNathansonPruning
public import Papers.arxiv_2609_08706.SequenceConstruction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verification of Lemma 1 Hypotheses and Proof of Theorem 1

Formalizes the verification of Erdős–Nathanson conditions (1)–(4) (`\eqref{eq8}`–`\eqref{eq14}`)
for the explicit set `ASet h θ α = BSet h θ ∪ CSet h θ α` and the conclusion of Theorem 1
(`\label{thm1}`, `lines 106–109` and `334–448`) of Shi-Qiang Chen and Quan-Hui Yang,
*On a problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$*
(`arXiv:2609.08706`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_08706.mem_uniqueCSummandSet_of_mod_eq_sub_one`:
  the congruence criterion `w ∈ h • A ∧ w % h = h - 1 → w ∈ W` (`\eqref{eq8}`).
* `Papers.arxiv_2609_08706.bSeq_sub_prev_gt`:
  the lacunary gap lower bound `b_t - b_{t-1} > (h / (h + 1)) * b_t` (`\eqref{eq10}`).
* `Papers.arxiv_2609_08706.exists_c_in_CSet_Ioo`:
  existence of `c ∈ C ∩ (2 b_t - b_u, 3 b_t - b_u)` for large `t` from `d(C) = α > 0`.
* `Papers.arxiv_2609_08706.erdosNathansonHypotheses_ASet`:
  verification of all hypotheses of Lemma 1 for `(BSet h θ, CSet h θ α, bSeq h θ, 1 / (h + 1))`.
* `Papers.arxiv_2609_08706.hcond4_cofinal_ASet`:
  cofinality of `c ∉ E` in branch `(4)(a)` via `c > 2 b_t - b_u → ∞`.
* `Papers.arxiv_2609_08706.theorem1`:
  main existence theorem: for `3 ≤ h` and `0 < α < 1 / h`, there exists a minimal
  asymptotic basis `A'` of order `h` with asymptotic density `α`.

## Source correspondence

Corresponds to Section 2 (`lines 334–448`, `\eqref{eq8}`–`\eqref{eq14}`) and Theorem 1
(`\label{thm1}`, `lines 106–109`) of `Chenyang20260908.tex`
(`arXiv:2609.08706`).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2609_08706

/-! ### 1. Congruence Criterion `\eqref{eq8}` and Lacunary Gap `\eqref{eq10}` -/

section CongruenceAndGap

private lemma add_sum_mem_nsmul {h : ℕ} (hh : 1 ≤ h) {S : Set ℕ} {a : Fin (h - 1) → ℕ} {c : ℕ}
    (ha : ∀ i, a i ∈ S) (hc : c ∈ S) :
    (∑ i, a i) + c ∈ h • S := by
  let f : Fin h → ℕ := fun i ↦ if hi : i.1 < h - 1 then a ⟨i.1, hi⟩ else c
  let last : Fin h := ⟨h - 1, by omega⟩
  refine Set.mem_nsmul_iff_fin.mpr ⟨f, fun i ↦ ?_, ?_⟩
  · dsimp [f]
    split_ifs
    · exact ha _
    · exact hc
  · rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ last)]
    have hlast : f last = c := by simp [f, last]
    have hsum : ∑ i : Fin (h - 1), a i = ∑ i ∈ Finset.univ.erase last, f i := by
      refine Finset.sum_bij (fun (i : Fin (h - 1)) _ ↦ ⟨i.1, by omega⟩)
        (fun i _ ↦ Finset.mem_erase.mpr
          ⟨Fin.ne_of_val_ne (by dsimp [last]; omega), Finset.mem_univ _⟩)
        (fun i₁ _ i₂ _ h12 ↦ Fin.ext (Fin.mk.inj h12))
        (fun j hj ↦ ?_) (fun i _ ↦ ?_)
      · have hjne : j ≠ last := (Finset.mem_erase.mp hj).1
        have hjl : j.1 < h - 1 := by
          have : j.1 ≠ h - 1 := fun h0 ↦ hjne (Fin.ext h0)
          omega
        exact ⟨⟨j.1, hjl⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · dsimp [f]
        simp [i.2]
    rw [hlast, ← hsum, add_comm]

private lemma bSeq_mod_zero_or_one {h : ℕ} (hh : 3 ≤ h) (θ : ℝ) (i : ℕ) :
    bSeq h θ i % h = 0 ∨ bSeq h θ i % h = 1 := by
  rw [bSeq_mod_eq hh θ i]
  have hlt : ((intervalEpsSeq i).2 : ℕ) < 2 := (intervalEpsSeq i).2.2
  omega

private lemma CSet_mod_eq_zero {h : ℕ} {θ α : ℝ} {c : ℕ} (hc : c ∈ CSet h θ α) :
    c % h = 0 := by
  obtain ⟨⟨m, rfl, _⟩, _⟩ := hc
  exact Nat.mul_mod_right h m

private lemma ASet_mod_zero_or_one {h : ℕ} (hh : 3 ≤ h) {θ α : ℝ} {a : ℕ}
    (ha : a ∈ ASet h θ α) :
    a % h = 0 ∨ a % h = 1 := by
  rcases ha with ⟨i, rfl⟩ | hc
  · exact bSeq_mod_zero_or_one hh θ i
  · exact Or.inl (CSet_mod_eq_zero hc)

/-- Congruence criterion `\eqref{eq8}`: every `w ∈ h • ASet h θ α` with `w % h = h - 1`
belongs to `uniqueCSummandSet h (ASet h θ α) (CSet h θ α)`. -/
theorem mem_uniqueCSummandSet_of_mod_eq_sub_one {h : ℕ} (hh : 3 ≤ h) (θ α : ℝ) {w : ℕ}
    (hwA : w ∈ h • ASet h θ α) (hwmod : w % h = h - 1) :
    w ∈ uniqueCSummandSet h (ASet h θ α) (CSet h θ α) := by
  refine ⟨hwA, fun a haA hasum i j hij hiC hjC ↦ ?_⟩
  have hmod_le : ∀ k : Fin h, a k % h ≤ 1 := fun k ↦ by
    rcases ASet_mod_zero_or_one hh (haA k) with h0 | h1 <;> omega
  have hi0 : a i % h = 0 := CSet_mod_eq_zero hiC
  have hj0 : a j % h = 0 := CSet_mod_eq_zero hjC
  let U := (Finset.univ.erase i).erase j
  have hj_mem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsum_mod : ∑ k : Fin h, (a k % h) = ∑ k ∈ U, (a k % h) := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ a k % h) (Finset.mem_univ i), hi0, zero_add]
    rw [← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ a k % h) hj_mem, hj0, zero_add]
  have hU_card : U.card = h - 2 := by
    dsimp [U]
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hsum_le : ∑ k : Fin h, (a k % h) ≤ h - 2 := by
    rw [hsum_mod]
    calc ∑ k ∈ U, (a k % h) ≤ ∑ _k ∈ U, 1 := Finset.sum_le_sum fun k _ ↦ hmod_le k
      _ = U.card := by simp
      _ = h - 2 := hU_card
  have hmod_eq : w % h = ∑ k : Fin h, (a k % h) := by
    rw [← hasum, Finset.sum_nat_mod]
    exact Nat.mod_eq_of_lt (by omega)
  omega

/-- Lacunary consecutive difference bound `\eqref{eq10}`: for `3 ≤ h`, irrational `θ`, and
`1 ≤ t`, `((h : ℝ) / ((h : ℝ) + 1)) * bSeq h θ t < bSeq h θ t - bSeq h θ (t - 1)`. -/
theorem bSeq_sub_prev_gt {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ) {t : ℕ}
    (ht : 1 ≤ t) :
    ((h : ℝ) / ((h : ℝ) + 1)) * (bSeq h θ t : ℝ) <
      (bSeq h θ t : ℝ) - (bSeq h θ (t - 1) : ℝ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨s, rfl⟩
  rw [Nat.succ_sub_one]
  have hlac : (2 * h - 1) * bSeq h θ s < bSeq h θ (s + 1) :=
    bSeq_lacunary (by omega) hθ s
  have hmul_nat : (h + 1) * bSeq h θ s < bSeq h θ (s + 1) := by
    have h1 : (h + 1) * bSeq h θ s ≤ (2 * h - 1) * bSeq h θ s :=
      Nat.mul_le_mul_right _ (by omega)
    exact lt_of_le_of_lt h1 hlac
  have hmul_real : ((h : ℝ) + 1) * (bSeq h θ s : ℝ) < (bSeq h θ (s + 1) : ℝ) := by
    exact_mod_cast hmul_nat
  have hpos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
  linarith

private lemma lt_bSeq_succ_of_lt_two_h_sub_one_mul {h : ℕ} (hh : 3 ≤ h) {θ : ℝ}
    (hθ : Irrational θ) {t w : ℕ} (hw : w < (2 * h - 1) * bSeq h θ t) :
    w < bSeq h θ (t + 1) :=
  lt_trans hw (bSeq_lacunary (by omega) hθ t)

private lemma idx_le_of_bSeq_lt_succ {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    {t : ℕ} {x : ℕ} (hxB : x ∈ BSet h θ) (hxw : x < bSeq h θ (t + 1)) :
    x ≤ bSeq h θ t := by
  obtain ⟨j, rfl⟩ := hxB
  have hj : j < t + 1 := (bSeq_strictMono hh hθ).lt_iff_lt.mp hxw
  exact (bSeq_strictMono hh hθ).monotone (Nat.lt_succ_iff.mp hj)

private lemma idx_le_prev_of_bSeq_ne {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    {t : ℕ} (ht : 1 ≤ t) {x : ℕ} (hxB : x ∈ BSet h θ) (hx_le : x ≤ bSeq h θ t)
    (hx_ne : x ≠ bSeq h θ t) :
    x ≤ bSeq h θ (t - 1) := by
  obtain ⟨j, rfl⟩ := hxB
  have hlt : bSeq h θ j < bSeq h θ t := lt_of_le_of_ne hx_le hx_ne
  have hj : j < t := (bSeq_strictMono hh hθ).lt_iff_lt.mp hlt
  exact (bSeq_strictMono hh hθ).monotone (by omega : j ≤ t - 1)

private lemma exists_b1_gt {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ) (N : ℕ) :
    ∃ t : ℕ, N < t ∧ 1 ≤ t ∧ bSeq h θ t ∈ BPart1 h θ := by
  have hinf := infinite_qSeq_fract_mem_Ioo hh hθ 1 le_rfl zero_lt_one le_rfl
  obtain ⟨t, htmem, htgt⟩ := hinf.exists_gt N
  refine ⟨t, htgt, by omega, ⟨t, rfl⟩, ?_⟩
  rw [bSeq_mod_eq hh θ t]
  rw [Set.mem_ofPred_eq] at htmem
  rw [htmem.1]
  rfl

end CongruenceAndGap

/-! ### 2. Density Consequence in $(2 b_t - b_u, 3 b_t - b_u)$ and Lemma 1 Hypotheses -/

section HypothesesVerification

/-- For any fixed `u : ℕ`, there are elements `c ∈ CSet h θ α ∩ (2 b_t - b_u, 3 b_t - b_u)` for
all sufficiently large `t : ℕ`. -/
theorem exists_c_in_CSet_Ioo {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    {α : ℝ} (hα0 : 0 < α) (hαh : α < 1 / (h : ℝ)) (u : ℕ) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, ∃ c ∈ CSet h θ α,
      2 * bSeq h θ t - bSeq h θ u < c ∧ c < 3 * bSeq h θ t - bSeq h θ u := by
  have hd : Filter.Tendsto (fun x : ℝ ↦ (prefixCount (CSet h θ α) x : ℝ) / x)
      Filter.atTop (𝓝 α) :=
    (hasAsymptoticDensity_iff_tendsto_prefixCount_div _ _).mp
      (hasAsymptoticDensity_CSet hh hθ hα0 hαh)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (7 / 8 : ℝ) * α < (prefixCount (CSet h θ α) x : ℝ) / x ∧
        (prefixCount (CSet h θ α) x : ℝ) / x < (9 / 8 : ℝ) * α := by
    have h1 := hd.eventually (eventually_gt_nhds (by linarith : (7 / 8 : ℝ) * α < α))
    have h2 := hd.eventually (eventually_lt_nhds (by linarith : α < (9 / 8 : ℝ) * α))
    exact h1.and h2
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  let B₀ : ℕ := max (max u (⌈X₀⌉₊ + 1)) (3 * (bSeq h θ u + 1))
  refine ⟨B₀ + 1, fun t ht ↦ ?_⟩
  have htu : u < t := by dsimp [B₀] at ht; omega
  have hbt_gt_bu : bSeq h θ u < bSeq h θ t := bSeq_strictMono hh hθ htu
  have hbt_ge_t : t ≤ bSeq h θ t := (bSeq_strictMono hh hθ).id_le t
  have hbt_X₀ : X₀ ≤ (bSeq h θ t : ℝ) := by
    have h1 : (⌈X₀⌉₊ : ℝ) < (bSeq h θ t : ℝ) := by
      exact_mod_cast (by dsimp [B₀] at ht; omega : ⌈X₀⌉₊ < bSeq h θ t)
    exact (Nat.le_ceil X₀).trans h1.le
  have hbt_bu3 : 3 * (bSeq h θ u + 1) < bSeq h θ t := by
    dsimp [B₀] at ht
    omega
  let p : ℕ := 2 * bSeq h θ t - bSeq h θ u
  let q : ℕ := 3 * bSeq h θ t - bSeq h θ u - 1
  have hp_ge : bSeq h θ t ≤ p := by dsimp [p]; omega
  have hq_ge : bSeq h θ t ≤ q := by dsimp [q]; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hp_X₀ : X₀ ≤ (p : ℝ) := hbt_X₀.trans (by exact_mod_cast hp_ge)
  have hq_X₀ : X₀ ≤ (q : ℝ) := hbt_X₀.trans (by exact_mod_cast hq_ge)
  have hCp : (prefixCount (CSet h θ α) (p : ℝ) : ℝ) < (9 / 8 : ℝ) * α * (p : ℝ) :=
    (div_lt_iff₀ hp_pos).mp (hX₀ (p : ℝ) hp_X₀).2
  have hCq : (7 / 8 : ℝ) * α * (q : ℝ) < (prefixCount (CSet h θ α) (q : ℝ) : ℝ) :=
    (lt_div_iff₀ hq_pos).mp (hX₀ (q : ℝ) hq_X₀).1
  have hp_real : (p : ℝ) = 2 * (bSeq h θ t : ℝ) - (bSeq h θ u : ℝ) := by
    dsimp [p]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hq_real : (q : ℝ) = 3 * (bSeq h θ t : ℝ) - (bSeq h θ u : ℝ) - 1 := by
    dsimp [q]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
  have hbu_bt_real : 3 * ((bSeq h θ u : ℝ) + 1) < (bSeq h θ t : ℝ) := by
    exact_mod_cast hbt_bu3
  have hgap : (9 / 8 : ℝ) * α * (p : ℝ) ≤ (7 / 8 : ℝ) * α * (q : ℝ) := by
    rw [hp_real, hq_real]
    have hdiff : 7 * (3 * (bSeq h θ t : ℝ) - (bSeq h θ u : ℝ) - 1) -
        9 * (2 * (bSeq h θ t : ℝ) - (bSeq h θ u : ℝ)) =
        3 * (bSeq h θ t : ℝ) + 2 * (bSeq h θ u : ℝ) - 7 := by ring
    have hpos_expr : 0 ≤ 3 * (bSeq h θ t : ℝ) + 2 * (bSeq h θ u : ℝ) - 7 := by linarith
    have hmul : 9 * (2 * (bSeq h θ t : ℝ) - (bSeq h θ u : ℝ)) ≤
        7 * (3 * (bSeq h θ t : ℝ) - (bSeq h θ u : ℝ) - 1) := by linarith
    nlinarith
  have hcnt_lt : prefixCount (CSet h θ α) (p : ℝ) < prefixCount (CSet h θ α) (q : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hCp (hgap.trans_lt hCq).le
  rw [prefixCount_natCast, prefixCount_natCast, Dynamics.prefixCardIcc_def,
    Dynamics.prefixCardIcc_def] at hcnt_lt
  have hnot_sub : ¬ (CSet h θ α ∩ Set.Icc 1 q ⊆ CSet h θ α ∩ Set.Icc 1 p) := fun hsub ↦ by
    have hle := Set.ncard_le_ncard hsub
      ((Set.finite_Icc 1 p).subset Set.inter_subset_right)
    omega
  rw [Set.not_subset] at hnot_sub
  obtain ⟨c, ⟨hcC, hc1, hcq⟩, hcnot⟩ := hnot_sub
  have hcp : p < c := by
    by_contra hle
    push Not at hle
    exact hcnot ⟨hcC, hc1, hle⟩
  refine ⟨c, hcC, hcp, ?_⟩
  dsimp [p, q] at hcp hcq ⊢
  omega

private lemma omega_gt_delta_of_lt_h_mul {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    {α : ℝ} {t w x₀ c' : ℕ} (ht1 : 1 ≤ t) (hw_eq : w = (h - 1) * bSeq h θ t + x₀)
    (hw_hi : w < h * bSeq h θ t) (hw_lt_succ : w < bSeq h θ (t + 1))
    (hc'Ω : c' ∈ omegaSet h (BSet h θ) (CSet h θ α) w) (hc'ne : c' ≠ x₀) :
    (1 / ((h : ℝ) + 1)) * (w : ℝ) < (c' : ℝ) := by
  let bt := bSeq h θ t
  have hw_eq' : w = (h - 1) * bt + x₀ := hw_eq
  obtain ⟨_, hc'w, hc'mem⟩ := hc'Ω
  obtain ⟨a', ha'B, ha'sum⟩ := Set.mem_nsmul_iff_fin.mp hc'mem
  have ha'_le : ∀ i : Fin (h - 1), a' i ≤ bt := fun i ↦ by
    have hle : a' i ≤ w := by
      have h1 : a' i ≤ ∑ j, a' j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact idx_le_of_bSeq_lt_succ hh hθ (ha'B i) (lt_of_le_of_lt hle hw_lt_succ)
  have hex_ne : ∃ i₀ : Fin (h - 1), a' i₀ ≠ bt := by
    by_contra hall
    push Not at hall
    have hsum_bt' : ∑ i : Fin (h - 1), a' i = (h - 1) * bt := by
      calc ∑ i : Fin (h - 1), a' i = ∑ _i : Fin (h - 1), bt :=
            Finset.sum_congr rfl fun i _ ↦ hall i
        _ = (h - 1) * bt := by simp [Finset.sum_const, smul_eq_mul]
    have hc'eq : c' = x₀ := by omega
    exact hc'ne hc'eq
  obtain ⟨i₀, hi₀ne⟩ := hex_ne
  have hi₀_le : a' i₀ ≤ bSeq h θ (t - 1) :=
    idx_le_prev_of_bSeq_ne hh hθ ht1 (ha'B i₀) (ha'_le i₀) hi₀ne
  have hsum_a' : ∑ i : Fin (h - 1), a' i ≤ (h - 2) * bt + bSeq h θ (t - 1) := by
    rw [← Finset.add_sum_erase Finset.univ a' (Finset.mem_univ i₀)]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, a' j ≤ (h - 2) * bt := by
      calc ∑ j ∈ Finset.univ.erase i₀, a' j
          ≤ ∑ _j ∈ Finset.univ.erase i₀, bt := Finset.sum_le_sum fun j _ ↦ ha'_le j
        _ = (Finset.univ.erase i₀).card * bt := by simp [Finset.sum_const, smul_eq_mul]
        _ = (h - 2) * bt := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
            rfl
    omega
  have hprev_le_bt : bSeq h θ (t - 1) ≤ bt :=
    (bSeq_strictMono hh hθ).monotone (Nat.sub_le t 1)
  have hc'_ge : bt - bSeq h θ (t - 1) ≤ c' := by
    have h1 : w - c' ≤ (h - 2) * bt + bSeq h θ (t - 1) := ha'sum ▸ hsum_a'
    have h2 : (h - 1) * bt = (h - 2) * bt + bt := by
      calc (h - 1) * bt = (h - 2 + 1) * bt := by rw [show h - 2 + 1 = h - 1 by omega]
        _ = (h - 2) * bt + bt := by rw [add_mul, one_mul]
    omega
  have hgap_real := bSeq_sub_prev_gt hh hθ ht1
  have hc'_real : (bt : ℝ) - (bSeq h θ (t - 1) : ℝ) ≤ (c' : ℝ) := by
    have h1 : ((bt - bSeq h θ (t - 1) : ℕ) : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hc'_ge
    rwa [Nat.cast_sub hprev_le_bt] at h1
  have hw_real : (w : ℝ) < (h : ℝ) * (bt : ℝ) := by exact_mod_cast hw_hi
  have hhpos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have hdiv_lt : (1 / ((h : ℝ) + 1)) * (w : ℝ) < ((h : ℝ) / ((h : ℝ) + 1)) * (bt : ℝ) := by
    rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hhpos]
    exact hw_real
  linarith

private lemma erdos_condition3 {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    {α : ℝ} :
    ∀ c ∈ CSet h θ α, ∀ W₀ : ℕ, ∃ bTuple : Fin (h - 1) → ℕ,
      (∀ i, bTuple i ∈ BSet h θ) ∧
      let w := (∑ i, bTuple i) + c
      W₀ ≤ w ∧ w ∈ uniqueCSummandSet h (BSet h θ ∪ CSet h θ α) (CSet h θ α) \ h • BSet h θ ∧
        ∀ c' ∈ omegaSet h (BSet h θ) (CSet h θ α) w \ {c},
          (1 / ((h : ℝ) + 1)) * (w : ℝ) < (c' : ℝ) := by
  intro c hcC W₀
  obtain ⟨t, ht_gt, ht1, htB, htmod⟩ := exists_b1_gt hh hθ (max c W₀)
  have hbt_ge_t : t ≤ bSeq h θ t := (bSeq_strictMono hh hθ).id_le t
  have hbt_gt_c : c < bSeq h θ t := by omega
  have hbt_gt_W₀ : W₀ < bSeq h θ t := by omega
  let bt := bSeq h θ t
  have hbtm : bt % h = 1 := htmod
  refine ⟨fun _ ↦ bt, fun _ ↦ bSeq_mem_BSet h θ t, ?_⟩
  dsimp only
  have hsum_bt : (∑ _i : Fin (h - 1), bt) = (h - 1) * bt := by
    simp [Finset.sum_const, smul_eq_mul]
  set w := (∑ _i : Fin (h - 1), bt) + c
  have hw_eq : w = (h - 1) * bt + c := by rw [← hsum_bt]
  have hw_ge_W₀ : W₀ ≤ w := by
    have hmul : bt ≤ (h - 1) * bt := Nat.le_mul_of_pos_left bt (by omega)
    omega
  have hw_lo : (h - 1) * bt ≤ w := by omega
  have hw_hi : w < h * bt := by
    have h1 : (h - 1) * bt + bt = h * bt := by
      calc (h - 1) * bt + bt = (h - 1) * bt + 1 * bt := by rw [one_mul]
        _ = (h - 1 + 1) * bt := (add_mul _ _ _).symm
        _ = h * bt := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hw_lt_succ : w < bSeq h θ (t + 1) := by
    refine lt_bSeq_succ_of_lt_two_h_sub_one_mul hh hθ ?_
    have hmul : h * bt ≤ (2 * h - 1) * bt := Nat.mul_le_mul_right bt (by omega)
    exact lt_of_lt_of_le hw_hi hmul
  have hw_mem_A : w ∈ h • ASet h θ α :=
    add_sum_mem_nsmul (by omega) (fun _ ↦ Or.inl (bSeq_mem_BSet h θ t)) (Or.inr hcC)
  have hw_mod : w % h = h - 1 := by
    have hcm : c % h = 0 := CSet_mod_eq_zero hcC
    rw [hw_eq]
    simp only [Nat.add_mod, Nat.mul_mod, hbtm, hcm, mul_one, add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hw_W : w ∈ uniqueCSummandSet h (BSet h θ ∪ CSet h θ α) (CSet h θ α) := by
    simpa [ASet_def] using mem_uniqueCSummandSet_of_mod_eq_sub_one hh θ α hw_mem_A hw_mod
  have hw_not_hB : w ∉ h • BSet h θ := by
    rintro hmem
    obtain ⟨a, haB, hasum⟩ := Set.mem_nsmul_iff_fin.mp hmem
    have ha_le : ∀ i : Fin h, a i ≤ bt := fun i ↦ by
      have hle : a i ≤ w := by
        rw [← hasum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact idx_le_of_bSeq_lt_succ hh hθ (haB i) (lt_of_le_of_lt hle hw_lt_succ)
    let S_eq : Finset (Fin h) := Finset.univ.filter (fun i ↦ a i = bt)
    have hS_le : S_eq.card ≤ h := by
      calc S_eq.card ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_filter_le _ _
        _ = h := Fintype.card_fin h
    by_cases hcard_h : S_eq.card = h
    · have hS_univ : S_eq = Finset.univ :=
        Finset.eq_univ_of_card S_eq (by rw [hcard_h, Fintype.card_fin])
      have ha_eq : ∀ i : Fin h, a i = bt := fun i ↦ by
        have hi : i ∈ S_eq := hS_univ ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      have hsum_h : w = h * bt := by
        rw [← hasum]
        calc ∑ i : Fin h, a i = ∑ _i : Fin h, bt := Finset.sum_congr rfl fun i _ ↦ ha_eq i
          _ = h * bt := by simp [Finset.sum_const, smul_eq_mul]
      omega
    · by_cases hcard_h1 : S_eq.card = h - 1
      · have hcomp_card : (Finset.univ \ S_eq).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hcard_h1]
          omega
        obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcomp_card
        have hj_eq : ∀ j ∈ S_eq, a j = bt := fun j hj ↦ (Finset.mem_filter.mp hj).2
        have hS_erase : S_eq = Finset.univ.erase i₀ := by
          ext j
          have h1 : j ∈ Finset.univ \ S_eq ↔ j = i₀ := by rw [hi₀_eq, Finset.mem_singleton]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase] at h1 ⊢
          tauto
        have hasum_split : a i₀ + ∑ j ∈ S_eq, a j = w := by
          rw [hS_erase]
          exact (Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)).trans hasum
        have hsum_S : ∑ j ∈ S_eq, a j = (h - 1) * bt := by
          calc ∑ j ∈ S_eq, a j = ∑ _j ∈ S_eq, bt := Finset.sum_congr rfl hj_eq
            _ = S_eq.card * bt := by simp [Finset.sum_const, smul_eq_mul]
            _ = (h - 1) * bt := by rw [hcard_h1]
        have hc_eq : a i₀ = c := by omega
        exact Set.disjoint_left.mp (disjoint_BSet_CSet h θ α) (hc_eq ▸ haB i₀) hcC
      · have hcard_le2 : S_eq.card ≤ h - 2 := by omega
        have hsum_split : ∑ i ∈ S_eq, a i + ∑ i ∈ Finset.univ \ S_eq, a i = w := by
          rw [← hasum, ← Finset.sum_sdiff (Finset.subset_univ S_eq), add_comm]
        have hsum_S : ∑ i ∈ S_eq, a i = S_eq.card * bt := by
          calc ∑ i ∈ S_eq, a i = ∑ _i ∈ S_eq, bt :=
              Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
            _ = S_eq.card * bt := by simp [Finset.sum_const, smul_eq_mul]
        have ha_prev : ∀ i ∈ Finset.univ \ S_eq, a i ≤ bSeq h θ (t - 1) := fun i hi ↦ by
          have hne : a i ≠ bt := fun heq ↦
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
          exact idx_le_prev_of_bSeq_ne hh hθ ht1 (haB i) (ha_le i) hne
        have hsum_comp : ∑ i ∈ Finset.univ \ S_eq, a i ≤ (h - S_eq.card) * bSeq h θ (t - 1) := by
          calc ∑ i ∈ Finset.univ \ S_eq, a i
              ≤ ∑ _i ∈ Finset.univ \ S_eq, bSeq h θ (t - 1) := Finset.sum_le_sum ha_prev
            _ = (Finset.univ \ S_eq).card * bSeq h θ (t - 1) := by
                simp [Finset.sum_const, smul_eq_mul]
            _ = (h - S_eq.card) * bSeq h θ (t - 1) := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                  Fintype.card_fin]
        have hprev_lt : 2 * bSeq h θ (t - 1) < bt := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨s, rfl⟩
          rw [Nat.succ_sub_one]
          have h1 : 2 * bSeq h θ s ≤ (2 * h - 1) * bSeq h θ s := Nat.mul_le_mul_right _ (by omega)
          exact lt_of_le_of_lt h1 (bSeq_lacunary (by omega) hθ s)
        have hbt_ge_prev : bSeq h θ (t - 1) ≤ bt :=
          (bSeq_strictMono hh hθ).monotone (Nat.sub_le t 1)
        have hdiff_mul :
            (h - 2 - S_eq.card) * bSeq h θ (t - 1) ≤ (h - 2 - S_eq.card) * bt :=
          Nat.mul_le_mul_left _ hbt_ge_prev
        have hbound_mid : S_eq.card * bt + (h - S_eq.card) * bSeq h θ (t - 1) ≤
            (h - 2) * bt + 2 * bSeq h θ (t - 1) := by
          zify [hcard_le2, hS_le, (by omega : 2 ≤ h)] at hdiff_mul ⊢
          linarith
        have hbt_sum : (h - 2) * bt + bt = (h - 1) * bt := by
          calc (h - 2) * bt + bt = (h - 2) * bt + 1 * bt := by rw [one_mul]
            _ = (h - 2 + 1) * bt := (add_mul _ _ _).symm
            _ = (h - 1) * bt := by rw [show h - 2 + 1 = h - 1 by omega]
        omega
  refine ⟨hw_ge_W₀, ⟨hw_W, hw_not_hB⟩, fun c' ⟨hc'Ω, hc'ne⟩ ↦ ?_⟩
  exact omega_gt_delta_of_lt_h_mul hh hθ ht1 hw_eq hw_hi hw_lt_succ hc'Ω hc'ne

private lemma erdos_condition4_b0 {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ) (α : ℝ)
    {b₁ : ℕ} (hb₁B : b₁ ∈ BSet h θ) (hb₁mod : b₁ % h = 0) (W₀ : ℕ) :
    ∃ w : ℕ, W₀ ≤ w ∧
      ∃ bTail : Fin (h - 1) → ℕ, (∀ i, bTail i ∈ BSet h θ) ∧ w = b₁ + ∑ i, bTail i ∧
        w ∈ uniqueCSummandSet h (BSet h θ ∪ CSet h θ α) (CSet h θ α) ∧
        ∀ c' ∈ omegaSet h (BSet h θ) (CSet h θ α) w, (1 / ((h : ℝ) + 1)) * (w : ℝ) < (c' : ℝ) := by
  obtain ⟨u, rfl⟩ := hb₁B
  obtain ⟨t, ht_gt, ht1, htB, htmod⟩ := exists_b1_gt hh hθ (max u W₀)
  have htu : u < t := by omega
  have hbu_lt_bt : bSeq h θ u < bSeq h θ t := bSeq_strictMono hh hθ htu
  have hbu_pos : 0 < bSeq h θ u := lt_of_lt_of_le (by omega) (bSeq_pos h θ u)
  have hbt_ge_t : t ≤ bSeq h θ t := (bSeq_strictMono hh hθ).id_le t
  let bt := bSeq h θ t
  have hbtm : bt % h = 1 := htmod
  let bTail : Fin (h - 1) → ℕ := fun _ ↦ bt
  have hsum_bt : ∑ i, bTail i = (h - 1) * bt := by simp [bTail, Finset.sum_const, smul_eq_mul]
  let w := bSeq h θ u + ∑ i, bTail i
  have hw_eq : w = bSeq h θ u + (h - 1) * bt := by dsimp [w]; rw [hsum_bt]
  have hw_ge_W₀ : W₀ ≤ w := by
    have h1 : bt ≤ (h - 1) * bt := Nat.le_mul_of_pos_left bt (by omega)
    omega
  have hw_hi : w < h * bt := by
    have h1 : (h - 1) * bt + bt = h * bt := by
      calc (h - 1) * bt + bt = (h - 1) * bt + 1 * bt := by rw [one_mul]
        _ = (h - 1 + 1) * bt := (add_mul _ _ _).symm
        _ = h * bt := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hw_lt_succ : w < bSeq h θ (t + 1) := by
    refine lt_bSeq_succ_of_lt_two_h_sub_one_mul hh hθ ?_
    have hmul : h * bt ≤ (2 * h - 1) * bt := Nat.mul_le_mul_right bt (by omega)
    exact lt_of_lt_of_le hw_hi hmul
  have hw_mem_A : w ∈ h • ASet h θ α := by
    rw [show w = (∑ i, bTail i) + bSeq h θ u by dsimp [w]; rw [add_comm]]
    exact add_sum_mem_nsmul (by omega) (fun _ ↦ Or.inl (bSeq_mem_BSet h θ t))
      (Or.inl (bSeq_mem_BSet h θ u))
  have hw_mod : w % h = h - 1 := by
    rw [hw_eq]
    simp only [Nat.add_mod, hb₁mod, zero_add, Nat.mul_mod, hbtm, mul_one, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hw_W : w ∈ uniqueCSummandSet h (BSet h θ ∪ CSet h θ α) (CSet h θ α) := by
    simpa [ASet_def] using mem_uniqueCSummandSet_of_mod_eq_sub_one hh θ α hw_mem_A hw_mod
  refine ⟨w, hw_ge_W₀, bTail, fun _ ↦ bSeq_mem_BSet h θ t, rfl, hw_W, fun c' hc'Ω ↦ ?_⟩
  refine omega_gt_delta_of_lt_h_mul hh hθ ht1 (by omega : w = (h - 1) * bt + bSeq h θ u)
    hw_hi hw_lt_succ hc'Ω ?_
  intro heq
  exact Set.disjoint_left.mp (disjoint_BSet_CSet h θ α) (heq ▸ bSeq_mem_BSet h θ u) hc'Ω.1

private lemma erdos_condition4_b1_cofinal {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    {α : ℝ} (hα0 : 0 < α) (hαh : α < 1 / (h : ℝ))
    {b₁ : ℕ} (hb₁B : b₁ ∈ BSet h θ) (hb₁mod : b₁ % h = 1) (E : Finset ℕ) (W₀ : ℕ) :
    ∃ w : ℕ, W₀ ≤ w ∧
      ∃ (bTail : Fin (h - 2) → ℕ) (c : ℕ),
        (∀ i, bTail i ∈ BSet h θ) ∧ c ∈ CSet h θ α ∧ c ∉ E ∧ w = b₁ + (∑ i, bTail i) + c ∧
        w ∈ uniqueCSummandSet h (BSet h θ ∪ CSet h θ α) (CSet h θ α) \ h • BSet h θ ∧
        ∀ c' ∈ omegaSet h (BSet h θ) (CSet h θ α) w \ {c},
          (1 / ((h : ℝ) + 1)) * (w : ℝ) < (c' : ℝ) := by
  obtain ⟨u, rfl⟩ := hb₁B
  obtain ⟨T₀, hT₀⟩ := exists_c_in_CSet_Ioo hh hθ hα0 hαh u
  let K : ℕ := max (max u T₀) (max W₀ (E.sup id + bSeq h θ u + 1))
  obtain ⟨t, ht_gt, _, htB, htmod⟩ := exists_b1_gt hh hθ K
  have htu : u < t := by omega
  have htT₀ : T₀ ≤ t := by omega
  have hbu_lt_bt : bSeq h θ u < bSeq h θ t := bSeq_strictMono hh hθ htu
  have hbt_ge_t : t ≤ bSeq h θ t := (bSeq_strictMono hh hθ).id_le t
  obtain ⟨c, hcC, hc_lo, hc_hi⟩ := hT₀ t htT₀
  let bt := bSeq h θ t
  have hbtm : bt % h = 1 := htmod
  have hc_not_E : c ∉ E := fun hcE ↦ by
    have hle : c ≤ E.sup id := Finset.le_sup (f := id) hcE
    dsimp [K] at ht_gt
    omega
  let bTail : Fin (h - 2) → ℕ := fun _ ↦ bt
  have hsum_bt : ∑ i, bTail i = (h - 2) * bt := by simp [bTail, Finset.sum_const, smul_eq_mul]
  let w := bSeq h θ u + (∑ i, bTail i) + c
  have hw_eq : w = bSeq h θ u + (h - 2) * bt + c := by dsimp [w]; rw [hsum_bt]
  have hw_ge_W₀ : W₀ ≤ w := by
    have h1 : bt ≤ (h - 2) * bt := Nat.le_mul_of_pos_left bt (by omega)
    omega
  have hw_lo : h * bt < w := by
    have h1 : (h - 2) * bt + 2 * bt = h * bt := by
      calc (h - 2) * bt + 2 * bt = (h - 2 + 2) * bt := (add_mul _ _ _).symm
        _ = h * bt := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hw_hi : w < (h + 1) * bt := by
    have h1 : (h - 2) * bt + 3 * bt = (h + 1) * bt := by
      calc (h - 2) * bt + 3 * bt = (h - 2 + 3) * bt := (add_mul _ _ _).symm
        _ = (h + 1) * bt := by rw [show h - 2 + 3 = h + 1 by omega]
    omega
  have hw_lt_succ : w < bSeq h θ (t + 1) := by
    refine lt_bSeq_succ_of_lt_two_h_sub_one_mul hh hθ ?_
    have hmul : (h + 1) * bt ≤ (2 * h - 1) * bt := Nat.mul_le_mul_right bt (by omega)
    exact lt_of_lt_of_le hw_hi hmul
  have hw_mem_A : w ∈ h • ASet h θ α := by
    let f : Fin (h - 1) → ℕ := fun i ↦ if i.1 = 0 then bSeq h θ u else bt
    have hsum_f : ∑ i : Fin (h - 1), f i = bSeq h θ u + (h - 2) * bt := by
      let i₀ : Fin (h - 1) := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
      have hi₀ : f i₀ = bSeq h θ u := by simp [f, i₀]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, f j = (h - 2) * bt := by
        have hcongr : ∑ j ∈ Finset.univ.erase i₀, f j = ∑ _j ∈ Finset.univ.erase i₀, bt := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjne : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
          simp [f, hjne]
        rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin]
        rfl
      rw [hi₀, hrest]
    have hfA : ∀ i : Fin (h - 1), f i ∈ ASet h θ α := fun i ↦ by
      dsimp [f]
      split_ifs
      · exact Or.inl (bSeq_mem_BSet h θ u)
      · exact Or.inl (bSeq_mem_BSet h θ t)
    have hmem := add_sum_mem_nsmul (by omega : 1 ≤ h) hfA (Or.inr hcC)
    rwa [hsum_f, ← hw_eq] at hmem
  have hw_mod : w % h = h - 1 := by
    have hcm : c % h = 0 := CSet_mod_eq_zero hcC
    have hmul_mod : ((h - 2) * bt) % h = h - 2 := by
      rw [Nat.mul_mod, hbtm, mul_one, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hw_eq, Nat.add_mod, hcm, add_zero, Nat.mod_mod, Nat.add_mod, hb₁mod, hmul_mod]
    have hsum1 : 1 + (h - 2) = h - 1 := by omega
    rw [hsum1]
    exact Nat.mod_eq_of_lt (by omega)
  have hw_W : w ∈ uniqueCSummandSet h (BSet h θ ∪ CSet h θ α) (CSet h θ α) := by
    simpa [ASet_def] using mem_uniqueCSummandSet_of_mod_eq_sub_one hh θ α hw_mem_A hw_mod
  have hw_not_hB : w ∉ h • BSet h θ := by
    intro hmem
    obtain ⟨a, haB, hasum⟩ := Set.mem_nsmul_iff_fin.mp hmem
    have ha_le : ∀ i : Fin h, a i ≤ bt := fun i ↦ by
      have hle : a i ≤ w := by
        rw [← hasum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact idx_le_of_bSeq_lt_succ hh hθ (haB i) (lt_of_le_of_lt hle hw_lt_succ)
    have hsum_le : w ≤ h * bt := by
      rw [← hasum]
      calc ∑ i : Fin h, a i ≤ ∑ _i : Fin h, bt := Finset.sum_le_sum fun i _ ↦ ha_le i
        _ = h * bt := by simp [Finset.sum_const, smul_eq_mul]
    omega
  refine ⟨w, hw_ge_W₀, bTail, c, fun _ ↦ bSeq_mem_BSet h θ t, hcC, hc_not_E, rfl,
    ⟨hw_W, hw_not_hB⟩, fun c' ⟨hc'Ω, _⟩ ↦ ?_⟩
  obtain ⟨_, hc'w, hc'mem⟩ := hc'Ω
  obtain ⟨a', ha'B, ha'sum⟩ := Set.mem_nsmul_iff_fin.mp hc'mem
  have ha'_le : ∀ i : Fin (h - 1), a' i ≤ bt := fun i ↦ by
    have hle : a' i ≤ w := by
      have h1 : a' i ≤ ∑ j, a' j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact idx_le_of_bSeq_lt_succ hh hθ (ha'B i) (lt_of_le_of_lt hle hw_lt_succ)
  have hsum_le : ∑ i : Fin (h - 1), a' i ≤ (h - 1) * bt := by
    calc ∑ i : Fin (h - 1), a' i ≤ ∑ _i : Fin (h - 1), bt :=
        Finset.sum_le_sum fun i _ ↦ ha'_le i
      _ = (h - 1) * bt := by simp [Finset.sum_const, smul_eq_mul]
  have hbt_lt_c' : bt < c' := by
    have h1 : (h - 1) * bt + bt = h * bt := by
      calc (h - 1) * bt + bt = (h - 1) * bt + 1 * bt := by rw [one_mul]
        _ = (h - 1 + 1) * bt := (add_mul _ _ _).symm
        _ = h * bt := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hw_real : (w : ℝ) < ((h : ℝ) + 1) * (bt : ℝ) := by exact_mod_cast hw_hi
  have hc'_real : (bt : ℝ) < (c' : ℝ) := by exact_mod_cast hbt_lt_c'
  have hhpos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have hw_div : (1 / ((h : ℝ) + 1)) * (w : ℝ) < (bt : ℝ) := by
    rw [one_div_mul_eq_div, div_lt_iff₀ hhpos]
    linarith
  exact hw_div.trans hc'_real

/-- Full verification of `ErdosNathansonHypotheses` for `BSet h θ`, `CSet h θ α`, `bSeq h θ`,
and `δ = 1 / (h + 1)`. -/
theorem erdosNathansonHypotheses_ASet {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    {α : ℝ} (hα0 : 0 < α) (hαh : α < 1 / (h : ℝ)) :
    ErdosNathansonHypotheses h (BSet h θ) (CSet h θ α) (bSeq h θ) (1 / ((h : ℝ) + 1)) := by
  have hbasis : (BSet h θ ∪ CSet h θ α).IsAsymptoticBasisOfOrder h := by
    rw [Set.isAsymptoticBasisOfOrder_iff]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_disjointRepCount hh hθ hα0 hαh).eventually (Filter.eventually_ge_atTop 1))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨ℱ, hℱ, hℱcard⟩ := exists_isDisjointRepFamily_card_eq h (BSet h θ) (CSet h θ α) n
    have hne : ℱ.Nonempty := Finset.card_pos.mp (by have := hN n hn; omega)
    obtain ⟨p, hp⟩ := hne
    obtain ⟨hpB, hpcard, hpC, hpsum⟩ := hℱ.1 p hp
    let e := p.1.orderEmbOfFin hpcard
    have he_sum : ∑ i, e i = ∑ x ∈ p.1, x := by
      refine Finset.sum_bij (fun (i : Fin (h - 1)) _ ↦ e i)
        (fun i _ ↦ Finset.orderEmbOfFin_mem p.1 hpcard i)
        (fun i₁ _ i₂ _ hij ↦ e.injective hij)
        (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
      have hmem : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      obtain ⟨i, rfl⟩ := hmem
      exact ⟨i, Finset.mem_univ i, rfl⟩
    have hmem := add_sum_mem_nsmul (S := BSet h θ ∪ CSet h θ α) (by omega : 1 ≤ h)
      (fun i ↦ Or.inl (hpB (Finset.orderEmbOfFin_mem p.1 hpcard i))) (Or.inr hpC)
    rwa [he_sum, hpsum] at hmem
  refine ⟨by omega, disjoint_BSet_CSet h θ α, hbasis, by positivity, ?_,
    bSeq_strictMono hh hθ, (BSet_def h θ).symm, bSeq_lacunary_2h_sub_2 hh hθ,
    tendsto_disjointRepCount hh hθ hα0 hαh, erdos_condition3 hh hθ, fun b₁ hb₁B W₀ ↦ ?_⟩
  · rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : (1 : ℕ) < h + 1)
  · obtain ⟨u, rfl⟩ := hb₁B
    rcases bSeq_mod_zero_or_one hh θ u with hb0 | hb1
    · obtain ⟨w, hwW₀, bTail, hbTailB, hw_eq, hwW, hwΩ⟩ :=
        erdos_condition4_b0 hh hθ α ⟨u, rfl⟩ hb0 W₀
      exact ⟨w, hwW₀, Or.inr ⟨bTail, hbTailB, hw_eq, hwW, hwΩ⟩⟩
    · obtain ⟨w, hwW₀, bTail, c, hbTailB, hcC, _, hw_eq, hwW, hwΩ⟩ :=
        erdos_condition4_b1_cofinal hh hθ hα0 hαh ⟨u, rfl⟩ hb1 ∅ W₀
      exact ⟨w, hwW₀, Or.inl ⟨bTail, c, hbTailB, hcC, hw_eq, hwW, hwΩ⟩⟩

/-- Cofinal strengthening of Condition (4)(a) for `(BSet h θ, CSet h θ α)` avoiding any finite
excluded subset `E : Finset ℕ`. -/
theorem hcond4_cofinal_ASet {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    {α : ℝ} (hα0 : 0 < α) (hαh : α < 1 / (h : ℝ)) :
    ∀ b₁ ∈ BSet h θ, ∀ E : Finset ℕ, ∀ W₀ : ℕ, ∃ w : ℕ, W₀ ≤ w ∧
      ((∃ (bTail : Fin (h - 2) → ℕ) (c : ℕ),
          (∀ i, bTail i ∈ BSet h θ) ∧ c ∈ CSet h θ α ∧ c ∉ E ∧ w = b₁ + (∑ i, bTail i) + c ∧
          w ∈ uniqueCSummandSet h (BSet h θ ∪ CSet h θ α) (CSet h θ α) \ h • BSet h θ ∧
          ∀ c' ∈ omegaSet h (BSet h θ) (CSet h θ α) w \ {c},
            (1 / ((h : ℝ) + 1)) * (w : ℝ) < (c' : ℝ)) ∨
       (∃ (bTail : Fin (h - 1) → ℕ),
          (∀ i, bTail i ∈ BSet h θ) ∧ w = b₁ + (∑ i, bTail i) ∧
          w ∈ uniqueCSummandSet h (BSet h θ ∪ CSet h θ α) (CSet h θ α) ∧
          ∀ c' ∈ omegaSet h (BSet h θ) (CSet h θ α) w,
            (1 / ((h : ℝ) + 1)) * (w : ℝ) < (c' : ℝ))) := by
  intro b₁ hb₁B E W₀
  obtain ⟨u, rfl⟩ := hb₁B
  rcases bSeq_mod_zero_or_one hh θ u with hb0 | hb1
  · obtain ⟨w, hwW₀, bTail, hbTailB, hw_eq, hwW, hwΩ⟩ :=
      erdos_condition4_b0 hh hθ α ⟨u, rfl⟩ hb0 W₀
    exact ⟨w, hwW₀, Or.inr ⟨bTail, hbTailB, hw_eq, hwW, hwΩ⟩⟩
  · obtain ⟨w, hwW₀, bTail, c, hbTailB, hcC, hcE, hw_eq, hwW, hwΩ⟩ :=
      erdos_condition4_b1_cofinal hh hθ hα0 hαh ⟨u, rfl⟩ hb1 E W₀
    exact ⟨w, hwW₀, Or.inl ⟨bTail, c, hbTailB, hcC, hcE, hw_eq, hwW, hwΩ⟩⟩

end HypothesesVerification

/-! ### 3. Proof of Theorem 1 -/

section Theorem1

private lemma prefixCount_BSet_le_const_log {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ) :
    ∃ C₀ > 0, ∀ᶠ x : ℝ in Filter.atTop,
      (prefixCount (BSet h θ) x : ℝ) ≤ C₀ * Real.log x := by
  refine ⟨2 / Real.log 2, div_pos two_pos (Real.log_pos (by norm_num)), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2, fun x hx ↦ ?_⟩
  have hb0 : 1 ≤ bSeq h θ 0 := le_trans (by omega) (bSeq_pos h θ 0)
  have hlac2 : ∀ i : ℕ, 2 * bSeq h θ i < bSeq h θ (i + 1) := fun i ↦
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * h - 1))
      (bSeq_lacunary (by omega) hθ i)
  have hlog := prefixCount_le_log_of_lacunary hb0 hlac2 x
  rw [← BSet_def] at hlog
  have hcnt_real : (prefixCount (BSet h θ) x : ℝ) ≤ (Nat.log 2 ⌊x⌋₊ : ℝ) + 1 := by
    exact_mod_cast hlog
  have hfl2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hpow_le : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x := by
    have hnat : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have hr : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnat
    push_cast at hr
    exact hr.trans (Nat.floor_le (by linarith))
  have hlog_pow : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow] at h1
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : ((Nat.log 2 ⌊x⌋₊ : ℝ) + 1) * Real.log 2 ≤ 2 * Real.log x := by linarith
  have hdiv : (Nat.log 2 ⌊x⌋₊ : ℝ) + 1 ≤ (2 / Real.log 2) * Real.log x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    exact hmul
  exact hcnt_real.trans hdiv

/-- **Theorem 1**: for every integer `h ≥ 3` and `0 < α < 1 / h`, there exists a
minimal asymptotic basis `A'` of order `h` having asymptotic density `d(A') = α`. -/
theorem theorem1 {h : ℕ} (hh : 3 ≤ h) {α : ℝ} (hα0 : 0 < α) (hαh : α < 1 / (h : ℝ)) :
    ∃ A' : Set ℕ, A'.IsMinAsymptoticBasisOfOrder h ∧
      ProbabilityTheory.HasAsymptoticDensity A' α := by
  have hθ : Irrational (Real.sqrt 2) := irrational_sqrt_two
  obtain ⟨C', hC'C, hmin', _, hd_fn⟩ := erdos_nathanson_pruning
    (erdosNathansonHypotheses_ASet hh hθ hα0 hαh)
    (hcond4_cofinal_ASet hh hθ hα0 hαh)
  have hd_diff : ProbabilityTheory.HasAsymptoticDensity (CSet h (Real.sqrt 2) α \ C') 0 :=
    hd_fn (prefixCount_BSet_le_const_log hh hθ)
  have hd_A : ProbabilityTheory.HasAsymptoticDensity (ASet h (Real.sqrt 2) α) α :=
    hasAsymptoticDensity_ASet hh hθ hα0 hαh
  have hdisj : Disjoint (BSet h (Real.sqrt 2) ∪ C') (CSet h (Real.sqrt 2) α \ C') := by
    rw [Set.disjoint_left]
    rintro x (hxB | hxC') ⟨hxC, hnotC'⟩
    · exact Set.disjoint_left.mp (disjoint_BSet_CSet h (Real.sqrt 2) α) hxB hxC
    · exact hnotC' hxC'
  have hunion : (BSet h (Real.sqrt 2) ∪ C') ∪ (CSet h (Real.sqrt 2) α \ C') =
      ASet h (Real.sqrt 2) α := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, ASet_def]
    tauto
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hd_diff hd_A
  have hd_A' : ProbabilityTheory.HasAsymptoticDensity (BSet h (Real.sqrt 2) ∪ C') α := by
    rw [ProbabilityTheory.hasAsymptoticDensity_iff]
    have heq : ∀ n : ℕ, ProbabilityTheory.natInitialDensity (BSet h (Real.sqrt 2) ∪ C') n =
        ProbabilityTheory.natInitialDensity (ASet h (Real.sqrt 2) α) n -
          ProbabilityTheory.natInitialDensity (CSet h (Real.sqrt 2) α \ C') n := fun n ↦ by
      have h1 := ProbabilityTheory.natInitialDensity_union_disjoint hdisj n
      rw [hunion] at h1
      linarith
    simpa using Filter.Tendsto.congr' (Eventually.of_forall fun n ↦ (heq n).symm)
      (hd_A.sub hd_diff)
  exact ⟨BSet h (Real.sqrt 2) ∪ C', hmin', hd_A'⟩

end Theorem1

end Papers.arxiv_2609_08706

end
