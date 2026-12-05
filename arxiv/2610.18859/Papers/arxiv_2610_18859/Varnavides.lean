module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dahia, "Szemerédi's theorem with
   random differences and Arithmetic Kakeya", arXiv:2610.18859,
   https://arxiv.org/abs/2610.18859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18859.Defs

import PaperLib.Dynamics.NilfactorGowers.DenseSzemeredi

/-!
# Varnavides' Supersaturation Theorem for Arithmetic Progressions

This module formalizes Varnavides' supersaturation theorem (`varnavides`) for $k$-term arithmetic
progressions in dense subsets of $[n] = \{1, \dots, n\}$, as used in Gabriel Dahia's
*Szemerédi's theorem with random differences and Arithmetic Kakeya* (`arXiv:2610.18859v1`), under
standard Lean axioms:

1. **Varnavides' supersaturation theorem (`varnavides`)**: deduced from the finitary Szemerédi
   theorem (`Dynamics.szemeredi_nat`) by double-counting intersections of $S \subseteq [n]$ with
   short $M$-term progressions of step $b \le B \asymp (\delta / M) n$ and bounding fiber
   multiplicities via `arithProgFinset_eq_iff`, together with its induced progression-hypergraph
   formulation (`varnavides_arithProgHypergraph`).
2. **Sharpness of $k \ge 2$ (`not_varnavides_one`)**: for $k = 1$, `#(arithProgsIn 1 S) = #S ≤ n`,
   so no quadratic lower bound $\varepsilon n^2$ with $\varepsilon > 0$ can hold for large $n$.
3. **Exact $k = 2$ counting and joint non-vacuity**: identification of `arithProgsIn 2 S` with
   `S.powersetCard 2`, the closed formula `#(arithProgsIn 2 S) = (#S).choose 2`, an explicit
   $\delta^2 n^2 / 4$ bound for $k = 2$ (`varnavides_two_explicit`), and construction of genuine
   $\delta$-dense witnesses in $[n]$ (`exists_dense_subset_arithProgsIn_ge`) for all $k \ge 2$ and
   $0 < \delta \le 1$.

## Main declarations

- `Papers.arxiv_2610_18859.varnavides`
- `Papers.arxiv_2610_18859.varnavides_arithProgHypergraph`
- `Papers.arxiv_2610_18859.not_varnavides_one`
- `Papers.arxiv_2610_18859.arithProgsIn_two_eq_powersetCard`,
  `Papers.arxiv_2610_18859.card_arithProgsIn_two`,
  `Papers.arxiv_2610_18859.varnavides_two_explicit`
- `Papers.arxiv_2610_18859.exists_dense_subset_arithProgsIn_ge`

## Source correspondence

- `main.tex`, Section 2, Theorem 2.1 (`\label{stmt:varnavides}`,
  lines 236–241): `varnavides`, `varnavides_arithProgHypergraph`, `not_varnavides_one`,
  `varnavides_two_explicit`, `exists_dense_subset_arithProgsIn_ge`.

## Formalization Notes

- In `arXiv:2610.18859v1`, Theorem 2.1 states $k \in \mathbb{N}$
  without explicitly writing $k \ge 2$. When $k$-term progressions in $S \subseteq [n]$ are counted
  as non-trivial progression subsets (`arithProgsIn k S`), the case $k = 1$ yields at most $n$
  singletons (`card_arithProgsIn_one`), refuting any $\varepsilon n^2$ lower bound for large $n$
  (`not_varnavides_one`). Theorem `varnavides` proves the sharp statement for all $k \ge 2$ (the
  paper only invokes it for $k \ge 3$ in the proof of Lemma 1.2).
-/

public section

open scoped Finset BigOperators

namespace Papers.arxiv_2610_18859

/-! ### Double-counting along rescaled $M$-term slices -/

private lemma card_sdiff_low_le (M b n : ℕ) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n) :
    #(S.filter fun s ↦ ¬ ((M - 1) * b + 1 ≤ s)) ≤ (M - 1) * b := by
  have hsub : S.filter (fun s ↦ ¬ ((M - 1) * b + 1 ≤ s)) ⊆ Finset.Icc 1 ((M - 1) * b) := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsS, hnot⟩
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (hS hsS)).1
    exact Finset.mem_Icc.mpr ⟨hs1, by omega⟩
  calc
    #(S.filter fun s ↦ ¬ ((M - 1) * b + 1 ≤ s)) ≤ #(Finset.Icc 1 ((M - 1) * b)) :=
      Finset.card_le_card hsub
    _ = (M - 1) * b := by simp [Nat.card_Icc]

private lemma mul_card_filter_mid_le_sum_apSlice (M b n : ℕ) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) :
    #(S.filter fun s ↦ (M - 1) * b + 1 ≤ s) * M ≤
      ∑ a ∈ Finset.Icc 1 n, #((Finset.range M).filter fun j ↦ a + j * b ∈ S) := by
  let S_mid : Finset ℕ := S.filter fun s ↦ (M - 1) * b + 1 ≤ s
  let T : ℕ → Finset ℕ := fun a ↦ (Finset.range M).filter fun j ↦ a + j * b ∈ S
  have hlhs : #(S_mid ×ˢ Finset.range M) = #S_mid * M := by
    rw [Finset.card_product, Finset.card_range]
  have hrhs : #((Finset.Icc 1 n).sigma T) = ∑ a ∈ Finset.Icc 1 n, #(T a) :=
    Finset.card_sigma (Finset.Icc 1 n) T
  rw [← hlhs, ← hrhs]
  refine Finset.card_le_card_of_injOn
    (fun p : ℕ × ℕ ↦ (⟨p.1 - p.2 * b, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
  · rintro ⟨s, j⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hsMid, hjRange⟩
    rcases Finset.mem_filter.mp hsMid with ⟨hsS, hsGe⟩
    have hsn : s ≤ n := (Finset.mem_Icc.mp (hS hsS)).2
    have hjLt : j < M := Finset.mem_range.mp hjRange
    have hjb : j * b ≤ (M - 1) * b := Nat.mul_le_mul_right b (by omega)
    rw [Finset.mem_coe, Finset.mem_sigma]
    dsimp only
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_filter.mpr ⟨hjRange, ?_⟩⟩
    have hadd : s - j * b + j * b = s := by omega
    rw [hadd]
    exact hsS
  · rintro ⟨s₁, j₁⟩ hp₁ ⟨s₂, j₂⟩ hp₂ hEq
    dsimp only at hEq
    have hjEq : j₁ = j₂ := congrArg Sigma.snd hEq
    have haEq : s₁ - j₁ * b = s₂ - j₂ * b := congrArg Sigma.fst hEq
    have hs₁Ge : (M - 1) * b + 1 ≤ s₁ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
    have hs₂Ge : (M - 1) * b + 1 ≤ s₂ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
    have hj₁Lt : j₁ < M := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
    have hj₁b : j₁ * b ≤ (M - 1) * b := Nat.mul_le_mul_right b (by omega)
    subst hjEq
    exact Prod.ext (by omega) rfl

private lemma step_good_starts_card_ge {M b B n : ℕ} (hM1 : 1 ≤ M) (hbB : b ≤ B)
    {δ : ℝ} (hδ : 0 < δ) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (hcard : δ * (n : ℝ) ≤ (#S : ℝ)) (hMB : (M : ℝ) * (B : ℝ) ≤ (δ / 2) * (n : ℝ)) :
    (δ / 4) * (n : ℝ) ≤
      (#((Finset.Icc 1 n).filter fun a ↦
        (δ / 4) * (M : ℝ) ≤ (#((Finset.range M).filter fun j ↦ a + j * b ∈ S) : ℝ)) : ℝ) := by
  let T : ℕ → Finset ℕ := fun a ↦ (Finset.range M).filter fun j ↦ a + j * b ∈ S
  let G : Finset ℕ := (Finset.Icc 1 n).filter fun a ↦ (δ / 4) * (M : ℝ) ≤ (#(T a) : ℝ)
  let S_mid : Finset ℕ := S.filter fun s ↦ (M - 1) * b + 1 ≤ s
  let S_low : Finset ℕ := S.filter fun s ↦ ¬ ((M - 1) * b + 1 ≤ s)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hpart : #S_mid + #S_low = #S :=
    Finset.card_filter_add_card_filter_not (fun s ↦ (M - 1) * b + 1 ≤ s)
  have hlow_nat : #S_low ≤ M * B :=
    (card_sdiff_low_le M b n hS).trans (Nat.mul_le_mul (Nat.sub_le M 1) hbB)
  have hlow_real : (#S_low : ℝ) ≤ (δ / 2) * (n : ℝ) := by
    have hcast : (#S_low : ℝ) ≤ (M : ℝ) * (B : ℝ) := by exact_mod_cast hlow_nat
    exact hcast.trans hMB
  have hmid_real : (δ / 2) * (n : ℝ) ≤ (#S_mid : ℝ) := by
    have hpart_real : (#S_mid : ℝ) + (#S_low : ℝ) = (#S : ℝ) := by exact_mod_cast hpart
    linarith
  have hsum_ge : (δ / 2) * (n : ℝ) * (M : ℝ) ≤ ∑ a ∈ Finset.Icc 1 n, (#(T a) : ℝ) := by
    have hnat := mul_card_filter_mid_le_sum_apSlice M b n hS
    have hcast : (#S_mid : ℝ) * (M : ℝ) ≤ ∑ a ∈ Finset.Icc 1 n, (#(T a) : ℝ) := by
      exact_mod_cast hnat
    exact (mul_le_mul_of_nonneg_right hmid_real hM_pos.le).trans hcast
  have hsplit : ∑ a ∈ Finset.Icc 1 n, (#(T a) : ℝ) =
      (∑ a ∈ G, (#(T a) : ℝ)) +
        ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ ¬ (δ / 4) * (M : ℝ) ≤ (#(T a) : ℝ)),
          (#(T a) : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n)
      (fun a ↦ (δ / 4) * (M : ℝ) ≤ (#(T a) : ℝ)) (fun a ↦ (#(T a) : ℝ))).symm
  have hup_good : ∑ a ∈ G, (#(T a) : ℝ) ≤ (#G : ℝ) * (M : ℝ) := by
    calc
      ∑ a ∈ G, (#(T a) : ℝ) ≤ ∑ _a ∈ G, (M : ℝ) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hle : #(T a) ≤ M :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_range M)
        exact_mod_cast hle
      _ = (#G : ℝ) * (M : ℝ) := by simp [Finset.sum_const]
  have hup_bad :
      ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ ¬ (δ / 4) * (M : ℝ) ≤ (#(T a) : ℝ)),
          (#(T a) : ℝ) ≤
        (n : ℝ) * ((δ / 4) * (M : ℝ)) := by
    let B_bad : Finset ℕ :=
      (Finset.Icc 1 n).filter fun a ↦ ¬ (δ / 4) * (M : ℝ) ≤ (#(T a) : ℝ)
    calc
      ∑ a ∈ B_bad, (#(T a) : ℝ) ≤ ∑ _a ∈ B_bad, (δ / 4) * (M : ℝ) :=
        Finset.sum_le_sum fun a ha ↦ (not_le.mp (Finset.mem_filter.mp ha).2).le
      _ = (#B_bad : ℝ) * ((δ / 4) * (M : ℝ)) := by simp [Finset.sum_const]
      _ ≤ (n : ℝ) * ((δ / 4) * (M : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hle : #B_bad ≤ n :=
          (Finset.card_filter_le _ _).trans_eq (by simp [Nat.card_Icc])
        exact_mod_cast hle
  have hmul : (δ / 4) * (n : ℝ) * (M : ℝ) ≤ (#G : ℝ) * (M : ℝ) := by linarith
  exact le_of_mul_le_mul_right hmul hM_pos

/-! ### Varnavides' supersaturation theorem -/

/-- **Varnavides' theorem**: for every progression length $k \ge 2$ and density $\delta > 0$, there
exist $\varepsilon > 0$ and $n_0 \ge 1$ such that for all $n \ge n_0$, every subset
$S \subseteq [n]$ with $|S| \ge \delta n$ contains at least $\varepsilon n^2$ non-trivial $k$-term
arithmetic progressions. -/
theorem varnavides {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ {n : ℕ}, n₀ ≤ n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n →
        δ * (n : ℝ) ≤ (#S : ℝ) →
        ε * (n : ℝ) ^ 2 ≤ (#(arithProgsIn k S) : ℝ) := by
  obtain ⟨M, hM1, hsz⟩ := Dynamics.szemeredi_nat k hk (by positivity : 0 < δ / 4)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let ε : ℝ := δ ^ 2 / (16 * (M : ℝ) ^ 3)
  let n₀ : ℕ := max 1 ⌈(4 * (M : ℝ)) / δ⌉₊
  refine ⟨ε, by positivity, n₀, le_max_left 1 _, ?_⟩
  intro n hn S hS hcard
  let α : ℝ := δ / (4 * (M : ℝ))
  have hα_pos : 0 < α := by positivity
  have hn_ceil : ⌈(4 * (M : ℝ)) / δ⌉₊ ≤ n := (le_max_right 1 _).trans hn
  have hn_ge : (4 * (M : ℝ)) / δ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn_ceil)
  have hαn_ge_one : 1 ≤ α * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn_ge hα_pos.le
    have hcancel : α * ((4 * (M : ℝ)) / δ) = 1 := by
      dsimp only [α]
      field_simp [hδ.ne', hM_pos.ne']
    rwa [hcancel] at hmul
  let B : ℕ := ⌊(δ / (2 * (M : ℝ))) * (n : ℝ)⌋₊
  have h2α : (δ / (2 * (M : ℝ))) * (n : ℝ) = 2 * (α * (n : ℝ)) := by
    dsimp only [α]
    ring
  have hB_ge : α * (n : ℝ) ≤ (B : ℝ) := by
    have hlt : 2 * (α * (n : ℝ)) - 1 < (B : ℝ) := by
      rw [← h2α]
      exact Nat.sub_one_lt_floor _
    linarith
  have hB_le : (B : ℝ) ≤ (δ / (2 * (M : ℝ))) * (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hMB : (M : ℝ) * (B : ℝ) ≤ (δ / 2) * (n : ℝ) := by
    calc
      (M : ℝ) * (B : ℝ) ≤ (M : ℝ) * ((δ / (2 * (M : ℝ))) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hB_le hM_pos.le
      _ = (δ / 2) * (n : ℝ) := by
        field_simp [hM_pos.ne']
  let T : ℕ → ℕ → Finset ℕ := fun b a ↦ (Finset.range M).filter fun j ↦ a + j * b ∈ S
  let G : ℕ → Finset ℕ := fun b ↦
    (Finset.Icc 1 n).filter fun a ↦ (δ / 4) * (M : ℝ) ≤ (#(T b a) : ℝ)
  let Ω : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 B).sigma G
  have hΩ_ge : (δ ^ 2 / (16 * (M : ℝ))) * (n : ℝ) ^ 2 ≤ (#Ω : ℝ) := by
    have hsum : (B : ℝ) * ((δ / 4) * (n : ℝ)) ≤ (#Ω : ℝ) := by
      have hcardΩ : (#Ω : ℝ) = ∑ b ∈ Finset.Icc 1 B, (#(G b) : ℝ) := by
        rw [Finset.card_sigma, Nat.cast_sum]
      rw [hcardΩ]
      calc
        (B : ℝ) * ((δ / 4) * (n : ℝ)) = ∑ _b ∈ Finset.Icc 1 B, (δ / 4) * (n : ℝ) := by
          simp [Finset.sum_const, Nat.card_Icc]
        _ ≤ ∑ b ∈ Finset.Icc 1 B, (#(G b) : ℝ) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          exact step_good_starts_card_ge hM1 (Finset.mem_Icc.mp hb).2 hδ hS hcard hMB
    calc
      (δ ^ 2 / (16 * (M : ℝ))) * (n : ℝ) ^ 2 = (α * (n : ℝ)) * ((δ / 4) * (n : ℝ)) := by
        dsimp only [α]
        ring
      _ ≤ (B : ℝ) * ((δ / 4) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hB_ge (by positivity)
      _ ≤ (#Ω : ℝ) := hsum
  have hap_ex : ∀ p ∈ Ω, ∃ a₀ d₀ : ℕ, 0 < d₀ ∧ ∀ i < k, a₀ + i * d₀ ∈ T p.1 p.2 := by
    intro p hp
    have hpG : p.2 ∈ G p.1 := (Finset.mem_sigma.mp hp).2
    exact hsz le_rfl (T p.1 p.2) (Finset.filter_subset _ _) (Finset.mem_filter.mp hpG).2
  classical
  let a₀ : (Σ _ : ℕ, ℕ) → ℕ := fun p ↦ if h : p ∈ Ω then (hap_ex p h).choose else 0
  let d₀ : (Σ _ : ℕ, ℕ) → ℕ := fun p ↦
    if h : p ∈ Ω then (hap_ex p h).choose_spec.choose else 1
  have hd₀_pos : ∀ p ∈ Ω, 0 < d₀ p := fun p hp ↦ by
    simp only [d₀, hp, ↓reduceDIte]
    exact (hap_ex p hp).choose_spec.choose_spec.1
  have hap_mem : ∀ p ∈ Ω, ∀ i < k, a₀ p + i * d₀ p ∈ T p.1 p.2 := fun p hp i hi ↦ by
    simp only [a₀, d₀, hp, ↓reduceDIte]
    exact (hap_ex p hp).choose_spec.choose_spec.2 i hi
  have ha₀_lt : ∀ p ∈ Ω, a₀ p < M := fun p hp ↦ by
    have h0 := hap_mem p hp 0 (by omega)
    simp only [zero_mul, add_zero] at h0
    exact Finset.mem_range.mp (Finset.mem_filter.mp h0).1
  have hd₀_lt : ∀ p ∈ Ω, d₀ p < M := fun p hp ↦ by
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (hap_mem p hp 1 (by omega))).1
    omega
  have hΩ_le : #Ω ≤ #(arithProgsIn k S) * M ^ 2 := by
    have hprod_card :
        #(arithProgsIn k S ×ˢ (Finset.univ : Finset (Fin M × Fin M))) =
          #(arithProgsIn k S) * M ^ 2 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      ring
    rw [← hprod_card]
    refine Finset.card_le_card_of_injOn
      (fun p : Σ _ : ℕ, ℕ ↦
        if h : p ∈ Ω then
          (arithProgFinset k (p.2 + a₀ p * p.1) (d₀ p * p.1),
            (⟨a₀ p, ha₀_lt p h⟩, ⟨d₀ p, hd₀_lt p h⟩))
        else (∅, (⟨0, hM1⟩, ⟨0, hM1⟩))) ?_ ?_
    · intro p hp
      have hpΩ : p ∈ Ω := hp
      simp only [hpΩ, ↓reduceDIte]
      have hb_pos : 0 < p.1 := by
        have hb1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hpΩ).1).1
        omega
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨mem_arithProgsIn_iff.mpr ⟨?_, p.2 + a₀ p * p.1, d₀ p * p.1,
        Nat.mul_pos (hd₀_pos p hpΩ) hb_pos, rfl⟩, Finset.mem_univ _⟩
      refine arithProgFinset_subset_iff.mpr fun i hi ↦ ?_
      have hmem := (Finset.mem_filter.mp (hap_mem p hpΩ i hi)).2
      have hring : p.2 + a₀ p * p.1 + i * (d₀ p * p.1) = p.2 + (a₀ p + i * d₀ p) * p.1 := by
        ring
      rw [hring]
      exact hmem
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1Ω : p₁ ∈ Ω := hp₁
      have h2Ω : p₂ ∈ Ω := hp₂
      simp only [h1Ω, h2Ω, ↓reduceDIte] at hEq
      have hP : arithProgFinset k (p₁.2 + a₀ p₁ * p₁.1) (d₀ p₁ * p₁.1) =
          arithProgFinset k (p₂.2 + a₀ p₂ * p₂.1) (d₀ p₂ * p₂.1) :=
        congrArg Prod.fst hEq
      have ha₀_eq : a₀ p₁ = a₀ p₂ := congrArg (fun z ↦ z.2.1.val) hEq
      have hd₀_eq : d₀ p₁ = d₀ p₂ := congrArg (fun z ↦ z.2.2.val) hEq
      have hb₁_pos : 0 < p₁.1 := by
        have hb1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp h1Ω).1).1
        omega
      have hb₂_pos : 0 < p₂.1 := by
        have hb2 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp h2Ω).1).1
        omega
      rcases (arithProgFinset_eq_iff hk
          (Nat.mul_pos (hd₀_pos p₁ h1Ω) hb₁_pos)
          (Nat.mul_pos (hd₀_pos p₂ h2Ω) hb₂_pos)).mp hP with ⟨hstart, hstep⟩
      rw [hd₀_eq] at hstep
      have hb_eq : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_left (hd₀_pos p₂ h2Ω) hstep
      rw [ha₀_eq, hb_eq] at hstart
      have ha_eq : p₁.2 = p₂.2 := Nat.add_right_cancel hstart
      rcases p₁ with ⟨b₁, a₁⟩
      rcases p₂ with ⟨b₂, a₂⟩
      dsimp only at hb_eq ha_eq
      subst hb_eq ha_eq
      rfl
  have hΩ_le_real : (#Ω : ℝ) ≤ (#(arithProgsIn k S) : ℝ) * (M : ℝ) ^ 2 := by
    exact_mod_cast hΩ_le
  have hmul : ε * (n : ℝ) ^ 2 * (M : ℝ) ^ 2 ≤ (#(arithProgsIn k S) : ℝ) * (M : ℝ) ^ 2 := by
    have hε_eq : ε * (n : ℝ) ^ 2 * (M : ℝ) ^ 2 = (δ ^ 2 / (16 * (M : ℝ))) * (n : ℝ) ^ 2 := by
      dsimp only [ε]
      field_simp [hM_pos.ne']
    rw [hε_eq]
    exact hΩ_ge.trans hΩ_le_real
  exact le_of_mul_le_mul_right hmul (by positivity)

/-- Induced hypergraph formulation of `varnavides`: for $k \ge 2$ and $\delta > 0$, every vertex
subset $U \subseteq [n]$ of `arithProgHypergraph k n` (`n ≥ n₀`) of size at least $\delta n$
induces at least $\varepsilon n^2$ hyperedges. -/
theorem varnavides_arithProgHypergraph {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ {n : ℕ}, n₀ ≤ n → ∀ U : Finset ↥(Finset.Icc 1 n),
        δ * (n : ℝ) ≤ (#U : ℝ) →
        ε * (n : ℝ) ^ 2 ≤ (#((arithProgHypergraph k n).induce U).edges : ℝ) := by
  obtain ⟨ε, hε, n₀, hn₀, hvar⟩ := varnavides hk hδ
  refine ⟨ε, hε, n₀, hn₀, fun {n} hn U hcard ↦ ?_⟩
  let S : Finset ℕ := U.map (Function.Embedding.subtype _)
  have hS : S ⊆ Finset.Icc 1 n := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
    exact u.2
  have hcardS : δ * (n : ℝ) ≤ (#S : ℝ) := by
    simpa [S] using hcard
  rw [card_induce_arithProgHypergraph_edges]
  exact hvar hn S hS hcardS

/-! ### Sharpness at $k = 1$, explicit $k = 2$ bound, and intended-domain non-vacuity -/

/-- Varnavides' quadratic lower bound fails at $k = 1$: even at density $\delta = 1/2$, no
$\varepsilon > 0$ can bound `#(arithProgsIn 1 S)` below by $\varepsilon n^2$ for all large $n$,
because `#(arithProgsIn 1 [n]) = n`. -/
theorem not_varnavides_one :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ {n : ℕ}, max 1 n₀ ≤ n →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → (1 / 2 : ℝ) * (n : ℝ) ≤ (#S : ℝ) →
        ε * (n : ℝ) ^ 2 ≤ (#(arithProgsIn 1 S) : ℝ) := by
  rintro ⟨ε, hε, n₀, h⟩
  let n : ℕ := max (max 1 n₀) (⌈1 / ε⌉₊ + 1)
  have hn_max : max 1 n₀ ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := (le_max_left 1 n₀).trans hn_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ceil : ⌈1 / ε⌉₊ + 1 ≤ n := le_max_right _ _
  have hinv_lt : 1 / ε < (n : ℝ) := by
    calc
      1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      _ < (⌈1 / ε⌉₊ : ℝ) + 1 := lt_add_one _
      _ ≤ (n : ℝ) := by exact_mod_cast hn_ceil
  have h1_lt : 1 < ε * (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hinv_lt hε
    have hcancel : ε * (1 / ε) = 1 := by field_simp [hε.ne']
    rwa [hcancel] at hmul
  have hn_lt_sq : (n : ℝ) < ε * (n : ℝ) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right h1_lt hn_pos
    simpa [sq, mul_assoc] using hmul
  have hIcc_card : #(Finset.Icc 1 n) = n := by simp [Nat.card_Icc]
  have hdense : (1 / 2 : ℝ) * (n : ℝ) ≤ (#(Finset.Icc 1 n) : ℝ) := by
    rw [hIcc_card]
    linarith
  have hle := h hn_max (Finset.Icc 1 n) Finset.Subset.rfl hdense
  rw [card_arithProgsIn_one, hIcc_card] at hle
  linarith

/-- Non-trivial $2$-term arithmetic progressions in $S \subseteq \mathbb{N}$ coincide with the
$2$-element subsets of $S$. -/
theorem arithProgsIn_two_eq_powersetCard (S : Finset ℕ) :
    arithProgsIn 2 S = S.powersetCard 2 := by
  ext P
  rw [mem_arithProgsIn_iff, Finset.mem_powersetCard]
  refine ⟨fun ⟨hPS, hAP⟩ ↦ ⟨hPS, hAP.card_eq⟩, fun ⟨hPS, hcard⟩ ↦ ⟨hPS, ?_⟩⟩
  rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · refine ⟨x, y - x, by omega, ?_⟩
    rw [arithProgFinset_two_left]
    have hadd : x + (y - x) = y := by omega
    rw [hadd]
  · refine ⟨y, x - y, by omega, ?_⟩
    rw [arithProgFinset_two_left, Finset.pair_comm]
    have hadd : y + (x - y) = x := by omega
    rw [hadd]

/-- Every finite subset $S \subseteq \mathbb{N}$ contains exactly $\binom{|S|}{2}$ non-trivial
$2$-term arithmetic progressions. -/
theorem card_arithProgsIn_two (S : Finset ℕ) :
    #(arithProgsIn 2 S) = (#S).choose 2 := by
  rw [arithProgsIn_two_eq_powersetCard, Finset.card_powersetCard]

/-- Explicit $k = 2$ Varnavides bound: for every $\delta > 0$, $n \ge \max(1, \lceil 2/\delta
\rceil)$, and $S \subseteq \mathbb{N}$ with $|S| \ge \delta n$, the set $S$ contains at least
$(\delta^2 / 4) n^2$ non-trivial $2$-term arithmetic progressions. -/
theorem varnavides_two_explicit {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : max 1 ⌈2 / δ⌉₊ ≤ n) {S : Finset ℕ} (hcard : δ * (n : ℝ) ≤ (#S : ℝ)) :
    (δ ^ 2 / 4) * (n : ℝ) ^ 2 ≤ (#(arithProgsIn 2 S) : ℝ) := by
  have hn_ceil : ⌈2 / δ⌉₊ ≤ n := (le_max_right 1 _).trans hn
  have hn_ge : 2 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_ceil)
  have h2_le_real : (2 : ℝ) ≤ (#S : ℝ) := by
    have hmul : δ * (2 / δ) ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge hδ.le
    have hcancel : δ * (2 / δ) = 2 := by field_simp [hδ.ne']
    rw [hcancel] at hmul
    exact hmul.trans hcard
  have h2_le : 2 ≤ #S := by exact_mod_cast h2_le_real
  have hchoose_nat : #S ^ 2 ≤ 4 * (#S).choose 2 := by
    have htwo : 2 * (#S).choose 2 = #S * (#S - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self #S).two_dvd]
    have hsub : #S + (#S - 2) = 2 * (#S - 1) := by omega
    nlinarith
  have hchoose_real : (#S : ℝ) ^ 2 ≤ 4 * ((#S).choose 2 : ℝ) := by exact_mod_cast hchoose_nat
  rw [card_arithProgsIn_two]
  have hsq : (δ * (n : ℝ)) ^ 2 ≤ (#S : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcard 2
  linarith

/-- Joint non-vacuity of `varnavides`: for every $k \ge 2$ and $0 < \delta \le 1$, there exist
$\varepsilon > 0$ and $n_0 \ge 1$ such that every $n \ge n_0$ admits a subset $S \subseteq [n]$ of
asymptotic density $\delta$ ($\delta n \le |S| < \delta n + 1$) containing at least
$\varepsilon n^2 > 0$ non-trivial $k$-term arithmetic progressions. -/
theorem exists_dense_subset_arithProgsIn_ge {k : ℕ} (hk : 2 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ {n : ℕ}, n₀ ≤ n →
        ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ δ * (n : ℝ) ≤ (#S : ℝ) ∧
          (#S : ℝ) < δ * (n : ℝ) + 1 ∧
          ε * (n : ℝ) ^ 2 ≤ (#(arithProgsIn k S) : ℝ) ∧ 0 < #(arithProgsIn k S) := by
  obtain ⟨ε, hε, n₀, hn₀, hvar⟩ := varnavides hk hδ
  refine ⟨ε, hε, n₀, hn₀, fun {n} hn ↦ ?_⟩
  let m : ℕ := ⌈δ * (n : ℝ)⌉₊
  have hm_le : m ≤ n := by
    refine Nat.ceil_le.mpr ?_
    calc
      δ * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg n)
      _ = (n : ℝ) := one_mul _
  let S : Finset ℕ := Finset.Icc 1 m
  have hS_sub : S ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hm_le
  have hS_card : #S = m := by simp [S, Nat.card_Icc]
  have hS_ge : δ * (n : ℝ) ≤ (#S : ℝ) := by
    rw [hS_card]
    exact Nat.le_ceil _
  have hS_lt : (#S : ℝ) < δ * (n : ℝ) + 1 := by
    rw [hS_card]
    exact Nat.ceil_lt_add_one (by positivity)
  have hap_ge : ε * (n : ℝ) ^ 2 ≤ (#(arithProgsIn k S) : ℝ) := hvar hn S hS_sub hS_ge
  have hn1 : 1 ≤ n := hn₀.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hap_pos_real : (0 : ℝ) < (#(arithProgsIn k S) : ℝ) :=
    lt_of_lt_of_le (by positivity) hap_ge
  exact ⟨S, hS_sub, hS_ge, hS_lt, hap_ge, Nat.cast_pos.mp hap_pos_real⟩

end Papers.arxiv_2610_18859
