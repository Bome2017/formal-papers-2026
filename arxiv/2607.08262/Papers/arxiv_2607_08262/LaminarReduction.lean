module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Alex Turoczy,
   "Primal-Dual Online Algorithms for the Parking Permit Problem", arXiv:2607.08262,
   https://arxiv.org/abs/2607.08262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08262.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction from General Fractional PPP to Laminar Fractional PPP

This module formalizes Lemma 5 (`lem:laminarsufficient`) from Coester and Turoczy's *Primal-Dual
Online Algorithms for the Parking Permit Problem* (`arXiv:2607.08262`): for any fixed `K`, any
`ρ`-competitive online fractional algorithm for general PPP can be converted online into a
`ρ`-competitive online fractional algorithm for Laminar PPP (both against `optLaminarFrac` and
against `optLaminarInt`).

## Main definitions

* `Papers.arxiv_2607_08262.laminarExpandedSpec`: the expanded non-laminar permit catalog with
  durations `D'_k = 2^k · (D_k / D_0)` and unchanged costs `C'_k = C_k`.
* `Papers.arxiv_2607_08262.laminarSimAlg`: the online laminar fractional algorithm obtained by
  simulating a non-laminar algorithm on the mixed-radix sparse rain sequence `embedSeq`.

## Main results

* `Papers.arxiv_2607_08262.isLaminarFracCompetitive_of_isFracCompetitive`: Lemma 5
  (`lem:laminarsufficient`) against `optFrac` / `optLaminarFrac`.
* `Papers.arxiv_2607_08262.isLaminarFracCompetitiveAgainstInt_of_isFracCompetitiveAgainstInt`:
  Lemma 5 (`lem:laminarsufficient`) against `optInt` / `optLaminarInt`.
-/

public section

namespace Papers.arxiv_2607_08262

open scoped BigOperators

/-! ### Part 1: Normalized Durations, Expanded Spec, and Mixed-Radix Embedding `φ` -/

/-- Base duration `D_0` of a nonempty laminar catalog. -/
private def baseDur {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) : ℕ :=
  spec.duration ⟨0, hK⟩

private theorem baseDur_pos {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) :
    0 < baseDur hK spec :=
  spec.duration_pos ⟨0, hK⟩

private theorem baseDur_dvd {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) (k : Fin K) :
    baseDur hK spec ∣ spec.duration k :=
  spec.duration_dvd_of_le (Nat.zero_le k.val)

/-- Normalized duration `D̃_k = D_k / D_0`, so `D̃_0 = 1` and `D̃_k ∣ D̃_{k+1}`. -/
private def normDur {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) (k : Fin K) : ℕ :=
  spec.duration k / baseDur hK spec

private theorem normDur_mul_baseDur {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) (k : Fin K) :
    normDur hK spec k * baseDur hK spec = spec.duration k :=
  Nat.div_mul_cancel (baseDur_dvd hK spec k)

private theorem normDur_zero {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) :
    normDur hK spec ⟨0, hK⟩ = 1 :=
  Nat.div_self (baseDur_pos hK spec)

private theorem normDur_pos {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) (k : Fin K) :
    0 < normDur hK spec k := by
  have hmul := normDur_mul_baseDur hK spec k
  have hpos := spec.duration_pos k
  by_contra h0
  have hz : normDur hK spec k = 0 := by omega
  rw [hz, zero_mul] at hmul
  omega

private theorem normDur_dvd_of_le {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    {k₁ k₂ : Fin K} (h : k₁.val ≤ k₂.val) : normDur hK spec k₁ ∣ normDur hK spec k₂ := by
  have hdvd := spec.duration_dvd_of_le h
  rw [← normDur_mul_baseDur hK spec k₁, ← normDur_mul_baseDur hK spec k₂] at hdvd
  exact (mul_dvd_mul_iff_right (Nat.ne_of_gt (baseDur_pos hK spec))).mp hdvd

private theorem normDur_le_of_le {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    {k₁ k₂ : Fin K} (h : k₁.val ≤ k₂.val) : normDur hK spec k₁ ≤ normDur hK spec k₂ :=
  Nat.le_of_dvd (normDur_pos hK spec k₂) (normDur_dvd_of_le hK spec h)

/-- Expanded non-laminar permit catalog (`D'_k = 2^k · D̃_k`, `C'_k = C_k`) used in Lemma 5. -/
def laminarExpandedSpec {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) : PermitSpec K where
  duration k := 2 ^ k.val * normDur hK spec k
  cost k := spec.cost k
  duration_pos k := Nat.mul_pos (Nat.two_pow_pos k.val) (normDur_pos hK spec k)
  cost_pos k := spec.cost_pos k

private theorem expandedDur_zero {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) :
    (laminarExpandedSpec hK spec).duration ⟨0, hK⟩ = 1 := by
  simp [laminarExpandedSpec, normDur_zero]

private theorem expandedDur_succ {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    (k : Fin K) (hk : k.val + 1 < K) :
    (laminarExpandedSpec hK spec).duration ⟨k.val + 1, hk⟩ =
      2 * (normDur hK spec ⟨k.val + 1, hk⟩ / normDur hK spec k) *
        (laminarExpandedSpec hK spec).duration k := by
  dsimp only [laminarExpandedSpec]
  have hdvd : normDur hK spec k ∣ normDur hK spec ⟨k.val + 1, hk⟩ :=
    normDur_dvd_of_le hK spec (by dsimp only; omega)
  have hmul : normDur hK spec ⟨k.val + 1, hk⟩ / normDur hK spec k * normDur hK spec k =
      normDur hK spec ⟨k.val + 1, hk⟩ := Nat.div_mul_cancel hdvd
  rw [pow_succ']
  calc
    2 * 2 ^ k.val * normDur hK spec ⟨k.val + 1, hk⟩
      = 2 * 2 ^ k.val *
          (normDur hK spec ⟨k.val + 1, hk⟩ / normDur hK spec k * normDur hK spec k) := by
            rw [hmul]
    _ = 2 * (normDur hK spec ⟨k.val + 1, hk⟩ / normDur hK spec k) *
          (2 ^ k.val * normDur hK spec k) := by ring

private theorem expandedDur_mono {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    {k₁ k₂ : Fin K} (h : k₁.val ≤ k₂.val) :
    (laminarExpandedSpec hK spec).duration k₁ ≤ (laminarExpandedSpec hK spec).duration k₂ := by
  dsimp only [laminarExpandedSpec]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h) (normDur_le_of_le hK spec h)

/-- Mixed-radix digit `a_k(B)` of block index `B` at level `k`. -/
private def mixedDigit {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    (k : Fin K) (B : ℕ) : ℕ :=
  if h : k.val + 1 < K then
    (B / normDur hK spec k) % (normDur hK spec ⟨k.val + 1, h⟩ / normDur hK spec k)
  else
    B / normDur hK spec k

private theorem mixedDigit_lt {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    (k : Fin K) (hk : k.val + 1 < K) (B : ℕ) :
    mixedDigit hK spec k B < normDur hK spec ⟨k.val + 1, hk⟩ / normDur hK spec k := by
  unfold mixedDigit
  simp only [hk, ↓reduceDIte]
  have hdvd : normDur hK spec k ∣ normDur hK spec ⟨k.val + 1, hk⟩ :=
    normDur_dvd_of_le hK spec (by dsimp only; omega)
  have hq_pos : 0 < normDur hK spec ⟨k.val + 1, hk⟩ / normDur hK spec k :=
    Nat.div_pos (Nat.le_of_dvd (normDur_pos hK spec _) hdvd) (normDur_pos hK spec k)
  exact Nat.mod_lt _ hq_pos

/-- Mixed-radix embedding `φ(B) = ∑_k 2 · a_k(B) · D'_k` (0-indexed version of `f'(2i_1,…,2i_K)`).
-/
private def embedDay {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) (B : ℕ) : ℕ :=
  ∑ k : Fin K, 2 * mixedDigit hK spec k B * (laminarExpandedSpec hK spec).duration k

/-- Low-order partial sum `∑_{k < m} 2 · a_k(B) · D'_k`. -/
private def embedLo {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) (m B : ℕ) : ℕ :=
  ∑ k : Fin K, if k.val < m then
    2 * mixedDigit hK spec k B * (laminarExpandedSpec hK spec).duration k else 0

private theorem embedLo_lt_expandedDur {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    (B : ℕ) : ∀ (m : ℕ) (hm : m < K),
      embedLo hK spec m B < (laminarExpandedSpec hK spec).duration ⟨m, hm⟩ := by
  intro m
  induction m with
  | zero =>
    intro hm
    have h0 : embedLo hK spec 0 B = 0 := by
      unfold embedLo; simp
    rw [h0, expandedDur_zero]
    exact Nat.one_pos
  | succ m ih =>
    intro hm
    have hm' : m < K := by omega
    have ih' := ih hm'
    have hsplit : embedLo hK spec (m + 1) B =
        embedLo hK spec m B +
          2 * mixedDigit hK spec ⟨m, hm'⟩ B * (laminarExpandedSpec hK spec).duration ⟨m, hm'⟩ := by
      unfold embedLo
      have hterm :
          (∑ k : Fin K, if k.val < m + 1 then
              2 * mixedDigit hK spec k B * (laminarExpandedSpec hK spec).duration k else 0) =
            (∑ k : Fin K, ((if k.val < m then
              2 * mixedDigit hK spec k B * (laminarExpandedSpec hK spec).duration k else 0) +
              (if k = ⟨m, hm'⟩ then
                2 * mixedDigit hK spec k B * (laminarExpandedSpec hK spec).duration k
              else 0))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hlt : k.val < m
        · have hne : k ≠ ⟨m, hm'⟩ := fun h => by
            have := congr_arg Fin.val h; dsimp only at this; omega
          have hlt1 : k.val < m + 1 := by omega
          simp [hlt, hlt1, hne]
        · by_cases heq : k = ⟨m, hm'⟩
          · subst heq; simp
          · have hneval : k.val ≠ m := fun h => heq (Fin.ext h)
            have hnot1 : ¬ k.val < m + 1 := by omega
            simp [hlt, heq, hnot1]
      rw [hterm, Finset.sum_add_distrib]
      simp
    rw [hsplit, expandedDur_succ hK spec ⟨m, hm'⟩ hm]
    set q := normDur hK spec ⟨m + 1, hm⟩ / normDur hK spec ⟨m, hm'⟩
    set d := (laminarExpandedSpec hK spec).duration ⟨m, hm'⟩
    have hdig : mixedDigit hK spec ⟨m, hm'⟩ B + 1 ≤ q := mixedDigit_lt hK spec ⟨m, hm'⟩ hm B
    have hd_pos : 0 < d := (laminarExpandedSpec hK spec).duration_pos ⟨m, hm'⟩
    have hmul_le : 2 * mixedDigit hK spec ⟨m, hm'⟩ B * d + d ≤ (2 * q - 1) * d := by
      have h1 : 2 * mixedDigit hK spec ⟨m, hm'⟩ B + 1 ≤ 2 * q - 1 := by omega
      calc
        2 * mixedDigit hK spec ⟨m, hm'⟩ B * d + d
          = (2 * mixedDigit hK spec ⟨m, hm'⟩ B + 1) * d := by ring
        _ ≤ (2 * q - 1) * d := Nat.mul_le_mul_right d h1
    have hsub_le : (2 * q - 1) * d ≤ 2 * q * d := Nat.mul_le_mul_right d (Nat.sub_le _ 1)
    omega

/-- Mixed-radix order recovery: if `B₁ / D̃_k < B₂ / D̃_k`, then there is a highest index `r ≥ k`
where `mixedDigit r B₁ < mixedDigit r B₂` and all higher digits agree. -/
private theorem exists_top_diff_digit {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    {k : Fin K} {B₁ B₂ : ℕ} (hdiv : B₁ / normDur hK spec k < B₂ / normDur hK spec k) :
    ∃ r : Fin K, k.val ≤ r.val ∧
      mixedDigit hK spec r B₁ < mixedDigit hK spec r B₂ ∧
      ∀ j : Fin K, r.val < j.val → mixedDigit hK spec j B₁ = mixedDigit hK spec j B₂ := by
  -- Induction downward from `K - 1` to `k` on `gap = K - 1 - m`.
  suffices h : ∀ (g : ℕ) (m : ℕ) (hm : m < K), g = K - 1 - m →
      B₁ / normDur hK spec ⟨m, hm⟩ < B₂ / normDur hK spec ⟨m, hm⟩ →
      ∃ r : Fin K, m ≤ r.val ∧
        mixedDigit hK spec r B₁ < mixedDigit hK spec r B₂ ∧
        ∀ j : Fin K, r.val < j.val → mixedDigit hK spec j B₁ = mixedDigit hK spec j B₂ by
    exact h (K - 1 - k.val) k.val k.isLt rfl hdiv
  intro g
  induction g with
  | zero =>
    intro m hm hgeq hlt
    have hmtop : ¬ m + 1 < K := by omega
    refine ⟨⟨m, hm⟩, le_rfl, ?_, fun j hj => by dsimp only at hj; have := j.isLt; omega⟩
    unfold mixedDigit
    simp only [hmtop, ↓reduceDIte]
    exact hlt
  | succ g ih =>
    intro m hm hgeq hlt
    have hm1 : m + 1 < K := by omega
    set d₁ := normDur hK spec ⟨m, hm⟩
    set d₂ := normDur hK spec ⟨m + 1, hm1⟩
    set q := d₂ / d₁
    have hdvd : d₁ ∣ d₂ := normDur_dvd_of_le hK spec (by dsimp only; omega)
    have hqmul : d₁ * q = d₂ := by rw [mul_comm]; exact Nat.div_mul_cancel hdvd
    have hdiv_step : ∀ B : ℕ, (B / d₁) / q = B / d₂ := fun B => by
      rw [Nat.div_div_eq_div_mul, hqmul]
    have hle_next : B₁ / d₂ ≤ B₂ / d₂ := by
      rw [← hdiv_step B₁, ← hdiv_step B₂]
      exact Nat.div_le_div_right (le_of_lt hlt)
    by_cases hlt_next : B₁ / d₂ < B₂ / d₂
    · rcases ih (m + 1) hm1 (by omega) hlt_next with ⟨r, hmr, hdig, hhi⟩
      exact ⟨r, by omega, hdig, hhi⟩
    · have heq_next : B₁ / d₂ = B₂ / d₂ := le_antisymm hle_next (not_lt.mp hlt_next)
      have hmod_lt : (B₁ / d₁) % q < (B₂ / d₁) % q := by
        have h1 := Nat.div_add_mod (B₁ / d₁) q
        have h2 := Nat.div_add_mod (B₂ / d₁) q
        rw [hdiv_step B₁, heq_next] at h1
        rw [hdiv_step B₂] at h2
        omega
      refine ⟨⟨m, hm⟩, le_rfl, ?_, ?_⟩
      · unfold mixedDigit
        simp only [hm1, ↓reduceDIte]
        exact hmod_lt
      · intro j hj
        dsimp only at hj
        have hj_ge : m + 1 ≤ j.val := by omega
        have hdvd_j : d₂ ∣ normDur hK spec j := normDur_dvd_of_le hK spec hj_ge
        obtain ⟨c, hc⟩ := hdvd_j
        have hdiv_eq : B₁ / normDur hK spec j = B₂ / normDur hK spec j := by
          rw [hc, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, heq_next]
        unfold mixedDigit
        split_ifs with h1
        · rw [hdiv_eq]
        · exact hdiv_eq

/-- Key separation lemma of Lemma 5: if `B₁ / D̃_k < B₂ / D̃_k`, then
`φ(B₁) + D'_k < φ(B₂)` (so no single type-`k` permit in `spec'` covers both `φ(B₁)` and `φ(B₂)`). -/
private theorem embedDay_sep {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    {k : Fin K} {B₁ B₂ : ℕ} (hdiv : B₁ / normDur hK spec k < B₂ / normDur hK spec k) :
    embedDay hK spec B₁ + (laminarExpandedSpec hK spec).duration k < embedDay hK spec B₂ := by
  rcases exists_top_diff_digit hK spec hdiv with ⟨r, hkr, hdig_lt, hhi_eq⟩
  have hsplit : ∀ B : ℕ, embedDay hK spec B =
      embedLo hK spec r.val B +
        2 * mixedDigit hK spec r B * (laminarExpandedSpec hK spec).duration r +
        ∑ j : Fin K, if r.val < j.val then
          2 * mixedDigit hK spec j B * (laminarExpandedSpec hK spec).duration j else 0 := by
    intro B
    unfold embedDay embedLo
    have hsum :
        (∑ j : Fin K, 2 * mixedDigit hK spec j B * (laminarExpandedSpec hK spec).duration j) =
          ∑ j : Fin K,
            ((if j.val < r.val then
                2 * mixedDigit hK spec j B * (laminarExpandedSpec hK spec).duration j else 0) +
             (if j = r then
                2 * mixedDigit hK spec j B * (laminarExpandedSpec hK spec).duration j else 0) +
             (if r.val < j.val then
                2 * mixedDigit hK spec j B * (laminarExpandedSpec hK spec).duration j else 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j.val r.val with hlt | heq | hgt
      · have hne : j ≠ r := fun h => by subst h; omega
        have hnotgt : ¬ r.val < j.val := by omega
        simp [hlt, hne, hnotgt]
      · have hjr : j = r := Fin.ext heq
        subst hjr; simp
      · have hne : j ≠ r := fun h => by subst h; omega
        have hnotlt : ¬ j.val < r.val := by omega
        simp [hgt, hne, hnotlt]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp
  rw [hsplit B₁, hsplit B₂]
  have hhi_sum :
      (∑ j : Fin K, if r.val < j.val then
          2 * mixedDigit hK spec j B₁ * (laminarExpandedSpec hK spec).duration j else 0) =
      ∑ j : Fin K, if r.val < j.val then
          2 * mixedDigit hK spec j B₂ * (laminarExpandedSpec hK spec).duration j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [hhi_eq j hj]
    · rfl
  rw [hhi_sum]
  have hlo₁ := embedLo_lt_expandedDur hK spec B₁ r.val r.isLt
  have hdur_ge := expandedDur_mono hK spec hkr
  set dr := (laminarExpandedSpec hK spec).duration r
  have hdiff_dig :
      2 * mixedDigit hK spec r B₁ * dr + 2 * dr ≤ 2 * mixedDigit hK spec r B₂ * dr := by
    calc
      2 * mixedDigit hK spec r B₁ * dr + 2 * dr
        = 2 * (mixedDigit hK spec r B₁ + 1) * dr := by ring
      _ ≤ 2 * mixedDigit hK spec r B₂ * dr :=
          Nat.mul_le_mul_right dr (Nat.mul_le_mul_left 2 hdig_lt)
  omega

/-- Strict monotonicity of `embedDay`: `B₁ < B₂ → φ(B₁) < φ(B₂)`. -/
private theorem embedDay_strictMono {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    {B₁ B₂ : ℕ} (h : B₁ < B₂) : embedDay hK spec B₁ < embedDay hK spec B₂ := by
  have hdiv : B₁ / normDur hK spec ⟨0, hK⟩ < B₂ / normDur hK spec ⟨0, hK⟩ := by
    simpa [normDur_zero] using h
  have hsep := embedDay_sep hK spec (k := ⟨0, hK⟩) hdiv
  omega

private theorem embedDay_mono {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) : embedDay hK spec B₁ ≤ embedDay hK spec B₂ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (embedDay_strictMono hK spec hlt)

/-- Block-alignment property of `embedDay`: if `D̃_k ∣ B₀` and `B₀ ≤ B < B₀ + D̃_k`, then
`φ(B₀) ≤ φ(B) < φ(B₀) + D'_k` (so a single type-`k` permit at `φ(B₀)` covers `φ(B)`). -/
private theorem embedDay_block_covers {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    (k : Fin K) {B₀ B : ℕ} (hdvd : normDur hK spec k ∣ B₀)
    (hlo : B₀ ≤ B) (hhi : B < B₀ + normDur hK spec k) :
    covers (laminarExpandedSpec hK spec) k (embedDay hK spec B₀) (embedDay hK spec B) := by
  rw [covers_iff]
  refine ⟨embedDay_mono hK spec hlo, ?_⟩
  have hdiv_eq : ∀ j : Fin K, k.val ≤ j.val → B₀ / normDur hK spec j = B / normDur hK spec j := by
    intro j hkj
    have hkj_dvd : normDur hK spec k ∣ normDur hK spec j := normDur_dvd_of_le hK spec hkj
    obtain ⟨c, hc⟩ := hkj_dvd
    have hB_div_k : B / normDur hK spec k = B₀ / normDur hK spec k := by
      obtain ⟨q, rfl⟩ := hdvd
      have hpos := normDur_pos hK spec k
      have hr : B - normDur hK spec k * q < normDur hK spec k := by omega
      have hB_eq : B = (B - normDur hK spec k * q) + normDur hK spec k * q := by omega
      rw [hB_eq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr, zero_add,
        Nat.mul_div_right _ hpos]
    rw [hc, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hB_div_k]
  have hdig_ge : ∀ j : Fin K, k.val ≤ j.val →
      mixedDigit hK spec j B₀ = mixedDigit hK spec j B := by
    intro j hkj
    unfold mixedDigit
    split_ifs with h1
    · rw [hdiv_eq j hkj]
    · exact hdiv_eq j hkj
  have hdig_lt_zero : ∀ j : Fin K, j.val < k.val → mixedDigit hK spec j B₀ = 0 := by
    intro j hjk
    have hj1 : j.val + 1 < K := by have := k.isLt; omega
    unfold mixedDigit
    simp only [hj1, ↓reduceDIte]
    have hdvd1 : normDur hK spec ⟨j.val + 1, hj1⟩ ∣ B₀ :=
      dvd_trans (normDur_dvd_of_le hK spec (by dsimp only; omega)) hdvd
    have hdvd0 : normDur hK spec j ∣ normDur hK spec ⟨j.val + 1, hj1⟩ :=
      normDur_dvd_of_le hK spec (by dsimp only; omega)
    obtain ⟨a, ha⟩ := hdvd1
    obtain ⟨q, hq⟩ := hdvd0
    have hpos := normDur_pos hK spec j
    have hq_eq : normDur hK spec ⟨j.val + 1, hj1⟩ / normDur hK spec j = q := by
      rw [hq, Nat.mul_div_right _ hpos]
    rw [hq_eq, ha, hq, mul_assoc, Nat.mul_div_right _ hpos]
    exact Nat.mul_mod_right q a
  have hsplit_B : embedDay hK spec B =
      embedLo hK spec k.val B +
        ∑ j : Fin K, if k.val ≤ j.val then
          2 * mixedDigit hK spec j B * (laminarExpandedSpec hK spec).duration j else 0 := by
    unfold embedDay embedLo
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : j.val < k.val
    · have hnot : ¬ k.val ≤ j.val := by omega
      simp [hlt, hnot]
    · have hge : k.val ≤ j.val := by omega
      simp [hlt, hge]
  have hsplit_B₀ : embedDay hK spec B₀ =
      ∑ j : Fin K, if k.val ≤ j.val then
        2 * mixedDigit hK spec j B * (laminarExpandedSpec hK spec).duration j else 0 := by
    unfold embedDay
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hge : k.val ≤ j.val
    · simp only [hge, ↓reduceIte, hdig_ge j hge]
    · have hlt : j.val < k.val := by omega
      simp [hge, hdig_lt_zero j hlt]
  rw [hsplit_B, hsplit_B₀]
  have hlo_lt := embedLo_lt_expandedDur hK spec B k.val k.isLt
  have hk_eta : (⟨k.val, k.isLt⟩ : Fin K) = k := Fin.eta k _
  rw [hk_eta] at hlo_lt
  omega

/-! ### Part 2: Prefix-Monotone Online Sequence Embedding `embedSeq` -/

/-- Online step extending the embedded sequence `σ'` when a new day `b` arrives after prefix `σ`. -/
private def embedSeqStep {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    (σ : List Bool) (b : Bool) (σ' : List Bool) : List Bool :=
  let d₀ := baseDur hK spec
  if b = true ∧ ¬ ∃ s : Fin σ.length, σ[s] = true ∧ s.val / d₀ = σ.length / d₀ then
    σ' ++ List.replicate (embedDay hK spec (σ.length / d₀) - σ'.length) false ++ [true]
  else
    σ'

/-- Prefix-monotone online embedding of a rain sequence `σ` into `laminarExpandedSpec hK spec`. -/
private def embedSeq {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) (σ : List Bool) :
    List Bool :=
  List.reverseRecOn (motive := fun _ => List Bool) σ [] fun σ₀ b prev =>
    embedSeqStep hK spec σ₀ b prev

private theorem embedSeq_nil {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) :
    embedSeq hK spec [] = [] := by
  simp [embedSeq]

private theorem embedSeq_snoc {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    (σ : List Bool) (b : Bool) :
    embedSeq hK spec (σ ++ [b]) = embedSeqStep hK spec σ b (embedSeq hK spec σ) := by
  simp [embedSeq]

/-- `embedSeq` is prefix-monotone: extending `σ₁` by `σ₂` appends a suffix to `embedSeq σ₁`. -/
private theorem embedSeq_prefix {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    (σ₁ σ₂ : List Bool) :
    ∃ suf : List Bool, embedSeq hK spec (σ₁ ++ σ₂) = embedSeq hK spec σ₁ ++ suf := by
  induction σ₂ using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton σ₂ b ih =>
    rcases ih with ⟨suf, hsuf⟩
    rw [← List.append_assoc, embedSeq_snoc, hsuf]
    unfold embedSeqStep
    dsimp only
    split_ifs
    · refine ⟨suf ++ List.replicate
        (embedDay hK spec ((σ₁ ++ σ₂).length / baseDur hK spec) -
          (embedSeq hK spec σ₁ ++ suf).length) false ++ [true], ?_⟩
      simp [List.append_assoc]
    · exact ⟨suf, rfl⟩

/-- Exact length and rainy-day characterization of `embedSeq hK spec σ`. -/
private theorem embedSeq_spec {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K) (σ : List Bool) :
    (∀ t : Fin σ.length, σ[t] = true → embedDay hK spec (t.val / baseDur hK spec) <
      (embedSeq hK spec σ).length) ∧
    (∀ j : Fin (embedSeq hK spec σ).length,
      (embedSeq hK spec σ)[j] = true ↔
        ∃ t : Fin σ.length, σ[t] = true ∧ j.val = embedDay hK spec (t.val / baseDur hK spec)) ∧
    (∀ B : ℕ, (∀ t : Fin σ.length, σ[t] = true → t.val / baseDur hK spec < B) →
      (embedSeq hK spec σ).length ≤ embedDay hK spec B) := by
  induction σ using List.reverseRecOn with
  | nil =>
    refine ⟨fun t => Fin.elim0 t, fun j => by rw [embedSeq_nil] at j; exact Fin.elim0 j,
      fun B _ => by simp [embedSeq_nil]⟩
  | append_singleton σ b ih =>
    rcases ih with ⟨ih_lt, ih_iff, ih_bound⟩
    set d₀ := baseDur hK spec
    set prev := embedSeq hK spec σ
    let P : List Bool → Prop := fun L =>
      (∀ t : Fin (σ ++ [b]).length, (σ ++ [b])[t] = true →
        embedDay hK spec (t.val / d₀) < L.length) ∧
      (∀ j : Fin L.length, L[j] = true ↔
        ∃ t : Fin (σ ++ [b]).length, (σ ++ [b])[t] = true ∧
          j.val = embedDay hK spec (t.val / d₀)) ∧
      (∀ B : ℕ, (∀ t : Fin (σ ++ [b]).length, (σ ++ [b])[t] = true → t.val / d₀ < B) →
        L.length ≤ embedDay hK spec B)
    change P (embedSeq hK spec (σ ++ [b]))
    rw [embedSeq_snoc]
    by_cases hnew : b = true ∧ ¬ ∃ s : Fin σ.length, σ[s] = true ∧ s.val / d₀ = σ.length / d₀
    · set pad := List.replicate (embedDay hK spec (σ.length / d₀) - prev.length) false
      have hstep : embedSeqStep hK spec σ b prev = prev ++ pad ++ [true] := by
        unfold embedSeqStep
        dsimp only
        exact ite_eq_left hnew
      rw [hstep]
      dsimp only [P]
      have hall_lt : ∀ s : Fin σ.length, σ[s] = true → s.val / d₀ < σ.length / d₀ := by
        intro s hs
        have hle : s.val / d₀ ≤ σ.length / d₀ := Nat.div_le_div_right (le_of_lt s.isLt)
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact False.elim (hnew.2 ⟨s, hs, heq⟩)
        · exact hlt
      have hprev_le : prev.length ≤ embedDay hK spec (σ.length / d₀) := ih_bound _ hall_lt
      have hlen_new : (prev ++ pad ++ [true]).length = embedDay hK spec (σ.length / d₀) + 1 := by
        simp [pad]; omega
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        rw [hlen_new]
        by_cases ht' : t.val < σ.length
        · have ht_prev : σ[t.val]'ht' = true := by simpa [List.getElem_append_left ht'] using ht
          have h1 := ih_lt ⟨t.val, ht'⟩ ht_prev
          dsimp only at h1
          omega
        · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
          rw [hteq]; omega
      · intro j
        have hj_lt : j.val < embedDay hK spec (σ.length / d₀) + 1 := by
          rw [← hlen_new]; exact j.isLt
        by_cases hj_old : j.val < prev.length
        · have hj_left : j.val < (prev ++ pad).length := by simp [pad]; omega
          let j' : Fin prev.length := ⟨j.val, hj_old⟩
          have hget : (prev ++ pad ++ [true])[j] = prev[j'] := by
            simp only [j', Fin.getElem_fin, List.getElem_append_left hj_left,
              List.getElem_append_left hj_old]
          rw [hget]
          have hiff_prev := ih_iff j'
          dsimp only [j'] at hiff_prev
          rw [hiff_prev]
          constructor
          · rintro ⟨t, ht, heq⟩
            refine ⟨⟨t.val, by simp⟩, by simpa [List.getElem_append_left t.isLt] using ht, heq⟩
          · rintro ⟨t, ht, heq⟩
            by_cases ht' : t.val < σ.length
            · exact ⟨⟨t.val, ht'⟩, by simpa [List.getElem_append_left ht'] using ht, heq⟩
            · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
              rw [hteq] at heq; omega
        · by_cases hj_last : j.val = embedDay hK spec (σ.length / d₀)
          · have hlen_pp : (prev ++ pad).length = embedDay hK spec (σ.length / d₀) := by
              simp [pad]; omega
            have hget : (prev ++ pad ++ [true])[j] = true := by
              have hge : (prev ++ pad).length ≤ j.val := by omega
              have hsub : j.val - (prev ++ pad).length = 0 := by omega
              simp only [Fin.getElem_fin, List.getElem_append_right hge]
              have h0 : ([true][j.val - (prev ++ pad).length]'(by rw [hsub]; simp)) = true := by
                simp
              exact h0
            rw [hget]
            constructor
            · intro _
              refine ⟨⟨σ.length, by simp⟩, by simp [hnew.1], hj_last⟩
            · intro _; rfl
          · have hj_mid : j.val < (prev ++ pad).length := by simp [pad]; omega
            have hge_prev : prev.length ≤ j.val := by omega
            have hget : (prev ++ pad ++ [true])[j] = false := by
              simp only [Fin.getElem_fin, List.getElem_append_left hj_mid,
                List.getElem_append_right hge_prev, pad, List.getElem_replicate]
            rw [hget]
            simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
            intro t ht heq
            by_cases ht' : t.val < σ.length
            · have ht_prev : σ[t.val]'ht' = true := by
                simpa [List.getElem_append_left ht'] using ht
              have h1 := ih_lt ⟨t.val, ht'⟩ ht_prev
              dsimp only at h1
              omega
            · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
              rw [hteq] at heq; omega
      · intro B hB
        rw [hlen_new]
        have hlt_B : σ.length / d₀ < B := hB ⟨σ.length, by simp⟩ (by simp [hnew.1])
        have hlt_day := embedDay_strictMono hK spec hlt_B
        omega
    · have hstep : embedSeqStep hK spec σ b prev = prev := by
        unfold embedSeqStep
        dsimp only
        exact ite_eq_right hnew
      rw [hstep]
      dsimp only [P]
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        by_cases ht' : t.val < σ.length
        · exact ih_lt ⟨t.val, ht'⟩ (by simpa [List.getElem_append_left ht'] using ht)
        · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
          have hb : b = true := by
            have hget : (σ ++ [b])[t.val] = b := by
              rw [List.getElem_append_right (by omega)]; simp [hteq]
            have ht' : (σ ++ [b])[t.val] = true := ht
            rw [hget] at ht'; exact ht'
          have hex : ∃ s : Fin σ.length, σ[s] = true ∧ s.val / d₀ = σ.length / d₀ := by
            by_contra hno; exact hnew ⟨hb, hno⟩
          rcases hex with ⟨s, hs, hblk⟩
          rw [hteq, ← hblk]
          exact ih_lt s hs
      · intro j
        rw [ih_iff j]
        constructor
        · rintro ⟨t, ht, heq⟩
          exact ⟨⟨t.val, by simp⟩, by simpa [List.getElem_append_left t.isLt] using ht, heq⟩
        · rintro ⟨t, ht, heq⟩
          by_cases ht' : t.val < σ.length
          · exact ⟨⟨t.val, ht'⟩, by simpa [List.getElem_append_left ht'] using ht, heq⟩
          · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
            have hb : b = true := by
              have hget : (σ ++ [b])[t.val] = b := by
                rw [List.getElem_append_right (by omega)]; simp [hteq]
              have ht' : (σ ++ [b])[t.val] = true := ht
              rw [hget] at ht'; exact ht'
            have hex : ∃ s : Fin σ.length, σ[s] = true ∧ s.val / d₀ = σ.length / d₀ := by
              by_contra hno; exact hnew ⟨hb, hno⟩
            rcases hex with ⟨s, hs, hblk⟩
            exact ⟨s, hs, by rw [hblk, ← hteq]; exact heq⟩
      · intro B hB
        exact ih_bound B fun t ht =>
          hB ⟨t.val, by simp⟩ (by simpa [List.getElem_append_left t.isLt] using ht)

/-! ### Part 3: Offline Optimum Comparison (`opt' ≤ opt`) -/

/-- Any feasible laminar fractional solution on `(spec, σ)` transfers to a feasible fractional
solution on `(laminarExpandedSpec hK spec, embedSeq hK spec σ)` with no greater cost. -/
private theorem optFrac_embedSeq_le_optLaminarFrac {K : ℕ} (hK : 0 < K)
    (spec : LaminarPermitSpec K) (σ : List Bool) :
    optFrac (laminarExpandedSpec hK spec) (embedSeq hK spec σ) ≤
      optLaminarFrac spec.toPermitSpec σ := by
  set spec' := laminarExpandedSpec hK spec
  set σ' := embedSeq hK spec σ
  set d₀ := baseDur hK spec
  have hspec := embedSeq_spec hK spec σ
  refine le_optLaminarFrac_of_forall hK spec.toPermitSpec fun x hx => ?_
  rw [isLaminarFracFeasible_iff] at hx
  rcases hx with ⟨hx_feas, hx_lam⟩
  rw [isFracFeasible_iff] at hx_feas
  rw [isLaminarSolution_iff] at hx_lam
  -- Map laminar start `s` (with `D_k ∣ s`) to `s' = φ(s / d₀)` by summing fibers
  let x' : Fin σ'.length → Fin K → ℝ := fun r k =>
    ∑ s : Fin σ.length, if spec.duration k ∣ s.val ∧ embedDay hK spec (s.val / d₀) = r.val then
      x s k else 0
  have hx'_nn : ∀ r k, 0 ≤ x' r k := fun r k =>
    Finset.sum_nonneg fun s _ => by
      split_ifs
      · exact hx_feas.1 s k
      · exact le_rfl
  have hx'_feas : IsFracFeasible spec' σ' x' := by
    rw [isFracFeasible_iff]
    refine ⟨hx'_nn, fun j => ?_⟩
    cases hj : σ'[j]
    · rw [rainVal_false]
      exact dayCoverage_nonneg spec' hx'_nn j
    · rw [rainVal_true]
      rcases (hspec.2.1 j).mp hj with ⟨t, ht, hjeq⟩
      have hcov_t : 1 ≤ dayCoverage spec.toPermitSpec x t := by
        have := hx_feas.2 t; rwa [ht, rainVal_true] at this
      refine le_trans hcov_t ?_
      rw [dayCoverage_eq, dayCoverage_eq]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [permitCoverage_eq, permitCoverage_eq]
      calc
        (∑ s : Fin σ.length, if covers spec.toPermitSpec k s.val t.val then x s k else 0)
          = ∑ s : Fin σ.length,
              if spec.duration k ∣ s.val ∧ covers spec.toPermitSpec k s.val t.val then
                x s k else 0 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              by_cases hdvd : spec.duration k ∣ s.val
              · simp [hdvd]
              · simp [hdvd, hx_lam s k hdvd]
        _ ≤ ∑ s : Fin σ.length, ∑ r : Fin σ'.length,
              if covers spec' k r.val j.val ∧
                  (spec.duration k ∣ s.val ∧ embedDay hK spec (s.val / d₀) = r.val) then
                x s k else 0 := by
              refine Finset.sum_le_sum fun s _ => ?_
              by_cases hcond : spec.duration k ∣ s.val ∧ covers spec.toPermitSpec k s.val t.val
              · rcases hcond with ⟨hdvd, hcov⟩
                rw [covers_iff] at hcov
                have hdvd_d0 : d₀ ∣ s.val := dvd_trans (baseDur_dvd hK spec k) hdvd
                have hdvd_norm : normDur hK spec k ∣ s.val / d₀ := by
                  obtain ⟨m, hm⟩ := hdvd
                  have hmul := normDur_mul_baseDur hK spec k
                  have h1 : s.val = d₀ * (normDur hK spec k * m) := by
                    rw [hm, ← hmul]; ring
                  rw [h1, Nat.mul_div_right _ (baseDur_pos hK spec)]
                  exact dvd_mul_right _ _
                have hblo : s.val / d₀ ≤ t.val / d₀ := Nat.div_le_div_right hcov.1
                have hbhi : t.val / d₀ < s.val / d₀ + normDur hK spec k := by
                  have hpos := baseDur_pos hK spec
                  have hmul := normDur_mul_baseDur hK spec k
                  have hs_eq : (s.val / d₀) * d₀ = s.val := Nat.div_mul_cancel hdvd_d0
                  have hlt : t.val < (s.val / d₀ + normDur hK spec k) * d₀ := by
                    rw [add_mul, hs_eq, hmul]; exact hcov.2
                  exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
                have hcov' := embedDay_block_covers hK spec k hdvd_norm hblo hbhi
                rw [← hjeq] at hcov'
                have hr_lt : embedDay hK spec (s.val / d₀) < σ'.length :=
                  lt_of_le_of_lt (covers_le hcov') j.isLt
                let r₀ : Fin σ'.length := ⟨embedDay hK spec (s.val / d₀), hr_lt⟩
                have hcov'' : covers spec' k r₀.val j.val := hcov'
                calc
                  (if spec.duration k ∣ s.val ∧ covers spec.toPermitSpec k s.val t.val then
                      x s k else 0)
                    = x s k := by simp [hdvd, covers_iff, hcov.1, hcov.2]
                  _ = if covers spec' k r₀.val j.val ∧
                        (spec.duration k ∣ s.val ∧ embedDay hK spec (s.val / d₀) = r₀.val) then
                        x s k else 0 := by simp [r₀, hcov'', hdvd]
                  _ ≤ ∑ r : Fin σ'.length,
                        if covers spec' k r.val j.val ∧
                          (spec.duration k ∣ s.val ∧ embedDay hK spec (s.val / d₀) = r.val) then
                          x s k else 0 :=
                      Finset.single_le_sum
                        (f := fun r : Fin σ'.length =>
                          if covers spec' k r.val j.val ∧
                            (spec.duration k ∣ s.val ∧ embedDay hK spec (s.val / d₀) = r.val) then
                            x s k else 0)
                        (fun r _ => by
                          split_ifs
                          · exact hx_feas.1 s k
                          · exact le_rfl)
                        (Finset.mem_univ r₀)
              · simp only [hcond, ↓reduceIte]
                exact Finset.sum_nonneg fun r _ => by
                  split_ifs
                  · exact hx_feas.1 s k
                  · exact le_rfl
        _ = ∑ r : Fin σ'.length, if covers spec' k r.val j.val then x' r k else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hcov : covers spec' k r.val j.val
              · simp only [hcov, true_and, ↓reduceIte, x']
              · simp [hcov]
  have hcost_le : fracCost spec' x' ≤ fracCost spec.toPermitSpec x := by
    rw [fracCost_eq, fracCost_eq, Finset.sum_comm,
      Finset.sum_comm (f := fun s k => spec.cost k * x s k)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (spec.cost_pos k))
    dsimp only [x']
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hlt : embedDay hK spec (s.val / d₀) < σ'.length
    · let r₀ : Fin σ'.length := ⟨embedDay hK spec (s.val / d₀), hlt⟩
      rw [Finset.sum_eq_single r₀]
      · by_cases hdvd : spec.duration k ∣ s.val
        · simp [r₀, hdvd]
        · simp [hdvd, hx_feas.1 s k]
      · intro r _ hne
        have hvalne : embedDay hK spec (s.val / d₀) ≠ r.val := fun h => hne (Fin.ext h.symm)
        simp [hvalne]
      · intro h; exact False.elim (h (Finset.mem_univ r₀))
    · have hzero : ∀ r : Fin σ'.length,
          (if spec.duration k ∣ s.val ∧ embedDay hK spec (s.val / d₀) = r.val then
            x s k else 0) = 0 := fun r => by
        have hne : embedDay hK spec (s.val / d₀) ≠ r.val := by have := r.isLt; omega
        simp [hne]
      simp [hzero, hx_feas.1 s k]
  exact le_trans (optFrac_le_of_feasible spec' hx'_feas) hcost_le

/-- Integral counterpart of `optFrac_embedSeq_le_optLaminarFrac`:
`optInt (laminarExpandedSpec hK spec) (embedSeq hK spec σ) ≤ optLaminarInt spec σ`. -/
private theorem optInt_embedSeq_le_optLaminarInt {K : ℕ} (hK : 0 < K)
    (spec : LaminarPermitSpec K) (σ : List Bool) :
    optInt (laminarExpandedSpec hK spec) (embedSeq hK spec σ) ≤
      optLaminarInt spec.toPermitSpec σ := by
  set spec' := laminarExpandedSpec hK spec
  set σ' := embedSeq hK spec σ
  set d₀ := baseDur hK spec
  have hspec := embedSeq_spec hK spec σ
  refine le_optLaminarInt_of_forall hK spec.toPermitSpec fun x hx => ?_
  have hx_real_lam : ∀ (t : Fin σ.length) (k : Fin K), ¬ spec.duration k ∣ t.val → x t k = 0 := by
    have hrf := (isLaminarFracFeasible_iff _ _ _).mp
      ((isLaminarFracFeasible_intToReal_iff spec.toPermitSpec σ x).mpr hx)
    have hlam_r := (isLaminarSolution_iff _ _).mp hrf.2
    intro t k hnd
    have h0 := hlam_r t k hnd
    rw [intToReal_apply] at h0
    exact_mod_cast h0
  rw [isLaminarIntegralFeasible_iff] at hx
  rcases hx with ⟨hx_feas, _⟩
  rw [isIntegralFeasible_iff] at hx_feas
  let x' : Fin σ'.length → Fin K → ℕ := fun r k =>
    ∑ s : Fin σ.length, if spec.duration k ∣ s.val ∧ embedDay hK spec (s.val / d₀) = r.val then
      x s k else 0
  have hx'_feas : IsIntegralFeasible spec' σ' x' := by
    rw [isIntegralFeasible_iff]
    intro j hj
    rcases (hspec.2.1 j).mp hj with ⟨t, ht, hjeq⟩
    rcases hx_feas t ht with ⟨k, s, hcov, hpos⟩
    have hdvd : spec.duration k ∣ s.val := by
      by_contra hndvd
      have := hx_real_lam s k hndvd; omega
    rw [covers_iff] at hcov
    have hdvd_d0 : d₀ ∣ s.val := dvd_trans (baseDur_dvd hK spec k) hdvd
    have hdvd_norm : normDur hK spec k ∣ s.val / d₀ := by
      obtain ⟨m, hm⟩ := hdvd
      have hmul := normDur_mul_baseDur hK spec k
      have h1 : s.val = d₀ * (normDur hK spec k * m) := by rw [hm, ← hmul]; ring
      rw [h1, Nat.mul_div_right _ (baseDur_pos hK spec)]
      exact dvd_mul_right _ _
    have hblo : s.val / d₀ ≤ t.val / d₀ := Nat.div_le_div_right hcov.1
    have hbhi : t.val / d₀ < s.val / d₀ + normDur hK spec k := by
      have hpos_d0 := baseDur_pos hK spec
      have hmul := normDur_mul_baseDur hK spec k
      have hs_eq : (s.val / d₀) * d₀ = s.val := Nat.div_mul_cancel hdvd_d0
      have hlt : t.val < (s.val / d₀ + normDur hK spec k) * d₀ := by
        rw [add_mul, hs_eq, hmul]; exact hcov.2
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hcov' := embedDay_block_covers hK spec k hdvd_norm hblo hbhi
    rw [← hjeq] at hcov'
    have hr_lt : embedDay hK spec (s.val / d₀) < σ'.length :=
      lt_of_le_of_lt (covers_le hcov') j.isLt
    let r₀ : Fin σ'.length := ⟨embedDay hK spec (s.val / d₀), hr_lt⟩
    refine ⟨k, r₀, hcov', ?_⟩
    have hle : x s k ≤ x' r₀ k := by
      dsimp only [x']
      calc
        x s k = if spec.duration k ∣ s.val ∧ embedDay hK spec (s.val / d₀) = r₀.val then
            x s k else 0 := by simp [hdvd, r₀]
        _ ≤ ∑ s' : Fin σ.length,
              if spec.duration k ∣ s'.val ∧ embedDay hK spec (s'.val / d₀) = r₀.val then
                x s' k else 0 :=
            Finset.single_le_sum
              (f := fun s' : Fin σ.length =>
                if spec.duration k ∣ s'.val ∧ embedDay hK spec (s'.val / d₀) = r₀.val then
                  x s' k else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    omega
  have hcost_le : integralCost spec' x' ≤ integralCost spec.toPermitSpec x := by
    rw [integralCost_eq, integralCost_eq, Finset.sum_comm,
      Finset.sum_comm (f := fun s k => spec.cost k * (x s k : ℝ))]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (spec.cost_pos k))
    have hnat : (∑ r : Fin σ'.length, x' r k) ≤ ∑ s : Fin σ.length, x s k := by
      dsimp only [x']
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hlt : embedDay hK spec (s.val / d₀) < σ'.length
      · let r₀ : Fin σ'.length := ⟨embedDay hK spec (s.val / d₀), hlt⟩
        rw [Finset.sum_eq_single r₀]
        · split_ifs <;> omega
        · intro r _ hne
          have hvalne : embedDay hK spec (s.val / d₀) ≠ r.val := fun h => hne (Fin.ext h.symm)
          simp [hvalne]
        · intro h; exact False.elim (h (Finset.mem_univ r₀))
      · have hzero : ∀ r : Fin σ'.length,
            (if spec.duration k ∣ s.val ∧ embedDay hK spec (s.val / d₀) = r.val then
              x s k else 0) = 0 := fun r => by
          have hne : embedDay hK spec (s.val / d₀) ≠ r.val := by have := r.isLt; omega
          simp [hne]
        simp [hzero]
    exact_mod_cast hnat
  exact le_trans (optInt_le_of_feasible spec' hx'_feas) hcost_le

/-! ### Part 4: Online Laminar Simulation `laminarSimAlg` and Lemma 5 -/

/-- Finite maximum of a nonnegative function `f : ι → ℝ` over a `Finset`, defaulting to `0`. -/
private def finsetMaxZero {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  if h : s.Nonempty then s.sup' h f else 0

private theorem finsetMaxZero_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ finsetMaxZero s f := by
  unfold finsetMaxZero
  split_ifs with h
  · rcases h with ⟨i, hi⟩
    exact le_trans (hf i hi) (Finset.le_sup' f hi)
  · exact le_rfl

private theorem le_finsetMaxZero {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    {i : ι} (hi : i ∈ s) : f i ≤ finsetMaxZero s f := by
  unfold finsetMaxZero
  have hne : s.Nonempty := ⟨i, hi⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' f hi

private theorem finsetMaxZero_eq_zero_or_exists {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    finsetMaxZero s f = 0 ∨ ∃ i ∈ s, finsetMaxZero s f = f i := by
  unfold finsetMaxZero
  split_ifs with h
  · right
    rcases Finset.exists_mem_eq_sup' h f with ⟨i, hi, heq⟩
    exact ⟨i, hi, heq⟩
  · left; rfl

/-- Rainy days in `σ` belonging to the laminar block starting at `s` of permit type `k`. -/
private def blockRainyDays {K : ℕ} (spec : LaminarPermitSpec K) (σ : List Bool)
    (k : Fin K) (s : Fin σ.length) : Finset (Fin σ.length) :=
  Finset.univ.filter fun t : Fin σ.length => σ[t] = true ∧ covers spec.toPermitSpec k s.val t.val

/-- Type-`k` coverage achieved by `alg'` at the embedded day `φ(t / d₀)`. -/
private def embeddedCov {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    (alg' : FracOnlineAlg (laminarExpandedSpec hK spec)) (σ : List Bool)
    (k : Fin K) (t : Fin σ.length) : ℝ :=
  if h : embedDay hK spec (t.val / baseDur hK spec) < (embedSeq hK spec σ).length then
    permitCoverage (laminarExpandedSpec hK spec) (alg'.sol (embedSeq hK spec σ)) k
      ⟨embedDay hK spec (t.val / baseDur hK spec), h⟩
  else 0

/-- Online laminar fractional algorithm simulating `alg'` on `embedSeq` (Lemma 5). -/
def laminarSimAlg {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    (alg' : FracOnlineAlg (laminarExpandedSpec hK spec)) : LaminarFracOnlineAlg spec where
  sol σ s k :=
    if spec.duration k ∣ s.val then
      finsetMaxZero (blockRainyDays spec σ k s) (embeddedCov hK spec alg' σ k)
    else 0
  feasible σ := by
    have hfeas' := (isFracFeasible_iff _ _ _).mp (alg'.feasible (embedSeq hK spec σ))
    have hspec := embedSeq_spec hK spec σ
    have hnn : ∀ (s : Fin σ.length) (k : Fin K), 0 ≤
        (if spec.duration k ∣ s.val then
          finsetMaxZero (blockRainyDays spec σ k s) (embeddedCov hK spec alg' σ k) else 0) := by
      intro s k
      split_ifs
      · exact finsetMaxZero_nonneg fun t _ => by
          unfold embeddedCov
          split_ifs
          · exact permitCoverage_nonneg _ hfeas'.1 k _
          · exact le_rfl
      · exact le_rfl
    rw [isFracFeasible_iff]
    refine ⟨hnn, fun t => ?_⟩
    cases ht : σ[t]
    · rw [rainVal_false]
      exact dayCoverage_nonneg _ hnn t
    · rw [rainVal_true]
      have hlt' : embedDay hK spec (t.val / baseDur hK spec) < (embedSeq hK spec σ).length :=
        hspec.1 t ht
      let j : Fin (embedSeq hK spec σ).length :=
        ⟨embedDay hK spec (t.val / baseDur hK spec), hlt'⟩
      have hj_rain : (embedSeq hK spec σ)[j] = true := (hspec.2.1 j).mpr ⟨t, ht, rfl⟩
      have hcov' : 1 ≤ dayCoverage (laminarExpandedSpec hK spec)
          (alg'.sol (embedSeq hK spec σ)) j := by
        have := hfeas'.2 j; rwa [hj_rain, rainVal_true] at this
      refine le_trans hcov' ?_
      rw [dayCoverage_eq, dayCoverage_eq]
      refine Finset.sum_le_sum fun k _ => ?_
      let s₀ : Fin σ.length := ⟨(t.val / spec.duration k) * spec.duration k,
        lt_of_le_of_lt (Nat.div_mul_le_self _ _) t.isLt⟩
      have hdvd₀ : spec.duration k ∣ s₀.val := Nat.dvd_mul_left _ _
      have hcov₀ : covers spec.toPermitSpec k s₀.val t.val := by
        rw [covers_iff]
        have hpos := spec.duration_pos k
        have h1 := Nat.div_mul_le_self t.val (spec.duration k)
        have h2 := Nat.lt_div_mul_add hpos (a := t.val)
        dsimp only [s₀]; omega
      have hmem : t ∈ blockRainyDays spec σ k s₀ := by
        simp only [blockRainyDays, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨ht, hcov₀⟩
      have hle_max : permitCoverage (laminarExpandedSpec hK spec)
          (alg'.sol (embedSeq hK spec σ)) k j ≤
          finsetMaxZero (blockRainyDays spec σ k s₀) (embeddedCov hK spec alg' σ k) := by
        have heq : embeddedCov hK spec alg' σ k t =
            permitCoverage (laminarExpandedSpec hK spec) (alg'.sol (embedSeq hK spec σ)) k j := by
          unfold embeddedCov
          simp only [hlt', ↓reduceDIte]
          rfl
        rw [← heq]
        exact le_finsetMaxZero (f := embeddedCov hK spec alg' σ k) hmem
      calc
        permitCoverage (laminarExpandedSpec hK spec) (alg'.sol (embedSeq hK spec σ)) k j
          ≤ if covers spec.toPermitSpec k s₀.val t.val then
              (if spec.duration k ∣ s₀.val then
                finsetMaxZero (blockRainyDays spec σ k s₀) (embeddedCov hK spec alg' σ k) else 0)
            else 0 := by simpa [hcov₀, hdvd₀] using hle_max
        _ ≤ permitCoverage spec.toPermitSpec _ k t := by
            rw [permitCoverage_eq]
            exact Finset.single_le_sum
              (f := fun s : Fin σ.length =>
                if covers spec.toPermitSpec k s.val t.val then
                  (if spec.duration k ∣ s.val then
                    finsetMaxZero (blockRainyDays spec σ k s) (embeddedCov hK spec alg' σ k)
                  else 0)
                else 0)
              (fun s _ => by
                by_cases hc : covers spec.toPermitSpec k s.val t.val
                · simp only [hc, ↓reduceIte]; exact hnn s k
                · simp only [hc, ↓reduceIte]; exact le_rfl)
              (Finset.mem_univ s₀)
  monotone σ₁ σ₂ s k := by
    have hfeas₂ := (isFracFeasible_iff _ _ _).mp (alg'.feasible (embedSeq hK spec (σ₁ ++ σ₂)))
    split_ifs with hdvd
    · rcases finsetMaxZero_eq_zero_or_exists
        (blockRainyDays spec σ₁ k s) (embeddedCov hK spec alg' σ₁ k) with h0 | ⟨t, ht, hmax⟩
      · rw [h0]
        exact finsetMaxZero_nonneg fun t' _ => by
          unfold embeddedCov
          split_ifs
          · exact permitCoverage_nonneg _ hfeas₂.1 k _
          · exact le_rfl
      · rw [hmax]
        have ht_props : σ₁[t] = true ∧ covers spec.toPermitSpec k s.val t.val := by
          simpa [blockRainyDays] using ht
        let t' : Fin (σ₁ ++ σ₂).length := ⟨t.val, by rw [List.length_append]; omega⟩
        have ht'_mem : t' ∈ blockRainyDays spec (σ₁ ++ σ₂) k
            ⟨s.val, by rw [List.length_append]; omega⟩ := by
          simp only [blockRainyDays, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by simpa [t', List.getElem_append_left t.isLt] using ht_props.1, ht_props.2⟩
        have hle_max := le_finsetMaxZero (f := embeddedCov hK spec alg' (σ₁ ++ σ₂) k) ht'_mem
        refine le_trans ?_ hle_max
        have hlt₁ := (embedSeq_spec hK spec σ₁).1 t ht_props.1
        have hlt₂ := (embedSeq_spec hK spec (σ₁ ++ σ₂)).1 t'
          (by simpa [t', List.getElem_append_left t.isLt] using ht_props.1)
        unfold embeddedCov
        simp only [hlt₁, hlt₂, ↓reduceDIte, t']
        rcases embedSeq_prefix hK spec σ₁ σ₂ with ⟨suf, hsuf⟩
        have hcov_mono :
            permitCoverage (laminarExpandedSpec hK spec) (alg'.sol (embedSeq hK spec σ₁)) k
              ⟨embedDay hK spec (t.val / baseDur hK spec), hlt₁⟩ ≤
            permitCoverage (laminarExpandedSpec hK spec)
              (alg'.sol (embedSeq hK spec σ₁ ++ suf)) k
              ⟨embedDay hK spec (t.val / baseDur hK spec), by rw [← hsuf]; exact hlt₂⟩ := by
          rw [permitCoverage_eq, permitCoverage_eq]
          let f : Fin (embedSeq hK spec σ₁).length → Fin (embedSeq hK spec σ₁ ++ suf).length :=
            fun r => ⟨r.val, by rw [List.length_append]; omega⟩
          have hinj : Function.Injective f := fun a b hab =>
            Fin.ext (by have := congr_arg Fin.val hab; dsimp only [f] at this; exact this)
          have h1 :
              (∑ r : Fin (embedSeq hK spec σ₁).length,
                if covers (laminarExpandedSpec hK spec) k r.val
                    (embedDay hK spec (t.val / baseDur hK spec)) then
                  alg'.sol (embedSeq hK spec σ₁) r k else 0) ≤
              ∑ r : Fin (embedSeq hK spec σ₁).length,
                if covers (laminarExpandedSpec hK spec) k (f r).val
                    (embedDay hK spec (t.val / baseDur hK spec)) then
                  alg'.sol (embedSeq hK spec σ₁ ++ suf) (f r) k else 0 := by
            refine Finset.sum_le_sum fun r _ => ?_
            split_ifs
            · exact alg'.monotone _ suf r k
            · exact le_rfl
          refine le_trans h1 ?_
          rw [← Finset.sum_image (f := fun r : Fin (embedSeq hK spec σ₁ ++ suf).length =>
            if covers (laminarExpandedSpec hK spec) k r.val
                (embedDay hK spec (t.val / baseDur hK spec)) then
              alg'.sol (embedSeq hK spec σ₁ ++ suf) r k else 0)
            (g := f) (fun a _ b _ hab => hinj hab)]
          refine Finset.sum_le_univ_sum_of_nonneg fun r => ?_
          split_ifs
          · have hfeas_app := (isFracFeasible_iff _ _ _).mp
              (alg'.feasible (embedSeq hK spec σ₁ ++ suf))
            exact hfeas_app.1 r k
          · exact le_rfl
        have hcongr :
            permitCoverage (laminarExpandedSpec hK spec)
              (alg'.sol (embedSeq hK spec σ₁ ++ suf)) k
              ⟨embedDay hK spec (t.val / baseDur hK spec), by rw [← hsuf]; exact hlt₂⟩ =
            permitCoverage (laminarExpandedSpec hK spec)
              (alg'.sol (embedSeq hK spec (σ₁ ++ σ₂))) k
              ⟨embedDay hK spec (t.val / baseDur hK spec), hlt₂⟩ := by
          generalize hL : embedSeq hK spec (σ₁ ++ σ₂) = L at hsuf hlt₂ ⊢
          subst hsuf
          rfl
        exact hcov_mono.trans_eq hcongr
    · exact le_rfl
  laminar σ := by
    rw [isLaminarSolution_iff]
    intro s k hndvd
    simp [hndvd]

/-- Charging bound of Lemma 5: `(laminarSimAlg hK spec alg').cost σ ≤ alg'.cost (embedSeq σ)`. -/
private theorem laminarSimAlg_cost_le {K : ℕ} (hK : 0 < K) (spec : LaminarPermitSpec K)
    (alg' : FracOnlineAlg (laminarExpandedSpec hK spec)) (σ : List Bool) :
    (laminarSimAlg hK spec alg').cost σ ≤ alg'.cost (embedSeq hK spec σ) := by
  set σ' := embedSeq hK spec σ
  set d₀ := baseDur hK spec
  have hfeas' := (isFracFeasible_iff (laminarExpandedSpec hK spec) σ' (alg'.sol σ')).mp
    (alg'.feasible σ')
  have hspec := embedSeq_spec hK spec σ
  rw [FracOnlineAlg.cost_eq, FracOnlineAlg.cost_eq, fracCost_eq, fracCost_eq,
    Finset.sum_comm,
    Finset.sum_comm (f := fun r k => (laminarExpandedSpec hK spec).cost k * alg'.sol σ' r k)]
  let spec' := laminarExpandedSpec hK spec
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (spec.cost_pos k))
  -- For each `s`, pick a maximizing rainy day `t_s` in block `(k, s)` (when nonzero)
  let S : Finset (Fin σ.length) := Finset.univ.filter fun s =>
    spec.duration k ∣ s.val ∧ (blockRainyDays spec σ k s).Nonempty
  have hpick : ∀ s ∈ S, ∃ t ∈ blockRainyDays spec σ k s,
      (laminarSimAlg hK spec alg').sol σ s k = embeddedCov hK spec alg' σ k t := by
    intro s hs
    have ⟨hdvd, hne⟩ : spec.duration k ∣ s.val ∧ (blockRainyDays spec σ k s).Nonempty := by
      simpa [S] using hs
    rcases Finset.exists_mem_eq_sup' hne (embeddedCov hK spec alg' σ k) with ⟨t, ht, hmax⟩
    refine ⟨t, ht, ?_⟩
    dsimp only [laminarSimAlg]
    simp only [hdvd, ↓reduceIte, finsetMaxZero, hne, ↓reduceDIte]
    exact hmax
  classical
  let witness : Fin σ.length → Fin σ.length := fun s =>
    if h : s ∈ S then Classical.choose (hpick s h) else s
  have hwit_mem : ∀ s (hs : s ∈ S), witness s ∈ blockRainyDays spec σ k s := fun s hs => by
    dsimp only [witness]; rw [dite_eq_left_of_eq_true (eq_true hs)]
    exact (Classical.choose_spec (hpick s hs)).1
  have hwit_eq : ∀ s (hs : s ∈ S),
      (laminarSimAlg hK spec alg').sol σ s k = embeddedCov hK spec alg' σ k (witness s) :=
    fun s hs => by
      dsimp only [witness]; rw [dite_eq_left_of_eq_true (eq_true hs)]
      exact (Classical.choose_spec (hpick s hs)).2
  have hsum_filter :
      (∑ s : Fin σ.length, (laminarSimAlg hK spec alg').sol σ s k) =
        ∑ s ∈ S, embeddedCov hK spec alg' σ k (witness s) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun s hs => hwit_eq s hs
    · intro s _ hs
      have hnot : ¬ (spec.duration k ∣ s.val ∧ (blockRainyDays spec σ k s).Nonempty) := by
        simpa [S] using hs
      dsimp only [laminarSimAlg]
      by_cases hdvd : spec.duration k ∣ s.val
      · have hempty : ¬ (blockRainyDays spec σ k s).Nonempty := fun h => hnot ⟨hdvd, h⟩
        simp [hdvd, finsetMaxZero, hempty]
      · simp [hdvd]
  rw [hsum_filter]
  -- Disjointness: no `r' : Fin σ'.length` covers both `φ(witness s₁ / d₀)` and `φ(witness s₂ / d₀)`
  have hdisj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → ∀ r : Fin σ'.length,
      ¬ (covers spec' k r.val (embedDay hK spec ((witness s₁).val / d₀)) ∧
         covers spec' k r.val (embedDay hK spec ((witness s₂).val / d₀))) := by
    intro s₁ hs₁ s₂ hs₂ hne r ⟨hc₁, hc₂⟩
    have hdvd₁ : spec.duration k ∣ s₁.val := (by simpa [S] using hs₁ : _ ∧ _).1
    have hdvd₂ : spec.duration k ∣ s₂.val := (by simpa [S] using hs₂ : _ ∧ _).1
    have hm₁ : covers spec.toPermitSpec k s₁.val (witness s₁).val :=
      (by simpa [blockRainyDays] using hwit_mem s₁ hs₁ : _ ∧ _).2
    have hm₂ : covers spec.toPermitSpec k s₂.val (witness s₂).val :=
      (by simpa [blockRainyDays] using hwit_mem s₂ hs₂ : _ ∧ _).2
    have hdiv_s : ∀ (s t : Fin σ.length), spec.duration k ∣ s.val →
        covers spec.toPermitSpec k s.val t.val →
        (t.val / d₀) / normDur hK spec k = s.val / spec.duration k := by
      intro s t hdvd hcov
      rw [covers_iff] at hcov
      rw [Nat.div_div_eq_div_mul, mul_comm, normDur_mul_baseDur hK spec k]
      obtain ⟨q, hq⟩ := hdvd
      have hpos := spec.duration_pos k
      have hr : t.val - spec.duration k * q < spec.duration k := by omega
      have ht_eq : t.val = (t.val - spec.duration k * q) + spec.duration k * q := by omega
      rw [ht_eq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr, zero_add, hq,
        Nat.mul_div_right _ hpos]
    have hq₁ := hdiv_s s₁ (witness s₁) hdvd₁ hm₁
    have hq₂ := hdiv_s s₂ (witness s₂) hdvd₂ hm₂
    have hne_q : s₁.val / spec.duration k ≠ s₂.val / spec.duration k := by
      intro heq
      apply hne; apply Fin.ext
      rw [← Nat.div_mul_cancel hdvd₁, ← Nat.div_mul_cancel hdvd₂, heq]
    rw [covers_iff] at hc₁ hc₂
    dsimp only [spec'] at hc₁ hc₂
    rcases lt_or_gt_of_ne hne_q with hlt | hgt
    · have hsep := embedDay_sep hK spec (k := k)
        (B₁ := (witness s₁).val / d₀) (B₂ := (witness s₂).val / d₀)
        (by rw [hq₁, hq₂]; exact hlt)
      omega
    · have hsep := embedDay_sep hK spec (k := k)
        (B₁ := (witness s₂).val / d₀) (B₂ := (witness s₁).val / d₀)
        (by rw [hq₁, hq₂]; exact hgt)
      omega
  -- Expand each `embeddedCov` as a sum over `r : Fin σ'.length`, swap sums, and use disjointness
  have hexpand :
      (∑ s ∈ S, embeddedCov hK spec alg' σ k (witness s)) =
        ∑ r : Fin σ'.length, ∑ s ∈ S,
          if covers spec' k r.val (embedDay hK spec ((witness s).val / d₀)) then
            alg'.sol σ' r k else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hrain : σ[witness s] = true := (by simpa [blockRainyDays] using hwit_mem s hs : _ ∧ _).1
    have hlt := hspec.1 (witness s) hrain
    unfold embeddedCov
    simp only [hlt, ↓reduceDIte]
    rw [permitCoverage_eq]
  rw [hexpand]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hex : ∃ s ∈ S, covers spec' k r.val (embedDay hK spec ((witness s).val / d₀))
  · rcases hex with ⟨s₀, hs₀, hcov₀⟩
    rw [Finset.sum_eq_single s₀]
    · simp [hcov₀]
    · intro s hs hne
      have hnot : ¬ covers spec' k r.val (embedDay hK spec ((witness s).val / d₀)) :=
        fun hc => hdisj s hs s₀ hs₀ hne r ⟨hc, hcov₀⟩
      simp [hnot]
    · intro h; exact False.elim (h hs₀)
  · push Not at hex
    have hzero : ∀ s ∈ S,
        (if covers spec' k r.val (embedDay hK spec ((witness s).val / d₀)) then
          alg'.sol σ' r k else 0) = 0 := fun s hs => by simp [hex s hs]
    rw [Finset.sum_eq_zero hzero]
    exact hfeas'.1 r k

/-- Lemma 5 (`lem:laminarsufficient`, fractional optimum): for every `K` and `ρ ≥ 0`, any
`ρ`-competitive online fractional algorithm for general PPP induces a `ρ`-competitive online
fractional algorithm for Laminar PPP. -/
theorem isLaminarFracCompetitive_of_isFracCompetitive {K : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : IsFracCompetitive K ρ) : IsLaminarFracCompetitive K ρ := by
  rw [isFracCompetitive_iff] at h
  rw [isLaminarFracCompetitive_iff]
  intro spec
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exfalso
    rcases h spec.toPermitSpec with ⟨alg', _⟩
    have hfeas := (isFracFeasible_iff spec.toPermitSpec [true] (alg'.sol [true])).mp
      (alg'.feasible [true])
    have h1 := hfeas.2 ⟨0, by simp⟩
    simp [dayCoverage_eq, rainVal_true] at h1
    linarith
  · rcases h (laminarExpandedSpec hK spec) with ⟨alg', halg'⟩
    refine ⟨laminarSimAlg hK spec alg', ?_⟩
    rw [LaminarFracOnlineAlg.isCompetitive_iff]
    intro σ
    have h1 := laminarSimAlg_cost_le hK spec alg' σ
    have h2 := (FracOnlineAlg.isCompetitive_iff alg' ρ).mp halg' (embedSeq hK spec σ)
    have h3 := optFrac_embedSeq_le_optLaminarFrac hK spec σ
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h3 hρ))

/-- Lemma 5 (`lem:laminarsufficient`, integral optimum): for every `K` and `ρ ≥ 0`, any online
fractional algorithm that is `ρ`-competitive against `opt_int` for general PPP induces a laminar
fractional online algorithm that is `ρ`-competitive against `optLaminarInt` for Laminar PPP. -/
theorem isLaminarFracCompetitiveAgainstInt_of_isFracCompetitiveAgainstInt {K : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h : IsFracCompetitiveAgainstInt K ρ) :
    IsLaminarFracCompetitiveAgainstInt K ρ := by
  rw [isFracCompetitiveAgainstInt_iff] at h
  rw [isLaminarFracCompetitiveAgainstInt_iff]
  intro spec
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exfalso
    rcases h spec.toPermitSpec with ⟨alg', _⟩
    have hfeas := (isFracFeasible_iff spec.toPermitSpec [true] (alg'.sol [true])).mp
      (alg'.feasible [true])
    have h1 := hfeas.2 ⟨0, by simp⟩
    simp [dayCoverage_eq, rainVal_true] at h1
    linarith
  · rcases h (laminarExpandedSpec hK spec) with ⟨alg', halg'⟩
    refine ⟨laminarSimAlg hK spec alg', ?_⟩
    rw [LaminarFracOnlineAlg.isCompetitiveAgainstInt_iff]
    intro σ
    have h1 := laminarSimAlg_cost_le hK spec alg' σ
    have h2 := (FracOnlineAlg.isCompetitiveAgainstInt_iff alg' ρ).mp halg' (embedSeq hK spec σ)
    have h3 := optInt_embedSeq_le_optLaminarInt hK spec σ
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h3 hρ))

end Papers.arxiv_2607_08262
