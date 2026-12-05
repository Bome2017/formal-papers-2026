module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junran Yu, Gregory Gutin, Hong-Jian Lai,
   Xiaoyan Zhang, "Sharp bounds and extremal structure of minimally strongly $k$-connected
   digraphs", arXiv:2610.14979, https://arxiv.org/abs/2610.14979v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14979.Preliminaries
public import Papers.arxiv_2610_14979.Sharpness

/-!
# Sharp Arc-Count Upper Bound for Minimally Strongly $k$-Connected Digraphs

This module formalizes the proof of the sharp arc-count upper bound and threshold sharpness at
order $3k - 1$ from Section 3 of Yu, Gutin, Lai, and Zhang (`arXiv:2610.14979v1`):
every finite simple minimally strongly $k$-connected digraph $D$ ($k \ge 2$) of order
$n \ge 3k - 1$ satisfies $|A(D)| \le 2k(n - k)$, and for every $k \ge 2$ the join digraph
$J_{k, 2k-1}$ has order $3k - 2$ and $2k(n - k) + 1$ arcs.

## Main declarations

- `arcCount_le_two_mul_mul_sub`
- `exists_minimallyStrong_arcCount_gt`
- `theorem_sharp_size`

## Source correspondence

- `mader_revise.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_14979

open Finset Function Relation

section PureAlgebraSizeBound

/-- Pure integer contradiction for Case 1 (`r ≤ s < k`, `k ≥ 3`, `n ≥ 3k - 1`). -/
private lemma pure_strict_case1 (n k r s p q h δp δm lam : ℤ)
    (hk : 3 ≤ k) (hn : 3 * k - 1 ≤ n)
    (hsm : k * (r + s - 2 * k) + 1 ≤ h - q)
    (hdp : δp = q + (n - r) * (s - k) - (s - p))
    (hdm : δm = q + (n - s) * (r - k) - (r - p))
    (hlam : lam = n - k + 1 - r - s + p)
    (hchg : lam * h ≤ δp + δm)
    (hp0 : 0 ≤ p) (hpr : p ≤ r) (hδm0 : 0 ≤ δm)
    (hrs : r ≤ s) (hsk : s < k) : False := by
  have h1 : 0 ≤ (k - s) * (k - s + n - 3 * k) := mul_nonneg (by omega) (by omega)
  have h2 : k * (s - r) ≤ (s - r) * (k - s + n - 2 * k) := by
    have : (s - r) * k ≤ (s - r) * (k - s + n - 2 * k) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  have h3 : n - k - 1 ≤ k * lam := by
    have : 0 ≤ (k - 1) * (n - 3 * k + 1) := mul_nonneg (by omega) (by omega)
    have : k * (n - 3 * k + 3) ≤ k * lam :=
      mul_le_mul_of_nonneg_left (by rw [hlam]; omega) (by omega)
    linarith
  have h4 : 0 < lam := by omega
  have h5 : (s - r) * (n - k - 1) ≤ lam * (k * (s - r)) := by
    have hmul : (s - r) * (n - k - 1) ≤ (s - r) * (k * lam) :=
      mul_le_mul_of_nonneg_left h3 (by omega)
    linarith
  have h6 : 2 * δm ≤ lam * δm := mul_le_mul_of_nonneg_right (by omega) hδm0
  have h7 : lam * (k * (s - r) + δm + 1) ≤ lam * h := by
    have hle : k * (s - r) + δm + 1 ≤ h := by
      have hid : (k - s) * (k - s + n - 3 * k) + (s - r) * (k - s + n - 2 * k) + (r - p) =
          k * (r + s - 2 * k) - (n - s) * (r - k) + (r - p) := by ring
      linarith [h1, h2, hsm, hdm]
    exact mul_le_mul_of_nonneg_left hle (le_of_lt h4)
  have hdef : δp + δm = 2 * δm + (s - r) * (n - k - 1) := by
    have : δp - δm = (s - r) * (n - k - 1) := by rw [hdp, hdm]; ring
    linarith
  have hring : lam * (k * (s - r) + δm + 1) = lam * (k * (s - r)) + lam * δm + lam := by ring
  linarith

/-- Pure integer contradiction for Case 2 (`1 ≤ r < k ≤ s`, `k ≥ 3`, `n ≥ 3k - 1`). -/
private lemma pure_strict_case2 (n k r s p q h δp δm lam : ℤ)
    (hk : 3 ≤ k) (hn : 3 * k - 1 ≤ n)
    (hsm : k * (r + s - 2 * k) + 1 ≤ h - q)
    (hdp : δp = q + (n - r) * (s - k) - (s - p))
    (hdm : δm = q + (n - s) * (r - k) - (r - p))
    (hlam : lam = n - k + 1 - r - s + p)
    (hchg : lam * h ≤ δp + δm)
    (hfor : 0 < h → h + 1 ≤ r + s)
    (hpr : p ≤ r) (hδm0 : 0 ≤ δm)
    (hr1 : 1 ≤ r) (hrk : r < k) (hks : k ≤ s) : False := by
  have hq_id : q = δm + (k - r) * (n - s) + (r - p) := by rw [hdm]; ring
  have hq_mul : (k - r) * (2 * k - 1 - (s - k)) ≤ (k - r) * (n - s) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hq_lb : (k - r) * (2 * k - 1 - (s - k)) ≤ q := by linarith
  have hh_id : (k - r) * (2 * k - 1 - (s - k)) + k * (r + s - 2 * k) + 1 =
      (k - r) * (k - 1) + (s - k) * r + 1 := by ring
  have hh_lb : (k - r) * (k - 1) + (s - k) * r + 1 ≤ h := by linarith
  have hh_pos : 0 < h := by
    have : 0 ≤ (k - r) * (k - 1) := mul_nonneg (by omega) (by omega)
    have : 0 ≤ (s - k) * r := mul_nonneg (by omega) (by omega)
    linarith
  have hh_ub : h + 1 ≤ r + s := hfor hh_pos
  have hac_id : (k - r) * k + (s - k) * (r - 1) - (2 * k - 2) =
      ((k - r) * (k - 1) + (s - k) * r + 2) - (r + s) := by ring
  have hac : (k - r) * k + (s - k) * (r - 1) ≤ 2 * k - 2 := by linarith
  have hr_eq : r = k - 1 := by
    by_contra hne
    have : 2 * k ≤ (k - r) * k := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have : 0 ≤ (s - k) * (r - 1) := mul_nonneg (by omega) (by omega)
    linarith
  have hs_ub : s ≤ k + 1 := by
    by_contra hgt_s
    have hmul : 2 * (k - 2) ≤ (s - k) * (k - 2) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [hr_eq] at hac
    have hid : (k - (k - 1)) * k + (s - k) * (k - 1 - 1) = k + (s - k) * (k - 2) := by ring
    linarith
  rcases (show s = k ∨ s = k + 1 by omega) with hs_eq | hs_eq
  · -- Subcase 2.1: s = k
    rw [hr_eq, hs_eq] at hsm hdp hdm hlam hh_ub
    ring_nf at hsm hdp hdm hlam
    have hq_21 : q = n - 1 - p + δm := by linarith [hdm]
    have hh_21 : n - k - p + δm ≤ h := by linarith [hsm, hq_21]
    have hdef_21 : δp + δm = n - k - 1 + 2 * δm := by linarith [hdp, hdm, hq_21]
    have hlam_21 : lam = n - 3 * k + 2 + p := by linarith [hlam]
    have hp_ge : n - 3 * k + 2 + δm ≤ p := by omega
    have hlam_ge2 : 2 ≤ lam := by omega
    have hh_ge : k - 1 + (n - 3 * k + 2) + δm ≤ h := by omega
    have hmul : 2 * h ≤ lam * h := mul_le_mul_of_nonneg_right hlam_ge2 (by omega)
    linarith
  · -- Subcase 2.2: s = k + 1
    rw [hr_eq, hs_eq] at hsm hdp hdm hlam hh_ub
    ring_nf at hsm hdp hdm hlam
    have hq_22 : q = n - 2 - p + δm := by linarith [hdm]
    have hh_22 : q + 1 ≤ h := by linarith [hsm]
    have hn_eq : n = 3 * k - 1 := by omega
    have hδm0' : δm = 0 := by omega
    have hp_eq : p = k - 1 := by omega
    have hh_eq : h = 2 * k - 1 := by omega
    have hlam_22 : lam = k - 1 := by omega
    have hdef_22 : δp + δm = 4 * k - 4 := by linarith [hdp, hdm]
    have hcontra : (k - 1) * (2 * k - 1) ≤ 4 * k - 4 := by
      rwa [hlam_22, hh_eq, hdef_22] at hchg
    have hquad : 0 ≤ (k - 3) * (2 * k - 1) := mul_nonneg (by omega) (by omega)
    have hid : (k - 1) * (2 * k - 1) - (4 * k - 4) = (k - 3) * (2 * k - 1) + 2 := by ring
    linarith

/-- Pure integer reduction for Subcase 3.1 (`r = k`, `s = k`, `k ≥ 3`, `n ≥ 3k - 1`). -/
private lemma pure_strict_case3_kk (n k p q h δp δm lam : ℤ)
    (hn : 3 * k - 1 ≤ n)
    (hsm : k * (k + k - 2 * k) + 1 ≤ h - q)
    (hdp : δp = q + (n - k) * (k - k) - (k - p))
    (hdm : δm = q + (n - k) * (k - k) - (k - p))
    (hlam : lam = n - k + 1 - k - k + p)
    (hchg : lam * h ≤ δp + δm)
    (hfor : 0 < h → h + 1 ≤ k + k)
    (hp0 : 0 ≤ p) (hpk : p ≤ k) (hq0 : 0 ≤ q) :
    0 ≤ lam ∧ lam ≤ 1 ∧ 2 * δm < h := by
  ring_nf at hsm hdp hdm hlam
  have hh_ub : h + 1 ≤ 2 * k := by have := hfor (by omega); omega
  have hlam_lt2 : lam ≤ 1 := by
    by_contra hge2
    have : 2 * h ≤ lam * h := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  refine ⟨by omega, hlam_lt2, by omega⟩

/-- Pure integer reduction for Subcase 3.2 (`r = k`, `s = k + 1`, `k ≥ 3`, `n ≥ 3k - 1`). -/
private lemma pure_strict_case3_kk1 (n k p q h δp δm lam : ℤ)
    (hk : 3 ≤ k) (hn : 3 * k - 1 ≤ n)
    (hsm : k * (k + (k + 1) - 2 * k) + 1 ≤ h - q)
    (hdp : δp = q + (n - k) * (k + 1 - k) - (k + 1 - p))
    (hdm : δm = q + (n - (k + 1)) * (k - k) - (k - p))
    (hlam : lam = n - k + 1 - k - (k + 1) + p)
    (hchg : lam * h ≤ δp + δm)
    (hfor : 0 < h → h + 1 ≤ k + (k + 1))
    (hp0 : 0 ≤ p) (hpk : p ≤ k) (hq0 : 0 ≤ q) (hδm0 : 0 ≤ δm) :
    (n = 3 * k - 1 ∧ h = 2 * k ∧ p = 1 ∧ δp + δm = 2 * k - 2) ∨
      (n = 3 * k - 1 ∧ h = 2 * k ∧ p = 2 ∧ δp + δm = 2 * k ∧ lam = 1) := by
  ring_nf at hsm hdp hdm
  have hh_ub : h + 1 ≤ 2 * k + 1 := by have := hfor (by omega); omega
  have hdef_sum : δp + δm = 2 * δm + 2 * k + lam - p - 1 := by
    rw [hdp, hdm, hlam]; ring
  have hpoly : (lam - 1) * (2 * k - p) + 1 + (lam - 2) * δm ≤ lam * h - (δp + δm) := by
    have hmul : lam * (2 * k - p + δm + 1) ≤ lam * h :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hid : lam * (2 * k - p + δm + 1) - (2 * δm + 2 * k + lam - p - 1) =
        (lam - 1) * (2 * k - p) + 1 + (lam - 2) * δm := by ring
    linarith
  have hlam_lt2 : lam ≤ 1 := by
    by_contra hge2
    have h1 : 0 < (lam - 1) * (2 * k - p) + 1 := by
      have : 0 ≤ (lam - 1) * (2 * k - p) := mul_nonneg (by omega) (by omega)
      linarith
    have h2 : 0 ≤ (lam - 2) * δm := mul_nonneg (by omega) hδm0
    linarith
  rcases (show lam = 0 ∨ lam = 1 by omega) with hl0 | hl1
  · left; refine ⟨by omega, by omega, by omega, by omega⟩
  · right
    have h1 : 1 ≤ δm := by rw [hl1] at hpoly hchg; linarith
    refine ⟨by omega, by omega, by omega, by omega, hl1⟩

/-- Pure integer reduction for Subcase 3.3 (`r = k`, `s = k + 2`, `k ≥ 3`, `n ≥ 3k - 1`). -/
private lemma pure_strict_case3_kk2 (n k p q h δp δm lam : ℤ)
    (hk : 3 ≤ k) (hn : 3 * k - 1 ≤ n)
    (hsm : k * (k + (k + 2) - 2 * k) + 1 ≤ h - q)
    (hdp : δp = q + (n - k) * (k + 2 - k) - (k + 2 - p))
    (hdm : δm = q + (n - (k + 2)) * (k - k) - (k - p))
    (hlam : lam = n - k + 1 - k - (k + 2) + p)
    (hchg : lam * h ≤ δp + δm)
    (hfor : 0 < h → h + 1 ≤ k + (k + 2))
    (hp0 : 0 ≤ p) (hpk : p ≤ k) (hq0 : 0 ≤ q) (hδm0 : 0 ≤ δm) :
    k = 3 ∧ n = 8 ∧ p = 3 ∧ h = 7 ∧ δp = 8 ∧ δm = 0 ∧ lam = 1 := by
  ring_nf at hsm hdp hdm
  have hh_ub : h + 1 ≤ 2 * k + 2 := by have := hfor (by omega); omega
  have hq_eq : q = 0 := by omega
  have hh_eq : h = 2 * k + 1 := by omega
  have hp_eq : p = k := by omega
  have hdm_eq : δm = 0 := by omega
  have hdp_eq : δp = 2 * (k + lam) := by rw [hdp, hlam, hq_eq, hp_eq]; ring
  have hlam1 : lam = 1 := by
    by_contra hne1
    have hlam2 : 2 ≤ lam := by omega
    have hnonneg : 0 ≤ (lam - 2) * (2 * k - 1) := mul_nonneg (by omega) (by omega)
    have hid : lam * (2 * k + 1) - 2 * (k + lam) =
        (lam - 2) * (2 * k - 1) + 2 * k - 2 := by ring
    rw [hh_eq, hdp_eq, hdm_eq] at hchg
    linarith
  refine ⟨by omega, by omega, by omega, by omega, by omega, hdm_eq, hlam1⟩

/-- Pure integer contradiction for Subcase 3.4 (`r = k + 1`, `s = k + 1`, `k ≥ 3`, `k ≤ p`). -/
private lemma pure_strict_case3_k1k1 (n k p q h δp δm lam : ℤ)
    (hk : 3 ≤ k) (hn : 3 * k - 1 ≤ n)
    (hsm : k * (k + 1 + (k + 1) - 2 * k) + 1 ≤ h - q)
    (hdp : δp = q + (n - (k + 1)) * (k + 1 - k) - (k + 1 - p))
    (hdm : δm = q + (n - (k + 1)) * (k + 1 - k) - (k + 1 - p))
    (hlam : lam = n - k + 1 - (k + 1) - (k + 1) + p)
    (hchg : lam * h ≤ δp + δm)
    (hfor : 0 < h → h + 1 ≤ k + 1 + (k + 1))
    (hpk : k ≤ p) (hq0 : 0 ≤ q) : False := by
  ring_nf at hsm hdp hdm
  have hh_ub : h + 1 ≤ 2 * k + 2 := by have := hfor (by omega); omega
  have hq_eq : q = 0 := by omega
  have hh_eq : h = 2 * k + 1 := by omega
  have hdef_eq : δp + δm = 2 * (k - 1 + lam) := by rw [hdp, hdm, hlam, hq_eq]; ring
  have hlam1 : 1 ≤ lam := by omega
  have hnonneg : 0 ≤ (lam - 1) * (2 * k - 1) := mul_nonneg (by omega) (by omega)
  have hid : lam * (2 * k + 1) - 2 * (k - 1 + lam) =
      (lam - 1) * (2 * k - 1) + 1 := by ring
  rw [hh_eq, hdef_eq] at hchg
  linarith

/-- Pure integer contradiction for `k = 2` (`n ≥ 5`, `r ≥ 2`, `s ≥ 2`). -/
private lemma pure_strict_k2 (n r s p q h δp δm lam : ℤ)
    (hsm : 2 * (r + s - 4) + 1 ≤ h - q)
    (hdp : δp = q + (n - r) * (s - 2) - (s - p))
    (hdm : δm = q + (n - s) * (r - 2) - (r - p))
    (hlam : lam = n - 1 - r - s + p)
    (hchg : lam * h ≤ δp + δm)
    (hfor : 0 < h → h + 1 ≤ r + s)
    (hpr : p ≤ r) (hps : p ≤ s) (hq0 : 0 ≤ q)
    (hr2 : 2 ≤ r) (hs2 : 2 ≤ s)
    (hk2_r : r = 2 → h ≤ δm) (hk2_s : s = 2 → h ≤ δp)
    (hk2_m : h ≤ δm) : False := by
  have hh_lb : q + 2 * (r - 2 + (s - 2)) + 1 ≤ h := by omega
  have hh_ub : h + 1 ≤ r + s := hfor (by omega)
  have hqrs : q + (r - 2) + (s - 2) ≤ 2 := by omega
  have hr_ne2 : r ≠ 2 := by
    intro hr
    have h1 : h ≤ δm := hk2_r hr
    have h2 : δm ≤ q := by rw [hdm, hr]; ring_nf; omega
    omega
  have hs_ne2 : s ≠ 2 := by
    intro hs
    have h1 : h ≤ δp := hk2_s hs
    have h2 : δp ≤ q := by rw [hdp, hs]; ring_nf; omega
    omega
  have hr3 : r = 3 := by omega
  have hs3 : s = 3 := by omega
  have hq0' : q = 0 := by omega
  have hh5 : h = 5 := by omega
  have hdm_eq : δm = lam + 1 := by rw [hdm, hlam, hr3, hs3, hq0']; ring
  have hdef_eq : δp + δm = 2 * (lam + 1) := by rw [hdp, hdm, hlam, hr3, hs3, hq0']; ring
  have h5_le : 5 ≤ δm := by omega
  have hlam4 : 4 ≤ lam := by omega
  have hmul : 4 * 5 ≤ lam * 5 := mul_le_mul_of_nonneg_right hlam4 (by omega)
  rw [hh5, hdef_eq] at hchg
  omega

end PureAlgebraSizeBound

section SizeBoundHelpers
variable {V : Type*} [Fintype V]

/-- Under `|A(D)| ≥ 2k(n - k) + 1`, `h - q ≥ k(r + s - 2k) + 1` in `ℤ`. -/
private lemma strict_master_ineq {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hmin : D.IsMinimallyStrong k)
    (hgt : 2 * k * (Fintype.card V - k) + 1 ≤ D.arcCount) :
    (k : ℤ) * ((outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ) - 2 * (k : ℤ)) + 1 ≤
      (heavyArcCount D k : ℤ) - (lightArcCount D k : ℤ) := by
  have hm := master_arcCount_eq_int hloop hmin.1
  have hkn : k ≤ Fintype.card V :=
    le_of_lt (Digraph.isVertexStrong_iff_card_and_induce_compl.mp hmin.1).1
  have hgt' : 2 * (k : ℤ) * ((Fintype.card V : ℤ) - (k : ℤ)) + 1 ≤ (D.arcCount : ℤ) := by
    zify [hkn] at hgt; exact hgt
  linarith

/-- Bundled integer identities and inequalities under `|A(D)| ≥ 2k(n - k) + 1` for `k ≥ 3`. -/
private lemma strict_case3_setup {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k)
    (hgt : 2 * k * (Fintype.card V - k) + 1 ≤ D.arcCount) :
    ((k : ℤ) * ((outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ) - 2 * (k : ℤ)) + 1 ≤
      (heavyArcCount D k : ℤ) - (lightArcCount D k : ℤ)) ∧
    (0 < (heavyArcCount D k : ℤ) →
      (heavyArcCount D k : ℤ) + 1 ≤ (outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ)) ∧
    ((posDefect D k : ℤ) = (lightArcCount D k : ℤ) +
      ((Fintype.card V : ℤ) - (outHeavyCount D k : ℤ)) *
        ((inHeavyCount D k : ℤ) - (k : ℤ)) -
      ((inHeavyCount D k : ℤ) - (biHeavyCount D k : ℤ))) ∧
    ((negDefect D k : ℤ) = (lightArcCount D k : ℤ) +
      ((Fintype.card V : ℤ) - (inHeavyCount D k : ℤ)) *
        ((outHeavyCount D k : ℤ) - (k : ℤ)) -
      ((outHeavyCount D k : ℤ) - (biHeavyCount D k : ℤ))) ∧
    (excessParam D k = (Fintype.card V : ℤ) - (k : ℤ) + 1 - (outHeavyCount D k : ℤ) -
      (inHeavyCount D k : ℤ) + (biHeavyCount D k : ℤ)) ∧
    (excessParam D k * (heavyArcCount D k : ℤ) ≤
      (posDefect D k : ℤ) + (negDefect D k : ℤ)) :=
  ⟨strict_master_ineq hloop hmin hgt,
    fun hh ↦ by
      have hh' : 0 < heavyArcCount D k := by exact_mod_cast hh
      exact_mod_cast heavyArcCount_add_one_le_of_pos hloop (by omega) hmin hh',
    posDefect_eq_int hloop hmin.1,
    negDefect_eq_int hloop hmin.1,
    excessParam_def D k,
    excessParam_mul_heavyArcCount_le_defect_sum hloop (by omega) hmin⟩

/-- Pigeonhole witness: if total arc charge is strictly less than `h`, some heavy arc has
charge `0`. -/
private lemma exists_arcCharge_eq_zero_of_sum_lt {D : Digraph V} {k : ℕ} (hk : 1 ≤ k)
    (hmin : D.IsMinimallyStrong k)
    (hlt : ∑ e : ↑(heavyArcFinset D k),
      arcCharge hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ < heavyArcCount D k) :
    ∃ e : ↑(D.heavyArcSet k), arcCharge hk hmin e = 0 := by
  by_contra! hall
  have hsum1 : heavyArcCount D k ≤ ∑ e : ↑(heavyArcFinset D k),
      arcCharge hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := by
    calc heavyArcCount D k = ∑ _e : ↑(heavyArcFinset D k), 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_heavyArcFinset,
            smul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun e _ ↦
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hall ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩))
  omega

/-- For `k ≥ 3` and `|A(D)| ≥ 2k(n - k) + 1`, `r + s ≤ 2k + 2`. -/
private lemma strict_small_core {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k)
    (hgt : 2 * k * (Fintype.card V - k) + 1 ≤ D.arcCount) :
    outHeavyCount D k + inHeavyCount D k ≤ 2 * k + 2 := by
  have hsm := strict_master_ineq hloop hmin hgt
  rcases Nat.eq_zero_or_pos (heavyArcCount D k) with hh0 | hhpos
  · have hle : (k : ℤ) * ((outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ) - 2 * (k : ℤ)) +
        1 ≤ 0 := by omega
    nlinarith
  · have hfor : (heavyArcCount D k : ℤ) + 1 ≤
        (outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ) := by
      exact_mod_cast heavyArcCount_add_one_le_of_pos hloop (by omega) hmin hhpos
    have : ((k : ℤ) - 1) * ((outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ) - 2 * (k : ℤ)) ≤
        2 * (k : ℤ) - 2 := by nlinarith
    nlinarith

/-- Case 2 (`r < k ≤ s`) exclusion for `k ≥ 3` and `|A(D)| ≥ 2k(n - k) + 1`. -/
private lemma absurd_strict_case2_ordered {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k) (hn : 3 * k - 1 ≤ Fintype.card V)
    (hgt : 2 * k * (Fintype.card V - k) + 1 ≤ D.arcCount)
    (hrk : outHeavyCount D k < k) (hks : k ≤ inHeavyCount D k) : False := by
  obtain ⟨hsm, hfor, hdp, hdm, hlam, hchg⟩ := strict_case3_setup hloop hk hmin hgt
  have hr1 : 1 ≤ outHeavyCount D k := by
    by_contra h0
    have hr0 : outHeavyCount D k = 0 := by omega
    have hp0 : biHeavyCount D k = 0 :=
      Nat.eq_zero_of_le_zero (hr0 ▸ biHeavyCount_le_outHeavyCount D k)
    have hh0 : heavyArcCount D k = 0 := heavyArcCount_eq_zero_of_outHeavyCount_eq_zero hr0
    rw [hr0, hp0] at hdm; rw [hr0, hh0] at hsm
    ring_nf at hdm hsm
    have hkn : (k : ℤ) * (Fintype.card V : ℤ) ≤ 2 * (k : ℤ) ^ 2 - 1 := by linarith
    have hn_cast : 3 * (k : ℤ) - 1 ≤ (Fintype.card V : ℤ) := by omega
    have hmul : (k : ℤ) * (3 * (k : ℤ) - 1) ≤ (k : ℤ) * (Fintype.card V : ℤ) :=
      mul_le_mul_of_nonneg_left hn_cast (by omega)
    nlinarith
  exact pure_strict_case2 (Fintype.card V) k (outHeavyCount D k) (inHeavyCount D k)
    (biHeavyCount D k) (lightArcCount D k) (heavyArcCount D k)
    (posDefect D k) (negDefect D k) (excessParam D k)
    (by omega) (by omega) hsm hdp hdm hlam hchg hfor
    (by exact_mod_cast biHeavyCount_le_outHeavyCount D k)
    (Nat.cast_nonneg _)
    (by exact_mod_cast hr1) (by exact_mod_cast hrk) (by exact_mod_cast hks)

/-- Subcase 3.1 (`(r, s) = (k, k)`) exclusion for `k ≥ 3` and `|A(D)| ≥ 2k(n - k) + 1`. -/
private lemma absurd_strict_case3_kk {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k) (hn : 3 * k - 1 ≤ Fintype.card V)
    (hgt : 2 * k * (Fintype.card V - k) + 1 ≤ D.arcCount)
    (hr : outHeavyCount D k = k) (hs : inHeavyCount D k = k) : False := by
  obtain ⟨hsm, hfor, hdp, hdm, hlam, hchg⟩ := strict_case3_setup hloop hk hmin hgt
  rw [hr, hs] at hsm hdp hdm hlam hfor
  obtain ⟨_, _, h2δ_lt⟩ := pure_strict_case3_kk (Fintype.card V) k (biHeavyCount D k)
    (lightArcCount D k) (heavyArcCount D k) (posDefect D k) (negDefect D k) (excessParam D k)
    (by omega) hsm hdp hdm hlam hchg hfor
    (Nat.cast_nonneg _) (by exact_mod_cast (biHeavyCount_le_outHeavyCount D k).trans_eq hr)
    (Nat.cast_nonneg _)
  have hsum_w : ∑ e : ↑(heavyArcFinset D k), arcCharge (by omega) hmin
      ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ < heavyArcCount D k := by
    have h := sum_arcCharge_le_defect_sum hloop (by omega) hmin
    have : posDefect D k = negDefect D k := by omega
    omega
  obtain ⟨e', hw0⟩ := exists_arcCharge_eq_zero_of_sum_lt (by omega) hmin hsum_w
  have hex_le := excessParam_le_arcCharge hloop (by omega) hmin e'
  rw [hw0, excessParam_def] at hex_le
  have hcard_n : Fintype.card V = 3 * k - 1 := by omega
  have hp0 : biHeavyCount D k = 0 := by omega
  have ht := chosenSepTriple_isArcSepTriple (by omega) hmin e'
  rw [arcCharge_def] at hw0
  have hsub_pos := subset_outHeavySet_of_alphaCharge_eq_zero hloop
    (by omega : alphaCharge _ hmin e' = 0)
  have hsub_neg := subset_inHeavySet_of_etaCharge_eq_zero hloop
    (by omega : etaCharge _ hmin e' = 0)
  have hpos_eq : posFrag (by omega) hmin e' = outHeavySet D k :=
    Set.eq_of_subset_of_ncard_le hsub_pos (by
      have := ht.ncard_pos_add_neg
      have := Set.ncard_le_ncard hsub_neg (Set.toFinite _)
      rw [← outHeavyCount_def, ← inHeavyCount_def, hr, hs, hcard_n] at *; omega) (Set.toFinite _)
  have hneg_eq : negFrag (by omega) hmin e' = inHeavySet D k :=
    Set.eq_of_subset_of_ncard_le hsub_neg (by
      have := ht.ncard_pos_add_neg
      have := Set.ncard_le_ncard hsub_pos (Set.toFinite _)
      rw [← outHeavyCount_def, ← inHeavyCount_def, hr, hs, hcard_n] at *; omega) (Set.toFinite _)
  have hh1 := heavyArcCount_eq_one_of_frag_eq hpos_eq hneg_eq
  omega

/-- Subcase 3.2 (`(r, s) = (k, k + 1)`) exclusion for `k ≥ 3` and `|A(D)| ≥ 2k(n - k) + 1`. -/
private lemma absurd_strict_case3_kk1 {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k) (hn : 3 * k - 1 ≤ Fintype.card V)
    (hgt : 2 * k * (Fintype.card V - k) + 1 ≤ D.arcCount)
    (hr : outHeavyCount D k = k) (hs : inHeavyCount D k = k + 1) : False := by
  classical
  obtain ⟨hsm, hfor, hdp, hdm, hlam, hchg⟩ := strict_case3_setup hloop hk hmin hgt
  rw [hr, hs] at hsm hdp hdm hlam hfor
  have hcases := pure_strict_case3_kk1 (Fintype.card V) k (biHeavyCount D k)
    (lightArcCount D k) (heavyArcCount D k) (posDefect D k) (negDefect D k) (excessParam D k)
    (by omega) (by omega) hsm (by push_cast at hdp; exact hdp)
    (by push_cast at hdm; exact hdm) (by push_cast at hlam; exact hlam) hchg
    (by push_cast at hfor; exact hfor)
    (Nat.cast_nonneg _) (by exact_mod_cast (biHeavyCount_le_outHeavyCount D k).trans_eq hr)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rcases hcases with ⟨hn_z, hh_z, hp_z, hdef_z⟩ | ⟨hn_z, hh_z, hp_z, hdef_z, hlam1⟩
  · -- Subcase 3.2.1: (p, δ) = (1, 0)
    have hcard_n : Fintype.card V = 3 * k - 1 := by omega
    have hh_eq2k : heavyArcCount D k = 2 * k := by omega
    have hp_nat : biHeavyCount D k = 1 := by omega
    have hdef_2k2 : posDefect D k + negDefect D k = 2 * k - 2 := by omega
    have hsum_lt : ∑ e : ↑(heavyArcFinset D k),
        arcCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ < heavyArcCount D k := by
      have := sum_arcCharge_le_defect_sum hloop (by omega) hmin
      omega
    obtain ⟨e', hw0⟩ := exists_arcCharge_eq_zero_of_sum_lt (by omega) hmin hsum_lt
    have ht := chosenSepTriple_isArcSepTriple (by omega) hmin e'
    obtain ⟨z, hz_eq⟩ := Set.ncard_eq_one.mp hp_nat
    rw [arcCharge_def] at hw0
    have hsub_pos := subset_outHeavySet_of_alphaCharge_eq_zero hloop
      (by omega : alphaCharge _ hmin e' = 0)
    have hsub_neg := subset_inHeavySet_of_etaCharge_eq_zero hloop
      (by omega : etaCharge _ hmin e' = 0)
    have hsum_frags : (posFrag (by omega) hmin e').ncard +
        (negFrag (by omega) hmin e').ncard = 2 * k := by
      have := ht.ncard_pos_add_neg; omega
    have hun_rc : (outHeavySet D k ∪ inHeavySet D k).ncard = 2 * k := by
      have := ncard_outHeavySet_union_inHeavySet_add_biHeavyCount D k; omega
    have hun_eq : posFrag (by omega) hmin e' ∪ negFrag (by omega) hmin e' =
        outHeavySet D k ∪ inHeavySet D k :=
      Set.eq_of_subset_of_ncard_le (Set.union_subset_union hsub_pos hsub_neg) (by
        rw [Set.ncard_union_eq ht.disjoint_pos_neg (Set.toFinite _) (Set.toFinite _)]; omega)
        (Set.toFinite _)
    have hz_mem : z ∈ outHeavySet D k ∩ inHeavySet D k := by rw [hz_eq]; rfl
    rcases (hun_eq ▸ Set.mem_union_left _ hz_mem.1 :
        z ∈ posFrag (by omega) hmin e' ∪ negFrag (by omega) hmin e') with hzP | hzN
    · have hpos_eq : posFrag (by omega) hmin e' = outHeavySet D k :=
        Set.eq_of_subset_of_ncard_le hsub_pos (by
          have : (negFrag (by omega) hmin e').ncard ≤ k := by
            have hsubN : negFrag (by omega) hmin e' ⊆ inHeavySet D k \ {z} := fun w hw ↦
              ⟨hsub_neg hw, fun hwz ↦ Set.disjoint_left.mp ht.disjoint_pos_neg hzP (hwz ▸ hw)⟩
            have := Set.ncard_le_ncard hsubN (Set.toFinite _)
            have := Set.ncard_sdiff_singleton_add_one hz_mem.2 (Set.toFinite _)
            rw [← inHeavyCount_def, hs] at *; omega
          rw [← outHeavyCount_def, hr]; omega) (Set.toFinite _)
      have hneg_eq : negFrag (by omega) hmin e' = inHeavySet D k \ {z} :=
        Set.eq_of_subset_of_ncard_le (fun w hw ↦ ⟨hsub_neg hw, fun hwz ↦
          Set.disjoint_left.mp ht.disjoint_pos_neg hzP (hwz ▸ hw)⟩) (by
          have := Set.ncard_sdiff_singleton_add_one hz_mem.2 (Set.toFinite _)
          have := Set.ncard_le_ncard hsub_pos (Set.toFinite _)
          rw [← outHeavyCount_def, ← inHeavyCount_def, hr, hs] at *; omega) (Set.toFinite _)
      have hsub_arcs : D.heavyArcSet k ⊆ insert e'.1 ((fun u ↦ (u, z)) '' outHeavySet D k) := by
        rintro ⟨u, v⟩ ⟨huv, huR, hvC⟩
        by_cases hvz : v = z
        · subst hvz; exact .inr ⟨u, huR, rfl⟩
        · have hm : (u, v) ∈ D.arcSetBetween (posFrag (by omega) hmin e')
              (negFrag (by omega) hmin e') := ⟨hpos_eq ▸ huR, hneg_eq ▸ ⟨hvC, hvz⟩, huv⟩
          rw [ht.arcSetBetween_eq] at hm; exact .inl hm
      have : heavyArcCount D k ≤ k + 1 := by
        rw [heavyArcCount_def]
        calc (D.heavyArcSet k).ncard
            ≤ (insert e'.1 ((fun u ↦ (u, z)) '' outHeavySet D k)).ncard :=
              Set.ncard_le_ncard hsub_arcs (Set.toFinite _)
          _ ≤ ((fun u ↦ (u, z)) '' outHeavySet D k).ncard + 1 := Set.ncard_insert_le _ _
          _ ≤ (outHeavySet D k).ncard + 1 :=
              Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite _)) 1
          _ = k + 1 := by rw [← outHeavyCount_def, hr]
      omega
    · have hneg_eq : negFrag (by omega) hmin e' = inHeavySet D k :=
        Set.eq_of_subset_of_ncard_le hsub_neg (by
          have : (posFrag (by omega) hmin e').ncard ≤ k - 1 := by
            have hsubP : posFrag (by omega) hmin e' ⊆ outHeavySet D k \ {z} := fun w hw ↦
              ⟨hsub_pos hw, fun hwz ↦ Set.disjoint_left.mp ht.disjoint_pos_neg (hwz ▸ hw) hzN⟩
            have := Set.ncard_le_ncard hsubP (Set.toFinite _)
            have := Set.ncard_sdiff_singleton_add_one hz_mem.1 (Set.toFinite _)
            rw [← outHeavyCount_def, hr] at *; omega
          rw [← inHeavyCount_def, hs]; omega) (Set.toFinite _)
      have hpos_eq : posFrag (by omega) hmin e' = outHeavySet D k \ {z} :=
        Set.eq_of_subset_of_ncard_le (fun w hw ↦ ⟨hsub_pos hw, fun hwz ↦
          Set.disjoint_left.mp ht.disjoint_pos_neg (hwz ▸ hw) hzN⟩) (by
          have := Set.ncard_sdiff_singleton_add_one hz_mem.1 (Set.toFinite _)
          have := Set.ncard_le_ncard hsub_neg (Set.toFinite _)
          rw [← outHeavyCount_def, ← inHeavyCount_def, hr, hs] at *; omega) (Set.toFinite _)
      have hsub_arcs : D.heavyArcSet k ⊆ insert e'.1 ((fun v ↦ (z, v)) '' inHeavySet D k) := by
        rintro ⟨u, v⟩ ⟨huv, huR, hvC⟩
        by_cases huz : u = z
        · subst huz; exact .inr ⟨v, hvC, rfl⟩
        · have hm : (u, v) ∈ D.arcSetBetween (posFrag (by omega) hmin e')
              (negFrag (by omega) hmin e') := ⟨hpos_eq ▸ ⟨huR, huz⟩, hneg_eq ▸ hvC, huv⟩
          rw [ht.arcSetBetween_eq] at hm; exact .inl hm
      have : heavyArcCount D k ≤ k + 2 := by
        rw [heavyArcCount_def]
        calc (D.heavyArcSet k).ncard
            ≤ (insert e'.1 ((fun v ↦ (z, v)) '' inHeavySet D k)).ncard :=
              Set.ncard_le_ncard hsub_arcs (Set.toFinite _)
          _ ≤ ((fun v ↦ (z, v)) '' inHeavySet D k).ncard + 1 := Set.ncard_insert_le _ _
          _ ≤ (inHeavySet D k).ncard + 1 :=
              Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite _)) 1
          _ = k + 2 := by rw [← inHeavyCount_def, hs]
      omega
  · -- Subcase 3.2.2: (p, δ) = (2, 1)
    have hcard_n : Fintype.card V = 3 * k - 1 := by omega
    have hh_eq2k : heavyArcCount D k = 2 * k := by omega
    have hp_nat : biHeavyCount D k = 2 := by omega
    have hdef_2k : posDefect D k + negDefect D k = 2 * k := by omega
    have hall_w1 : ∀ e : ↑(heavyArcFinset D k),
        arcCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ = 1 := by
      have hsum_le := sum_arcCharge_le_defect_sum hloop (by omega) hmin
      have hge1 : ∀ e : ↑(heavyArcFinset D k),
          1 ≤ arcCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := fun e ↦ by
        have := excessParam_le_arcCharge hloop (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩
        omega
      intro e₀
      by_contra hne1
      have hge2 : 2 ≤ arcCharge (by omega) hmin ⟨e₀.1, mem_heavyArcFinset_iff.mp e₀.2⟩ := by
        have := hge1 e₀; omega
      have hsum_gt : 2 * k < ∑ e : ↑(heavyArcFinset D k),
          arcCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun e : ↑(heavyArcFinset D k) ↦
            arcCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩)
          (Finset.mem_univ e₀)
        have hrest : 2 * k - 1 ≤ ∑ e ∈ Finset.univ.erase e₀,
            arcCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := by
          calc 2 * k - 1 = ∑ _e ∈ Finset.univ.erase e₀, 1 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e₀),
                  Finset.card_univ, Fintype.card_coe, card_heavyArcFinset, hh_eq2k,
                  smul_eq_mul, mul_one]
            _ ≤ _ := Finset.sum_le_sum fun e _ ↦ hge1 e
        omega
      omega
    have hun_rc : (outHeavySet D k ∪ inHeavySet D k).ncard = 2 * k - 1 := by
      have := ncard_outHeavySet_union_inHeavySet_add_biHeavyCount D k; omega
    have hsubB : ∀ e : ↑(heavyArcFinset D k),
        inHeavySet D k \ outHeavySet D k ⊆
          negFrag (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := by
      intro e y hy
      let e' : ↑(D.heavyArcSet k) := ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩
      have ht := chosenSepTriple_isArcSepTriple (by omega) hmin e'
      have hdecomp := arcCharge_add_heavy_inter_eq hloop (by omega) hmin e'
      have hw1 : arcCharge (by omega) hmin e' = 1 := hall_w1 e
      have hdisj : Disjoint (posFrag (by omega) hmin e' ∩ outHeavySet D k)
          (negFrag (by omega) hmin e' ∩ inHeavySet D k) :=
        ht.disjoint_pos_neg.mono Set.inter_subset_left Set.inter_subset_left
      have hsub : (posFrag (by omega) hmin e' ∩ outHeavySet D k) ∪
          (negFrag (by omega) hmin e' ∩ inHeavySet D k) ⊆
          outHeavySet D k ∪ inHeavySet D k :=
        Set.union_subset_union Set.inter_subset_right Set.inter_subset_right
      have hun_eq : (posFrag (by omega) hmin e' ∩ outHeavySet D k) ∪
          (negFrag (by omega) hmin e' ∩ inHeavySet D k) =
          outHeavySet D k ∪ inHeavySet D k :=
        Set.eq_of_subset_of_ncard_le hsub (by
          rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]; omega) (Set.toFinite _)
      rcases (hun_eq ▸ Set.mem_union_right _ hy.1 :
          y ∈ (posFrag (by omega) hmin e' ∩ outHeavySet D k) ∪
            (negFrag (by omega) hmin e' ∩ inHeavySet D k)) with hy1 | hy2
      · exact (hy.2 hy1.2).elim
      · exact hy2.1
    have hB_ne : (inHeavySet D k \ outHeavySet D k).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]
      have hsd := ncard_inHeavySet_sdiff_outHeavySet_add_biHeavyCount D k
      omega
    obtain ⟨b₀, hb₀⟩ := hB_ne
    let g : ↑(heavyArcFinset D k) → ↑(outHeavySet D k) :=
      fun e ↦ ⟨e.1.1, (mem_heavyArcFinset_iff.mp e.2).2.1⟩
    have hinj_g : Injective g := by
      intro e₁ e₂ heq
      have htail : e₁.1.1 = e₂.1.1 := congrArg (Subtype.val : ↑(outHeavySet D k) → V) heq
      by_contra hne
      have hne' : (⟨e₁.1, mem_heavyArcFinset_iff.mp e₁.2⟩ : ↑(D.heavyArcSet k)) ≠
          ⟨e₂.1, mem_heavyArcFinset_iff.mp e₂.2⟩ :=
        fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : ↑(D.heavyArcSet k) → V × V) h))
      exact Set.disjoint_left.mp (negFrag_disjoint_of_same_tail hloop (by omega) hmin htail hne')
        (hsubB e₁ hb₀) (hsubB e₂ hb₀)
    have hle_r : heavyArcCount D k ≤ outHeavyCount D k := by
      rw [outHeavyCount_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        ← card_heavyArcFinset, ← Fintype.card_coe]
      exact Fintype.card_le_of_injective g hinj_g
    omega

/-- Subcase 3.3 (`(r, s) = (k, k + 2)`) exclusion for `k ≥ 3` and `|A(D)| ≥ 2k(n - k) + 1`. -/
private lemma absurd_strict_case3_kk2 {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k) (hn : 3 * k - 1 ≤ Fintype.card V)
    (hgt : 2 * k * (Fintype.card V - k) + 1 ≤ D.arcCount)
    (hr : outHeavyCount D k = k) (hs : inHeavyCount D k = k + 2) : False := by
  classical
  obtain ⟨hsm, hfor, hdp, hdm, hlam, hchg⟩ := strict_case3_setup hloop hk hmin hgt
  rw [hr, hs] at hsm hdp hdm hlam hfor
  obtain ⟨hk_z, hn_z, hp_z, hh_z, hdp_z, hdm_z, hlam1⟩ := pure_strict_case3_kk2 (Fintype.card V) k
    (biHeavyCount D k) (lightArcCount D k) (heavyArcCount D k)
    (posDefect D k) (negDefect D k) (excessParam D k)
    (by omega) (by omega) hsm (by push_cast at hdp; exact hdp)
    (by push_cast at hdm; exact hdm) (by push_cast at hlam; exact hlam) hchg
    (by push_cast at hfor; exact hfor)
    (Nat.cast_nonneg _) (by exact_mod_cast (biHeavyCount_le_outHeavyCount D k).trans_eq hr)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hk3 : k = 3 := by omega
  subst hk3
  have hn8 : Fintype.card V = 8 := by omega
  have hh7 : heavyArcCount D 3 = 7 := by omega
  have hdp8 : posDefect D 3 = 8 := by omega
  have hdm0 : negDefect D 3 = 0 := by omega
  have hp3 : biHeavyCount D 3 = 3 := by omega
  have hsum_alpha : ∑ e : ↑(heavyArcFinset D 3),
      alphaCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ ≤ 8 := by
    have := sum_alphaCharge_le_posDefect hloop (by omega) hmin; omega
  have hsum_eta : ∑ e : ↑(heavyArcFinset D 3),
      etaCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ ≤ 0 := by
    have := sum_etaCharge_le_negDefect hloop (by omega) hmin; omega
  have hall_alpha_ge1 : ∀ e : ↑(heavyArcFinset D 3),
      1 ≤ alphaCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := by
    intro e
    have heta0 : etaCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ e)).trans hsum_eta)
    have hw := excessParam_le_arcCharge hloop (by omega) hmin
      ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩
    rw [arcCharge_def] at hw; omega
  let E1 := Finset.univ.filter fun e : ↑(heavyArcFinset D 3) ↦
    alphaCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ = 1
  have hE1_card : 6 ≤ #E1 := by
    by_contra hlt6
    have hsum_split : ∑ e ∈ E1, alphaCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ +
        ∑ e ∈ Finset.univ \ E1, alphaCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ =
        ∑ e : ↑(heavyArcFinset D 3),
          alphaCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := by
      rw [← Finset.sum_sdiff (Finset.subset_univ E1), add_comm]
    have hs1 : #E1 ≤ ∑ e ∈ E1,
        alphaCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := by
      calc #E1 = ∑ _e ∈ E1, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun e _ ↦ hall_alpha_ge1 e
    have hs2 : 2 * #(Finset.univ \ E1) ≤ ∑ e ∈ Finset.univ \ E1,
        alphaCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := by
      calc 2 * #(Finset.univ \ E1) = ∑ _e ∈ Finset.univ \ E1, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun e he ↦ by
          have hnot : e ∉ E1 := (Finset.mem_sdiff.mp he).2
          have hne1 : alphaCharge (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ ≠ 1 := by
            intro h1; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1⟩)
          have := hall_alpha_ge1 e; omega
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E1)
    have h2 : #(Finset.univ : Finset ↑(heavyArcFinset D 3)) = 7 := by
      rw [Finset.card_univ, Fintype.card_coe, card_heavyArcFinset, hh7]
    omega
  have hun_rc : (outHeavySet D 3 ∪ inHeavySet D 3).ncard = 5 := by
    have := ncard_outHeavySet_union_inHeavySet_add_biHeavyCount D 3; omega
  have hsubB : ∀ e ∈ E1, inHeavySet D 3 \ outHeavySet D 3 ⊆
      negFrag (by omega) hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := by
    intro e he y hy
    let e' : ↑(D.heavyArcSet 3) := ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩
    have ht := chosenSepTriple_isArcSepTriple (by omega) hmin e'
    have hdecomp := arcCharge_add_heavy_inter_eq hloop (by omega) hmin e'
    have ha1 : alphaCharge (by omega) hmin e' = 1 := (Finset.mem_filter.mp he).2
    have heta0 : etaCharge (by omega) hmin e' = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ e)).trans hsum_eta)
    have hdisj : Disjoint (posFrag (by omega) hmin e' ∩ outHeavySet D 3)
        (negFrag (by omega) hmin e' ∩ inHeavySet D 3) :=
      ht.disjoint_pos_neg.mono Set.inter_subset_left Set.inter_subset_left
    have hsub : (posFrag (by omega) hmin e' ∩ outHeavySet D 3) ∪
        (negFrag (by omega) hmin e' ∩ inHeavySet D 3) ⊆
        outHeavySet D 3 ∪ inHeavySet D 3 :=
      Set.union_subset_union Set.inter_subset_right Set.inter_subset_right
    have hun_eq : (posFrag (by omega) hmin e' ∩ outHeavySet D 3) ∪
        (negFrag (by omega) hmin e' ∩ inHeavySet D 3) =
        outHeavySet D 3 ∪ inHeavySet D 3 :=
      Set.eq_of_subset_of_ncard_le hsub (by
        rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        rw [arcCharge_def] at hdecomp; omega) (Set.toFinite _)
    rcases (hun_eq ▸ Set.mem_union_right _ hy.1 :
        y ∈ (posFrag (by omega) hmin e' ∩ outHeavySet D 3) ∪
          (negFrag (by omega) hmin e' ∩ inHeavySet D 3)) with hy1 | hy2
    · exact (hy.2 hy1.2).elim
    · exact hy2.1
  have hB_ne : (inHeavySet D 3 \ outHeavySet D 3).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    have hsd := ncard_inHeavySet_sdiff_outHeavySet_add_biHeavyCount D 3
    omega
  obtain ⟨b₀, hb₀⟩ := hB_ne
  let g : ↑E1 → ↑(outHeavySet D 3) :=
    fun e ↦ ⟨e.1.1.1, (mem_heavyArcFinset_iff.mp e.1.2).2.1⟩
  have hinj_g : Injective g := by
    intro e₁ e₂ heq
    have htail : e₁.1.1.1 = e₂.1.1.1 := congrArg (Subtype.val : ↑(outHeavySet D 3) → V) heq
    by_contra hne
    have hne' : (⟨e₁.1.1, mem_heavyArcFinset_iff.mp e₁.1.2⟩ : ↑(D.heavyArcSet 3)) ≠
        ⟨e₂.1.1, mem_heavyArcFinset_iff.mp e₂.1.2⟩ :=
      fun h ↦ hne (Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : ↑(D.heavyArcSet 3) → V × V) h)))
    exact Set.disjoint_left.mp (negFrag_disjoint_of_same_tail hloop (by omega) hmin htail hne')
      (hsubB e₁.1 e₁.2 hb₀) (hsubB e₂.1 e₂.2 hb₀)
  have hle3 : #E1 ≤ 3 := by
    have hcard_R : Fintype.card ↑(outHeavySet D 3) = 3 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← outHeavyCount_def, hr]
    rw [← Fintype.card_coe]
    exact (Fintype.card_le_of_injective g hinj_g).trans_eq hcard_R
  omega

/-- Subcase 3.4 (`(r, s) = (k + 1, k + 1)`) exclusion for `k ≥ 3` and `|A(D)| ≥ 2k(n - k) + 1`. -/
private lemma absurd_strict_case3_k1k1 {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k) (hn : 3 * k - 1 ≤ Fintype.card V)
    (hgt : 2 * k * (Fintype.card V - k) + 1 ≤ D.arcCount)
    (hr : outHeavyCount D k = k + 1) (hs : inHeavyCount D k = k + 1) : False := by
  obtain ⟨hsm, hfor, hdp, hdm, hlam, hchg⟩ := strict_case3_setup hloop hk hmin hgt
  have hq0 : lightArcCount D k = 0 := by
    have hh_ub : (heavyArcCount D k : ℤ) + 1 ≤ 2 * (k : ℤ) + 2 := by
      have := hfor (by rw [hr, hs] at hsm; push_cast at hsm; omega)
      rw [hr, hs] at this; push_cast at this; omega
    rw [hr, hs] at hsm; push_cast at hsm; omega
  have hp_ge : k ≤ biHeavyCount D k := by
    by_contra hlt
    let S := outHeavySet D k ∩ inHeavySet D k
    let B := inHeavySet D k \ outHeavySet D k
    let Y := inMinSet D k
    have hB_sub_X : B ⊆ outMinSet D k := by
      intro v hv
      rcases (outMinSet_union_outHeavySet_of_isVertexStrong hloop hmin.1 ▸ Set.mem_univ v :
          v ∈ outMinSet D k ∪ outHeavySet D k) with hvX | hvR
      exacts [hvX, (hv.2 hvR).elim]
    have hSB_disj : Disjoint S B := Set.disjoint_left.mpr fun _ hS hB ↦ hB.2 hS.1
    have hSY_disj : Disjoint S Y :=
      (disjoint_inMinSet_inHeavySet D k).symm.mono_left Set.inter_subset_right
    have hBY_disj : Disjoint B Y :=
      (disjoint_inMinSet_inHeavySet D k).symm.mono_left Set.sdiff_subset
    have hun_all : S ∪ B ∪ Y = Set.univ := by
      have hSB : S ∪ B = inHeavySet D k := by
        change (outHeavySet D k ∩ inHeavySet D k) ∪ (inHeavySet D k \ outHeavySet D k) =
          inHeavySet D k
        rw [Set.inter_comm, Set.inter_union_sdiff]
      rw [hSB, Set.union_comm]; exact inMinSet_union_inHeavySet_of_isVertexStrong hloop hmin.1
    have hB_ne : B.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]
      dsimp only [B]
      have hsd := ncard_inHeavySet_sdiff_outHeavySet_add_biHeavyCount D k
      omega
    have hY_ne : Y.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]
      have hsum := ncard_inMinSet_add_inHeavyCount hloop hmin.1
      change Y.ncard + inHeavyCount D k = Fintype.card V at hsum
      omega
    have hno_arc : D.arcSetBetween B Y = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ⟨u, v⟩ ⟨huB, hvY, huv⟩
      have hemp : D.arcSetBetween (outMinSet D k) Y = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp (by
          change (D.arcSetBetween (outMinSet D k) (inMinSet D k)).ncard = 0
          rw [← Digraph.setArcCountBetween_def, ← lightArcCount_def, hq0])
      have hm : (u, v) ∈ D.arcSetBetween (outMinSet D k) Y := ⟨hB_sub_X huB, hvY, huv⟩
      rw [hemp] at hm; exact hm
    have hsc := (Digraph.isVertexStrong_iff_card_and_induce_compl.mp hmin.1).2 S (by
      change biHeavyCount D k < k; omega)
    obtain ⟨b, hbB⟩ := hB_ne; obtain ⟨y, hyY⟩ := hY_ne
    have hbS : b ∈ Sᶜ := fun hbS ↦ Set.disjoint_left.mp hSB_disj hbS hbB
    have hyS : y ∈ Sᶜ := fun hyS ↦ Set.disjoint_left.mp hSY_disj hyS hyY
    let T : Set ↑Sᶜ := {z | z.1 ∈ B}
    have hTnu : T ≠ Set.univ := fun heq ↦
      Set.disjoint_left.mp hBY_disj (Set.eq_univ_iff_forall.mp heq ⟨y, hyS⟩) hyY
    obtain ⟨a, haT, c, hcT, hac⟩ := hsc.exists_adj_mem_notMem ⟨⟨b, hbS⟩, hbB⟩ hTnu
    have hc_mem : c.1 ∈ S ∪ B ∪ Y := hun_all ▸ Set.mem_univ c.1
    have hcY : c.1 ∈ Y := by
      rcases hc_mem with (hcS | hcB) | hcY
      exacts [(c.2 hcS).elim, (hcT hcB).elim, hcY]
    have hm : (a.1, c.1) ∈ D.arcSetBetween B Y := ⟨haT, hcY, Digraph.induce_adj.mp hac⟩
    rw [hno_arc] at hm; exact hm
  rw [hr, hs] at hsm hdp hdm hlam hfor
  exact pure_strict_case3_k1k1 (Fintype.card V) k (biHeavyCount D k)
    (lightArcCount D k) (heavyArcCount D k) (posDefect D k) (negDefect D k) (excessParam D k)
    (by omega) (by omega) hsm (by push_cast at hdp; exact hdp)
    (by push_cast at hdm; exact hdm) (by push_cast at hlam; exact hlam) hchg
    (by push_cast at hfor; exact hfor)
    (by exact_mod_cast hp_ge) (Nat.cast_nonneg _)

/-- Reduction for `k ≥ 3`: any minimally `k`-vertex-strong simple digraph of order `n ≥ 3k - 1`
satisfies `|A(D)| ≤ 2k(n - k)`. -/
private lemma arcCount_le_of_three_le {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k) (hn : 3 * k - 1 ≤ Fintype.card V) :
    D.arcCount ≤ 2 * k * (Fintype.card V - k) := by
  by_contra! hgt
  have hcore := strict_small_core hloop hk hmin hgt
  by_cases hrk : outHeavyCount D k < k
  · by_cases hsk : inHeavyCount D k < k
    · by_cases hrs : outHeavyCount D k ≤ inHeavyCount D k
      · have hsm := strict_master_ineq hloop hmin hgt
        exact pure_strict_case1 (Fintype.card V) k (outHeavyCount D k) (inHeavyCount D k)
          (biHeavyCount D k) (lightArcCount D k) (heavyArcCount D k)
          (posDefect D k) (negDefect D k) (excessParam D k)
          (by omega) (by omega) hsm (posDefect_eq_int hloop hmin.1) (negDefect_eq_int hloop hmin.1)
          (excessParam_def D k) (excessParam_mul_heavyArcCount_le_defect_sum hloop (by omega) hmin)
          (Nat.cast_nonneg _) (by exact_mod_cast biHeavyCount_le_outHeavyCount D k)
          (Nat.cast_nonneg _) (by exact_mod_cast hrs) (by exact_mod_cast hsk)
      · have hsm := strict_master_ineq (Digraph.isLoopless_reverse_iff.mpr hloop)
          (Digraph.isMinimallyStrong_reverse_iff.mpr hmin) (by simpa using hgt)
        exact pure_strict_case1 (Fintype.card V) k (outHeavyCount D.reverse k)
          (inHeavyCount D.reverse k) (biHeavyCount D.reverse k) (lightArcCount D.reverse k)
          (heavyArcCount D.reverse k) (posDefect D.reverse k) (negDefect D.reverse k)
          (excessParam D.reverse k)
          (by omega) (by omega) hsm
          (posDefect_eq_int (Digraph.isLoopless_reverse_iff.mpr hloop)
            (Digraph.isVertexStrong_reverse.mpr hmin.1))
          (negDefect_eq_int (Digraph.isLoopless_reverse_iff.mpr hloop)
            (Digraph.isVertexStrong_reverse.mpr hmin.1))
          (excessParam_def D.reverse k) (excessParam_mul_heavyArcCount_le_defect_sum
            (Digraph.isLoopless_reverse_iff.mpr hloop) (by omega)
            (Digraph.isMinimallyStrong_reverse_iff.mpr hmin))
          (Nat.cast_nonneg _) (by exact_mod_cast biHeavyCount_le_outHeavyCount D.reverse k)
          (Nat.cast_nonneg _) (by simp; omega) (by simp; omega)
    · exact absurd_strict_case2_ordered hloop hk hmin hn hgt hrk (by omega)
  · by_cases hsk : inHeavyCount D k < k
    · exact absurd_strict_case2_ordered (Digraph.isLoopless_reverse_iff.mpr hloop) hk
        (Digraph.isMinimallyStrong_reverse_iff.mpr hmin) (by simpa using hn)
        (by simpa using hgt) (by simp; omega) (by simp; omega)
    · have hcases : (outHeavyCount D k = k ∧ inHeavyCount D k = k) ∨
          (outHeavyCount D k = k ∧ inHeavyCount D k = k + 1) ∨
          (outHeavyCount D k = k + 1 ∧ inHeavyCount D k = k) ∨
          (outHeavyCount D k = k ∧ inHeavyCount D k = k + 2) ∨
          (outHeavyCount D k = k + 2 ∧ inHeavyCount D k = k) ∨
          (outHeavyCount D k = k + 1 ∧ inHeavyCount D k = k + 1) := by omega
      rcases hcases with ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩
      · exact absurd_strict_case3_kk hloop hk hmin hn hgt hr hs
      · exact absurd_strict_case3_kk1 hloop hk hmin hn hgt hr hs
      · exact absurd_strict_case3_kk1 (Digraph.isLoopless_reverse_iff.mpr hloop) hk
          (Digraph.isMinimallyStrong_reverse_iff.mpr hmin) (by simpa using hn)
          (by simpa using hgt) (by simp [hs]) (by simp [hr])
      · exact absurd_strict_case3_kk2 hloop hk hmin hn hgt hr hs
      · exact absurd_strict_case3_kk2 (Digraph.isLoopless_reverse_iff.mpr hloop) hk
          (Digraph.isMinimallyStrong_reverse_iff.mpr hmin) (by simpa using hn)
          (by simpa using hgt) (by simp [hs]) (by simp [hr])
      · exact absurd_strict_case3_k1k1 hloop hk hmin hn hgt hr hs

/-- Degree-sum upper bound `|A(D)| ≤ k(n - r) + r(n - 1)` for any loopless `k`-vertex-strong
digraph. -/
private lemma arcCount_le_outDegree_split {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) :
    D.arcCount ≤ k * (Fintype.card V - outHeavyCount D k) +
      outHeavyCount D k * (Fintype.card V - 1) := by
  classical
  have hsum : D.arcCount = ∑ v : V, D.outDegree v := (D.sum_outDegree_eq_arcCount).symm
  have hpart : ∑ v : V, D.outDegree v =
      ∑ v ∈ (outMinSet D k).toFinset, D.outDegree v +
      ∑ v ∈ (outHeavySet D k).toFinset, D.outDegree v := by
    rw [← Finset.sum_union]
    · congr 1; ext v
      have hv : v ∈ outMinSet D k ∪ outHeavySet D k :=
        outMinSet_union_outHeavySet_of_isVertexStrong hloop hstrong ▸ Set.mem_univ v
      simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, true_iff]
      exact hv
    · rw [Finset.disjoint_left]; intro v hv1 hv2
      exact Set.disjoint_left.mp (disjoint_outMinSet_outHeavySet D k)
        (Set.mem_toFinset.mp hv1) (Set.mem_toFinset.mp hv2)
  have h1 : ∑ v ∈ (outMinSet D k).toFinset, D.outDegree v =
      k * (Fintype.card V - outHeavyCount D k) := by
    have hnX := ncard_outMinSet_add_outHeavyCount hloop hstrong
    calc ∑ v ∈ (outMinSet D k).toFinset, D.outDegree v
        = ∑ _v ∈ (outMinSet D k).toFinset, k :=
          Finset.sum_congr rfl fun v hv ↦ (Set.mem_toFinset.mp hv).out
      _ = k * #(outMinSet D k).toFinset := by simp [mul_comm]
      _ = k * (outMinSet D k).ncard := by rw [Set.ncard_eq_toFinset_card']
      _ = k * (Fintype.card V - outHeavyCount D k) := by congr 1; omega
  have h2 : ∑ v ∈ (outHeavySet D k).toFinset, D.outDegree v ≤
      outHeavyCount D k * (Fintype.card V - 1) := by
    calc ∑ v ∈ (outHeavySet D k).toFinset, D.outDegree v
        ≤ ∑ _v ∈ (outHeavySet D k).toFinset, (Fintype.card V - 1) :=
          Finset.sum_le_sum fun v _ ↦ by
            rw [Digraph.outDegree_def, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
            have hsub : D.outNeighborSet v ⊆ Set.univ \ {v} := fun w hw ↦
              ⟨Set.mem_univ w, fun hwv ↦ hloop v (hwv ▸ hw)⟩
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            have hsd := Set.ncard_sdiff_singleton_add_one (Set.mem_univ v) (Set.toFinite _)
            rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hsd ⊢; omega
      _ = #(outHeavySet D k).toFinset * (Fintype.card V - 1) := by simp
      _ = outHeavyCount D k * (Fintype.card V - 1) := by
          rw [outHeavyCount_def, Set.ncard_eq_toFinset_card']
  omega

/-- The `k = 2` case of the sharp arc-count bound (`n ≥ 5`). -/
private lemma arcCount_le_of_eq_two {D : Digraph V} (hloop : D.IsLoopless)
    (hmin : D.IsMinimallyStrong 2) (hn : 5 ≤ Fintype.card V) :
    D.arcCount ≤ 4 * (Fintype.card V - 2) := by
  by_contra! hgt
  have hr_ge2 : 2 ≤ outHeavyCount D 2 := by
    by_contra hlt2
    have hdeg := arcCount_le_outDegree_split hloop hmin.1
    have hr1 : outHeavyCount D 2 ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos (outHeavyCount D 2) with hr0 | hrpos
    · rw [hr0] at hdeg; omega
    · have : outHeavyCount D 2 = 1 := by omega
      rw [this] at hdeg; omega
  have hs_ge2 : 2 ≤ inHeavyCount D 2 := by
    have hdeg := arcCount_le_outDegree_split (Digraph.isLoopless_reverse_iff.mpr hloop)
      (Digraph.isVertexStrong_reverse.mpr hmin.1)
    simp only [Digraph.arcCount_reverse, outHeavyCount_reverse] at hdeg
    by_contra hlt2
    have hs1 : inHeavyCount D 2 ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos (inHeavyCount D 2) with hs0 | hspos
    · rw [hs0] at hdeg; omega
    · have : inHeavyCount D 2 = 1 := by omega
      rw [this] at hdeg; omega
  have hsm := strict_master_ineq hloop hmin (by omega)
  have hfor : 0 < (heavyArcCount D 2 : ℤ) →
      (heavyArcCount D 2 : ℤ) + 1 ≤ (outHeavyCount D 2 : ℤ) + (inHeavyCount D 2 : ℤ) := fun hh ↦ by
    have hh' : 0 < heavyArcCount D 2 := by exact_mod_cast hh
    exact_mod_cast heavyArcCount_add_one_le_of_pos hloop (by omega) hmin hh'
  exact pure_strict_k2 (Fintype.card V) (outHeavyCount D 2) (inHeavyCount D 2)
    (biHeavyCount D 2) (lightArcCount D 2) (heavyArcCount D 2)
    (posDefect D 2) (negDefect D 2) (excessParam D 2)
    hsm (posDefect_eq_int hloop hmin.1) (negDefect_eq_int hloop hmin.1)
    (by have h := excessParam_def D 2; omega)
    (excessParam_mul_heavyArcCount_le_defect_sum hloop (by omega) hmin) hfor
    (by exact_mod_cast biHeavyCount_le_outHeavyCount D 2)
    (by exact_mod_cast biHeavyCount_le_inHeavyCount D 2)
    (Nat.cast_nonneg _) (by exact_mod_cast hr_ge2) (by exact_mod_cast hs_ge2)
    (fun _ ↦ by exact_mod_cast heavyArcCount_le_negDefect_of_k2 hloop hmin)
    (fun _ ↦ by exact_mod_cast heavyArcCount_le_posDefect_of_k2 hloop hmin)
    (by exact_mod_cast heavyArcCount_le_negDefect_of_k2 hloop hmin)

end SizeBoundHelpers

section MainSizeTheorem

/-- **Sharp Arc-Count Upper Bound**: for every `k ≥ 2`, every finite loopless minimally
`k`-vertex-strong digraph `D` of order `n ≥ 3k - 1` satisfies `|A(D)| ≤ 2k(n - k)`. -/
theorem arcCount_le_two_mul_mul_sub {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hmin : D.IsMinimallyStrong k)
    (hn : 3 * k - 1 ≤ Fintype.card V) :
    D.arcCount ≤ 2 * k * (Fintype.card V - k) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact arcCount_le_of_eq_two hloop hmin (by omega)
  · exact arcCount_le_of_three_le hloop hk3 hmin hn

/-- **Sharpness of the Order Threshold `3k - 1`**: for every `k ≥ 2`, the join digraph
`sharpDigraph k (2 * k - 1)` is a finite loopless minimally `k`-vertex-strong digraph of order
`3k - 2` with strictly more than `2k(n - k)` arcs. -/
theorem exists_minimallyStrong_arcCount_gt {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (D : Digraph V),
      D.IsLoopless ∧ D.IsMinimallyStrong k ∧
        Fintype.card V = 3 * k - 2 ∧ 2 * k * (Fintype.card V - k) < D.arcCount := by
  refine ⟨Fin (2 * k - 1) ⊕ Fin (k - 1), inferInstance, sharpDigraph k (2 * k - 1),
    isLoopless_sharpDigraph k (2 * k - 1),
    isMinimallyStrong_sharpDigraph hk le_rfl, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega
  · have h := arcCount_sharpDigraph_threshold_sub_one hk
    simp only [Fintype.card_sum, Fintype.card_fin] at h ⊢
    omega

/-- Combined statement of the sharp arc-count upper bound and optimality of the order threshold
`3k - 1` for minimally strongly `k`-connected digraphs (`k ≥ 2`). -/
theorem theorem_sharp_size {k : ℕ} (hk : 2 ≤ k) :
    (∀ {V : Type*} [Fintype V] {D : Digraph V},
      D.IsLoopless → D.IsMinimallyStrong k → 3 * k - 1 ≤ Fintype.card V →
        D.arcCount ≤ 2 * k * (Fintype.card V - k)) ∧
    (∃ (V : Type) (_ : Fintype V) (D : Digraph V),
      D.IsLoopless ∧ D.IsMinimallyStrong k ∧
        Fintype.card V = 3 * k - 2 ∧ 2 * k * (Fintype.card V - k) < D.arcCount) :=
  ⟨fun hloop hmin hn ↦ arcCount_le_two_mul_mul_sub hloop hk hmin hn,
    exists_minimallyStrong_arcCount_gt hk⟩

end MainSizeTheorem

end Papers.arxiv_2610_14979
