module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08566.GDEncoding
public import CslibFrontier.Computability.Complexity.FineGrained.OrthogonalVectors
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1 (Part 3b): Theorem 6 (Binary GD-String Indexing Lower Bound under OVH)

This module formalizes **Theorem 6** (`main.tex:324-326`, recalling [Gibney, 2020]) of Estéban
Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching* (`arXiv:2607.08566`).
Over a binary alphabet (`Bool`), any multi-query GD-string index with polynomial preprocessing
cannot answer queries in time `O(n^α m^k + m)` for any constant `α < 1` under `OVH` (and
unconditionally transfers to both subquadratic `OV` and subexponential `SAT` via
`DecidableInTimeO.decidableInExpTime_SAT`).

## Main results

* `Papers.arxiv_2607_08566.decidableInTimeO_OV_of_gdIndex`: unconditional reduction from `OV`
  to a binary GD-string multi-query index with query time `O((n + 1)^α (m + 1)^k + m)` (`α < 1`).
* `Papers.arxiv_2607_08566.decidableInExpTime_SAT_of_gdIndex`: unconditional transfer to
  subexponential `SAT` via `Cslib.Complexity.DecidableInTimeO.decidableInExpTime_SAT`.
* `Papers.arxiv_2607_08566.theorem_gd_indexing_ov_lower_bound`,
  `Papers.arxiv_2607_08566.theorem_gd_indexing_ov_lower_bound_bare`: **Theorem 6** under
  `Cslib.Complexity.OVH`.

## References

* E. Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  `arXiv:2607.08566`, Section 4.1.
* D. Gibney, *An efficient elastic-degenerate text index? Not likely*, SPIRE 2020.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.Complexity Turing.MultiTapeTM

section Theorem6

private noncomputable def gdOVTMax (c k q cIdx : ℕ) (α₀ : ℝ)
    (p : List (List Bool) × List (List Bool)) : ℕ :=
  cIdx * (((30 * (ovChunkSize q p + 1) * (OV.dim p + 1) + 1) ^ c) +
    p.2.length * (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ * (2 * OV.dim p + 7) ^ (k + 2) +
      (2 * OV.dim p + 6)) +
    (2 * (30 * (ovChunkSize q p + 1) * (OV.dim p + 1)) + 1 +
      p.2.length * (4 * OV.dim p + 13))) + cIdx

private theorem gdIndex_ov_query_term_le {c k q cIdx E : ℕ} {α₀ ε₁ : ℝ}
    (hq1 : 1 ≤ q) (hα₀_nn : 0 ≤ α₀) (hα₀_lt : α₀ < 1)
    (hε₁_le : ε₁ ≤ 1 / 4) (hε₁_le_q : ε₁ ≤ (1 : ℝ) / q) (hε₁_le_aq : ε₁ ≤ (1 - α₀) / q)
    (hc4 : 4 * c ≤ q) (hEc : c ≤ E) (hEk : k + 2 ≤ E) (hE1 : 1 ≤ E)
    (p : List (List Bool) × List (List Bool)) :
    ((((ovChunkList (ovChunkSize q p) p.1).map (ovChunkToGD (OV.dim p))).length + 1 : ℕ) : ℝ) *
      ((gdOVTMax c k q cIdx α₀ p +
        (encList encBits (p.2.map (ovVecToPattern (OV.dim p)))).length +
        (encList encGDStringBool
          ((ovChunkList (ovChunkSize q p) p.1).map (ovChunkToGD (OV.dim p)))).length +
        1 : ℕ) : ℝ) ≤
      4 * (cIdx + 1) * ((61 : ℝ) ^ c + 3 * (7 : ℝ) ^ (k + 2) + 600) *
        ((((p.1.length + p.2.length + 1 : ℕ) : ℝ)) ^ (2 - ε₁) * ((OV.dim p : ℝ) + 1) ^ E) := by
  set M : ℝ := ((p.1.length + p.2.length + 1 : ℕ) : ℝ)
  set dR : ℝ := (OV.dim p : ℝ) + 1
  set gR : ℝ := (ovChunkSize q p : ℝ)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hM1 : 1 ≤ M := by
    dsimp only [M]; exact_mod_cast (by omega : 1 ≤ p.1.length + p.2.length + 1)
  have hM0 : 0 < M := by linarith
  have hd1 : 1 ≤ dR := by linarith [(Nat.cast_nonneg (OV.dim p) : (0 : ℝ) ≤ _)]
  have hg1 : 1 ≤ gR := by dsimp only [gR]; exact_mod_cast ovChunkSize_pos q p
  have hg_ub : gR ≤ M ^ ((1 : ℝ) / q) := ovChunkSize_rpow_le hq1 p
  have hts_ub : (((ovChunkList (ovChunkSize q p) p.1).length + 1 : ℕ) : ℝ) ≤
      4 * M ^ (1 - (1 : ℝ) / q) := ovChunkList_length_add_one_rle hq1 p
  have hM_mono : ∀ r : ℝ, r ≤ 2 - ε₁ → M ^ r ≤ M ^ (2 - ε₁) :=
    fun r hr ↦ Real.rpow_le_rpow_of_exponent_le hM1 hr
  have hd_mono : ∀ t : ℕ, t ≤ E → dR ^ t ≤ dR ^ E := fun t ht ↦ pow_le_pow_right₀ hd1 ht
  have hMd1 : 1 ≤ M * dR := one_le_mul_of_one_le_of_one_le hM1 hd1
  rw [List.length_map]
  have hc_q : (c : ℝ) / q ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hq_pos (by norm_num)]
    have hnat : c * 4 ≤ 1 * q := by omega
    exact_mod_cast hnat
  have hPA_tot : M ^ (1 - (1 : ℝ) / q) *
        (30 * ((ovChunkSize q p : ℝ) + 1) * ((OV.dim p : ℝ) + 1) + 1) ^ c ≤
      (61 : ℝ) ^ c * (M ^ (2 - ε₁) * dR ^ E) := by
    have hbase : 30 * ((ovChunkSize q p : ℝ) + 1) * ((OV.dim p : ℝ) + 1) + 1 ≤
        61 * gR * dR := by
      have hgd : 1 ≤ gR * dR := one_le_mul_of_one_le_of_one_le hg1 hd1
      dsimp only [gR, dR]; nlinarith only [hgd, hg1, hd1]
    have hM_c : M ^ (1 - (1 : ℝ) / q) * M ^ ((c : ℝ) / q) ≤ M ^ (2 - ε₁) := by
      rw [← Real.rpow_add hM0]
      exact hM_mono _ (by linarith only [hc_q, hε₁_le, div_nonneg zero_le_one hq_pos.le])
    have hg_c : gR ^ c ≤ M ^ ((c : ℝ) / q) := by
      calc gR ^ c ≤ (M ^ ((1 : ℝ) / q)) ^ c := pow_le_pow_left₀ (by positivity) hg_ub c
        _ = M ^ ((c : ℝ) / q) := by
            rw [← Real.rpow_natCast (M ^ ((1 : ℝ) / q)) c, ← Real.rpow_mul hM0.le]
            have hdiv : (1 : ℝ) / q * (c : ℝ) = (c : ℝ) / q := by ring
            rw [hdiv]
    have hd_c : dR ^ c ≤ dR ^ E := hd_mono c (by omega)
    calc _ ≤ M ^ (1 - (1 : ℝ) / q) * (61 * gR * dR) ^ c := by gcongr
      _ = (61 : ℝ) ^ c * ((M ^ (1 - (1 : ℝ) / q) * gR ^ c) * dR ^ c) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ (61 : ℝ) ^ c * ((M ^ (1 - (1 : ℝ) / q) * M ^ ((c : ℝ) / q)) * dR ^ E) := by gcongr
      _ ≤ (61 : ℝ) ^ c * (M ^ (2 - ε₁) * dR ^ E) := by gcongr
  have hceil_ub : (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ : ℝ) ≤ 3 * M ^ (α₀ / q) := by
    have hlt : (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ : ℝ) ≤
        ((ovChunkSize q p : ℝ) + 1) ^ α₀ + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hg_a : ((ovChunkSize q p : ℝ) + 1) ^ α₀ ≤ 2 * M ^ (α₀ / q) := by
      calc ((ovChunkSize q p : ℝ) + 1) ^ α₀ ≤ (2 * gR) ^ α₀ :=
            Real.rpow_le_rpow (by positivity) (by dsimp only [gR]; linarith only [hg1]) hα₀_nn
        _ = (2 : ℝ) ^ α₀ * gR ^ α₀ := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * (M ^ ((1 : ℝ) / q)) ^ α₀ :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₀_lt.le)
              (Real.rpow_le_rpow (by positivity) hg_ub hα₀_nn) (by positivity) (by positivity)
        _ = 2 * M ^ (α₀ / q) := by
            rw [Real.rpow_one, ← Real.rpow_mul hM0.le]
            have hdiv : (1 : ℝ) / q * α₀ = α₀ / q := by ring
            rw [hdiv]
    have hMa1 : 1 ≤ M ^ (α₀ / q) := Real.one_le_rpow hM1 (by positivity)
    linarith only [hlt, hg_a, hMa1]
  have hPB_tot : M ^ (1 - (1 : ℝ) / q) *
        ((p.2.length : ℝ) * ((⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ : ℝ) *
          (2 * (OV.dim p : ℝ) + 7) ^ (k + 2))) ≤
      3 * (7 : ℝ) ^ (k + 2) * (M ^ (2 - ε₁) * dR ^ E) := by
    have hY_le : (p.2.length : ℝ) ≤ M := by
      dsimp only [M]; exact_mod_cast (by omega : p.2.length ≤ p.1.length + p.2.length + 1)
    have hM_a : M ^ (1 - (1 : ℝ) / q) * M * M ^ (α₀ / q) ≤ M ^ (2 - ε₁) := by
      calc M ^ (1 - (1 : ℝ) / q) * M * M ^ (α₀ / q)
          = M ^ (1 - (1 : ℝ) / q) * M ^ (1 : ℝ) * M ^ (α₀ / q) := by rw [Real.rpow_one]
        _ = M ^ ((1 - (1 : ℝ) / q) + 1 + α₀ / q) := by
            rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]
        _ = M ^ (2 - (1 - α₀) / q) := by congr 1; ring
        _ ≤ M ^ (2 - ε₁) := hM_mono _ (by linarith only [hε₁_le_aq])
    have h27 : 2 * (OV.dim p : ℝ) + 7 ≤ 7 * dR := by dsimp only [dR]; linarith
    have hd_k2 : dR ^ (k + 2) ≤ dR ^ E := hd_mono (k + 2) (by omega)
    calc _ ≤ M ^ (1 - (1 : ℝ) / q) * (M * ((3 * M ^ (α₀ / q)) * (7 * dR) ^ (k + 2))) := by
          gcongr
      _ = 3 * (7 : ℝ) ^ (k + 2) *
            ((M ^ (1 - (1 : ℝ) / q) * M * M ^ (α₀ / q)) * dR ^ (k + 2)) := by
          rw [mul_pow]; ring
      _ ≤ 3 * (7 : ℝ) ^ (k + 2) * (M ^ (2 - ε₁) * dR ^ E) := by gcongr
  have hg_le_M : gR ≤ M := by
    calc gR ≤ M ^ ((1 : ℝ) / q) := hg_ub
      _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1
          (by rw [div_le_one hq_pos]; exact_mod_cast hq1)
      _ = M := Real.rpow_one M
  have hPC_tot : M ^ (1 - (1 : ℝ) / q) * (M * dR) ≤ M ^ (2 - ε₁) * dR ^ E := by
    have hM_q : M ^ (1 - (1 : ℝ) / q) * M ≤ M ^ (2 - ε₁) := by
      calc M ^ (1 - (1 : ℝ) / q) * M = M ^ (1 - (1 : ℝ) / q) * M ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = M ^ (2 - (1 : ℝ) / q) := by rw [← Real.rpow_add hM0]; congr 1; ring
        _ ≤ M ^ (2 - ε₁) := hM_mono _ (by linarith only [hε₁_le_q])
    have hd_1 : dR ≤ dR ^ E := by simpa using hd_mono 1 (by omega)
    calc M ^ (1 - (1 : ℝ) / q) * (M * dR) = (M ^ (1 - (1 : ℝ) / q) * M) * dR := by ring
      _ ≤ M ^ (2 - ε₁) * dR ^ E := mul_le_mul hM_q hd_1 (by positivity) (by positivity)
  have h1_tot : M ^ (1 - (1 : ℝ) / q) ≤ M ^ (2 - ε₁) * dR ^ E := by
    have : M ^ (1 - (1 : ℝ) / q) ≤ M ^ (1 - (1 : ℝ) / q) * (M * dR) :=
      le_mul_of_one_le_right (by positivity) hMd1
    linarith only [this, hPC_tot]
  have hqs_enc_le : ((encList encBits (p.2.map (ovVecToPattern (OV.dim p)))).length : ℝ) ≤
      13 * (M * dR) := by
    have h1 : (encList encBits (p.2.map (ovVecToPattern (OV.dim p)))).length ≤
        p.2.length * (4 * OV.dim p + 13) := by
      rw [length_encList, List.map_map]
      calc (p.2.map fun b ↦ 2 * (encBits (ovVecToPattern (OV.dim p) b)).length + 1).sum
          ≤ (p.2.map fun _ ↦ 4 * OV.dim p + 13).sum := by
            apply List.sum_le_sum; intro b _
            rw [encBits_apply, ovVecToPattern_length]; omega
        _ = p.2.length * (4 * OV.dim p + 13) := by simp
    have h2 : p.2.length * (4 * OV.dim p + 13) ≤
        13 * ((p.1.length + p.2.length + 1) * (OV.dim p + 1)) := by
      calc p.2.length * (4 * OV.dim p + 13)
          ≤ (p.1.length + p.2.length + 1) * (13 * (OV.dim p + 1)) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = 13 * ((p.1.length + p.2.length + 1) * (OV.dim p + 1)) := by ring
    have h3 := h1.trans h2
    dsimp only [M, dR]; exact_mod_cast h3
  have hts_enc_le : ((encList encGDStringBool
        ((ovChunkList (ovChunkSize q p) p.1).map (ovChunkToGD (OV.dim p)))).length : ℝ) ≤
      185 * (M * dR) := by
    have h1 : (encList encGDStringBool
          ((ovChunkList (ovChunkSize q p) p.1).map (ovChunkToGD (OV.dim p)))).length ≤
        185 * ((p.1.length + p.2.length + 1) * (OV.dim p + 1)) := by
      rw [length_encList, List.map_map]
      have hsum_c : ((ovChunkList (ovChunkSize q p) p.1).map List.length).sum = p.1.length := by
        rw [← List.length_flatten, ovChunkList_flatten (ovChunkSize_pos q p)]
      have hlen_c : (ovChunkList (ovChunkSize q p) p.1).length ≤ p.1.length := by
        have : ∀ cs : List (List (List Bool)), (∀ c ∈ cs, 1 ≤ c.length) →
            cs.length ≤ (cs.map List.length).sum := by
          intro cs hcs; induction cs with
          | nil => simp
          | cons c rest ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have := hcs c (by simp)
            have := ih fun c' hc' ↦ hcs c' (List.mem_cons_of_mem _ hc')
            omega
        have h := this _ fun c hc ↦ (ovChunkList_mem_length_le (ovChunkSize_pos q p) p.1 hc).1
        omega
      have hbound : ((ovChunkList (ovChunkSize q p) p.1).map fun c ↦
          2 * (encGDStringBool (ovChunkToGD (OV.dim p) c)).length + 1).sum ≤
          ((ovChunkList (ovChunkSize q p) p.1).map fun c ↦
            60 * (c.length + 1) * (OV.dim p + 1) + 1).sum := by
        apply List.sum_le_sum; intro c _
        have := length_encGDStringBool_ovChunkToGD_le (OV.dim p) c
        linarith only [this]
      have hexp_sum : ∀ cs : List (List (List Bool)),
          (cs.map fun c ↦ 60 * (c.length + 1) * (OV.dim p + 1) + 1).sum =
            60 * ((cs.map List.length).sum + cs.length) * (OV.dim p + 1) + cs.length := by
        intro cs; induction cs with
        | nil => simp
        | cons c rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
      rw [hexp_sum, hsum_c] at hbound
      have h1a : 60 * (p.1.length + (ovChunkList (ovChunkSize q p) p.1).length) * (OV.dim p + 1) ≤
          120 * ((p.1.length + p.2.length + 1) * (OV.dim p + 1)) := by
        calc _ ≤ (120 * (p.1.length + p.2.length + 1)) * (OV.dim p + 1) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      have h1b : (ovChunkList (ovChunkSize q p) p.1).length ≤
          (p.1.length + p.2.length + 1) * (OV.dim p + 1) :=
        (by omega : (ovChunkList (ovChunkSize q p) p.1).length ≤
          p.1.length + p.2.length + 1).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      change (List.map (fun c ↦ 2 * (encGDStringBool (ovChunkToGD (OV.dim p) c)).length + 1)
        (ovChunkList (ovChunkSize q p) p.1)).sum ≤ _
      linarith only [hbound, h1a, h1b]
    dsimp only [M, dR]; exact_mod_cast h1
  have hinside : M ^ (1 - (1 : ℝ) / q) *
      ((gdOVTMax c k q cIdx α₀ p + (encList encBits (p.2.map (ovVecToPattern (OV.dim p)))).length +
        (encList encGDStringBool ((ovChunkList (ovChunkSize q p) p.1).map
          (ovChunkToGD (OV.dim p)))).length + 1 : ℕ) : ℝ) ≤
      (cIdx + 1) * ((61 : ℝ) ^ c + 3 * (7 : ℝ) ^ (k + 2) + 600) * (M ^ (2 - ε₁) * dR ^ E) := by
    have hY_le : (p.2.length : ℝ) ≤ M := by
      dsimp only [M]; exact_mod_cast (by omega : p.2.length ≤ p.1.length + p.2.length + 1)
    have hlin1 : (p.2.length : ℝ) * (2 * (OV.dim p : ℝ) + 6) +
        (2 * (30 * ((ovChunkSize q p : ℝ) + 1) * ((OV.dim p : ℝ) + 1)) + 1 +
          (p.2.length : ℝ) * (4 * (OV.dim p : ℝ) + 13)) ≤ 140 * (M * dR) := by
      have h1 : (p.2.length : ℝ) * (2 * (OV.dim p : ℝ) + 6) ≤ 6 * (M * dR) := by
        have : 2 * (OV.dim p : ℝ) + 6 ≤ 6 * dR := by dsimp only [dR]; linarith
        have := mul_le_mul hY_le this (by positivity) (by positivity); linarith only [this]
      have h2 : (p.2.length : ℝ) * (4 * (OV.dim p : ℝ) + 13) ≤ 13 * (M * dR) := by
        have : 4 * (OV.dim p : ℝ) + 13 ≤ 13 * dR := by dsimp only [dR]; linarith
        have := mul_le_mul hY_le this (by positivity) (by positivity); linarith only [this]
      have h3 : ((ovChunkSize q p : ℝ) + 1) * ((OV.dim p : ℝ) + 1) ≤ 2 * (M * dR) := by
        have : (ovChunkSize q p : ℝ) + 1 ≤ 2 * M := by
          dsimp only [gR] at hg_le_M; linarith only [hg_le_M, hM1]
        have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ dR)
        dsimp only [dR] at this ⊢; linarith only [this]
      linarith only [h1, h2, h3, hMd1]
    have hMq0 : (0 : ℝ) ≤ M ^ (1 - (1 : ℝ) / q) := by positivity
    have hc0 : (0 : ℝ) ≤ (cIdx : ℝ) := Nat.cast_nonneg cIdx
    have hL' : M ^ (1 - (1 : ℝ) / q) *
        ((p.2.length : ℝ) * (2 * (OV.dim p : ℝ) + 6) +
          (2 * (30 * ((ovChunkSize q p : ℝ) + 1) * ((OV.dim p : ℝ) + 1)) + 1 +
            (p.2.length : ℝ) * (4 * (OV.dim p : ℝ) + 13))) ≤ 140 * (M ^ (2 - ε₁) * dR ^ E) := by
      have := mul_le_mul_of_nonneg_left hlin1 hMq0
      linarith only [this, hPC_tot]
    have hRest : M ^ (1 - (1 : ℝ) / q) *
        (((encList encBits (p.2.map (ovVecToPattern (OV.dim p)))).length : ℝ) +
          ((encList encGDStringBool ((ovChunkList (ovChunkSize q p) p.1).map
            (ovChunkToGD (OV.dim p)))).length : ℝ) + 1) ≤ 199 * (M ^ (2 - ε₁) * dR ^ E) := by
      have hsum : ((encList encBits (p.2.map (ovVecToPattern (OV.dim p)))).length : ℝ) +
          ((encList encGDStringBool ((ovChunkList (ovChunkSize q p) p.1).map
            (ovChunkToGD (OV.dim p)))).length : ℝ) + 1 ≤ 199 * (M * dR) := by
        linarith only [hqs_enc_le, hts_enc_le, hMd1]
      have := mul_le_mul_of_nonneg_left hsum hMq0
      linarith only [this, hPC_tot]
    set X := M ^ (2 - ε₁) * dR ^ E
    have hX0 : 0 ≤ X := by positivity
    have h61 : (0 : ℝ) ≤ (61 : ℝ) ^ c := by positivity
    have h7k : (0 : ℝ) ≤ (7 : ℝ) ^ (k + 2) := by positivity
    have h1m := mul_le_mul_of_nonneg_left hPA_tot hc0
    have h2m := mul_le_mul_of_nonneg_left hPB_tot hc0
    have h3m := mul_le_mul_of_nonneg_left hL' hc0
    have h4m := mul_le_mul_of_nonneg_left h1_tot hc0
    have hRHS_in : (cIdx + 1) * ((61 : ℝ) ^ c + 3 * (7 : ℝ) ^ (k + 2) + 600) * X =
        (cIdx : ℝ) * ((61 : ℝ) ^ c * X) + (cIdx : ℝ) * (3 * (7 : ℝ) ^ (k + 2) * X) +
        (cIdx : ℝ) * (600 * X) + (61 : ℝ) ^ c * X + 3 * (7 : ℝ) ^ (k + 2) * X + 600 * X := by
      ring
    have hnnA : 0 ≤ (61 : ℝ) ^ c * X := mul_nonneg h61 hX0
    have hnnB : 0 ≤ 3 * (7 : ℝ) ^ (k + 2) * X := by positivity
    have hnnC : 0 ≤ (cIdx : ℝ) * X := mul_nonneg hc0 hX0
    rw [show (cIdx + 1) * ((61 : ℝ) ^ c + 3 * (7 : ℝ) ^ (k + 2) + 600) *
        (M ^ (2 - ε₁) * dR ^ E) =
        (cIdx + 1) * ((61 : ℝ) ^ c + 3 * (7 : ℝ) ^ (k + 2) + 600) * X from rfl, hRHS_in]
    dsimp only [gdOVTMax]
    push_cast
    have hdist_lhs : M ^ (1 - (1 : ℝ) / q) *
        (((cIdx : ℝ) * ((30 * ((ovChunkSize q p : ℝ) + 1) * ((OV.dim p : ℝ) + 1) + 1) ^ c +
            (p.2.length : ℝ) * ((⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ : ℝ) *
              (2 * (OV.dim p : ℝ) + 7) ^ (k + 2) + (2 * (OV.dim p : ℝ) + 6)) +
            (2 * (30 * ((ovChunkSize q p : ℝ) + 1) * ((OV.dim p : ℝ) + 1)) + 1 +
              (p.2.length : ℝ) * (4 * (OV.dim p : ℝ) + 13))) + (cIdx : ℝ)) +
          ((encList encBits (p.2.map (ovVecToPattern (OV.dim p)))).length : ℝ) +
          ((encList encGDStringBool ((ovChunkList (ovChunkSize q p) p.1).map
            (ovChunkToGD (OV.dim p)))).length : ℝ) + 1) =
        (cIdx : ℝ) * (M ^ (1 - (1 : ℝ) / q) *
          (30 * ((ovChunkSize q p : ℝ) + 1) * ((OV.dim p : ℝ) + 1) + 1) ^ c) +
        (cIdx : ℝ) * (M ^ (1 - (1 : ℝ) / q) *
          ((p.2.length : ℝ) * ((⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ : ℝ) *
            (2 * (OV.dim p : ℝ) + 7) ^ (k + 2)))) +
        (cIdx : ℝ) * (M ^ (1 - (1 : ℝ) / q) *
          ((p.2.length : ℝ) * (2 * (OV.dim p : ℝ) + 6) +
            (2 * (30 * ((ovChunkSize q p : ℝ) + 1) * ((OV.dim p : ℝ) + 1)) + 1 +
              (p.2.length : ℝ) * (4 * (OV.dim p : ℝ) + 13)))) +
        (cIdx : ℝ) * M ^ (1 - (1 : ℝ) / q) +
        M ^ (1 - (1 : ℝ) / q) *
          (((encList encBits (p.2.map (ovVecToPattern (OV.dim p)))).length : ℝ) +
            ((encList encGDStringBool ((ovChunkList (ovChunkSize q p) p.1).map
              (ovChunkToGD (OV.dim p)))).length : ℝ) + 1) := by ring
    rw [hdist_lhs]
    dsimp only [X] at h1m h2m h3m h4m hRest hX0 hnnA hnnB hnnC ⊢
    linarith only [h1m, h2m, h3m, h4m, hRest, hX0, hnnA, hnnB, hnnC]
  calc _ ≤ (4 * M ^ (1 - (1 : ℝ) / q)) *
        ((gdOVTMax c k q cIdx α₀ p +
          (encList encBits (p.2.map (ovVecToPattern (OV.dim p)))).length +
          (encList encGDStringBool ((ovChunkList (ovChunkSize q p) p.1).map
            (ovChunkToGD (OV.dim p)))).length + 1 : ℕ) : ℝ) := by gcongr
    _ = 4 * (M ^ (1 - (1 : ℝ) / q) *
        ((gdOVTMax c k q cIdx α₀ p +
          (encList encBits (p.2.map (ovVecToPattern (OV.dim p)))).length +
          (encList encGDStringBool ((ovChunkList (ovChunkSize q p) p.1).map
            (ovChunkToGD (OV.dim p)))).length + 1 : ℕ) : ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hinside (by norm_num)).trans_eq (by ring)

/-- Unconditional transfer for **Theorem 6** (`main.tex:324-326`, recalling [Gibney, 2020]):
any binary GD-string multi-query index with polynomial preprocessing and query time
`O((n + 1)^α (m + 1)^k + m)` for `α < 1` yields a genuinely subquadratic `OV` decider. -/
theorem decidableInTimeO_OV_of_gdIndex {c k : ℕ} {α : ℝ} (hα : α < 1)
    (hIdx : HasMultiQueryIndex
      (fun (T : GDString Bool) (P : List Bool) ↦ T.toEDString.Occurs P)
      encGDStringBool encBits
      (fun T ↦ ((encGDStringBool T).length + 1 : ℝ) ^ c)
      (fun T P ↦ ((T.length : ℝ) + 1) ^ α * ((P.length : ℝ) + 1) ^ k + (P.length : ℝ))) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ e : ℕ, DecidableInTimeO OV encOV
      (fun p ↦ ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε) * ((OV.dim p : ℝ) + 1) ^ e) := by
  set α₀ : ℝ := max α 0
  have hα₀_nn : 0 ≤ α₀ := le_max_right α 0
  have hα₀_lt : α₀ < 1 := max_lt hα one_pos
  have hIdx₀ : HasMultiQueryIndex
      (fun (T : GDString Bool) (P : List Bool) ↦ T.toEDString.Occurs P)
      encGDStringBool encBits
      (fun T ↦ ((encGDStringBool T).length + 1 : ℝ) ^ c)
      (fun T P ↦ ((T.length : ℝ) + 1) ^ α₀ * ((P.length : ℝ) + 1) ^ k + (P.length : ℝ)) := by
    refine hIdx.mono (fun _ ↦ le_rfl) (fun T P ↦ ?_) (fun _ ↦ by positivity)
      (fun _ _ ↦ by positivity)
    have hT1 : (1 : ℝ) ≤ (T.length : ℝ) + 1 := by
      linarith [(Nat.cast_nonneg T.length : (0 : ℝ) ≤ _)]
    have h1 := Real.rpow_le_rpow_of_exponent_le hT1 (le_max_left α 0)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((P.length : ℝ) + 1) ^ k)
    linarith only [h2]
  obtain ⟨gIdx, tIdx, cIdx, hgIdx, hgIdx_spec, htIdx⟩ := hIdx₀.exists_computableInO
  obtain ⟨Dc, hchunk_all⟩ := exists_computableInO_ovChunkList
  obtain ⟨Dp, hmapP⟩ := exists_computableInO_mapPattern
  obtain ⟨Dg, hmapG⟩ := exists_computableInO_mapChunkToGD
  set q : ℕ := max 4 (4 * (c + Dc + Dg + 2))
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨D', hchunks⟩ := hchunk_all q hq1
  obtain ⟨Dm, hmeta⟩ := exists_computableInO_ovMeta q
  have hdim : ComputableInO OV.dim encOV encUnary
      (fun p ↦ ((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm)
      (fun p ↦ ((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm) :=
    hmeta.snd'
  have hqs_raw := hmapP.comp (hdim.prod (ComputableInO.snd (encList encBits) (encList encBits)))
  have hts_raw := hmapG.comp (hdim.prod hchunks)
  set tMax : List (List Bool) × List (List Bool) → ℕ := fun p ↦
    cIdx * (((30 * (ovChunkSize q p + 1) * (OV.dim p + 1) + 1) ^ c) +
      p.2.length * (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ * (2 * OV.dim p + 7) ^ (k + 2) +
        (2 * OV.dim p + 6)) +
      (2 * (30 * (ovChunkSize q p + 1) * (OV.dim p + 1)) + 1 +
        p.2.length * (4 * OV.dim p + 13))) + cIdx
  have htMax : ∀ p T_i,
      T_i ∈ (ovChunkList (ovChunkSize q p) p.1).map (ovChunkToGD (OV.dim p)) →
        tIdx (T_i, p.2.map (ovVecToPattern (OV.dim p))) ≤ tMax p := by
    intro p T_i hTi
    obtain ⟨X_i, hXi, rfl⟩ := List.mem_map.mp hTi
    have hXi_len := (ovChunkList_mem_length_le (ovChunkSize_pos q p) p.1 hXi).2
    have hTi_enc : (encGDStringBool (ovChunkToGD (OV.dim p) X_i)).length ≤
        30 * (ovChunkSize q p + 1) * (OV.dim p + 1) :=
      (length_encGDStringBool_ovChunkToGD_le (OV.dim p) X_i).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 30 (Nat.add_le_add_right hXi_len 1)))
    have hqs_enc : (encList encBits (p.2.map (ovVecToPattern (OV.dim p)))).length ≤
        p.2.length * (4 * OV.dim p + 13) := by
      rw [length_encList, List.map_map]
      calc (p.2.map fun b ↦ 2 * (encBits (ovVecToPattern (OV.dim p) b)).length + 1).sum
          ≤ (p.2.map fun _ ↦ 4 * OV.dim p + 13).sum := by
            apply List.sum_le_sum; intro b _
            rw [encBits_apply, ovVecToPattern_length]; omega
        _ = p.2.length * (4 * OV.dim p + 13) := by simp
    have hpair_enc : (encPair encGDStringBool (encList encBits)
          (ovChunkToGD (OV.dim p) X_i, p.2.map (ovVecToPattern (OV.dim p)))).length ≤
        2 * (30 * (ovChunkSize q p + 1) * (OV.dim p + 1)) + 1 +
          p.2.length * (4 * OV.dim p + 13) := by
      rw [length_encPair]; dsimp only; omega
    have hTi_len2 : ((ovChunkToGD (OV.dim p) X_i).length : ℝ) + 1 ≤
        ((ovChunkSize q p : ℝ) + 1) * (2 * (OV.dim p : ℝ) + 7) := by
      have h1 : (ovChunkToGD (OV.dim p) X_i).length + 1 ≤
          (ovChunkSize q p + 1) * (2 * OV.dim p + 7) := by
        rw [ovChunkToGD_length]
        have h1' : X_i.length * (OV.dim p + 1) ≤ ovChunkSize q p * (2 * OV.dim p + 7) :=
          Nat.mul_le_mul hXi_len (by omega)
        have hexp : (ovChunkSize q p + 1) * (2 * OV.dim p + 7) =
            ovChunkSize q p * (2 * OV.dim p + 7) + (2 * OV.dim p + 7) := by ring
        omega
      exact_mod_cast h1
    have hsum_q : ((p.2.map (ovVecToPattern (OV.dim p))).map fun P ↦
          (((ovChunkToGD (OV.dim p) X_i).length : ℝ) + 1) ^ α₀ * ((P.length : ℝ) + 1) ^ k +
            (P.length : ℝ)).sum ≤
        (p.2.length : ℝ) *
          ((⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ : ℝ) * ((2 * (OV.dim p : ℝ) + 7) ^ (k + 2)) +
            (2 * (OV.dim p : ℝ) + 6)) := by
      rw [List.map_map]
      have hterm : ∀ b ∈ p.2,
          (((ovChunkToGD (OV.dim p) X_i).length : ℝ) + 1) ^ α₀ *
              (((ovVecToPattern (OV.dim p) b).length : ℝ) + 1) ^ k +
            ((ovVecToPattern (OV.dim p) b).length : ℝ) ≤
          (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ : ℝ) * ((2 * (OV.dim p : ℝ) + 7) ^ (k + 2)) +
            (2 * (OV.dim p : ℝ) + 6) := by
        intro b _
        have hPlen : ((ovVecToPattern (OV.dim p) b).length : ℝ) = 2 * (OV.dim p : ℝ) + 6 := by
          exact_mod_cast ovVecToPattern_length (OV.dim p) b
        rw [hPlen]
        have hTpow : (((ovChunkToGD (OV.dim p) X_i).length : ℝ) + 1) ^ α₀ ≤
            (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ : ℝ) * (2 * (OV.dim p : ℝ) + 7) ^ 2 := by
          have hD1 : (1 : ℝ) ≤ 2 * (OV.dim p : ℝ) + 7 := by
            linarith [(Nat.cast_nonneg (OV.dim p) : (0 : ℝ) ≤ _)]
          calc (((ovChunkToGD (OV.dim p) X_i).length : ℝ) + 1) ^ α₀
              ≤ (((ovChunkSize q p : ℝ) + 1) * (2 * (OV.dim p : ℝ) + 7)) ^ α₀ :=
                Real.rpow_le_rpow (by positivity) hTi_len2 hα₀_nn
            _ = ((ovChunkSize q p : ℝ) + 1) ^ α₀ * (2 * (OV.dim p : ℝ) + 7) ^ α₀ :=
                Real.mul_rpow (by positivity) (by positivity)
            _ ≤ (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ : ℝ) *
                  (2 * (OV.dim p : ℝ) + 7) ^ (2 : ℝ) :=
                mul_le_mul (Nat.le_ceil _)
                  (Real.rpow_le_rpow_of_exponent_le hD1 (by linarith))
                  (by positivity) (by positivity)
            _ = (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ : ℝ) * (2 * (OV.dim p : ℝ) + 7) ^ 2 := by
                rw [Real.rpow_two]
        have h61 : (2 * (OV.dim p : ℝ) + 6) + 1 = 2 * (OV.dim p : ℝ) + 7 := by ring
        rw [h61]
        have hmul : (((ovChunkToGD (OV.dim p) X_i).length : ℝ) + 1) ^ α₀ *
              (2 * (OV.dim p : ℝ) + 7) ^ k ≤
            (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ : ℝ) * (2 * (OV.dim p : ℝ) + 7) ^ (k + 2) := by
          calc _ ≤ ((⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ : ℝ) * (2 * (OV.dim p : ℝ) + 7) ^ 2) *
                (2 * (OV.dim p : ℝ) + 7) ^ k :=
                mul_le_mul_of_nonneg_right hTpow (by positivity)
            _ = _ := by ring
        linarith only [hmul]
      have hsum_le : ∀ (ys : List (List Bool)) (B : ℝ),
          (∀ b ∈ ys, (((ovChunkToGD (OV.dim p) X_i).length : ℝ) + 1) ^ α₀ *
            (((ovVecToPattern (OV.dim p) b).length : ℝ) + 1) ^ k +
            ((ovVecToPattern (OV.dim p) b).length : ℝ) ≤ B) →
          (ys.map fun b ↦ (((ovChunkToGD (OV.dim p) X_i).length : ℝ) + 1) ^ α₀ *
            (((ovVecToPattern (OV.dim p) b).length : ℝ) + 1) ^ k +
            ((ovVecToPattern (OV.dim p) b).length : ℝ)).sum ≤ ys.length * B := by
        intro ys B hB
        induction ys with
        | nil => simp
        | cons y rest ih =>
          have hlen : ((y :: rest).length : ℝ) = (rest.length : ℝ) + 1 := by simp
          rw [List.map_cons, List.sum_cons, hlen]
          have h1 := hB y (by simp)
          have h2 := ih fun y' hy' ↦ hB y' (List.mem_cons_of_mem _ hy')
          have hdist : ((rest.length : ℝ) + 1) * B = (rest.length : ℝ) * B + B := by ring
          linarith only [h1, h2, hdist]
      simpa [Function.comp_def] using hsum_le p.2 _ hterm
    have hreal : (tIdx (ovChunkToGD (OV.dim p) X_i, p.2.map (ovVecToPattern (OV.dim p))) : ℝ) ≤
        (tMax p : ℝ) := by
      refine (htIdx (ovChunkToGD (OV.dim p) X_i, p.2.map (ovVecToPattern (OV.dim p)))).trans ?_
      have hprep_le : ((encGDStringBool (ovChunkToGD (OV.dim p) X_i)).length + 1 : ℝ) ^ c ≤
          (30 * ((ovChunkSize q p : ℝ) + 1) * ((OV.dim p : ℝ) + 1) + 1) ^ c := by
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast Nat.add_le_add_right hTi_enc 1
      have henc_le : ((encPair encGDStringBool (encList encBits)
            (ovChunkToGD (OV.dim p) X_i, p.2.map (ovVecToPattern (OV.dim p)))).length : ℝ) ≤
          2 * (30 * ((ovChunkSize q p : ℝ) + 1) * ((OV.dim p : ℝ) + 1)) + 1 +
            (p.2.length : ℝ) * (4 * (OV.dim p : ℝ) + 13) := by exact_mod_cast hpair_enc
      dsimp only [tMax]
      push_cast
      have hc0 : (0 : ℝ) ≤ (cIdx : ℝ) := Nat.cast_nonneg cIdx
      have hinner : (((encGDStringBool (ovChunkToGD (OV.dim p) X_i)).length : ℝ) + 1) ^ c +
            ((p.2.map (ovVecToPattern (OV.dim p))).map fun P ↦
              (((ovChunkToGD (OV.dim p) X_i).length : ℝ) + 1) ^ α₀ * ((P.length : ℝ) + 1) ^ k +
                (P.length : ℝ)).sum +
            ((encPair encGDStringBool (encList encBits)
              (ovChunkToGD (OV.dim p) X_i, p.2.map (ovVecToPattern (OV.dim p)))).length : ℝ) ≤
          (30 * ((ovChunkSize q p : ℝ) + 1) * ((OV.dim p : ℝ) + 1) + 1) ^ c +
            (p.2.length : ℝ) *
              ((⌈((ovChunkSize q p : ℝ) + 1) ^ α₀⌉₊ : ℝ) * (2 * (OV.dim p : ℝ) + 7) ^ (k + 2) +
                (2 * (OV.dim p : ℝ) + 6)) +
            (2 * (30 * ((ovChunkSize q p : ℝ) + 1) * ((OV.dim p : ℝ) + 1)) + 1 +
              (p.2.length : ℝ) * (4 * (OV.dim p : ℝ) + 13)) := by
        linarith only [hprep_le, hsum_q, henc_le]
      have hmul := mul_le_mul_of_nonneg_left hinner hc0
      linarith only [hmul]
    exact_mod_cast hreal
  have hdec := computableInO_foldl_index hgIdx hqs_raw hts_raw htMax
  have hOV_spec : ∀ p : List (List Bool) × List (List Bool),
      p ∈ OV ↔ (((ovChunkList (ovChunkSize q p) p.1).map (ovChunkToGD (OV.dim p))).any
        fun T_i ↦ gIdx (T_i, p.2.map (ovVecToPattern (OV.dim p)))) = true := by
    intro p
    simp only [List.any_eq_true, List.mem_map, exists_exists_and_eq_and, ← hgIdx_spec,
      Set.mem_ofPred_eq, ovChunkToGD_occurs_iff, OV]
    constructor
    · rintro ⟨a, ha, b, hb, horth⟩
      rw [← ovChunkList_flatten (ovChunkSize_pos q p) p.1, List.mem_flatten] at ha
      obtain ⟨X_i, hXi, haXi⟩ := ha
      exact ⟨X_i, hXi, b, hb, a, haXi, fun j _ ↦ horth j⟩
    · rintro ⟨X_i, hXi, b, hb, a, haXi, horth⟩
      have ha : a ∈ p.1 := by
        rw [← ovChunkList_flatten (ovChunkSize_pos q p) p.1, List.mem_flatten]
        exact ⟨X_i, hXi, haXi⟩
      have halen : a.length ≤ OV.dim p :=
        le_listMax (f := List.length) (List.mem_append_left p.2 ha)
      exact ⟨a, ha, b, hb,
        OV.orthogonal_iff_forall_lt.mpr fun j hj ↦ horth j (lt_of_lt_of_le hj halen)⟩
  set ε₁ : ℝ := (1 - α₀) / (2 * q)
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_le : ε₁ ≤ 1 / 4 := by
    dsimp only [ε₁]
    have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast (by omega : 4 ≤ q)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hα₀_nn, hq4]
  have hε₁_le_q : ε₁ ≤ (1 : ℝ) / q := by
    dsimp only [ε₁]; rw [div_le_div_iff₀ (by positivity) hq_pos]; nlinarith only [hα₀_nn, hq_pos]
  have hε₁_le_aq : ε₁ ≤ (1 - α₀) / q := by
    dsimp only [ε₁]; rw [div_le_div_iff₀ (by positivity) hq_pos]; nlinarith only [hα₀_lt, hq_pos]
  set E : ℕ := max (Dm + 2) (max (D' + 2) (max (Dc + 2) (max (Dp + 2) (max (Dg + 2)
    (max (c + 2) (k + 4))))))
  obtain ⟨Kchk, hKchk0, hchk_rle⟩ := ovChunkList_time_rle (q := q) (D' := D') (Dc := Dc)
    (E := E) hq1 (by omega) (by omega) (by omega) hε₁_le
  obtain ⟨Km, hKm, hsz_m⟩ :=
    exists_size_encOV_pow_le_rpow Dm (δ := 1 / 4) (by norm_num) (by norm_num)
  set C : ℝ := (6 * 2 ^ Dm * Km + 15 + 2 ^ Dp) + (6 * 2 ^ Dm * Km + Kchk + 21 + 4 * 5 ^ Dg) + 6 +
    4 * (cIdx + 1) * ((61 : ℝ) ^ c + 3 * (7 : ℝ) ^ (k + 2) + 600)
  refine ⟨ε₁, hε₁_pos, E, decidableInTimeO_OV_of_shifted_bound hdec hOV_spec
    hε₁_pos (by linarith) (by positivity) (C := C) (e := E) fun p ↦ ?_⟩
  set M : ℝ := ((p.1.length + p.2.length + 1 : ℕ) : ℝ)
  set dR : ℝ := (OV.dim p : ℝ) + 1
  set gR : ℝ := (ovChunkSize q p : ℝ)
  have hM1 : 1 ≤ M := by
    dsimp only [M]; exact_mod_cast (by omega : 1 ≤ p.1.length + p.2.length + 1)
  have hM0 : 0 < M := by linarith
  have hd1 : 1 ≤ dR := by linarith [(Nat.cast_nonneg (OV.dim p) : (0 : ℝ) ≤ _)]
  have hg1 : 1 ≤ gR := by dsimp only [gR]; exact_mod_cast ovChunkSize_pos q p
  have hL : (((encOV p).length + 1 : ℕ) : ℝ) ≤ 6 * M * dR := length_encOV_add_one_rle p
  have hg_ub : gR ≤ M ^ ((1 : ℝ) / q) := ovChunkSize_rpow_le hq1 p
  have hts_ub : (((ovChunkList (ovChunkSize q p) p.1).length + 1 : ℕ) : ℝ) ≤
      4 * M ^ (1 - (1 : ℝ) / q) := ovChunkList_length_add_one_rle hq1 p
  have hM_mono : ∀ r : ℝ, r ≤ 2 - ε₁ → M ^ r ≤ M ^ (2 - ε₁) :=
    fun r hr ↦ Real.rpow_le_rpow_of_exponent_le hM1 hr
  have hd_mono : ∀ t : ℕ, t ≤ E → dR ^ t ≤ dR ^ E := fun t ht ↦ pow_le_pow_right₀ hd1 ht
  have hL_enc : ((encOV p).length : ℝ) ≤ 6 * M * dR := by
    have : ((encOV p).length : ℝ) ≤ (((encOV p).length + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith only [this, hL]
  have hL_tot : ((encOV p).length : ℝ) ≤ 6 * (M ^ (2 - ε₁) * dR ^ E) := by
    have hM_1 : M ≤ M ^ (2 - ε₁) := by simpa [Real.rpow_one] using hM_mono 1 (by linarith)
    have hd_1 : dR ≤ dR ^ E := by simpa using hd_mono 1 (by omega)
    have := mul_le_mul hM_1 hd_1 (by positivity) (by positivity)
    linarith only [hL_enc, this]
  have hMd_tot : M * dR ≤ M ^ (2 - ε₁) * dR ^ E := by
    have hM_1 : M ≤ M ^ (2 - ε₁) := by simpa [Real.rpow_one] using hM_mono 1 (by linarith)
    have hd_1 : dR ≤ dR ^ E := by simpa using hd_mono 1 (by omega)
    exact mul_le_mul hM_1 hd_1 (by positivity) (by positivity)
  have hMd1 : 1 ≤ M * dR := one_le_mul_of_one_le_of_one_le hM1 hd1
  have hTm : ((((encOV p).length + 1) *
      (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm : ℕ) : ℝ) ≤
      6 * 2 ^ Dm * Km * (M ^ (2 - ε₁) * dR ^ E) := by
    have hbase : ((Nat.size (encOV p).length + OV.dim p + 1 : ℕ) : ℝ) ≤
        2 * ((Nat.size (encOV p).length + 1 : ℕ) : ℝ) * dR := by
      have h1 : (1 : ℝ) ≤ ((Nat.size (encOV p).length + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Nat.size (encOV p).length + 1)
      push_cast; nlinarith only [h1, hd1]
    have hpow : ((Nat.size (encOV p).length + OV.dim p + 1 : ℕ) : ℝ) ^ Dm ≤
        2 ^ Dm * (Km * M ^ ((1 : ℝ) / 4) * dR) * dR ^ Dm := by
      calc _ ≤ (2 * ((Nat.size (encOV p).length + 1 : ℕ) : ℝ) * dR) ^ Dm :=
            pow_le_pow_left₀ (by positivity) hbase Dm
        _ = 2 ^ Dm * ((Nat.size (encOV p).length + 1 : ℕ) : ℝ) ^ Dm * dR ^ Dm := by
            rw [mul_pow, mul_pow]
        _ ≤ 2 ^ Dm * (Km * M ^ ((1 : ℝ) / 4) * dR) * dR ^ Dm := by gcongr; exact hsz_m p
    have hM_54 : M * M ^ ((1 : ℝ) / 4) ≤ M ^ (2 - ε₁) := by
      rw [← Real.rpow_one_add' (by positivity) (by norm_num)]
      exact hM_mono (1 + 1 / 4) (by linarith)
    have hd_Dm : dR * dR * dR ^ Dm ≤ dR ^ E := by
      have : dR * dR * dR ^ Dm = dR ^ (Dm + 2) := by ring
      rw [this]; exact hd_mono (Dm + 2) (by omega)
    push_cast
    have hL' : ((encOV p).length : ℝ) + 1 ≤ 6 * M * dR := by simpa using hL
    calc (((encOV p).length : ℝ) + 1) *
          ((Nat.size (encOV p).length : ℝ) + (OV.dim p : ℝ) + 1) ^ Dm
        ≤ (6 * M * dR) * (2 ^ Dm * (Km * M ^ ((1 : ℝ) / 4) * dR) * dR ^ Dm) := by
          refine mul_le_mul hL' ?_ (by positivity) (by positivity)
          simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hpow
      _ = 6 * 2 ^ Dm * Km * ((M * M ^ ((1 : ℝ) / 4)) * (dR * dR * dR ^ Dm)) := by ring
      _ ≤ 6 * 2 ^ Dm * Km * (M ^ (2 - ε₁) * dR ^ E) := by gcongr
  have hTq : (((((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm +
        (encOV p).length) +
      ((encPair encUnary (encList encBits) (OV.dim p, p.2)).length +
        (p.2.length + 1) * (OV.dim p + listMax List.length p.2 + 1) ^ Dp) : ℕ) : ℝ) ≤
      (6 * 2 ^ Dm * Km + 15 + 2 ^ Dp) * (M ^ (2 - ε₁) * dR ^ E) := by
    have hpair_dY : ((encPair encUnary (encList encBits) (OV.dim p, p.2)).length : ℝ) ≤
        9 * (M * dR) := by
      have h1 : (encPair encUnary (encList encBits) (OV.dim p, p.2)).length ≤
          2 * OV.dim p + 1 + (encOV p).length := by
        rw [length_encPair, encUnary_apply, List.length_replicate]
        have := length_le_encPair_right (encList encBits) (encList encBits) p
        dsimp only [encOV] at this ⊢
        omega
      have h1' : ((encPair encUnary (encList encBits) (OV.dim p, p.2)).length : ℝ) ≤
          2 * (OV.dim p : ℝ) + 1 + ((encOV p).length : ℝ) := by exact_mod_cast h1
      have h2 : 2 * (OV.dim p : ℝ) + 1 ≤ 2 * (M * dR) := by
        have h2a : 2 * (OV.dim p : ℝ) + 1 ≤ 2 * dR := by dsimp only [dR]; linarith
        have h2b : dR ≤ M * dR := le_mul_of_one_le_left (by positivity) hM1
        linarith only [h2a, h2b]
      linarith only [h1', h2, hL_enc, hMd1]
    have hY_dp : ((p.2.length + 1) * (OV.dim p + listMax List.length p.2 + 1) ^ Dp : ℝ) ≤
        2 ^ Dp * (M ^ (2 - ε₁) * dR ^ E) := by
      have hd2 : listMax List.length p.2 ≤ OV.dim p := by
        simp only [OV.dim, listMax_append_eq]; exact le_max_right _ _
      have hbase : ((OV.dim p : ℝ) + (listMax List.length p.2 : ℝ) + 1) ≤ 2 * dR := by
        have : (listMax List.length p.2 : ℝ) ≤ (OV.dim p : ℝ) := by exact_mod_cast hd2
        dsimp only [dR]; linarith
      have hY1 : (p.2.length : ℝ) + 1 ≤ M := by
        dsimp only [M]; exact_mod_cast (by omega : p.2.length + 1 ≤ p.1.length + p.2.length + 1)
      have hM_1 : M ≤ M ^ (2 - ε₁) := by simpa [Real.rpow_one] using hM_mono 1 (by linarith)
      have hd_Dp : dR ^ Dp ≤ dR ^ E := hd_mono Dp (by omega)
      calc ((p.2.length : ℝ) + 1) * ((OV.dim p : ℝ) + (listMax List.length p.2 : ℝ) + 1) ^ Dp
          ≤ M ^ (2 - ε₁) * (2 * dR) ^ Dp :=
            mul_le_mul (by linarith only [hY1, hM_1]) (pow_le_pow_left₀ (by positivity) hbase Dp)
              (by positivity) (by positivity)
        _ = 2 ^ Dp * (M ^ (2 - ε₁) * dR ^ Dp) := by rw [mul_pow]; ring
        _ ≤ 2 ^ Dp * (M ^ (2 - ε₁) * dR ^ E) := by gcongr
    have hRHS : (6 * 2 ^ Dm * Km + 15 + 2 ^ Dp) * (M ^ (2 - ε₁) * dR ^ E) =
        6 * 2 ^ Dm * Km * (M ^ (2 - ε₁) * dR ^ E) + 6 * (M ^ (2 - ε₁) * dR ^ E) +
        9 * (M ^ (2 - ε₁) * dR ^ E) + 2 ^ Dp * (M ^ (2 - ε₁) * dR ^ E) := by ring
    rw [hRHS]
    push_cast
    push_cast at hTm hY_dp
    linarith only [hTm, hL_tot, hpair_dY, hMd_tot, hY_dp]
  have hTt : (((((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ Dm +
        (((encOV p).length + 1) * (Nat.size (encOV p).length + OV.dim p + 1) ^ D' +
          (p.1.length + 1) * (ovChunkSize q p * (OV.dim p + 1) +
            Nat.size (encOV p).length + 1) ^ Dc)) +
      ((encPair encUnary (encList (encList encBits))
          (OV.dim p, ovChunkList (ovChunkSize q p) p.1)).length +
        ((ovChunkList (ovChunkSize q p) p.1).length + 1) *
          (OV.dim p + listMax (fun c ↦ (encList encBits c).length)
            (ovChunkList (ovChunkSize q p) p.1) + 1) ^ Dg) : ℕ) : ℝ) ≤
      (6 * 2 ^ Dm * Km + Kchk + 21 + 4 * 5 ^ Dg) * (M ^ (2 - ε₁) * dR ^ E) := by
    have hchk := hchk_rle p
    have hpair_dC : ((encPair encUnary (encList (encList encBits))
          (OV.dim p, ovChunkList (ovChunkSize q p) p.1)).length : ℝ) ≤ 21 * (M * dR) := by
      have h1 : (encPair encUnary (encList (encList encBits))
            (OV.dim p, ovChunkList (ovChunkSize q p) p.1)).length ≤
          2 * OV.dim p + 1 + 3 * (encOV p).length := by
        rw [length_encPair, encUnary_apply, List.length_replicate]
        have ha := length_encList_ovChunkList_le (ovChunkSize_pos q p) p.1
        have hb := length_le_encPair_left (encList encBits) (encList encBits) p
        dsimp only [encOV] at hb ⊢
        omega
      have h1' : ((encPair encUnary (encList (encList encBits))
            (OV.dim p, ovChunkList (ovChunkSize q p) p.1)).length : ℝ) ≤
          2 * (OV.dim p : ℝ) + 1 + 3 * ((encOV p).length : ℝ) := by exact_mod_cast h1
      have h2 : 2 * (OV.dim p : ℝ) + 1 ≤ 2 * (M * dR) := by
        have h2a : 2 * (OV.dim p : ℝ) + 1 ≤ 2 * dR := by dsimp only [dR]; linarith
        have h2b : dR ≤ M * dR := le_mul_of_one_le_left (by positivity) hM1
        linarith only [h2a, h2b]
      linarith only [h1', h2, hL_enc, hMd1]
    have hmax_c : listMax (fun c ↦ (encList encBits c).length)
        (ovChunkList (ovChunkSize q p) p.1) ≤ ovChunkSize q p * (2 * OV.dim p + 1) := by
      have hle_all : ∀ c ∈ ovChunkList (ovChunkSize q p) p.1,
          (encList encBits c).length ≤ ovChunkSize q p * (2 * OV.dim p + 1) := by
        intro c hc
        have hclen := (ovChunkList_mem_length_le (ovChunkSize_pos q p) p.1 hc).2
        refine (length_encList_bits_le_of_forall_le fun v hv ↦ ?_).trans
          (Nat.mul_le_mul_right _ hclen)
        have hv1 : v ∈ p.1 := by
          rw [← ovChunkList_flatten (ovChunkSize_pos q p) p.1, List.mem_flatten]
          exact ⟨c, hc, hv⟩
        exact le_listMax (f := List.length) (List.mem_append_left p.2 hv1)
      have hgen : ∀ (cs : List (List (List Bool))) (B : ℕ),
          (∀ c ∈ cs, (encList encBits c).length ≤ B) →
          listMax (fun c ↦ (encList encBits c).length) cs ≤ B := by
        intro cs B hB
        induction cs with
        | nil => simp [listMax]
        | cons c rest ih =>
          simp only [listMax, List.map_cons, List.foldr_cons]
          exact Nat.max_le.mpr ⟨hB c (by simp), ih fun c' hc' ↦ hB c' (List.mem_cons_of_mem _ hc')⟩
      exact hgen _ _ hle_all
    have hmapG_term : (((ovChunkList (ovChunkSize q p) p.1).length + 1 : ℕ) : ℝ) *
        ((OV.dim p + listMax (fun c ↦ (encList encBits c).length)
          (ovChunkList (ovChunkSize q p) p.1) + 1 : ℕ) : ℝ) ^ Dg ≤
        4 * 5 ^ Dg * (M ^ (2 - ε₁) * dR ^ E) := by
      have hbase : ((OV.dim p + listMax (fun c ↦ (encList encBits c).length)
          (ovChunkList (ovChunkSize q p) p.1) + 1 : ℕ) : ℝ) ≤ 5 * gR * dR := by
        have h1 : OV.dim p + listMax (fun c ↦ (encList encBits c).length)
            (ovChunkList (ovChunkSize q p) p.1) + 1 ≤
            5 * ovChunkSize q p * (OV.dim p + 1) := by
          have hg := ovChunkSize_pos q p
          have hmul1 : ovChunkSize q p * (2 * OV.dim p + 1) ≤
              2 * ovChunkSize q p * (OV.dim p + 1) := by
            have := Nat.mul_le_mul_left (ovChunkSize q p) (by omega : 2 * OV.dim p + 1 ≤
              2 * (OV.dim p + 1))
            linarith only [this]
          have hmul2 : OV.dim p + 1 ≤ ovChunkSize q p * (OV.dim p + 1) :=
            Nat.le_mul_of_pos_left _ hg
          have h5 : 5 * ovChunkSize q p * (OV.dim p + 1) =
              2 * ovChunkSize q p * (OV.dim p + 1) + 3 * (ovChunkSize q p * (OV.dim p + 1)) := by
            ring
          omega
        dsimp only [gR, dR]; exact_mod_cast h1
      have hDg_q : (Dg : ℝ) / q ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hq_pos (by norm_num)]
        have hnat : Dg * 4 ≤ 1 * q := by omega
        exact_mod_cast hnat
      have hM_dg : M ^ (1 - (1 : ℝ) / q) * M ^ ((Dg : ℝ) / q) ≤ M ^ (2 - ε₁) := by
        rw [← Real.rpow_add hM0]
        exact hM_mono _ (by linarith only [hDg_q, hε₁_le, div_nonneg zero_le_one hq_pos.le])
      have hg_pow : gR ^ Dg ≤ M ^ ((Dg : ℝ) / q) := by
        calc gR ^ Dg ≤ (M ^ ((1 : ℝ) / q)) ^ Dg := pow_le_pow_left₀ (by positivity) hg_ub Dg
          _ = M ^ ((Dg : ℝ) / q) := by
              rw [← Real.rpow_natCast (M ^ ((1 : ℝ) / q)) Dg, ← Real.rpow_mul hM0.le]
              have hdiv : (1 : ℝ) / q * (Dg : ℝ) = (Dg : ℝ) / q := by ring
              rw [hdiv]
      have hd_Dg : dR ^ Dg ≤ dR ^ E := hd_mono Dg (by omega)
      calc _ ≤ (4 * M ^ (1 - (1 : ℝ) / q)) * (5 * gR * dR) ^ Dg :=
            mul_le_mul hts_ub (pow_le_pow_left₀ (by positivity) hbase Dg)
              (by positivity) (by positivity)
        _ = 4 * 5 ^ Dg * ((M ^ (1 - (1 : ℝ) / q) * gR ^ Dg) * dR ^ Dg) := by
            rw [mul_pow, mul_pow]; ring
        _ ≤ 4 * 5 ^ Dg * ((M ^ (1 - (1 : ℝ) / q) * M ^ ((Dg : ℝ) / q)) * dR ^ E) := by gcongr
        _ ≤ 4 * 5 ^ Dg * (M ^ (2 - ε₁) * dR ^ E) := by gcongr
    have hRHS : (6 * 2 ^ Dm * Km + Kchk + 21 + 4 * 5 ^ Dg) * (M ^ (2 - ε₁) * dR ^ E) =
        6 * 2 ^ Dm * Km * (M ^ (2 - ε₁) * dR ^ E) + Kchk * (M ^ (2 - ε₁) * dR ^ E) +
        21 * (M ^ (2 - ε₁) * dR ^ E) + 4 * 5 ^ Dg * (M ^ (2 - ε₁) * dR ^ E) := by ring
    rw [hRHS]
    dsimp only [M, dR] at hTm hchk hpair_dC hMd_tot hmapG_term ⊢
    push_cast at hTm hchk hpair_dC hMd_tot hmapG_term ⊢
    linarith only [hTm, hchk, hpair_dC, hMd_tot, hmapG_term]
  have hT3 :
      ((((ovChunkList (ovChunkSize q p) p.1).map (ovChunkToGD (OV.dim p))).length + 1 : ℕ) : ℝ) *
      ((tMax p + (encList encBits (p.2.map (ovVecToPattern (OV.dim p)))).length +
        (encList encGDStringBool
          ((ovChunkList (ovChunkSize q p) p.1).map (ovChunkToGD (OV.dim p)))).length +
        1 : ℕ) : ℝ) ≤
      4 * (cIdx + 1) * ((61 : ℝ) ^ c + 3 * (7 : ℝ) ^ (k + 2) + 600) * (M ^ (2 - ε₁) * dR ^ E) :=
    gdIndex_ov_query_term_le hq1 hα₀_nn hα₀_lt hε₁_le hε₁_le_q hε₁_le_aq
      (by omega) (by omega) (by omega) (by omega) p
  have hC0 : 0 ≤ C := by positivity
  have hC_eq : C * (M ^ (2 - ε₁) * dR ^ E) =
      (6 * 2 ^ Dm * Km + 15 + 2 ^ Dp) * (M ^ (2 - ε₁) * dR ^ E) +
      (6 * 2 ^ Dm * Km + Kchk + 21 + 4 * 5 ^ Dg) * (M ^ (2 - ε₁) * dR ^ E) +
      6 * (M ^ (2 - ε₁) * dR ^ E) +
      4 * (cIdx + 1) * ((61 : ℝ) ^ c + 3 * (7 : ℝ) ^ (k + 2) + 600) *
        (M ^ (2 - ε₁) * dR ^ E) := by
    dsimp only [C]; ring
  rw [show ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ (2 - ε₁) * ((OV.dim p : ℝ) + 1) ^ E =
      M ^ (2 - ε₁) * dR ^ E from rfl, hC_eq]
  dsimp only [M, dR, Function.comp_apply, encOV] at hTq hTt hT3 hL_tot ⊢
  push_cast at hTq hTt hT3 hL_tot ⊢
  linarith only [hTq, hTt, hT3, hL_tot, hC0]

/-- Unconditional transfer to subexponential `SAT` for **Theorem 6** (`main.tex:324-326`):
any binary GD-string multi-query index with polynomial preprocessing and query time
`O((n + 1)^α (m + 1)^k + m)` for `α < 1` decides `SAT` in time `2 ^ ((1 - δ) * n) * poly(L)`
for some `δ > 0`. This captures the genuine, non-vacuous content of "and hence SETH" in
`cslib-frontier`, where `OVH` is unresolved while `SETH` is refuted. -/
theorem decidableInExpTime_SAT_of_gdIndex {c k : ℕ} {α : ℝ} (hα : α < 1)
    (hIdx : HasMultiQueryIndex
      (fun (T : GDString Bool) (P : List Bool) ↦ T.toEDString.Occurs P)
      encGDStringBool encBits
      (fun T ↦ ((encGDStringBool T).length + 1 : ℝ) ^ c)
      (fun T P ↦ ((T.length : ℝ) + 1) ^ α * ((P.length : ℝ) + 1) ^ k + (P.length : ℝ))) :
    ∃ δ : ℝ, 0 < δ ∧ DecidableInExpTime SAT encCNF Cslib.Logic.PL.CNF.numVars (1 - δ) := by
  obtain ⟨ε, hε, _, hOV⟩ := decidableInTimeO_OV_of_gdIndex hα hIdx
  exact ⟨min ε 1 / 2, half_pos (lt_min hε one_pos), hOV.decidableInExpTime_SAT hε⟩

/-- **Theorem 6** (`main.tex:324-326`, recalling [Gibney, 2020]): over a binary alphabet (`Bool`),
under `OVH`, no multi-query GD-string index with polynomial preprocessing answers queries in time
`O((n + 1)^α (m + 1)^k + m)` for any constant `α < 1`. -/
theorem theorem_gd_indexing_ov_lower_bound (hOVH : OVH) {c k : ℕ} {α : ℝ} (hα : α < 1) :
    ¬HasMultiQueryIndex
      (fun (T : GDString Bool) (P : List Bool) ↦ T.toEDString.Occurs P)
      encGDStringBool encBits
      (fun T ↦ ((encGDStringBool T).length + 1 : ℝ) ^ c)
      (fun T P ↦ ((T.length : ℝ) + 1) ^ α * ((P.length : ℝ) + 1) ^ k + (P.length : ℝ)) := by
  intro hIdx
  obtain ⟨ε, hε, e, hOV⟩ := decidableInTimeO_OV_of_gdIndex hα hIdx
  exact hOVH ε hε e hOV

/-- Bare-exponent form of **Theorem 6** (`main.tex:324-326`): over a binary alphabet (`Bool`),
under `OVH`, no multi-query GD-string index with polynomial preprocessing answers queries in time
`O(n^α m^k + m)` for constant `α < 1`. -/
theorem theorem_gd_indexing_ov_lower_bound_bare (hOVH : OVH) {c k : ℕ} {α : ℝ} (hα : α < 1) :
    ¬HasMultiQueryIndex
      (fun (T : GDString Bool) (P : List Bool) ↦ T.toEDString.Occurs P)
      encGDStringBool encBits
      (fun T ↦ ((encGDStringBool T).length + 1 : ℝ) ^ c)
      (fun T P ↦ (T.length : ℝ) ^ α * (P.length : ℝ) ^ k + (P.length : ℝ)) := by
  intro hIdx
  refine theorem_gd_indexing_ov_lower_bound hOVH (c := c) (k := k) (α := max α 0)
    (max_lt hα one_pos) ?_
  refine hIdx.mono (fun _ ↦ le_rfl) (fun T P ↦ ?_) (fun _ ↦ by positivity) (fun _ _ ↦ by positivity)
  have h1 := natCast_rpow_le_add_one_rpow_max T.length α
  have h2 : (P.length : ℝ) ^ k ≤ ((P.length : ℝ) + 1) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) k
  have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
  linarith only [h12]

end Theorem6

end Papers.arxiv_2607_08566
