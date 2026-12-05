module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, "A note on the multiple
   zeta functions and their variants at identical arguments", arXiv:2603.27266,
   https://arxiv.org/abs/2603.27266, DOI: https://doi.org/10.1007/s44007-026-00253-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27266.AnalyticStructure

import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Exact Pole Orders and Leading Laurent Asymptotics of $\zeta_r(s)$

This module formalizes Remark `\label{rmk-MMT}` (and its proof) of Pawan Singh Mehta,
*A note on the multiple zeta functions and their variants at identical arguments*
(`arXiv:2603.27266`), establishing the exact pole orders and leading Laurent asymptotics of
`mzfDiag r`:
* **Exact pole order and leading Laurent asymptotic at $s = 1/k$**: for
  $1 \le k \le r$ with Euclidean division $r = k l + m$ ($l = \lfloor r/k \rfloor$, $0 \le m < k$),
  `mzfDiag r` has a pole of exact order $l$ at $s = 1/k$, with
  $$(sk - 1)^l \zeta_r(s) \longrightarrow
    \frac{(-1)^{(k+1)l}}{k^l\, l!} \zeta_m\!\left(\frac{1}{k}\right) \qquad (s \to 1/k),$$
  equivalently $\zeta_r(s) \sim \frac{(-1)^{(k+1)l}}{k^l\, l!} \zeta_m(1/k)\,(sk - 1)^{-l}$ on
  both $\mathbb{C}$ and $\mathbb{R}$, together with the concrete depth-$3$ simple-pole witness at
  $s = 1/2$.

## Main declarations

- `Papers.arxiv_2603_27266.tendsto_sub_mul_pow_mzfDiag`,
  `Papers.arxiv_2603_27266.tendsto_sub_pow_mul_mzfDiag`,
  `Papers.arxiv_2603_27266.isPoleOfOrderAt_mzfDiag_inv_natCast`,
  `Papers.arxiv_2603_27266.mzfDiag_isEquivalent_inv_natCast`,
  `Papers.arxiv_2603_27266.mzfDiag_ofReal_isEquivalent_inv_natCast`,
  `Papers.arxiv_2603_27266.mzfDiag_re_isEquivalent_inv_natCast`: exact pole order
  $\lfloor r/k \rfloor$ and leading Laurent asymptotic of $\zeta_r(s)$ as $s \to 1/k$ on
  $\mathbb{C}$ and $\mathbb{R}$.
- `Papers.arxiv_2603_27266.mzfDiag_three_pole_one_half`: concrete depth-$3$ simple-pole witness
  at $s = 1/2$ with nonzero leading coefficient $-\frac{1}{2}\zeta(1/2)$.

## Source correspondence

Corresponds to `Overleaf_MZF_identical_agrgument.tex`:
- Remark `\label{rmk-MMT}` (lines 192–198) and its proof (lines 442–468):
  pole order $\lfloor r/k \rfloor$ and leading Laurent asymptotic (lines 192–198, 444–455):
  `tendsto_sub_mul_pow_mzfDiag`, `tendsto_sub_pow_mul_mzfDiag`,
  `isPoleOfOrderAt_mzfDiag_inv_natCast`, `mzfDiag_isEquivalent_inv_natCast`,
  `mzfDiag_ofReal_isEquivalent_inv_natCast`, `mzfDiag_re_isEquivalent_inv_natCast`.

## Formalization Notes

None for Remark `\label{rmk-MMT}` and its proof in `mzfDiag`, noting that at $r = 0$ the
continuation is the constant function $\zeta_0(s) = 1$ with no poles and that the remark's
asymptotic formula applies for $1 \le k \le r$.
-/

@[expose] public section

open Filter Finset PaperLib
open scoped Topology Asymptotics

namespace Papers.arxiv_2603_27266

/-! ### Exact Pole Order and Leading Laurent Asymptotics at $s = 1/k$ -/

section LeadingLaurentAsymptoticAndPoles

private lemma le_div_of_mem_weightPartitions {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r)
    {c : Fin r → ℕ} (hc : c ∈ Combinatorics.weightPartitions r) :
    c ⟨k - 1, by omega⟩ ≤ r / k := by
  have hsum := Combinatorics.mem_weightPartitions_iff.mp hc
  have hsingle := Finset.single_le_sum (f := fun i : Fin r ↦ (i.1 + 1) * c i)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin r))
  have hk1 : ((⟨k - 1, by omega⟩ : Fin r).1 + 1) = k := by simp; omega
  rw [hsum, hk1] at hsingle
  exact (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using hsingle)

private lemma eq_zero_of_mem_weightPartitions_of_eq_div {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r)
    {c : Fin r → ℕ} (hc : c ∈ Combinatorics.weightPartitions r)
    (hck : c ⟨k - 1, by omega⟩ = r / k) :
    ∀ i : Fin r, i ≠ ⟨k - 1, by omega⟩ → r % k ≤ i.1 → c i = 0 := by
  let kIdx : Fin r := ⟨k - 1, by omega⟩
  have hsum := Combinatorics.mem_weightPartitions_iff.mp hc
  have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin r ↦ (i.1 + 1) * c i)
    (Finset.mem_univ kIdx)
  have hk1 : kIdx.1 + 1 = k := by simp [kIdx]; omega
  rw [hsum, hk1, hck] at hsplit
  have herase : ∑ i ∈ Finset.univ.erase kIdx, (i.1 + 1) * c i = r % k := by
    have hdiv := Nat.div_add_mod r k
    omega
  intro i hi_ne hi_ge
  have hi_mem : i ∈ Finset.univ.erase kIdx := Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩
  have hsingle := Finset.single_le_sum (f := fun j : Fin r ↦ (j.1 + 1) * c j)
    (fun _ _ ↦ Nat.zero_le _) hi_mem
  rw [herase] at hsingle
  by_contra hci
  have hci_pos : 1 ≤ c i := Nat.pos_of_ne_zero hci
  have hmul : r % k + 1 ≤ (i.1 + 1) * c i := by nlinarith
  omega

private lemma sum_erase_eq_sum_castLE {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r)
    {f : Fin r → ℕ} (hf : ∀ i : Fin r, i ≠ ⟨k - 1, by omega⟩ → r % k ≤ i.1 → f i = 0) :
    ∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin r), f i =
      ∑ j : Fin (r % k), f (Fin.castLE (Nat.mod_le r k) j) := by
  let kIdx : Fin r := ⟨k - 1, by omega⟩
  let emb : Fin (r % k) → Fin r := Fin.castLE (Nat.mod_le r k)
  have hm_lt : r % k < k := Nat.mod_lt r hk
  have hsub : Finset.image emb Finset.univ ⊆ Finset.univ.erase kIdx := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hj_lt : j.1 < r % k := j.2
    have hval := congrArg Fin.val heq
    simp only [emb, Fin.val_castLE, kIdx] at hval
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    intro a _ b _ hab
    exact Fin.ext (by simpa [emb] using congrArg Fin.val hab)
  · intro i hi hi_not
    have hi_ne : i ≠ kIdx := (Finset.mem_erase.mp hi).1
    have hi_ge : r % k ≤ i.1 := by
      by_contra hlt
      push Not at hlt
      apply hi_not
      exact Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    exact hf i hi_ne hi_ge

private lemma prod_erase_eq_prod_castLE {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r)
    {f : Fin r → ℂ} (hf : ∀ i : Fin r, i ≠ ⟨k - 1, by omega⟩ → r % k ≤ i.1 → f i = 1) :
    ∏ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin r), f i =
      ∏ j : Fin (r % k), f (Fin.castLE (Nat.mod_le r k) j) := by
  let kIdx : Fin r := ⟨k - 1, by omega⟩
  let emb : Fin (r % k) → Fin r := Fin.castLE (Nat.mod_le r k)
  have hm_lt : r % k < k := Nat.mod_lt r hk
  have hsub : Finset.image emb Finset.univ ⊆ Finset.univ.erase kIdx := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hj_lt : j.1 < r % k := j.2
    have hval := congrArg Fin.val heq
    simp only [emb, Fin.val_castLE, kIdx] at hval
    omega
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_image]
    intro a _ b _ hab
    exact Fin.ext (by simpa [emb] using congrArg Fin.val hab)
  · intro i hi hi_not
    have hi_ne : i ≠ kIdx := (Finset.mem_erase.mp hi).1
    have hi_ge : r % k ≤ i.1 := by
      by_contra hlt
      push Not at hlt
      apply hi_not
      exact Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    exact hf i hi_ne hi_ge

private lemma sum_filter_weightPartitions_eq_mzfDiag_mod {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    (∑ c ∈ (Combinatorics.weightPartitions r).filter fun c ↦ c ⟨k - 1, by omega⟩ = r / k,
      ((-1 : ℂ) ^ (r + ∑ i : Fin r, c i) /
        ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ))) *
        ∏ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin r),
          riemannZeta (((i.1 + 1 : ℕ) : ℂ) * (1 / (k : ℂ))) ^ c i) =
      ((-1 : ℂ) ^ ((k + 1) * (r / k)) / ((k : ℂ) ^ (r / k) * ((r / k).factorial : ℂ))) *
        mzfDiag (r % k) (1 / (k : ℂ)) := by
  let kIdx : Fin r := ⟨k - 1, by omega⟩
  let emb : Fin (r % k) → Fin r := Fin.castLE (Nat.mod_le r k)
  let toMod : (Fin r → ℕ) → (Fin (r % k) → ℕ) := fun c j ↦ c (emb j)
  let fromMod : (Fin (r % k) → ℕ) → (Fin r → ℕ) :=
    fun d i ↦ if h : i.1 < r % k then d ⟨i.1, h⟩ else if i = kIdx then r / k else 0
  have hm_lt : r % k < k := Nat.mod_lt r hk
  have hk1 : kIdx.1 + 1 = k := by simp [kIdx]; omega
  have hmem_toMod : ∀ c ∈ (Combinatorics.weightPartitions r).filter (fun c ↦ c kIdx = r / k),
      toMod c ∈ Combinatorics.weightPartitions (r % k) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc_wt, hc_eq⟩
    have hc_zero := eq_zero_of_mem_weightPartitions_of_eq_div hk hkr hc_wt hc_eq
    rw [Combinatorics.mem_weightPartitions_iff]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin r ↦ (i.1 + 1) * c i)
      (Finset.mem_univ kIdx)
    rw [Combinatorics.mem_weightPartitions_iff.mp hc_wt, hk1, hc_eq] at hsplit
    have herase :
        ∑ i ∈ Finset.univ.erase kIdx, (i.1 + 1) * c i =
          ∑ j : Fin (r % k), (j.1 + 1) * toMod c j := by
      have hsub := sum_erase_eq_sum_castLE hk hkr (f := fun i : Fin r ↦ (i.1 + 1) * c i)
        fun i hi_ne hi_ge ↦ by simp [hc_zero i hi_ne hi_ge]
      simpa [kIdx, toMod, emb, Fin.val_castLE] using hsub
    have hdiv := Nat.div_add_mod r k
    omega
  have hmem_fromMod : ∀ d ∈ Combinatorics.weightPartitions (r % k),
      fromMod d ∈ (Combinatorics.weightPartitions r).filter (fun c ↦ c kIdx = r / k) := by
    intro d hd
    have hd_wt := Combinatorics.mem_weightPartitions_iff.mp hd
    have hnot_k : ¬ kIdx.1 < r % k := by simp [kIdx]; omega
    have hk_val : fromMod d kIdx = r / k := by simp [fromMod, hnot_k]
    refine Finset.mem_filter.mpr ⟨Combinatorics.mem_weightPartitions_iff.mpr ?_, hk_val⟩
    rw [← Finset.add_sum_erase Finset.univ (fun i : Fin r ↦ (i.1 + 1) * fromMod d i)
      (Finset.mem_univ kIdx)]
    have herase :
        ∑ i ∈ Finset.univ.erase kIdx, (i.1 + 1) * fromMod d i =
          ∑ j : Fin (r % k), (j.1 + 1) * d j := by
      have hz : ∀ i : Fin r, i ≠ kIdx → r % k ≤ i.1 → (i.1 + 1) * fromMod d i = 0 := by
        intro i hi_ne hi_ge
        have hnot : ¬ i.1 < r % k := not_lt.mpr hi_ge
        simp [fromMod, hnot, hi_ne]
      rw [sum_erase_eq_sum_castLE hk hkr hz]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [fromMod]
    rw [hk1, hk_val, herase, hd_wt]
    exact Nat.div_add_mod r k
  have hleft_inv : ∀ c ∈ (Combinatorics.weightPartitions r).filter (fun c ↦ c kIdx = r / k),
      fromMod (toMod c) = c := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc_wt, hc_eq⟩
    have hc_zero := eq_zero_of_mem_weightPartitions_of_eq_div hk hkr hc_wt hc_eq
    funext i
    by_cases hlt : i.1 < r % k
    · simp [fromMod, toMod, emb, hlt]
    · by_cases heq : i = kIdx
      · subst heq
        simp [fromMod, hlt, hc_eq]
      · have hge : r % k ≤ i.1 := not_lt.mp hlt
        simp [fromMod, hlt, heq, hc_zero i heq hge]
  have hright_inv : ∀ d ∈ Combinatorics.weightPartitions (r % k),
      toMod (fromMod d) = d := by
    intro d _
    funext j
    simp only [toMod, fromMod, emb, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]
  rw [mzfDiag_eq_sum_weightPartitions, Finset.mul_sum]
  refine Finset.sum_nbij' toMod fromMod hmem_toMod hmem_fromMod hleft_inv hright_inv fun c hc ↦ ?_
  rcases Finset.mem_filter.mp hc with ⟨hc_wt, hc_eq⟩
  have hc_zero := eq_zero_of_mem_weightPartitions_of_eq_div hk hkr hc_wt hc_eq
  have hsum_c : ∑ i : Fin r, c i = r / k + ∑ j : Fin (r % k), toMod c j := by
    rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ kIdx), hc_eq]
    congr 1
    exact sum_erase_eq_sum_castLE hk hkr hc_zero
  have hprod_den :
      ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ)) =
        ((k : ℂ) ^ (r / k) * ((r / k).factorial : ℂ)) *
          ∏ j : Fin (r % k),
            (((j.1 + 1 : ℕ) : ℂ) ^ toMod c j * ((toMod c j).factorial : ℂ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kIdx), hk1, hc_eq]
    congr 1
    refine prod_erase_eq_prod_castLE hk hkr fun i hi_ne hi_ge ↦ ?_
    simp [hc_zero i hi_ne hi_ge]
  have hprod_zeta :
      ∏ i ∈ Finset.univ.erase kIdx, riemannZeta (((i.1 + 1 : ℕ) : ℂ) * (1 / (k : ℂ))) ^ c i =
        ∏ j : Fin (r % k),
          riemannZeta (((j.1 + 1 : ℕ) : ℂ) * (1 / (k : ℂ))) ^ toMod c j :=
    prod_erase_eq_prod_castLE hk hkr fun i hi_ne hi_ge ↦ by simp [hc_zero i hi_ne hi_ge]
  have hsign :
      (-1 : ℂ) ^ (r + ∑ i : Fin r, c i) =
        (-1 : ℂ) ^ ((k + 1) * (r / k)) * (-1 : ℂ) ^ (r % k + ∑ j : Fin (r % k), toMod c j) := by
    rw [hsum_c, ← pow_add]
    congr 1
    nth_rw 1 [← Nat.div_add_mod r k]
    ring
  rw [hsign, hprod_den, hprod_zeta]
  ring

private lemma tendsto_sub_mul_pow_mul_zeta_pow {k l d : ℕ} (hk : 1 ≤ k) (hdl : d ≤ l) :
    Tendsto
      (fun s : ℂ ↦ (s * (k : ℂ) - 1) ^ l * riemannZeta ((k : ℂ) * s) ^ d)
      (𝓝[≠] (1 / (k : ℂ)))
      (𝓝 (if d = l then (1 : ℂ) else 0)) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℂ → ℂ := fun s ↦ (s * (k : ℂ) - 1) ^ (l - d) * riemannZeta₁ ((k : ℂ) * s) ^ d
  have hg_cont : ContinuousAt g (1 / (k : ℂ)) := by
    have h1 : ContinuousAt (fun s : ℂ ↦ (s * (k : ℂ) - 1) ^ (l - d)) (1 / (k : ℂ)) := by
      fun_prop
    have h2 : ContinuousAt (fun s : ℂ ↦ riemannZeta₁ ((k : ℂ) * s) ^ d) (1 / (k : ℂ)) :=
      ((differentiable_riemannZeta₁.continuous.comp
        (continuous_const.mul continuous_id)).pow d).continuousAt
    exact h1.mul h2
  have hg_val : g (1 / (k : ℂ)) = if d = l then (1 : ℂ) else 0 := by
    have hsub0 : (1 / (k : ℂ)) * (k : ℂ) - 1 = 0 := by
      rw [one_div_mul_cancel hk0, sub_self]
    have harg1 : (k : ℂ) * (1 / (k : ℂ)) = 1 := mul_one_div_cancel hk0
    simp only [g, hsub0, harg1, riemannZeta₁_one, one_pow, mul_one]
    by_cases heq : d = l
    · subst heq
      simp
    · have hpos : l - d ≠ 0 := by omega
      simp [heq, zero_pow hpos]
  have hev :
      (fun s : ℂ ↦ (s * (k : ℂ) - 1) ^ l * riemannZeta ((k : ℂ) * s) ^ d) =ᶠ[𝓝[≠] (1 / (k : ℂ))]
        g := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hks_ne : (k : ℂ) * s ≠ 1 := by
      intro heq
      apply hs
      exact eq_one_div_of_mul_eq_one_right heq
    have hsk_sub_ne : s * (k : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by rwa [mul_comm])
    have harg_sub : (k : ℂ) * s - 1 = s * (k : ℂ) - 1 := by ring
    rw [riemannZeta_eq_inv_sub_mul hks_ne, harg_sub, mul_pow]
    have hpow : (s * (k : ℂ) - 1) ^ l = (s * (k : ℂ) - 1) ^ (l - d) * (s * (k : ℂ) - 1) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hdl]
    have hcancel : (s * (k : ℂ) - 1) ^ d * ((s * (k : ℂ) - 1)⁻¹) ^ d = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hsk_sub_ne, one_pow]
    dsimp only [g]
    calc
      (s * (k : ℂ) - 1) ^ l * (((s * (k : ℂ) - 1)⁻¹) ^ d * riemannZeta₁ ((k : ℂ) * s) ^ d)
          = (s * (k : ℂ) - 1) ^ (l - d) *
              ((s * (k : ℂ) - 1) ^ d * ((s * (k : ℂ) - 1)⁻¹) ^ d) *
              riemannZeta₁ ((k : ℂ) * s) ^ d := by
            rw [hpow]
            ring
      _ = (s * (k : ℂ) - 1) ^ (l - d) * riemannZeta₁ ((k : ℂ) * s) ^ d := by
            rw [hcancel, mul_one]
  exact (hg_val ▸ hg_cont.continuousWithinAt.tendsto).congr' hev.symm

/-- Leading Laurent asymptotic limit of `(s * k - 1) ^ (r / k) * ζ_r(s)` as `s → 1 / k`: for $1
\le k \le r$ with $l = \lfloor r/k \rfloor$ and $m = r \bmod k$,
$(sk - 1)^l \zeta_r(s) \to \frac{(-1)^{(k+1)l}}{k^l l!}\zeta_m(1/k)$. -/
theorem tendsto_sub_mul_pow_mzfDiag {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    Tendsto (fun s : ℂ ↦ (s * (k : ℂ) - 1) ^ (r / k) * mzfDiag r s)
      (𝓝[≠] (1 / (k : ℂ)))
      (𝓝 (((-1 : ℂ) ^ ((k + 1) * (r / k)) / ((k : ℂ) ^ (r / k) * ((r / k).factorial : ℂ))) *
        mzfDiag (r % k) (1 / (k : ℂ)))) := by
  let kIdx : Fin r := ⟨k - 1, by omega⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : ((kIdx.1 + 1 : ℕ) : ℂ) = (k : ℂ) := by
    norm_cast
    simp [kIdx]
    omega
  have hrewrite :
      (fun s : ℂ ↦ (s * (k : ℂ) - 1) ^ (r / k) * mzfDiag r s) =
        fun s : ℂ ↦ ∑ c ∈ Combinatorics.weightPartitions r,
          ((-1 : ℂ) ^ (r + ∑ i : Fin r, c i) /
            ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ))) *
            (((s * (k : ℂ) - 1) ^ (r / k) * riemannZeta ((k : ℂ) * s) ^ c kIdx) *
              ∏ i ∈ Finset.univ.erase kIdx,
                riemannZeta (((i.1 + 1 : ℕ) : ℂ) * s) ^ c i) := by
    funext s
    rw [mzfDiag_eq_sum_weightPartitions, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin r ↦ riemannZeta (((i.1 + 1 : ℕ) : ℂ) * s) ^ c i) (Finset.mem_univ kIdx), hk1]
    ring
  rw [hrewrite, ← sum_filter_weightPartitions_eq_mzfDiag_mod hk hkr, Finset.sum_filter]
  refine tendsto_finsetSum _ fun c hc ↦ ?_
  have hck_le : c kIdx ≤ r / k := le_div_of_mem_weightPartitions hk hkr hc
  have hlim_k := tendsto_sub_mul_pow_mul_zeta_pow (k := k) (l := r / k) (d := c kIdx) hk hck_le
  have hlim_other :
      Tendsto
        (fun s : ℂ ↦
          ∏ i ∈ Finset.univ.erase kIdx, riemannZeta (((i.1 + 1 : ℕ) : ℂ) * s) ^ c i)
        (𝓝[≠] (1 / (k : ℂ)))
        (𝓝 (∏ i ∈ Finset.univ.erase kIdx,
          riemannZeta (((i.1 + 1 : ℕ) : ℂ) * (1 / (k : ℂ))) ^ c i)) := by
    refine tendsto_finsetProd _ fun i hi ↦ ?_
    have hi_ne : i ≠ kIdx := (Finset.mem_erase.mp hi).1
    have hi_arg_ne : (((i.1 + 1 : ℕ) : ℂ) * (1 / (k : ℂ))) ≠ 1 := by
      intro heq
      have heq_nat : ((i.1 + 1 : ℕ) : ℂ) = (k : ℂ) := by
        calc
          ((i.1 + 1 : ℕ) : ℂ) = (((i.1 + 1 : ℕ) : ℂ) * (1 / (k : ℂ))) * (k : ℂ) := by
            rw [mul_assoc, one_div_mul_cancel hk0, mul_one]
          _ = 1 * (k : ℂ) := by rw [heq]
          _ = (k : ℂ) := one_mul _
      have hi_val : i.1 + 1 = k := Nat.cast_injective heq_nat
      exact hi_ne (Fin.ext (by simp [kIdx]; omega))
    have hdiff : DifferentiableAt ℂ
        (fun s : ℂ ↦ riemannZeta (((i.1 + 1 : ℕ) : ℂ) * s) ^ c i) (1 / (k : ℂ)) :=
      ((differentiableAt_riemannZeta hi_arg_ne).comp (1 / (k : ℂ))
        ((differentiableAt_const _).mul differentiableAt_id)).pow (c i)
    exact hdiff.continuousAt.continuousWithinAt.tendsto
  have hlim_term := (hlim_k.mul hlim_other).const_mul
    ((-1 : ℂ) ^ (r + ∑ i : Fin r, c i) /
      ∏ i : Fin r, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ)))
  by_cases hck_eq : c kIdx = r / k
  · have hck_eq' : c ⟨k - 1, by omega⟩ = r / k := hck_eq
    simpa [kIdx, hck_eq'] using hlim_term
  · have hck_ne : c ⟨k - 1, by omega⟩ ≠ r / k := hck_eq
    simpa [kIdx, hck_ne] using hlim_term

/-- Centered leading Laurent limit `(s - 1 / k) ^ (r / k) * ζ_r(s)` as `s → 1 / k`. -/
theorem tendsto_sub_pow_mul_mzfDiag {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    Tendsto (fun s : ℂ ↦ (s - 1 / (k : ℂ)) ^ (r / k) * mzfDiag r s)
      (𝓝[≠] (1 / (k : ℂ)))
      (𝓝 (((-1 : ℂ) ^ ((k + 1) * (r / k)) /
        ((k : ℂ) ^ (2 * (r / k)) * ((r / k).factorial : ℂ))) *
        mzfDiag (r % k) (1 / (k : ℂ)))) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : (k : ℂ) ^ (r / k) ≠ 0 := pow_ne_zero _ hk0
  have hmul := (tendsto_sub_mul_pow_mzfDiag hk hkr).const_mul ((k : ℂ) ^ (r / k))⁻¹
  have hfn :
      (fun s : ℂ ↦ ((k : ℂ) ^ (r / k))⁻¹ * ((s * (k : ℂ) - 1) ^ (r / k) * mzfDiag r s)) =
        fun s : ℂ ↦ (s - 1 / (k : ℂ)) ^ (r / k) * mzfDiag r s := by
    funext s
    have hlin : s * (k : ℂ) - 1 = (k : ℂ) * (s - 1 / (k : ℂ)) := by
      rw [mul_sub, mul_one_div_cancel hk0, mul_comm]
    rw [hlin, mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
  have hlim :
      ((k : ℂ) ^ (r / k))⁻¹ *
          (((-1 : ℂ) ^ ((k + 1) * (r / k)) / ((k : ℂ) ^ (r / k) * ((r / k).factorial : ℂ))) *
            mzfDiag (r % k) (1 / (k : ℂ))) =
        ((-1 : ℂ) ^ ((k + 1) * (r / k)) /
          ((k : ℂ) ^ (2 * (r / k)) * ((r / k).factorial : ℂ))) *
          mzfDiag (r % k) (1 / (k : ℂ)) := by
    have h2 : (k : ℂ) ^ (2 * (r / k)) = (k : ℂ) ^ (r / k) * (k : ℂ) ^ (r / k) := by
      rw [two_mul, pow_add]
    rw [h2]
    ring
  rw [hfn, hlim] at hmul
  exact hmul

/-- Exact pole order `\lfloor r / k \rfloor` of `mzfDiag r` at $s = 1/k$ for $1 \le k \le r$. -/
theorem isPoleOfOrderAt_mzfDiag_inv_natCast {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    Complex.IsPoleOfOrderAt (mzfDiag r) (1 / (k : ℂ)) (r / k) := by
  rw [Complex.isPoleOfOrderAt_iff_tendsto_mul_pow_ne_zero]
  refine ⟨Nat.div_pos hkr hk, meromorphicOn_mzfDiag r (1 / (k : ℂ)) (Set.mem_univ _), ?_⟩
  let c : ℂ :=
    ((-1 : ℂ) ^ ((k + 1) * (r / k)) / ((k : ℂ) ^ (2 * (r / k)) * ((r / k).factorial : ℂ))) *
      mzfDiag (r % k) (1 / (k : ℂ))
  refine ⟨c, ?_, tendsto_sub_pow_mul_mzfDiag hk hkr⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum : (-1 : ℂ) ^ ((k + 1) * (r / k)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hden : (k : ℂ) ^ (2 * (r / k)) * ((r / k).factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hk0) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact mul_ne_zero (div_ne_zero hnum hden) (mzfDiag_inv_natCast_ne_zero (Nat.mod_lt r hk))

/-- Complex leading Laurent asymptotic equivalence for `mzfDiag r` around $s = 1/k$ for
$1 \le k \le r$:
$\zeta_r(s) \sim \frac{(-1)^{(k+1)l}}{k^l\, l!} \zeta_m(1/k)\,(sk - 1)^{-l}$ as $s \to 1/k$
in $\mathbb{C} \setminus \{1/k\}$. -/
theorem mzfDiag_isEquivalent_inv_natCast {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    mzfDiag r ~[𝓝[≠] (1 / (k : ℂ))]
      fun s : ℂ ↦
        (((-1 : ℂ) ^ ((k + 1) * (r / k)) / ((k : ℂ) ^ (r / k) * ((r / k).factorial : ℂ))) *
          mzfDiag (r % k) (1 / (k : ℂ))) *
          (s * (k : ℂ) - 1) ^ (-(r / k : ℤ)) := by
  let c : ℂ :=
    ((-1 : ℂ) ^ ((k + 1) * (r / k)) / ((k : ℂ) ^ (r / k) * ((r / k).factorial : ℂ))) *
      mzfDiag (r % k) (1 / (k : ℂ))
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : c ≠ 0 := by
    have hnum : (-1 : ℂ) ^ ((k + 1) * (r / k)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hden : (k : ℂ) ^ (r / k) * ((r / k).factorial : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hk0) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    exact mul_ne_zero (div_ne_zero hnum hden) (mzfDiag_inv_natCast_ne_zero (Nat.mod_lt r hk))
  have hdiv :
      Tendsto (fun s : ℂ ↦ ((s * (k : ℂ) - 1) ^ (r / k) * mzfDiag r s) / c)
        (𝓝[≠] (1 / (k : ℂ))) (𝓝 1) := by
    convert (tendsto_sub_mul_pow_mzfDiag hk hkr).div_const c using 2
    exact (div_self hc_ne).symm
  refine Asymptotics.isEquivalent_of_tendsto_one (hdiv.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsub_ne : s * (k : ℂ) - 1 ≠ 0 := by
    intro heq
    apply hs
    exact eq_one_div_of_mul_eq_one_right (by rw [mul_comm]; exact sub_eq_zero.mp heq)
  have hp_ne : (s * (k : ℂ) - 1) ^ (r / k) ≠ 0 := pow_ne_zero _ hsub_ne
  simp only [Pi.div_apply]
  rw [zpow_neg, ← Int.natCast_ediv, zpow_natCast,
    div_eq_div_iff hc_ne (mul_ne_zero hc_ne (inv_ne_zero hp_ne))]
  calc
    ((s * (k : ℂ) - 1) ^ (r / k) * mzfDiag r s) * (c * ((s * (k : ℂ) - 1) ^ (r / k))⁻¹)
        = (((s * (k : ℂ) - 1) ^ (r / k)) * ((s * (k : ℂ) - 1) ^ (r / k))⁻¹) *
            (mzfDiag r s * c) := by ring
    _ = mzfDiag r s * c := by rw [mul_inv_cancel₀ hp_ne, one_mul]

/-- Real-line complex-valued leading Laurent asymptotic equivalence for `mzfDiag r` around
$s = 1/k$ for $1 \le k \le r$. -/
theorem mzfDiag_ofReal_isEquivalent_inv_natCast {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    (fun s : ℝ ↦ mzfDiag r (s : ℂ)) ~[𝓝[≠] (1 / (k : ℝ))]
      fun s : ℝ ↦
        (((-1 : ℂ) ^ ((k + 1) * (r / k)) / ((k : ℂ) ^ (r / k) * ((r / k).factorial : ℂ))) *
          mzfDiag (r % k) (1 / (k : ℂ))) *
          ((s : ℂ) * (k : ℂ) - 1) ^ (-(r / k : ℤ)) := by
  have htend :
      Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[≠] (1 / (k : ℝ))) (𝓝[≠] (1 / (k : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcast : ((1 / (k : ℝ) : ℝ) : ℂ) = 1 / (k : ℂ) := by push_cast; rfl
      rw [← hcast]
      exact (Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro heq
      apply hs
      have hcast : (1 / (k : ℂ)) = ((1 / (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast] at heq
      exact Complex.ofReal_injective heq
  exact (mzfDiag_isEquivalent_inv_natCast hk hkr).comp_tendsto htend

/-- Real-valued leading Laurent asymptotic equivalence for `fun s : ℝ ↦ (mzfDiag r (s : ℂ)).re`
around $s = 1/k$ for $1 \le k \le r$. -/
theorem mzfDiag_re_isEquivalent_inv_natCast {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    (fun s : ℝ ↦ (mzfDiag r (s : ℂ)).re) ~[𝓝[≠] (1 / (k : ℝ))]
      fun s : ℝ ↦
        (((-1 : ℝ) ^ ((k + 1) * (r / k)) / ((k : ℝ) ^ (r / k) * ((r / k).factorial : ℝ))) *
          (mzfDiag (r % k) (1 / (k : ℂ))).re) *
          (s * (k : ℝ) - 1) ^ (-(r / k : ℤ)) := by
  have heq_c := mzfDiag_ofReal_isEquivalent_inv_natCast hk hkr
  have him_m : (mzfDiag (r % k) (1 / (k : ℂ))).im = 0 :=
    mzfDiag_inv_natCast_im_eq_zero (r % k) k
  have hm_cast : ((mzfDiag (r % k) (1 / (k : ℂ))).re : ℂ) = mzfDiag (r % k) (1 / (k : ℂ)) :=
    Complex.ext rfl him_m.symm
  have hlhs :
      (fun s : ℝ ↦ mzfDiag r (s : ℂ)) =
        fun s : ℝ ↦ ((mzfDiag r (s : ℂ)).re : ℂ) := by
    funext s
    exact Complex.ext rfl (by simp [mzfDiag_ofReal_im_eq_zero r s])
  have hrhs :
      (fun s : ℝ ↦
          (((-1 : ℂ) ^ ((k + 1) * (r / k)) / ((k : ℂ) ^ (r / k) * ((r / k).factorial : ℂ))) *
            mzfDiag (r % k) (1 / (k : ℂ))) *
            ((s : ℂ) * (k : ℂ) - 1) ^ (-(r / k : ℤ))) =
        fun s : ℝ ↦
          (((((-1 : ℝ) ^ ((k + 1) * (r / k)) / ((k : ℝ) ^ (r / k) * ((r / k).factorial : ℝ))) *
            (mzfDiag (r % k) (1 / (k : ℂ))).re) *
            (s * (k : ℝ) - 1) ^ (-(r / k : ℤ)) : ℝ) : ℂ) := by
    funext s
    rw [← hm_cast]
    push_cast
    rfl
  rw [hlhs, hrhs] at heq_c
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff] at heq_c ⊢
  intro c hc
  filter_upwards [heq_c hc] with s hs
  simpa only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real] using hs

end LeadingLaurentAsymptoticAndPoles

/-! ### Explicit Depth-$3$ Pole Witness at $s = 1/2$ -/

section ConcreteWitness

/-- Concrete depth-$3$ pole witness at $s = 1/2$: `mzfDiag 3` has a simple pole of order $1$ at
$s = 1/2$ with nonzero leading coefficient $-\frac{1}{2}\zeta(1/2)$. -/
theorem mzfDiag_three_pole_one_half :
    Complex.IsPoleOfOrderAt (mzfDiag 3) (1 / 2) 1 ∧
      -(1 / 2 : ℂ) * riemannZeta (1 / 2) ≠ 0 ∧
      Tendsto (fun s : ℂ ↦ (s * 2 - 1) * mzfDiag 3 s) (𝓝[≠] (1 / 2))
        (𝓝 (-(1 / 2 : ℂ) * riemannZeta (1 / 2))) ∧
      mzfDiag 3 ~[𝓝[≠] (1 / 2)]
        fun s : ℂ ↦ (-(1 / 2 : ℂ) * riemannZeta (1 / 2)) * (s * 2 - 1) ^ (-1 : ℤ) := by
  have hpole := isPoleOfOrderAt_mzfDiag_inv_natCast (r := 3) (k := 2) (by decide) (by decide)
  have hlim := tendsto_sub_mul_pow_mzfDiag (r := 3) (k := 2) (by decide) (by decide)
  have hequiv := mzfDiag_isEquivalent_inv_natCast (r := 3) (k := 2) (by decide) (by decide)
  have hzeta_ne : riemannZeta (1 / 2) ≠ 0 := by
    simpa [mzfDiag_one] using mzfDiag_inv_natCast_ne_zero (m := 1) (k := 2) (by decide)
  have hcoeff :
      ((-1 : ℂ) ^ ((2 + 1) * (3 / 2)) / ((2 : ℂ) ^ (3 / 2) * ((3 / 2).factorial : ℂ))) *
          mzfDiag (3 % 2) (1 / (2 : ℂ)) =
        -(1 / 2 : ℂ) * riemannZeta (1 / 2) := by
    norm_num [mzfDiag_one]
  refine ⟨by simpa using hpole, mul_ne_zero (by norm_num) hzeta_ne, ?_, ?_⟩
  · have hfn : (fun s : ℂ ↦ (s * (2 : ℕ) - 1) ^ (3 / 2) * mzfDiag 3 s) =
        fun s : ℂ ↦ (s * 2 - 1) * mzfDiag 3 s := by
      funext s
      simp [show (3 / 2 : ℕ) = 1 by rfl]
    rw [← hcoeff]
    simpa only [Nat.cast_ofNat, ← hfn] using hlim
  · have hrhs :
        (fun s : ℂ ↦
          (((-1 : ℂ) ^ ((2 + 1) * (3 / 2)) /
              (((2 : ℕ) : ℂ) ^ (3 / 2) * ((3 / 2).factorial : ℂ))) *
            mzfDiag (3 % 2) (1 / ((2 : ℕ) : ℂ))) *
            (s * ((2 : ℕ) : ℂ) - 1) ^ (-(3 / 2 : ℤ))) =
          fun s : ℂ ↦ (-(1 / 2 : ℂ) * riemannZeta (1 / 2)) * (s * 2 - 1) ^ (-1 : ℤ) := by
      funext s
      simp only [Nat.cast_ofNat, hcoeff]
      norm_num
    rw [← hrhs]
    exact hequiv

end ConcreteWitness

end Papers.arxiv_2603_27266
