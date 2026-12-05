module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Bachman, "On Heights and Diameters
   of Ternary Cyclotomic and Inclusion-Exclusion Polynomials", arXiv:2602.07727,
   https://arxiv.org/abs/2602.07727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07727.ShiftLemmas
public import Papers.arxiv_2602_07727.Theorem4

/-!
# Source Discrepancies and Repaired Counterexamples (`README.md#formalization-notes`)

This module records formal counterexamples on genuine canonical carriers for the two omitted
domain hypotheses in Section 4 of Bachman (`arXiv:2602.07727`, `main.tex:411-415` and
`main.tex:432-450`):

1. **Lemma 4 `(4.12)` (`main.tex:411-415`)**: states $\mathcal{A}_{\{p,q,r'\}} =
   -\mathcal{A}_{\{p,q,r\}}$ under $r' \equiv -r \pmod{pq}$ and $r' > p, q$, omitting the
   symmetric lower bound $r > \max(p, q)$ on $r$ (whereas Section 2 allows unordered pairwise
   coprime $p, q, r \ge 3$). For $(p, q, r, r') = (3, 11, 4, 29)$, $p, q, r, r' \ge 3$ are
   pairwise coprime, $r' = 29 > 11 = \max(p, q)$, and $29 \equiv -4 \pmod{33}$, yet
   $a_{320}(3, 11, 29) = 2 \in \mathcal{A}_{\{3,11,29\}}$ whereas $Q_{\{3,11,4\}} = Q_{\{3,4,11\}}$
   has height $A(3, 4, 11) = 1$ by Theorem 4 ($11 \equiv -1 \pmod{12}$), so
   $\mathcal{A}_{\{3,11,29\}} \ne -\mathcal{A}_{\{3,11,4\}}$. The repaired theorem is
   `coeffSet_inclusionExclusionTernary_neg_modEq` in `Theorem4.lean`.

2. **Lemma 6 `(4.15)` (`main.tex:432-450`)**: omits the ordering condition $p < \min(q, r)$ (under
   Section 2's unordered pairwise coprime convention $p, q, r \ge 3$) and the index bound
   $m < pqr$:
   - Unordered triple $(p, q, r) = (11, 8, 17)$ at $m = 25 \le \varphi(11, 8, 17) = 1120$:
     $\mathcal{N}_{25}$ contains exactly two multiples of $r = 17$ ($17 \in I_{25}$ and
     $0 \in I_8 \cap I_{17}$), yet $a_{25} - a_{25 - 88} = 0 \ne -1 = \chi(17) - \chi(0)$.
   - Ordered prime triple $(p, q, r) = (3, 5, 7)$ at $m = 106 > pqr = 105$:
     $\mathcal{N}_{106}$ contains exactly two multiples of $r = 7$ ($105 \in I_{106}$ and
     $98 \in I_{99}$), yet $a_{106} - a_{91} = 0 \ne -1 = \chi(105) - \chi(98)$.
   The repaired theorems are `existsUnique_pair_dvd_r_of_card_eq_two` and
   `ieCoeff_sub_pq_of_two_dvd` (and their $q$-analogues) in `ShiftLemmas.lean`.
3. **Proof of Corollary 5 at $h = 2$ (`main.tex:291-293`)**: the statement of Corollary 5 is valid,
   but its proof chooses $1 \le t < p$ with $t(h - 1) \equiv 1 \pmod p$, forcing $t = 1$ when
   $h = 2$. Any triple satisfying `(6)` with $t = 1$ (such as the primes $(3, 13, 79)$) has
   $A(p, q, r) = 1 \ne 2$ by Theorem 4; taking $t = p - 1 \ge 2$ repairs the proof of Corollary 5
   via Theorem 3(iii) (`corollary5_general` in `Corollaries.lean`).
-/

public section

namespace Papers.arxiv_2602_07727

open Polynomial

private theorem chi_zero_of_crt {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {n x y z : ℤ} (d : ℤ) (hx0 : 0 ≤ x) (hx : x < p) (hy0 : 0 ≤ y) (hy : y < q)
    (hz0 : 0 ≤ z) (hz : z < r) (hd : d ≠ 0)
    (heq : n = x * (q * r) + y * (p * r) + z * (p * q) + d * (p * q * r)) :
    chi p q r n = 0 := by
  have hu := crt_unique hp hq hr hpq hqr hrp hx0 hx hy0 hy hz0 hz heq
  exact (chi_eq_zero_iff p q r n).2 (hu.2.2.2 ▸ hd)

private theorem chi_one_of_crt {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p.Coprime q) (hqr : q.Coprime r) (hrp : r.Coprime p)
    {n x y z : ℤ} (hx0 : 0 ≤ x) (hx : x < p) (hy0 : 0 ≤ y) (hy : y < q)
    (hz0 : 0 ≤ z) (hz : z < r)
    (heq : n = x * (q * r) + y * (p * r) + z * (p * q) + (0 : ℤ) * (p * q * r)) :
    chi p q r n = 1 := by
  have hu := crt_unique hp hq hr hpq hqr hrp hx0 hx hy0 hy hz0 hz heq
  exact (chi_eq_one_iff p q r n).2 hu.2.2.2.symm

/-- Counterexample to the literal un-repaired statement of **Lemma 4 `(4.12)`**
(`arXiv:2602.07727`, `main.tex:411-415`) when $r > \max(p, q)$ is omitted:
for $(p, q, r, r') = (3, 11, 4, 29)$, all standing assumptions of Section 2 hold
($p, q, r, r' \ge 3$ pairwise coprime), $r' > \max(p, q)$, and $29 \equiv -4 \pmod{33}$,
yet $\mathcal{A}_{\{3,11,29\}} \ne -\mathcal{A}_{\{3,11,4\}}$ because $a_{320}(3, 11, 29) = 2$
whereas $Q_{\{3,11,4\}} = Q_{\{3,4,11\}}$ is flat of height $1$ by Theorem 4. -/
theorem errata_lemma4_neg_modEq_counterexample :
    (3 : ℕ) ≤ 3 ∧ (3 : ℕ) ≤ 11 ∧ (3 : ℕ) ≤ 4 ∧ (3 : ℕ) ≤ 29 ∧
    Nat.Coprime 3 11 ∧ Nat.Coprime 11 4 ∧ Nat.Coprime 4 3 ∧
    Nat.Coprime 11 29 ∧ Nat.Coprime 29 3 ∧
    max 3 11 < 29 ∧ ((29 : ℤ) ≡ -(4 : ℤ) [ZMOD (3 * 11 : ℕ)]) ∧
    (inclusionExclusionTernary 3 11 29 ℤ).coeffSet ≠
      (inclusionExclusionTernary 3 11 4 ℤ).coeffSet.image (-·) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  intro hset
  have hsub_320 : subRange 3 320 = ({318, 319, 320} : Finset ℤ) := by
    ext x
    simp only [mem_subRange, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hc318 : chi 3 11 29 318 = 1 :=
    chi_one_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (x := 0) (y := 1) (z := 7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num)
  have hc319 : chi 3 11 29 319 = 1 :=
    chi_one_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (x := 1) (y := 0) (z := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num)
  have hc320 : chi 3 11 29 320 = 0 :=
    chi_zero_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (x := 2) (y := 10) (z := 22) (-2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
  have hc307 : chi 3 11 29 307 = 0 :=
    chi_zero_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (x := 1) (y := 1) (z := 26) (-1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
  have hc308 : chi 3 11 29 308 = 0 :=
    chi_zero_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (x := 2) (y := 0) (z := 19) (-1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
  have hc309 : chi 3 11 29 309 = 0 :=
    chi_zero_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (x := 0) (y := 10) (z := 12) (-1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
  have hc289 : chi 3 11 29 289 = 0 :=
    chi_zero_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (x := 1) (y := 8) (z := 7) (-1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
  have hc290 : chi 3 11 29 290 = 0 :=
    chi_zero_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (x := 2) (y := 7) (z := 0) (-1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
  have hc291 : chi 3 11 29 291 = 0 :=
    chi_zero_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (x := 0) (y := 6) (z := 22) (-1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
  have hc278 : chi 3 11 29 278 = 0 :=
    chi_zero_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (x := 2) (y := 8) (z := 26) (-2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
  have hc279 : chi 3 11 29 279 = 0 :=
    chi_zero_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (x := 0) (y := 7) (z := 19) (-1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
  have hc280 : chi 3 11 29 280 = 0 :=
    chi_zero_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (x := 1) (y := 6) (z := 12) (-1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by norm_num)
  have ha320 : ieCoeff 3 11 29 320 = 2 := by
    rw [ieCoeff_eq_sum_chi (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by norm_num), hsub_320]
    simp [hc318, hc319, hc320, hc307, hc308, hc309, hc289, hc290, hc291, hc278, hc279, hc280]
  have h2_mem : (2 : ℤ) ∈ (inclusionExclusionTernary 3 11 29 ℤ).coeffSet :=
    (ieCoeff_mem_coeffSet_iff (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide)).2
      ⟨320, by omega, by rw [phiTriple_def]; norm_num, ha320⟩
  rw [hset, Finset.mem_image] at h2_mem
  obtain ⟨c, hc_mem, hc_neg⟩ := h2_mem
  have hc_eq : c = -2 := by omega
  subst hc_eq
  rw [inclusionExclusionTernary_swap_right 3 11 4 ℤ] at hc_mem
  obtain ⟨m, hm, hm_eq⟩ := mem_coeffSet.1 hc_mem
  have hflat : (inclusionExclusionTernary 3 4 11 ℤ).coeffHeight = 1 :=
    coeffHeight_eq_one_of_modEq_pm_one (by omega) (by omega) (by omega) (by decide)
      (Or.inr (by decide))
  have habs := natAbs_coeff_le_coeffHeight (inclusionExclusionTernary 3 4 11 ℤ) m
  rw [hm_eq, hflat] at habs
  omega

/-- Counterexample to **Lemma 6 `(4.15)`** (`arXiv:2602.07727`, `main.tex:432-450`) when the
index bound $m < pqr$ is omitted: for the distinct odd primes $(p, q, r) = (3, 5, 7)$ and
$m = 106$, $\mathcal{N}_{106}$ contains exactly two multiples of $r = 7$ ($105 \in I_{106}$ and
$98 \in I_{99}$), yet $a_{106} - a_{106 - 15} = 0 \ne -1 = \chi(105) - \chi(98)$. -/
theorem errata_lemma6_index_bound_counterexample :
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ (3 : ℕ) < 5 ∧ (5 : ℕ) < 7 ∧
    ((argRange 3 (-5) (-7) 106).filter (fun u ↦ (7 : ℤ) ∣ u)).card = 2 ∧
    (105 : ℤ) ∈ subRange 3 106 ∪ subRange 3 (106 - 5 - 7) ∧
    (105 - 7 : ℤ) ∈ subRange 3 (106 - 7) ∪ subRange 3 (106 - 5) ∧
    ieCoeff 3 5 7 106 - ieCoeff 3 5 7 (106 - 3 * 5) ≠
      chi 3 5 7 105 - chi 3 5 7 (105 - 7) := by
  have hfilt : (argRange 3 (-5) (-7) 106).filter (fun u ↦ (7 : ℤ) ∣ u) =
      ({98, 105} : Finset ℤ) := by
    ext u
    simp only [Finset.mem_filter, mem_argRange, mem_subRange, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  refine ⟨by decide, by decide, by decide, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hfilt]; decide
  · simp only [Finset.mem_union, mem_subRange]; omega
  · simp only [Finset.mem_union, mem_subRange]; omega
  · have ha1 : ieCoeff 3 5 7 106 = 0 :=
      ieCoeff_eq_zero_of_phiTriple_lt (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) (by rw [phiTriple_def]; norm_num)
    have ha2 : ieCoeff 3 5 7 (106 - 3 * 5) = 0 :=
      ieCoeff_eq_zero_of_phiTriple_lt (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) (by rw [phiTriple_def]; norm_num)
    have hc105 : chi 3 5 7 105 = 0 :=
      chi_zero_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
        (x := 0) (y := 0) (z := 0) 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        one_ne_zero (by norm_num)
    have hc98 : chi 3 5 7 98 = 1 :=
      chi_one_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
        (x := 1) (y := 3) (z := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
    rw [ha1, ha2, show (105 - 7 : ℤ) = 98 by rfl, hc105, hc98]
    omega

/-- Counterexample to **Lemma 6 `(4.15)`** (`arXiv:2602.07727`, `main.tex:432-450`) when the
ordering bound $p < \min(q, r)$ is omitted under Section 2's unordered pairwise coprime standing
assumptions ($p, q, r \ge 3$): for $(p, q, r) = (11, 8, 17)$ and $m = 25 \le \varphi(11, 8, 17) =
1120$, $\mathcal{N}_{25}$ contains exactly two multiples of $r = 17$ ($17 \in I_{25}$ and
$0 \in I_8 \cap I_{17}$), yet $a_{25} - a_{25 - 88} = 0 \ne -1 = \chi(17) - \chi(0)$. -/
theorem errata_lemma6_ordering_counterexample :
    (3 : ℕ) ≤ 11 ∧ (3 : ℕ) ≤ 8 ∧ (3 : ℕ) ≤ 17 ∧
    Nat.Coprime 11 8 ∧ Nat.Coprime 8 17 ∧ Nat.Coprime 17 11 ∧
    (25 : ℤ) ≤ phiTriple 11 8 17 ∧
    ((argRange 11 (-8) (-17) 25).filter (fun u ↦ (17 : ℤ) ∣ u)).card = 2 ∧
    (17 : ℤ) ∈ subRange 11 25 ∪ subRange 11 (25 - 8 - 17) ∧
    (17 - 17 : ℤ) ∈ subRange 11 (25 - 17) ∪ subRange 11 (25 - 8) ∧
    ieCoeff 11 8 17 25 - ieCoeff 11 8 17 (25 - 11 * 8) ≠
      chi 11 8 17 17 - chi 11 8 17 (17 - 17) := by
  have hfilt : (argRange 11 (-8) (-17) 25).filter (fun u ↦ (17 : ℤ) ∣ u) =
      ({0, 17} : Finset ℤ) := by
    ext u
    simp only [Finset.mem_filter, mem_argRange, mem_subRange, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  refine ⟨by omega, by omega, by omega, by decide, by decide, by decide,
    by rw [phiTriple_def]; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hfilt]; decide
  · simp only [Finset.mem_union, mem_subRange]; omega
  · simp only [Finset.mem_union, mem_subRange]; omega
  · have ha2 : ieCoeff 11 8 17 (25 - 11 * 8) = 0 := ieCoeff_of_neg (by omega)
    have hc17 : chi 11 8 17 17 = 0 :=
      chi_zero_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
        (x := 7) (y := 3) (z := 0) (-1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by norm_num)
    have hc0 : chi 11 8 17 0 = 1 :=
      chi_one_of_crt (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
        (x := 0) (y := 0) (z := 0)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
    have hchi_small : ∀ u : ℤ, u ≤ 25 → chi 11 8 17 u = if u = 0 then 1 else 0 := by
      intro u hu
      by_cases hu0 : u < 0
      · rw [chi_of_neg (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) hu0,
          ite_eq_right (by omega)]
      · by_cases h0 : u = 0
        · subst h0; simp [hc0]
        · rw [ite_eq_right h0, chi_eq_zero_iff]
          intro hd
          have hdec := crt_decomp (p := 11) (q := 8) (r := 17) (by decide) (by decide) (by decide) u
          rw [hd, zero_mul, add_zero] at hdec
          have hx := xCoord_nonneg (p := 11) (by omega) 8 17 u
          have hy := yCoord_nonneg 11 (q := 8) (by omega) 17 u
          have hz := zCoord_nonneg 11 8 (r := 17) (by omega) u
          have hdec' : u = 136 * xCoord 11 8 17 u + 187 * yCoord 11 8 17 u +
              88 * zCoord 11 8 17 u := by
            push_cast at hdec
            linarith only [hdec]
          by_cases hx0 : xCoord 11 8 17 u = 0
          · by_cases hy0 : yCoord 11 8 17 u = 0
            · by_cases hz0 : zCoord 11 8 17 u = 0
              · exact h0 (by rw [hdec', hx0, hy0, hz0]; ring)
              · omega
            · omega
          · omega
    have ha1 : ieCoeff 11 8 17 25 = 0 := by
      rw [ieCoeff_eq_sum_chi (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) (by norm_num)]
      have hterm : ∀ n ∈ subRange 11 25,
          chi 11 8 17 n - chi 11 8 17 (n - (8 : ℕ)) - chi 11 8 17 (n - (17 : ℕ)) +
            chi 11 8 17 (n - (8 : ℕ) - (17 : ℕ)) =
          (if n = 25 then (1 : ℤ) else 0) - (if n = 17 then (1 : ℤ) else 0) := by
        intro n hn
        rw [mem_subRange] at hn
        have hn_lo : 15 ≤ n := by push_cast at hn; omega
        have hn_hi : n ≤ 25 := hn.2
        have h1 : chi 11 8 17 n = 0 := by
          rw [hchi_small n hn_hi, ite_eq_right (by omega)]
        have h2 : chi 11 8 17 (n - (8 : ℕ)) = 0 := by
          rw [hchi_small _ (by push_cast; omega), ite_eq_right (by push_cast; omega)]
        have h3 : chi 11 8 17 (n - (17 : ℕ)) = if n = 17 then 1 else 0 := by
          rw [hchi_small _ (by push_cast; omega)]
          congr 1; push_cast; exact propext ⟨by omega, by omega⟩
        have h4 : chi 11 8 17 (n - (8 : ℕ) - (17 : ℕ)) = if n = 25 then 1 else 0 := by
          rw [hchi_small _ (by push_cast; omega)]
          congr 1; push_cast; exact propext ⟨by omega, by omega⟩
        rw [h1, h2, h3, h4]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' _ 25, Finset.sum_ite_eq' _ 17,
        ite_eq_left (mem_subRange.2 (by norm_num)),
        ite_eq_left (mem_subRange.2 (by norm_num)), sub_self]
    rw [ha1, ha2, show (17 - 17 : ℤ) = 0 by rfl, hc17, hc0]
    omega

/-- Counterexample to the proof step for $h = 2$ in **Proof of Corollary 5**
(`arXiv:2602.07727`, `main.tex:291-293`): when $h = 2$, $1 \le t < p$ with
$t(h - 1) \equiv 1 \pmod p$ forces $t = 1$. For every $(p, q, r)$ satisfying `(6)` with $t = 1$
(and explicitly for the prime triple $(p, q, r) = (3, 13, 79)$), Theorem 4 gives
$A(p, q, r) = 1 \ne 2$. Corollary 5 itself remains true by instead choosing $t = p - 1 \ge 2$
(`corollary5_general`).
-/
theorem errata_corollary5_proof_h2_counterexample :
    ((3 : ℕ).Prime ∧ (13 : ℕ).Prime ∧ (79 : ℕ).Prime ∧
      (3 : ℕ) ≤ 3 ∧ (3 : ℕ) ^ 2 < 13 ∧ (13 : ℕ) < 79 ∧
      (1 : ℕ) ≤ 2 - 1 ∧ 2 * (2 - 1) < 3 ∧ (2 - 1).Coprime 3 ∧
      (1 : ℕ) * (2 - 1) ≡ 1 [MOD 3] ∧
      13 ≡ 1 [MOD 3] ∧ 79 * 1 ≡ 1 [MOD 3 * 13] ∧
      (inclusionExclusionTernary 3 13 79 ℤ).coeffHeight = 1 ∧
      cyclotomicHeight (3 * 13 * 79) ≠ 2) ∧
    (∀ p q r : ℕ, 3 ≤ p → p ^ 2 < q → q < r → q ≡ 1 [MOD p] → r * 1 ≡ 1 [MOD p * q] →
      (inclusionExclusionTernary p q r ℤ).coeffHeight = 1) := by
  have hgen : ∀ p q r : ℕ, 3 ≤ p → p ^ 2 < q → q < r →
      q ≡ 1 [MOD p] → r * 1 ≡ 1 [MOD p * q] →
      (inclusionExclusionTernary p q r ℤ).coeffHeight = 1 := by
    intro p q r hp hp2q hqr hq_mod hr_mod
    have hpq : p.Coprime q := by
      have hg := hq_mod.gcd_eq
      rw [Nat.Coprime, Nat.gcd_comm, hg, Nat.gcd_one_left]
    have hmod_z : (r : ℤ) ≡ 1 [ZMOD (p * q : ℕ)] := by
      exact_mod_cast (by simpa only [mul_one] using hr_mod : r ≡ 1 [MOD p * q])
    exact coeffHeight_eq_one_of_modEq_pm_one (by omega) (by nlinarith) (by omega) hpq
      (Or.inl hmod_z)
  have hp3 : (3 : ℕ).Prime := by decide
  have hp13 : (13 : ℕ).Prime := by decide
  have hp79 : (79 : ℕ).Prime := by decide
  have hht : (inclusionExclusionTernary 3 13 79 ℤ).coeffHeight = 1 :=
    hgen 3 13 79 le_rfl (by norm_num) (by norm_num) (by decide) (by decide)
  have hcyc : cyclotomicHeight (3 * 13 * 79) = 1 := by
    rw [cyclotomicHeight_def, ← inclusionExclusionTernary_prime hp3 hp13 hp79 ℤ]
    exact hht
  refine ⟨⟨hp3, hp13, hp79, le_rfl, by norm_num, by norm_num, by omega, by omega,
    by decide, by decide, by decide, by decide, hht, by omega⟩, hgen⟩

end Papers.arxiv_2602_07727
