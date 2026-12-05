module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Li and Jing Zhang, "Sensitivity and
   Block Sensitivity of Elementary Symmetric Boolean Functions of Arbitrary Degree",
   arXiv:2609.23781, https://arxiv.org/abs/2609.23781. Dedicated to the public domain (2026)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23781.BlockSensitivity

/-!
# Strict Sensitivity--Block Sensitivity--Certificate Hierarchy (`arXiv:2609.23781`)

This module formalizes Subsection 6.2 (`Application to elementary symmetric Boolean functions`)
and Section 7 (`Relation with earlier formulas`) of Yuan Li and Jing Zhang, *Sensitivity and
Block Sensitivity of Elementary Symmetric Boolean Functions of Arbitrary Degree*
(`arXiv:2609.23781`, `Sensitivity-Li-Zhang-Sept20_2026.tex`).

Combining the general symmetric inequality $\mathrm{bs}(f) \le \max\{s(f), C(f) - 1\}$ and exact
certificate complexity formulas from `SymmetricHierarchy` with the sensitivity and block-sensitivity
results from `Sensitivity` and `BlockSensitivity`, we:
- characterize $\mathrm{bs}(\sigma_{n,d}) = C(\sigma_{n,d})$ vs. $\mathrm{bs}(\sigma_{n,d}) <
  C(\sigma_{n,d})$, including odd and power-of-two degrees;
- prove the mutually exclusive, exhaustive trichotomy among $s = \mathrm{bs} = C$,
  $s = \mathrm{bs} < C$, and $s < \mathrm{bs} < C$ (ruling out $s < \mathrm{bs} = C$);
- exhibit the infinite family $\sigma_{8m+2, 6}$ ($m \ge 1$) with $s = \mathrm{bs} = 8m < 8m + 1 =
  C$;
- characterize $s < \mathrm{bs} < C$ for every $1 \le d \le n$ and deduce the infinite
  full-separation family $\sigma_{8m+4, 6}$ ($m \ge 1$) with
  $s = 8m < \mathrm{bs} = 8m + 1 < C = 8m + 3$;
- recover the earlier power-of-two alternating-block formula, the modulo-$8$ and modulo-$16$
  formulas for degrees $6, 10, 12$, the binary role separation $d = 2^{\nu_2(d)} D$, and concrete
  witnesses for all three patterns.

## Main declarations

- `BooleanFunction.ElemSymm.blockSensitivity_eq_certificateComplexity_odd`,
  `BooleanFunction.ElemSymm.all_three_eq_of_preceqTwo`,
  `BooleanFunction.ElemSymm.blockSensitivity_lt_certificateComplexity_of_not_preceqTwo`,
  `BooleanFunction.ElemSymm.blockSensitivity_eq_certificateComplexity_iff_of_decomp`,
  `BooleanFunction.ElemSymm.blockSensitivity_lt_certificateComplexity_iff_of_decomp`,
  `BooleanFunction.ElemSymm.blockSensitivity_eq_certificateComplexity_iff`,
  `BooleanFunction.ElemSymm.blockSensitivity_lt_certificateComplexity_iff`,
  `BooleanFunction.ElemSymm.blockSensitivity_eq_certificateComplexity_two_pow`: upper-end
  block-sensitivity vs. certificate-complexity comparison and power-of-two collapse.
- `BooleanFunction.ElemSymm.three_pattern_I_iff_of_decomp`,
  `BooleanFunction.ElemSymm.three_pattern_II_iff_of_decomp`,
  `BooleanFunction.ElemSymm.three_pattern_II_iff_of_decomp'`,
  `BooleanFunction.ElemSymm.three_pattern_III_iff_of_decomp`,
  `BooleanFunction.ElemSymm.three_pattern_I_iff`,
  `BooleanFunction.ElemSymm.three_pattern_II_iff`, `BooleanFunction.ElemSymm.three_pattern_III_iff`,
  `not_booleanSensitivity_lt_and_blockSensitivity_eq_certificateComplexity_elemSymmBool`,
  `BooleanFunction.ElemSymm.three_pattern_classification_elemSymmBool`: complete three-pattern
  classification of $s(\sigma_{n,d})$, $\mathrm{bs}(\sigma_{n,d})$, and $C(\sigma_{n,d})$.
- `BooleanFunction.ElemSymm.bs_lt_certificateComplexity_family`,
  `BooleanFunction.ElemSymm.bs_lt_certificateComplexity_family_full`: infinite family
  $\sigma_{8m+2, 6}$ ($m \ge 1$) with $s = \mathrm{bs} = 8m < 8m + 1 = C$.
- `BooleanFunction.ElemSymm.strict_hierarchy_iff_of_decomp`,
  `BooleanFunction.ElemSymm.strict_hierarchy_iff`,
  `BooleanFunction.ElemSymm.strict_hierarchy_iff_exists_decomp`: complete binary and arithmetic
  characterization of $s(\sigma_{n,d}) < \mathrm{bs}(\sigma_{n,d}) < C(\sigma_{n,d})$.
- `BooleanFunction.ElemSymm.full_separation_family`: infinite full-separation family
  $\sigma_{8m+4, 6}$ ($m \ge 1$) with $s = 8m < \mathrm{bs} = 8m + 1 < C = 8m + 3$.
- `BooleanFunction.ElemSymm.two_pow_alternating_blocks`,
  `BooleanFunction.ElemSymm.two_pow_all_three_eq`,
  `BooleanFunction.ElemSymm.elemSymmSeq_six_mod_eight`,
  `BooleanFunction.ElemSymm.elemSymmSeq_ten_mod_sixteen`,
  `BooleanFunction.ElemSymm.elemSymmSeq_twelve_mod_sixteen`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_ten_mod_sixteen`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_twelve_mod_sixteen`,
  `BooleanFunction.ElemSymm.dyadic_decomposition_role_separation`: recovery of earlier
  power-of-two and residue-class formulas and binary role separation.
- `BooleanFunction.ElemSymm.three_pattern_realization_witness`,
  `BooleanFunction.ElemSymm.earlier_formulas_witness`: concrete realization witnesses for Patterns
  (I)--(III) and earlier residue-class formulas.

## Source correspondence

- Subsection 6.2, Corollary `\label{cor:bs-certificate}` and Remark:
  `BooleanFunction.ElemSymm.blockSensitivity_eq_certificateComplexity_odd`,
  `BooleanFunction.ElemSymm.all_three_eq_of_preceqTwo`,
  `BooleanFunction.ElemSymm.blockSensitivity_lt_certificateComplexity_of_not_preceqTwo`,
  `BooleanFunction.ElemSymm.blockSensitivity_eq_certificateComplexity_iff_of_decomp`,
  `BooleanFunction.ElemSymm.blockSensitivity_lt_certificateComplexity_iff_of_decomp`,
  `BooleanFunction.ElemSymm.blockSensitivity_eq_certificateComplexity_iff`,
  `BooleanFunction.ElemSymm.blockSensitivity_lt_certificateComplexity_iff`,
  `BooleanFunction.ElemSymm.blockSensitivity_eq_certificateComplexity_two_pow`.
- Subsection 6.2, Theorem `\label{thm:three-pattern-classification}`:
  `BooleanFunction.ElemSymm.three_pattern_I_iff_of_decomp`,
  `BooleanFunction.ElemSymm.three_pattern_II_iff_of_decomp`,
  `BooleanFunction.ElemSymm.three_pattern_II_iff_of_decomp'`,
  `BooleanFunction.ElemSymm.three_pattern_III_iff_of_decomp`,
  `BooleanFunction.ElemSymm.three_pattern_I_iff`,
  `BooleanFunction.ElemSymm.three_pattern_II_iff`, `BooleanFunction.ElemSymm.three_pattern_III_iff`,
  `not_booleanSensitivity_lt_and_blockSensitivity_eq_certificateComplexity_elemSymmBool`,
  `BooleanFunction.ElemSymm.three_pattern_classification_elemSymmBool`.
- Subsection 6.2, Corollary `\label{cor:bs-c-strict-family}`:
  `BooleanFunction.ElemSymm.bs_lt_certificateComplexity_family`,
  `BooleanFunction.ElemSymm.bs_lt_certificateComplexity_family_full`.
- Subsection 6.2, Theorem `\label{thm:strict-hierarchy}`, Equations
  `\label{eq:strict-hierarchy-terminal}`, and
  `\label{eq:strict-hierarchy-Q}`:
  `BooleanFunction.ElemSymm.strict_hierarchy_iff_of_decomp`,
  `BooleanFunction.ElemSymm.strict_hierarchy_iff`,
  `BooleanFunction.ElemSymm.strict_hierarchy_iff_exists_decomp`.
- Subsection 6.2, Corollary `\label{cor:full-separation-family}`:
  `BooleanFunction.ElemSymm.full_separation_family`.
- Section 7 (`Relation with earlier formulas`):
  `BooleanFunction.ElemSymm.two_pow_alternating_blocks`,
  `BooleanFunction.ElemSymm.two_pow_all_three_eq`,
  `BooleanFunction.ElemSymm.elemSymmSeq_six_mod_eight`,
  `BooleanFunction.ElemSymm.elemSymmSeq_ten_mod_sixteen`,
  `BooleanFunction.ElemSymm.elemSymmSeq_twelve_mod_sixteen`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_ten_mod_sixteen`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_twelve_mod_sixteen`,
  `BooleanFunction.ElemSymm.dyadic_decomposition_role_separation`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib.BooleanFunction

namespace BooleanFunction.ElemSymm

/-! ### Block Sensitivity versus Certificate Complexity -/

section BsVsCertificate

private lemma not_preceqTwo_facts {n d c D h q u : ℕ} (he : Even d) (hdn : d ≤ n)
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u) (hu : u < h)
    (hnotq : ¬ D ⪯₂ q) (hnotq1 : ¬ D ⪯₂ (q - 1)) :
    2 ≤ h ∧ 3 ≤ D ∧ D < q ∧ lastSupermask D q = lastSupermask D (q - 1) ∧
      lastSupermask D q + 2 ≤ q ∧ 2 ≤ q - lastSupermask D q := by
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hh2 : 2 ≤ h := by
    by_contra hlt
    have hh1 : h = 1 := by omega
    have hdD : d = D := by rw [hd, hh1, one_mul]
    exact Nat.not_odd_iff_even.mpr he (hdD ▸ hD)
  have hDq_le : D ≤ q := by
    have hmul : h * D < h * (q + 1) := by
      rw [← hd, Nat.mul_add, mul_one]
      omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hmul)
  have hDq_lt : D < q := lt_of_le_of_ne hDq_le fun heq ↦ hnotq (heq ▸ preceqTwo_refl D)
  have hD3 : 3 ≤ D := by
    by_contra hlt
    have hD1 : D = 1 := by
      obtain ⟨k, rfl⟩ := hD
      omega
    have hq2 : 2 ≤ q := by omega
    rcases Nat.even_or_odd q with hqe | hqo
    · have hq1o : Odd (q - 1) := by
        obtain ⟨k, hk⟩ := hqe
        exact ⟨k - 1, by omega⟩
      exact hnotq1 (hD1 ▸ preceqTwo_one_left_iff.mpr hq1o)
    · exact hnotq (hD1 ▸ preceqTwo_one_left_iff.mpr hqo)
  have hρ_eq : lastSupermask D q = lastSupermask D (q - 1) :=
    lastSupermask_eq_lastSupermask_pred hD hDq_le hnotq
  have hρ_lt : lastSupermask D q < q := lastSupermask_lt_of_not_preceqTwo hnotq hD hDq_le
  have hρ_ne : lastSupermask D q ≠ q - 1 := fun heq ↦
    hnotq1 (heq ▸ preceqTwo_lastSupermask hDq_le)
  have hρ2 : lastSupermask D q + 2 ≤ q := by omega
  exact ⟨hh2, hD3, hDq_lt, hρ_eq, hρ2, by omega⟩

/-- For odd degree $d$ with $1 \le d \le n$, sensitivity, block sensitivity, and certificate
complexity of $\sigma_{n,d}$ all equal $n$. -/
theorem blockSensitivity_eq_certificateComplexity_odd {n d : ℕ} (hd : Odd d) (hd1 : 1 ≤ d)
    (hdn : d ≤ n) :
    booleanSensitivity (elemSymmBool n d) = n ∧
      blockSensitivity (elemSymmBool n d) = n ∧
      certificateComplexity (elemSymmBool n d) = n :=
  ⟨booleanSensitivity_elemSymmBool_odd hd hd1 hdn,
    blockSensitivity_elemSymmBool_odd hd hd1 hdn,
    certificateComplexity_elemSymmBool_odd hd hd1 hdn⟩

/-- For even degree $d = h D$ ($2 \le d \le n$, $h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$),
if $D \preceq_2 q$ or $D \preceq_2 (q - 1)$, then all three complexity measures coincide and equal
$h q = n - u$. -/
theorem all_three_eq_of_preceqTwo {n d c D h q u : ℕ} (he : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n)
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u) (hu : u < h)
    (hq : D ⪯₂ q ∨ D ⪯₂ (q - 1)) :
    booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ∧
      blockSensitivity (elemSymmBool n d) = certificateComplexity (elemSymmBool n d) ∧
      certificateComplexity (elemSymmBool n d) = h * q ∧
      certificateComplexity (elemSymmBool n d) = n - u := by
  have hs := booleanSensitivity_elemSymmBool_of_preceqTwo he hd2 hdn hd hh hD hn hu hq
  have hc := certificateComplexity_elemSymmBool_even_of_decomp he hd2 hdn hd hh hD hn hu
  rw [ite_eq_left hq] at hc
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hhd : h ≤ d := hd ▸ Nat.le_mul_of_pos_right h hD.pos
  have hs_eq : booleanSensitivity (elemSymmBool n d) = h * q := by
    rw [hs]
    exact max_eq_right (by omega)
  have hsb := booleanSensitivity_le_blockSensitivity (elemSymmBool n d)
  have hbc := blockSensitivity_le_certificateComplexity (elemSymmBool n d)
  refine ⟨by omega, by omega, hc, by omega⟩

/-- For even degree $d = h D$ ($2 \le d \le n$, $h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$),
if neither $D \preceq_2 q$ nor $D \preceq_2 (q - 1)$ holds, then
$\mathrm{bs}(\sigma_{n,d}) < C(\sigma_{n,d}) = n - h + 1$. -/
theorem blockSensitivity_lt_certificateComplexity_of_not_preceqTwo {n d c D h q u : ℕ}
    (he : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D)
    (hn : n = h * q + u) (hu : u < h) (hnot : ¬ (D ⪯₂ q ∨ D ⪯₂ (q - 1))) :
    blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d) ∧
      certificateComplexity (elemSymmBool n d) = n - h + 1 := by
  have hnotq : ¬ D ⪯₂ q := fun h ↦ hnot (Or.inl h)
  have hnotq1 : ¬ D ⪯₂ (q - 1) := fun h ↦ hnot (Or.inr h)
  obtain ⟨hh2, hD3, hDq_lt, _, hρ2, _⟩ :=
    not_preceqTwo_facts he hdn hd hh hD hn hu hnotq hnotq1
  have hc := certificateComplexity_elemSymmBool_even_of_decomp he hd2 hdn hd hh hD hn hu
  rw [ite_eq_right hnot] at hc
  have hs := booleanSensitivity_elemSymmBool_even_of_decomp he hd2 hdn hd hh hD hn hu
  have hhd_lt : h < d := by
    have hmul : h * 1 < h * D := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    simpa [hd] using hmul
  have hI_lt : n - d + 1 < n - h + 1 := by omega
  have hH_lt : h * min q (lastSupermask D q + 1) < n - h + 1 := by
    have h1 : min q (lastSupermask D q + 1) ≤ q - 1 := (min_le_right _ _).trans (by omega)
    have h2 : h * min q (lastSupermask D q + 1) ≤ h * (q - 1) := Nat.mul_le_mul_left h h1
    have h3 : h * (q - 1) + h = h * q := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have hhq : h ≤ h * q := Nat.le_mul_of_pos_right h (by omega)
      omega
    omega
  have hs_lt_C :
      booleanSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d) := by
    rw [hs, hc]
    exact max_lt hI_lt hH_lt
  have hbc := blockSensitivity_le_certificateComplexity (elemSymmBool n d)
  have hbs_lt : blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d) := by
    refine lt_of_le_of_ne hbc fun heq ↦ ?_
    have hcollapse := booleanSensitivity_eq_certificateComplexity_of_blockSensitivity_eq
      (isSymmetric_elemSymmBool n d) (not_const_elemSymmBool (by omega) hdn) heq
    omega
  exact ⟨hbs_lt, hc⟩

/-- **Block sensitivity vs. certificate complexity (parameterized dyadic form)**: for even degree
$d = h D$ ($2 \le d \le n$, $h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$),
$\mathrm{bs}(\sigma_{n,d}) = C(\sigma_{n,d})$ if and only if $D \preceq_2 q$ or
$D \preceq_2 (q - 1)$. -/
theorem blockSensitivity_eq_certificateComplexity_iff_of_decomp {n d c D h q u : ℕ}
    (he : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D)
    (hn : n = h * q + u) (hu : u < h) :
    blockSensitivity (elemSymmBool n d) = certificateComplexity (elemSymmBool n d) ↔
      D ⪯₂ q ∨ D ⪯₂ (q - 1) := by
  constructor
  · intro heq
    by_contra hnot
    have hlt := (blockSensitivity_lt_certificateComplexity_of_not_preceqTwo
      he hd2 hdn hd hh hD hn hu hnot).1
    omega
  · intro hq
    exact (all_three_eq_of_preceqTwo he hd2 hdn hd hh hD hn hu hq).2.1

/-- Strict inequality characterization (parameterized dyadic form): for even degree $d = h D$
($2 \le d \le n$, $h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$),
$\mathrm{bs}(\sigma_{n,d}) < C(\sigma_{n,d})$ if and only if neither $q$ nor $q - 1$ is a
supermask of $D$. -/
theorem blockSensitivity_lt_certificateComplexity_iff_of_decomp {n d c D h q u : ℕ}
    (he : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D)
    (hn : n = h * q + u) (hu : u < h) :
    blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d) ↔
      ¬ D ⪯₂ q ∧ ¬ D ⪯₂ (q - 1) := by
  have hbc := blockSensitivity_le_certificateComplexity (elemSymmBool n d)
  have heq := blockSensitivity_eq_certificateComplexity_iff_of_decomp he hd2 hdn hd hh hD hn hu
  rw [lt_iff_le_and_ne, ne_eq, heq]
  exact ⟨fun ⟨_, hne⟩ ↦ not_or.mp hne, fun hnot ↦ ⟨hbc, fun h ↦ h.elim hnot.1 hnot.2⟩⟩

/-- **Block sensitivity vs. certificate complexity (canonical dyadic form)**: for even degree $d$
with $2 \le d \le n$, $\mathrm{bs}(\sigma_{n,d}) = C(\sigma_{n,d})$ if and only if
$\mathrm{oddPart}(d) \preceq_2 \lfloor n / \mathrm{dyadicPow}(d) \rfloor$ or
$\mathrm{oddPart}(d) \preceq_2 (\lfloor n / \mathrm{dyadicPow}(d) \rfloor - 1)$. -/
theorem blockSensitivity_eq_certificateComplexity_iff {n d : ℕ} (he : Even d) (hd2 : 2 ≤ d)
    (hdn : d ≤ n) :
    blockSensitivity (elemSymmBool n d) = certificateComplexity (elemSymmBool n d) ↔
      oddPart d ⪯₂ n / dyadicPow d ∨ oddPart d ⪯₂ (n / dyadicPow d - 1) :=
  blockSensitivity_eq_certificateComplexity_iff_of_decomp he hd2 hdn
    (dyadicPow_mul_oddPart_eq d).symm rfl (odd_oddPart (by omega))
    (Nat.div_add_mod n (dyadicPow d)).symm (Nat.mod_lt n (dyadicPow_pos d))

/-- Canonical dyadic characterization of strict upper-end inequality
$\mathrm{bs}(\sigma_{n,d}) < C(\sigma_{n,d})$ for even $2 \le d \le n$. -/
theorem blockSensitivity_lt_certificateComplexity_iff {n d : ℕ} (he : Even d) (hd2 : 2 ≤ d)
    (hdn : d ≤ n) :
    blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d) ↔
      ¬ oddPart d ⪯₂ n / dyadicPow d ∧ ¬ oddPart d ⪯₂ (n / dyadicPow d - 1) :=
  blockSensitivity_lt_certificateComplexity_iff_of_decomp he hd2 hdn
    (dyadicPow_mul_oddPart_eq d).symm rfl (odd_oddPart (by omega))
    (Nat.div_add_mod n (dyadicPow d)).symm (Nat.mod_lt n (dyadicPow_pos d))

/-- **Power-of-two upper-end equality**: for every $k : \mathbb{N}$ with $2^k \le n$,
$\mathrm{bs}(\sigma_{n, 2^k}) = C(\sigma_{n, 2^k})$. -/
theorem blockSensitivity_eq_certificateComplexity_two_pow {n k : ℕ} (hk : 2 ^ k ≤ n) :
    blockSensitivity (elemSymmBool n (2 ^ k)) = certificateComplexity (elemSymmBool n (2 ^ k)) := by
  rcases k with _ | m
  · simp only [pow_zero]
    have h := blockSensitivity_eq_certificateComplexity_odd odd_one le_rfl (by simpa using hk)
    exact h.2.1.trans h.2.2.symm
  · have he : Even (2 ^ (m + 1)) := by
      rw [pow_succ']
      exact even_two_mul (2 ^ m)
    have hd2 : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 2
    have hpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
    have hq_pos : 1 ≤ n / 2 ^ (m + 1) := Nat.div_pos hk hpos
    have hpre : 1 ⪯₂ (n / 2 ^ (m + 1)) ∨ 1 ⪯₂ (n / 2 ^ (m + 1) - 1) := by
      rw [preceqTwo_one_left_iff, preceqTwo_one_left_iff]
      rcases Nat.even_or_odd (n / 2 ^ (m + 1)) with hqe | hqo
      · right
        obtain ⟨t, ht⟩ := hqe
        exact ⟨t - 1, by omega⟩
      · exact Or.inl hqo
    exact (blockSensitivity_eq_certificateComplexity_iff_of_decomp (n := n) (d := 2 ^ (m + 1))
      (c := m + 1) (D := 1) (h := 2 ^ (m + 1)) (q := n / 2 ^ (m + 1)) (u := n % 2 ^ (m + 1))
      he hd2 hk (mul_one _).symm rfl odd_one (Nat.div_add_mod n (2 ^ (m + 1))).symm
      (Nat.mod_lt n hpos)).mpr hpre

end BsVsCertificate

/-! ### Complete Classification of Patterns Among `s`, `bs`, and `C` -/

section ThreePatternClassification

/-- **Pattern (I) characterization (parameterized dyadic form)**: for even $d = h D$
($2 \le d \le n$, $h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$),
$s(\sigma_{n,d}) = \mathrm{bs}(\sigma_{n,d}) \land \mathrm{bs}(\sigma_{n,d}) = C(\sigma_{n,d})$
if and only if $D \preceq_2 q \lor D \preceq_2 (q - 1)$. -/
theorem three_pattern_I_iff_of_decomp {n d c D h q u : ℕ} (he : Even d) (hd2 : 2 ≤ d)
    (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u)
    (hu : u < h) :
    (booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ∧
        blockSensitivity (elemSymmBool n d) = certificateComplexity (elemSymmBool n d)) ↔
      D ⪯₂ q ∨ D ⪯₂ (q - 1) := by
  constructor
  · intro ⟨_, hbc⟩
    exact (blockSensitivity_eq_certificateComplexity_iff_of_decomp
      he hd2 hdn hd hh hD hn hu).mp hbc
  · intro hq
    have h := all_three_eq_of_preceqTwo he hd2 hdn hd hh hD hn hu hq
    exact ⟨h.1, h.2.1⟩

/-- **Pattern (II) characterization (parameterized dyadic form)**: for even $d = h D$
($2 \le d \le n$, $h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$),
$s(\sigma_{n,d}) = \mathrm{bs}(\sigma_{n,d}) < C(\sigma_{n,d})$ if and only if
$D \npreceq_2 q$, $D \npreceq_2 (q - 1)$, and $E \le S$, $P \le S$, $Q \le S$. -/
theorem three_pattern_II_iff_of_decomp {n d c D h q u : ℕ} (he : Even d) (hd2 : 2 ≤ d)
    (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u)
    (hu : u < h) :
    (booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ∧
        blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d)) ↔
      let S := max (n - d + 1) (h * min q (lastSupermask D q + 1))
      let E := finalRunCandidate n d
      let P := n - h + 1 - (h - 1) * D
      let Q := q + (h - 1) * lastSupermask D (q - 1)
      ¬ D ⪯₂ q ∧ ¬ D ⪯₂ (q - 1) ∧ E ≤ S ∧ P ≤ S ∧ Q ≤ S := by
  have hbs_lt := blockSensitivity_lt_certificateComplexity_iff_of_decomp he hd2 hdn hd hh hD hn hu
  have hs_eq := booleanSensitivity_eq_blockSensitivity_iff_of_decomp he hd2 hdn hd hh hD hn hu
  dsimp only at hs_eq ⊢
  constructor
  · rintro ⟨hs, hlt⟩
    obtain ⟨hnotq, hnotq1⟩ := hbs_lt.mp hlt
    obtain ⟨_, _, hDq_lt, _, _, _⟩ :=
      not_preceqTwo_facts he hdn hd hh hD hn hu hnotq hnotq1
    obtain ⟨hE, hPQ⟩ := hs_eq.mp hs
    exact ⟨hnotq, hnotq1, hE, (hPQ hDq_lt).1, (hPQ hDq_lt).2⟩
  · rintro ⟨hnotq, hnotq1, hE, hP, hQ⟩
    exact ⟨hs_eq.mpr ⟨hE, fun _ ↦ ⟨hP, hQ⟩⟩, hbs_lt.mpr ⟨hnotq, hnotq1⟩⟩

/-- Conditional-candidate variant of `BooleanFunction.ElemSymm.three_pattern_II_iff_of_decomp`
retaining the explicit guard $D < q \to P \le S \land Q \le S$. -/
theorem three_pattern_II_iff_of_decomp' {n d c D h q u : ℕ} (he : Even d) (hd2 : 2 ≤ d)
    (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u)
    (hu : u < h) :
    (booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ∧
        blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d)) ↔
      let S := max (n - d + 1) (h * min q (lastSupermask D q + 1))
      let E := finalRunCandidate n d
      let P := n - h + 1 - (h - 1) * D
      let Q := q + (h - 1) * lastSupermask D (q - 1)
      ¬ D ⪯₂ q ∧ ¬ D ⪯₂ (q - 1) ∧ E ≤ S ∧ (D < q → P ≤ S ∧ Q ≤ S) := by
  have hbs_lt := blockSensitivity_lt_certificateComplexity_iff_of_decomp he hd2 hdn hd hh hD hn hu
  have hs_eq := booleanSensitivity_eq_blockSensitivity_iff_of_decomp he hd2 hdn hd hh hD hn hu
  dsimp only at hs_eq ⊢
  rw [hs_eq, hbs_lt]
  tauto

/-- **Pattern (III) characterization (parameterized dyadic form)**: for even $d = h D$
($2 \le d \le n$, $h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$),
$s(\sigma_{n,d}) < \mathrm{bs}(\sigma_{n,d}) < C(\sigma_{n,d})$ if and only if
$D \npreceq_2 q$, $D \npreceq_2 (q - 1)$, and at least one of $E, P, Q$ exceeds $S$. -/
theorem three_pattern_III_iff_of_decomp {n d c D h q u : ℕ} (he : Even d) (hd2 : 2 ≤ d)
    (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u)
    (hu : u < h) :
    (booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d) ∧
        blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d)) ↔
      let S := max (n - d + 1) (h * min q (lastSupermask D q + 1))
      let E := finalRunCandidate n d
      let P := n - h + 1 - (h - 1) * D
      let Q := q + (h - 1) * lastSupermask D (q - 1)
      ¬ D ⪯₂ q ∧ ¬ D ⪯₂ (q - 1) ∧ (S < E ∨ S < P ∨ S < Q) := by
  have hbs_lt := blockSensitivity_lt_certificateComplexity_iff_of_decomp he hd2 hdn hd hh hD hn hu
  have hs_lt := booleanSensitivity_lt_blockSensitivity_iff_of_decomp he hd2 hdn hd hh hD hn hu
  dsimp only at hs_lt ⊢
  constructor
  · rintro ⟨hs, hbc⟩
    obtain ⟨hnotq, hnotq1⟩ := hbs_lt.mp hbc
    rcases hs_lt.mp hs with hE | ⟨_, hP | hQ⟩
    · exact ⟨hnotq, hnotq1, Or.inl hE⟩
    · exact ⟨hnotq, hnotq1, Or.inr (Or.inl hP)⟩
    · exact ⟨hnotq, hnotq1, Or.inr (Or.inr hQ)⟩
  · rintro ⟨hnotq, hnotq1, hdisj⟩
    obtain ⟨_, _, hDq_lt, _, _, _⟩ :=
      not_preceqTwo_facts he hdn hd hh hD hn hu hnotq hnotq1
    refine ⟨hs_lt.mpr ?_, hbs_lt.mpr ⟨hnotq, hnotq1⟩⟩
    rcases hdisj with hE | hP | hQ
    · exact Or.inl hE
    · exact Or.inr ⟨hDq_lt, Or.inl hP⟩
    · exact Or.inr ⟨hDq_lt, Or.inr hQ⟩

/-- **Pattern (I) characterization (canonical dyadic form)** for even $2 \le d \le n$. -/
theorem three_pattern_I_iff {n d : ℕ} (he : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n) :
    (booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ∧
        blockSensitivity (elemSymmBool n d) = certificateComplexity (elemSymmBool n d)) ↔
      oddPart d ⪯₂ n / dyadicPow d ∨ oddPart d ⪯₂ (n / dyadicPow d - 1) :=
  three_pattern_I_iff_of_decomp he hd2 hdn (dyadicPow_mul_oddPart_eq d).symm rfl
    (odd_oddPart (by omega)) (Nat.div_add_mod n (dyadicPow d)).symm
    (Nat.mod_lt n (dyadicPow_pos d))

/-- **Pattern (II) characterization (canonical dyadic form)** for even $2 \le d \le n$. -/
theorem three_pattern_II_iff {n d : ℕ} (he : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n) :
    (booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ∧
        blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d)) ↔
      let h := dyadicPow d
      let D := oddPart d
      let q := n / h
      let S := max (n - d + 1) (h * min q (lastSupermask D q + 1))
      let E := finalRunCandidate n d
      let P := n - h + 1 - (h - 1) * D
      let Q := q + (h - 1) * lastSupermask D (q - 1)
      ¬ D ⪯₂ q ∧ ¬ D ⪯₂ (q - 1) ∧ E ≤ S ∧ P ≤ S ∧ Q ≤ S :=
  three_pattern_II_iff_of_decomp he hd2 hdn (dyadicPow_mul_oddPart_eq d).symm rfl
    (odd_oddPart (by omega)) (Nat.div_add_mod n (dyadicPow d)).symm
    (Nat.mod_lt n (dyadicPow_pos d))

/-- **Pattern (III) characterization (canonical dyadic form)** for even $2 \le d \le n$. -/
theorem three_pattern_III_iff {n d : ℕ} (he : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n) :
    (booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d) ∧
        blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d)) ↔
      let h := dyadicPow d
      let D := oddPart d
      let q := n / h
      let S := max (n - d + 1) (h * min q (lastSupermask D q + 1))
      let E := finalRunCandidate n d
      let P := n - h + 1 - (h - 1) * D
      let Q := q + (h - 1) * lastSupermask D (q - 1)
      ¬ D ⪯₂ q ∧ ¬ D ⪯₂ (q - 1) ∧ (S < E ∨ S < P ∨ S < Q) :=
  three_pattern_III_iff_of_decomp he hd2 hdn (dyadicPow_mul_oddPart_eq d).symm rfl
    (odd_oddPart (by omega)) (Nat.div_add_mod n (dyadicPow d)).symm
    (Nat.mod_lt n (dyadicPow_pos d))

/-- For $1 \le d \le n$, the pattern
$s(\sigma_{n,d}) < \mathrm{bs}(\sigma_{n,d}) = C(\sigma_{n,d})$ is impossible. -/
theorem not_booleanSensitivity_lt_and_blockSensitivity_eq_certificateComplexity_elemSymmBool
    {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ¬ (booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d) ∧
        blockSensitivity (elemSymmBool n d) = certificateComplexity (elemSymmBool n d)) :=
  not_booleanSensitivity_lt_and_blockSensitivity_eq_certificateComplexity
    (isSymmetric_elemSymmBool n d) (not_const_elemSymmBool hd1 hdn)

/-- **Exhaustive and mutually exclusive three-pattern trichotomy for $\sigma_{n,d}$**: for every
$1 \le d \le n$, $(s, \mathrm{bs}, C)$ satisfies exactly one of $s = \mathrm{bs} = C$,
$s = \mathrm{bs} < C$, or $s < \mathrm{bs} < C$. -/
theorem three_pattern_classification_elemSymmBool {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ((booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ∧
          blockSensitivity (elemSymmBool n d) = certificateComplexity (elemSymmBool n d)) ∨
        (booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ∧
          blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d)) ∨
        (booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d) ∧
          blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d))) ∧
      ¬ ((booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ∧
            blockSensitivity (elemSymmBool n d) = certificateComplexity (elemSymmBool n d)) ∧
          (booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ∧
            blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d))) ∧
      ¬ ((booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ∧
            blockSensitivity (elemSymmBool n d) = certificateComplexity (elemSymmBool n d)) ∧
          (booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d) ∧
            blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d))) ∧
      ¬ ((booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ∧
            blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d)) ∧
          (booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d) ∧
            blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d))) :=
  ⟨three_patterns_of_isSymmetric (isSymmetric_elemSymmBool n d) (not_const_elemSymmBool hd1 hdn),
    three_patterns_mutually_exclusive (elemSymmBool n d)⟩

end ThreePatternClassification

/-! ### Infinite Strict-Separation Family $\sigma_{8m+2, 6}$ -/

section BsLtCFamily

private lemma lastSupermask_three_of_mod_le_two {a r : ℕ} (ha : 1 ≤ a) (hr : r ≤ 2) :
    lastSupermask 3 (4 * a + r) = 4 * a - 1 := by
  have hpre_sub : 3 ⪯₂ (4 * a - 1) := preceqTwo_three_iff_mod_four.mpr (by omega)
  have hlo : 4 * a - 1 ≤ lastSupermask 3 (4 * a + r) :=
    le_lastSupermask_of_preceqTwo (by omega) hpre_sub
  have hhi : lastSupermask 3 (4 * a + r) ≤ 4 * a + r := lastSupermask_le 3 (4 * a + r)
  have hpre_last : 3 ⪯₂ lastSupermask 3 (4 * a + r) := preceqTwo_lastSupermask (by omega)
  have hmod : lastSupermask 3 (4 * a + r) % 4 = 3 := preceqTwo_three_iff_mod_four.mp hpre_last
  omega

/-- **Infinite family with $\mathrm{bs} < C$**: for every $m \ge 1$,
$\mathrm{bs}(\sigma_{8m+2, 6}) = 8 m < 8 m + 1 = C(\sigma_{8m+2, 6})$. -/
theorem bs_lt_certificateComplexity_family {m : ℕ} (hm : 1 ≤ m) :
    blockSensitivity (elemSymmBool (8 * m + 2) 6) = 8 * m ∧
      certificateComplexity (elemSymmBool (8 * m + 2) 6) = 8 * m + 1 ∧
      blockSensitivity (elemSymmBool (8 * m + 2) 6) <
        certificateComplexity (elemSymmBool (8 * m + 2) 6) := by
  have hn6 : 6 ≤ 8 * m + 2 := by omega
  have hnotq : ¬ 3 ⪯₂ (4 * m + 1) := by rw [preceqTwo_three_iff_mod_four]; omega
  have hnotq1 : ¬ 3 ⪯₂ (4 * m + 1 - 1) := by rw [preceqTwo_three_iff_mod_four]; omega
  have hR_q : lastSupermask 3 (4 * m + 1) = 4 * m - 1 :=
    lastSupermask_three_of_mod_le_two hm (by decide)
  have hR_q1 : lastSupermask 3 (4 * m + 1 - 1) = 4 * m - 1 := by
    simpa [Nat.add_sub_cancel] using lastSupermask_three_of_mod_le_two hm (by decide : 0 ≤ 2)
  have hE : finalRunCandidate (8 * m + 2) 6 = 8 * m := by
    rw [finalRunCandidate_eq_left_of_not_preceqTwo (c := 1) (D := 3) (h := 2) (q := 4 * m + 1)
      (u := 0) hn6 rfl rfl (by decide) (by omega) (by decide) hnotq, hR_q]
    omega
  have hbs : blockSensitivity (elemSymmBool (8 * m + 2) 6) = 8 * m := by
    rw [blockSensitivity_elemSymmBool_of_decomp (c := 1) (D := 3) (h := 2) (q := 4 * m + 1)
      (u := 0) (by decide) hn6 rfl rfl (by decide) (by omega) (by decide),
      ite_eq_right (by omega)]
    dsimp only; rw [hE, hR_q1]; omega
  have hC : certificateComplexity (elemSymmBool (8 * m + 2) 6) = 8 * m + 1 := by
    rw [certificateComplexity_elemSymmBool_even_of_decomp (c := 1) (D := 3) (h := 2)
      (q := 4 * m + 1) (u := 0) (by decide) (by decide) hn6 rfl rfl (by decide) (by omega)
      (by decide), ite_eq_right (fun h ↦ h.elim hnotq hnotq1)]
    omega
  exact ⟨hbs, hC, by omega⟩

/-- Full Pattern (II) witness family: for every $m \ge 1$,
$s(\sigma_{8m+2, 6}) = \mathrm{bs}(\sigma_{8m+2, 6}) = 8 m < 8 m + 1 = C(\sigma_{8m+2, 6})$. -/
theorem bs_lt_certificateComplexity_family_full {m : ℕ} (hm : 1 ≤ m) :
    booleanSensitivity (elemSymmBool (8 * m + 2) 6) = 8 * m ∧
      blockSensitivity (elemSymmBool (8 * m + 2) 6) = 8 * m ∧
      certificateComplexity (elemSymmBool (8 * m + 2) 6) = 8 * m + 1 ∧
      booleanSensitivity (elemSymmBool (8 * m + 2) 6) =
        blockSensitivity (elemSymmBool (8 * m + 2) 6) ∧
      blockSensitivity (elemSymmBool (8 * m + 2) 6) <
        certificateComplexity (elemSymmBool (8 * m + 2) 6) := by
  have hs : booleanSensitivity (elemSymmBool (8 * m + 2) 6) = 8 * m := by
    simpa using booleanSensitivity_elemSymmBool_six (n := 8 * m + 2) (a := m) (r := 2)
      (by omega) rfl (by decide)
  obtain ⟨hbs, hC, hlt⟩ := bs_lt_certificateComplexity_family hm
  exact ⟨hs, hbs, hC, hs.trans hbs.symm, hlt⟩

end BsLtCFamily

/-! ### Complete Strict Hierarchy $s < \mathrm{bs} < C$ -/

section StrictHierarchy

private lemma strict_hierarchy_H_lt_P_iff {n d h D q u ρ : ℕ} (hdn : d ≤ n) (hd : d = h * D)
    (hD : Odd D) (hn : n = h * q + u) (hDq : D < q) (hh2 : 2 ≤ h) (hρ2 : ρ + 2 ≤ q) :
    h * (ρ + 1) < n - h + 1 - (h - 1) * D ↔
      (h - 1) * D < h * (q - ρ) + u - 2 * h + 1 := by
  have hh1 : 1 ≤ h := by omega
  have hhn : h ≤ n := le_trans (hd ▸ Nat.le_mul_of_pos_right h hD.pos) hdn
  have hρq : ρ ≤ q := by omega
  have h2h : 2 * h ≤ h * (q - ρ) + u := by
    have hmul : h * 2 ≤ h * (q - ρ) := Nat.mul_le_mul_left h (by omega)
    omega
  have hsub_P : (h - 1) * D ≤ n - h + 1 := by
    have hmul : h * (D + 1) ≤ h * q := Nat.mul_le_mul_left h hDq
    rw [Nat.mul_add, mul_one, ← hd] at hmul
    rw [Nat.sub_one_mul]
    have hD_le : D ≤ h * D := Nat.le_mul_of_pos_left D hh1
    omega
  have hdiff : ((n - h + 1 - (h - 1) * D : ℕ) : ℤ) - (h : ℤ) * ((ρ : ℤ) + 1) =
      ((h * (q - ρ) + u - 2 * h + 1 : ℕ) : ℤ) - ((h : ℤ) - 1) * (D : ℤ) := by
    zify [hsub_P, hhn, hh1, h2h, hρq]
    have hnz : (n : ℤ) = (h : ℤ) * (q : ℤ) + (u : ℤ) := by exact_mod_cast hn
    rw [hnz]
    ring
  zify [hh1]
  omega

private lemma strict_hierarchy_I_lt_Q_iff {n d h D q u ρ : ℕ} (hdn : d ≤ n) (hd : d = h * D)
    (hD : Odd D) (hn : n = h * q + u) (hu : u < h) (hh1 : 1 ≤ h) (hρq : ρ ≤ q) :
    n - d + 1 < q + (h - 1) * ρ ↔ (h - 1) * (q - ρ) < h * D - u - 1 := by
  have hu_le : u ≤ h * D := le_trans hu.le (Nat.le_mul_of_pos_right h hD.pos)
  have hu1_le : 1 ≤ h * D - u := by
    have h1 : h ≤ h * D := Nat.le_mul_of_pos_right h hD.pos
    omega
  have hdiff : ((q + (h - 1) * ρ : ℕ) : ℤ) - ((n - d + 1 : ℕ) : ℤ) =
      ((h * D - u - 1 : ℕ) : ℤ) - (((h - 1) * (q - ρ) : ℕ) : ℤ) := by
    zify [hdn, hh1, hρq, hu_le, hu1_le]
    have hdz : (d : ℤ) = (h : ℤ) * (D : ℤ) := by exact_mod_cast hd
    have hnz : (n : ℤ) = (h : ℤ) * (q : ℤ) + (u : ℤ) := by exact_mod_cast hn
    rw [hdz, hnz]
    ring
  zify
  omega

/-- **Complete strict hierarchy (parameterized dyadic form)**: for even $d = h D$ with
$2 \le d \le n$, $h = 2^c$, $D$ odd, and $n = h q + u$ ($u < h$),
$s(\sigma_{n,d}) < \mathrm{bs}(\sigma_{n,d}) < C(\sigma_{n,d})$ holds if and only if
$D \npreceq_2 q$, $D \npreceq_2 (q - 1)$, and with $\rho = R_D(q)$ and $g = q - \rho$, either
$h < D \land (h - 1) D < h g + u - 2 h + 1$ or
$h < g \land (h - 1) g < h D - u - 1$. -/
theorem strict_hierarchy_iff_of_decomp {n d c D h q u : ℕ} (he : Even d) (hd2 : 2 ≤ d)
    (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u)
    (hu : u < h) :
    (booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d) ∧
        blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d)) ↔
      ¬ D ⪯₂ q ∧ ¬ D ⪯₂ (q - 1) ∧
        let ρ := lastSupermask D q
        let g := q - ρ
        (h < D ∧ (h - 1) * D < h * g + u - 2 * h + 1) ∨
          (h < g ∧ (h - 1) * g < h * D - u - 1) := by
  rw [three_pattern_III_iff_of_decomp he hd2 hdn hd hh hD hn hu]
  dsimp only
  refine and_congr_right fun hnotq ↦ and_congr_right fun hnotq1 ↦ ?_
  obtain ⟨hh2, _, hDq_lt, hρ_eq, hρ2, _⟩ :=
    not_preceqTwo_facts he hdn hd hh hD hn hu hnotq hnotq1
  have hmin : min q (lastSupermask D q + 1) = lastSupermask D q + 1 := min_eq_right (by omega)
  have hE : finalRunCandidate n d = h * (lastSupermask D q + 1) :=
    finalRunCandidate_eq_left_of_not_preceqTwo hdn hd hh hD hn hu hnotq
  have hS_not_E : ¬ (max (n - d + 1) (h * min q (lastSupermask D q + 1)) <
      finalRunCandidate n d) := by
    rw [hmin, hE]
    exact not_lt_of_ge (le_max_right _ _)
  have hS_lt_P : max (n - d + 1) (h * min q (lastSupermask D q + 1)) <
      n - h + 1 - (h - 1) * D ↔
      h < D ∧ (h - 1) * D < h * (q - lastSupermask D q) + u - 2 * h + 1 := by
    rw [hmin, max_lt_iff, (first_one_run_sub_initial_eq hd hh hD hn hDq_lt).2,
      strict_hierarchy_H_lt_P_iff hdn hd hD hn hDq_lt hh2 hρ2]
  have hH_lt_Q : h * (lastSupermask D q + 1) < q + (h - 1) * lastSupermask D (q - 1) ↔
      h < q - lastSupermask D q := by
    have hlt := (last_one_run_sub_last_transition_eq hh hD hDq_lt.le hnotq).2
    have hτ : lastTransition D q = lastSupermask D q + 1 := by
      rw [lastTransition_eq_min hD hDq_lt.le, hmin]
    rw [hτ, hρ_eq] at hlt
    rwa [hρ_eq]
  have hI_lt_Q : n - d + 1 < q + (h - 1) * lastSupermask D (q - 1) ↔
      (h - 1) * (q - lastSupermask D q) < h * D - u - 1 := by
    rw [← hρ_eq]
    exact strict_hierarchy_I_lt_Q_iff hdn hd hD hn hu (by omega) (by omega)
  have hS_lt_Q : max (n - d + 1) (h * min q (lastSupermask D q + 1)) <
      q + (h - 1) * lastSupermask D (q - 1) ↔
      h < q - lastSupermask D q ∧ (h - 1) * (q - lastSupermask D q) < h * D - u - 1 := by
    rw [hmin, max_lt_iff, hI_lt_Q, hH_lt_Q, and_comm]
  constructor
  · rintro (hE_lt | hP_lt | hQ_lt)
    · exact absurd hE_lt hS_not_E
    · exact Or.inl (hS_lt_P.mp hP_lt)
    · exact Or.inr (hS_lt_Q.mp hQ_lt)
  · rintro (hP | hQ)
    · exact Or.inr (Or.inl (hS_lt_P.mpr hP))
    · exact Or.inr (Or.inr (hS_lt_Q.mpr hQ))

/-- **Complete strict hierarchy (canonical dyadic form for arbitrary $1 \le d \le n$)**:
$s(\sigma_{n,d}) < \mathrm{bs}(\sigma_{n,d}) < C(\sigma_{n,d})$ if and only if $d$ is even and its
canonical dyadic decomposition satisfies the terminal non-supermask conditions and at least one
of the two arithmetic gap inequalities. -/
theorem strict_hierarchy_iff {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d) ∧
        blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d)) ↔
      Even d ∧
        let h := dyadicPow d
        let D := oddPart d
        let q := n / h
        let u := n % h
        let ρ := lastSupermask D q
        let g := q - ρ
        ¬ D ⪯₂ q ∧ ¬ D ⪯₂ (q - 1) ∧
          ((h < D ∧ (h - 1) * D < h * g + u - 2 * h + 1) ∨
            (h < g ∧ (h - 1) * g < h * D - u - 1)) := by
  rcases Nat.even_or_odd d with he | hodd
  · have hd2 : 2 ≤ d := by obtain ⟨k, hk⟩ := he; omega
    have hiff := strict_hierarchy_iff_of_decomp he hd2 hdn (dyadicPow_mul_oddPart_eq d).symm rfl
      (odd_oddPart (by omega)) (Nat.div_add_mod n (dyadicPow d)).symm
      (Nat.mod_lt n (dyadicPow_pos d))
    simpa [he] using hiff
  · have hodd_eq := blockSensitivity_eq_certificateComplexity_odd hodd hd1 hdn
    have hnot_even : ¬ Even d := Nat.not_even_iff_odd.mpr hodd
    exact ⟨fun h ↦ by omega, fun h ↦ (hnot_even h.1).elim⟩

/-- **Complete strict hierarchy (existential dyadic decomposition form)**: for $1 \le d \le n$,
$s(\sigma_{n,d}) < \mathrm{bs}(\sigma_{n,d}) < C(\sigma_{n,d})$ holds if and only if $d$ is even
and admits $d = h D$ ($h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$) satisfying the terminal
non-supermask and arithmetic gap conditions. -/
theorem strict_hierarchy_iff_exists_decomp {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d) ∧
        blockSensitivity (elemSymmBool n d) < certificateComplexity (elemSymmBool n d)) ↔
      Even d ∧
        ∃ c D h q u : ℕ, d = h * D ∧ h = 2 ^ c ∧ Odd D ∧ n = h * q + u ∧ u < h ∧
          ¬ D ⪯₂ q ∧ ¬ D ⪯₂ (q - 1) ∧
          let ρ := lastSupermask D q
          let g := q - ρ
          (h < D ∧ (h - 1) * D < h * g + u - 2 * h + 1) ∨
            (h < g ∧ (h - 1) * g < h * D - u - 1) := by
  constructor
  · intro h
    obtain ⟨he, hcond⟩ := (strict_hierarchy_iff hd1 hdn).mp h
    exact ⟨he, d.factorization 2, oddPart d, dyadicPow d, n / dyadicPow d, n % dyadicPow d,
      (dyadicPow_mul_oddPart_eq d).symm, dyadicPow_def d, odd_oddPart (by omega),
      (Nat.div_add_mod n (dyadicPow d)).symm, Nat.mod_lt n (dyadicPow_pos d), hcond⟩
  · rintro ⟨he, c, D, h, q, u, hd, hh, hD, hn, hu, hcond⟩
    have hd2 : 2 ≤ d := by obtain ⟨k, hk⟩ := he; omega
    exact (strict_hierarchy_iff_of_decomp he hd2 hdn hd hh hD hn hu).mpr hcond

end StrictHierarchy

/-! ### Infinite Full-Separation Family $\sigma_{8m+4, 6}$ -/

section FullSeparationFamily

/-- **Infinite full-separation family**: for every $m \ge 1$,
$s(\sigma_{8m+4, 6}) = 8 m < 8 m + 1 = \mathrm{bs}(\sigma_{8m+4, 6}) < 8 m + 3 =
C(\sigma_{8m+4, 6})$. -/
theorem full_separation_family {m : ℕ} (hm : 1 ≤ m) :
    booleanSensitivity (elemSymmBool (8 * m + 4) 6) = 8 * m ∧
      blockSensitivity (elemSymmBool (8 * m + 4) 6) = 8 * m + 1 ∧
      certificateComplexity (elemSymmBool (8 * m + 4) 6) = 8 * m + 3 ∧
      booleanSensitivity (elemSymmBool (8 * m + 4) 6) <
        blockSensitivity (elemSymmBool (8 * m + 4) 6) ∧
      blockSensitivity (elemSymmBool (8 * m + 4) 6) <
        certificateComplexity (elemSymmBool (8 * m + 4) 6) := by
  have hn6 : 6 ≤ 8 * m + 4 := by omega
  have hnotq : ¬ 3 ⪯₂ (4 * m + 2) := by rw [preceqTwo_three_iff_mod_four]; omega
  have hnotq1 : ¬ 3 ⪯₂ (4 * m + 2 - 1) := by rw [preceqTwo_three_iff_mod_four]; omega
  have hR_q : lastSupermask 3 (4 * m + 2) = 4 * m - 1 :=
    lastSupermask_three_of_mod_le_two hm (by decide)
  have hR_q1 : lastSupermask 3 (4 * m + 2 - 1) = 4 * m - 1 := by
    simpa [Nat.add_sub_cancel] using lastSupermask_three_of_mod_le_two hm (by decide : 1 ≤ 2)
  have hs : booleanSensitivity (elemSymmBool (8 * m + 4) 6) = 8 * m := by
    simpa using booleanSensitivity_elemSymmBool_six (n := 8 * m + 4) (a := m) (r := 4)
      (by omega) rfl (by decide)
  have hE : finalRunCandidate (8 * m + 4) 6 = 8 * m := by
    rw [finalRunCandidate_eq_left_of_not_preceqTwo (c := 1) (D := 3) (h := 2) (q := 4 * m + 2)
      (u := 0) hn6 rfl rfl (by decide) (by omega) (by decide) hnotq, hR_q]
    omega
  have hbs : blockSensitivity (elemSymmBool (8 * m + 4) 6) = 8 * m + 1 := by
    rw [blockSensitivity_elemSymmBool_of_decomp (c := 1) (D := 3) (h := 2) (q := 4 * m + 2)
      (u := 0) (by decide) hn6 rfl rfl (by decide) (by omega) (by decide),
      ite_eq_right (by omega)]
    dsimp only; rw [hE, hR_q1]; omega
  have hC : certificateComplexity (elemSymmBool (8 * m + 4) 6) = 8 * m + 3 := by
    rw [certificateComplexity_elemSymmBool_even_of_decomp (c := 1) (D := 3) (h := 2)
      (q := 4 * m + 2) (u := 0) (by decide) (by decide) hn6 rfl rfl (by decide) (by omega)
      (by decide), ite_eq_right (fun h ↦ h.elim hnotq hnotq1)]
    omega
  exact ⟨hs, hbs, hC, by omega, by omega⟩

end FullSeparationFamily

/-! ### Relation with Earlier Formulas and Binary Role Separation -/

section RelationWithEarlierFormulas

/-- **Power-of-two alternating block structure**: for $d = 2^k$, we have $\mathrm{dyadicPow}(2^k) =
2^k$, $\mathrm{oddPart}(2^k) = 1$, and `elemSymmSeq (2 ^ k)` alternates strictly between
$0$-blocks (even $t$) and $1$-blocks (odd $t$). -/
theorem two_pow_alternating_blocks {k t v : ℕ} (hv : v < 2 ^ k) :
    dyadicPow (2 ^ k) = 2 ^ k ∧
      oddPart (2 ^ k) = 1 ∧
      elemSymmSeq (2 ^ k) (2 ^ k * t + v) = decide (Odd t) := by
  refine ⟨dyadicPow_two_pow k, oddPart_two_pow k, ?_⟩
  rw [elemSymmSeq_mul_add_of_eq (c := k) (D := 1) (h := 2 ^ k) (mul_one _).symm rfl hv,
    chiMask_def]
  exact decide_eq_decide.mpr preceqTwo_one_left_iff

/-- **Power-of-two full collapse**: for every $k : \mathbb{N}$ with $2^k \le n$,
$s(\sigma_{n, 2^k}) = \mathrm{bs}(\sigma_{n, 2^k}) = C(\sigma_{n, 2^k}) =
2^k \lfloor n / 2^k \rfloor$. -/
theorem two_pow_all_three_eq {n k : ℕ} (hk : 2 ^ k ≤ n) :
    booleanSensitivity (elemSymmBool n (2 ^ k)) = 2 ^ k * (n / 2 ^ k) ∧
      blockSensitivity (elemSymmBool n (2 ^ k)) = 2 ^ k * (n / 2 ^ k) ∧
      certificateComplexity (elemSymmBool n (2 ^ k)) = 2 ^ k * (n / 2 ^ k) := by
  have hs := booleanSensitivity_elemSymmBool_two_pow hk
  rcases k with _ | m
  · simp only [pow_zero, Nat.div_one, one_mul]
    exact blockSensitivity_eq_certificateComplexity_odd odd_one le_rfl (by simpa using hk)
  · have he : Even (2 ^ (m + 1)) := by
      rw [pow_succ']
      exact even_two_mul (2 ^ m)
    have hd2 : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 2
    have hpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
    have hq_pos : 1 ≤ n / 2 ^ (m + 1) := Nat.div_pos hk hpos
    have hpre : 1 ⪯₂ (n / 2 ^ (m + 1)) ∨ 1 ⪯₂ (n / 2 ^ (m + 1) - 1) := by
      rw [preceqTwo_one_left_iff, preceqTwo_one_left_iff]
      rcases Nat.even_or_odd (n / 2 ^ (m + 1)) with hqe | hqo
      · right
        obtain ⟨t, ht⟩ := hqe
        exact ⟨t - 1, by omega⟩
      · exact Or.inl hqo
    have hall := all_three_eq_of_preceqTwo (n := n) (d := 2 ^ (m + 1)) (c := m + 1) (D := 1)
      (h := 2 ^ (m + 1)) (q := n / 2 ^ (m + 1)) (u := n % 2 ^ (m + 1))
      he hd2 hk (mul_one _).symm rfl odd_one (Nat.div_add_mod n (2 ^ (m + 1))).symm
      (Nat.mod_lt n hpos) hpre
    exact ⟨hs, hall.1.symm.trans hs, hall.2.2.1⟩

/-- Periodic modulo-$8$ value sequence for degree $6$:
`elemSymmSeq 6 w = decide (w % 8 = 6 ∨ w % 8 = 7)`. -/
theorem elemSymmSeq_six_mod_eight (w : ℕ) :
    elemSymmSeq 6 w = decide (w % 8 = 6 ∨ w % 8 = 7) := by
  have hsplit : w = 2 * (w / 2) + w % 2 := (Nat.div_add_mod w 2).symm
  conv_lhs => rw [hsplit, elemSymmSeq_mul_add_of_eq (c := 1) (D := 3) (h := 2) rfl rfl
    (Nat.mod_lt w (by decide)), chiMask_def]
  exact decide_eq_decide.mpr (by rw [preceqTwo_three_iff_mod_four]; omega)

private lemma preceqTwo_five_iff_mod_eight {t : ℕ} :
    5 ⪯₂ t ↔ t % 8 = 5 ∨ t % 8 = 7 := by
  rw [preceqTwo_five_iff_mod_sixteen]
  omega

/-- Periodic modulo-$16$ value sequence for degree $10$:
`elemSymmSeq 10 w = decide (w % 16 = 10 ∨ w % 16 = 11 ∨ w % 16 = 14 ∨ w % 16 = 15)`. -/
theorem elemSymmSeq_ten_mod_sixteen (w : ℕ) :
    elemSymmSeq 10 w =
      decide (w % 16 = 10 ∨ w % 16 = 11 ∨ w % 16 = 14 ∨ w % 16 = 15) := by
  have hsplit : w = 2 * (w / 2) + w % 2 := (Nat.div_add_mod w 2).symm
  conv_lhs => rw [hsplit, elemSymmSeq_mul_add_of_eq (c := 1) (D := 5) (h := 2) rfl rfl
    (Nat.mod_lt w (by decide)), chiMask_def]
  exact decide_eq_decide.mpr (by rw [preceqTwo_five_iff_mod_eight]; omega)

/-- Periodic modulo-$16$ value sequence for degree $12$:
`elemSymmSeq 12 w = decide (12 ≤ w % 16)`. -/
theorem elemSymmSeq_twelve_mod_sixteen (w : ℕ) :
    elemSymmSeq 12 w = decide (12 ≤ w % 16) := by
  have hsplit : w = 4 * (w / 4) + w % 4 := (Nat.div_add_mod w 4).symm
  conv_lhs => rw [hsplit, elemSymmSeq_mul_add_of_eq (c := 2) (D := 3) (h := 4) rfl rfl
    (Nat.mod_lt w (by decide)), chiMask_def]
  exact decide_eq_decide.mpr (by rw [preceqTwo_three_iff_mod_four]; omega)

/-- **Recovery of the modulo-$16$ degree-$10$ sensitivity formula**: for $n = 16 a + r \ge 10$
with $r \le 15$, $s(\sigma_{n, 10})$ equals $16 a$ for $0 \le r \le 9$, $n$ for even
$10 \le r \le 14$, and $n - 1$ for odd $11 \le r \le 15$. -/
theorem booleanSensitivity_elemSymmBool_ten_mod_sixteen {n a r : ℕ} (hn10 : 10 ≤ n)
    (hn : n = 16 * a + r) (hr : r ≤ 15) :
    booleanSensitivity (elemSymmBool n 10) =
      if r ≤ 9 then 16 * a else if Even r then n else n - 1 := by
  rw [booleanSensitivity_elemSymmBool_ten hn10]
  have hdiv : n / 2 = 8 * a + r / 2 := by omega
  rw [hdiv]
  by_cases hr9 : r ≤ 9
  · rw [ite_eq_left hr9]
    have ha : 1 ≤ a := by omega
    have hpre_sub : 5 ⪯₂ (8 * a - 1) := preceqTwo_five_iff_mod_eight.mpr (by omega)
    have hlo : 8 * a - 1 ≤ lastSupermask 5 (8 * a + r / 2) :=
      le_lastSupermask_of_preceqTwo (by omega) hpre_sub
    have hhi : lastSupermask 5 (8 * a + r / 2) ≤ 8 * a + r / 2 := lastSupermask_le 5 _
    have hpre_last : 5 ⪯₂ lastSupermask 5 (8 * a + r / 2) := preceqTwo_lastSupermask (by omega)
    have hmod := preceqTwo_five_iff_mod_eight.mp hpre_last
    have hR : lastSupermask 5 (8 * a + r / 2) = 8 * a - 1 := by omega
    have hmin : min (8 * a + r / 2) (lastSupermask 5 (8 * a + r / 2) + 1) = 8 * a := by omega
    rw [lastTransition_eq_min (by decide) (by omega), hmin]
    omega
  · rw [ite_eq_right hr9]
    have h5_le : 5 ≤ 8 * a + r / 2 := by omega
    have hpre : 5 ⪯₂ (8 * a + r / 2) ∨ 5 ⪯₂ (8 * a + r / 2 - 1) := by
      rw [preceqTwo_five_iff_mod_eight, preceqTwo_five_iff_mod_eight]
      omega
    rw [lastTransition_eq_self (by decide) h5_le hpre]
    have hle : n - 9 ≤ 2 * (8 * a + r / 2) := by omega
    rw [max_eq_right hle]
    rcases Nat.even_or_odd r with hre | hro
    · rw [ite_eq_left hre]
      obtain ⟨k, rfl⟩ := hre
      omega
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hro)]
      obtain ⟨k, rfl⟩ := hro
      omega

/-- **Recovery of the modulo-$16$ degree-$12$ sensitivity formula**: for $n = 16 a + r \ge 12$
with $r \le 15$, $s(\sigma_{n, 12})$ equals $16 a$ for $0 \le r \le 11$ and $16 a + 12$ for
$12 \le r \le 15$. -/
theorem booleanSensitivity_elemSymmBool_twelve_mod_sixteen {n a r : ℕ} (hn12 : 12 ≤ n)
    (hn : n = 16 * a + r) (hr : r ≤ 15) :
    booleanSensitivity (elemSymmBool n 12) =
      if r ≤ 11 then 16 * a else 16 * a + 12 := by
  rw [booleanSensitivity_elemSymmBool_twelve hn12]
  have hdiv : n / 4 = 4 * a + r / 4 := by omega
  rw [hdiv]
  by_cases hr11 : r ≤ 11
  · rw [ite_eq_left hr11]
    have ha : 1 ≤ a := by omega
    have hR := lastSupermask_three_of_mod_le_two ha (by omega : r / 4 ≤ 2)
    rw [lastTransition_eq_min (by decide) (by omega), hR]
    have hmin : min (4 * a + r / 4) (4 * a - 1 + 1) = 4 * a := by omega
    rw [hmin]
    omega
  · rw [ite_eq_right hr11]
    have hpre : 3 ⪯₂ (4 * a + r / 4) := preceqTwo_three_iff_mod_four.mpr (by omega)
    rw [lastTransition_eq_self (by decide) (by omega) (Or.inl hpre)]
    have hle : n - 11 ≤ 4 * (4 * a + r / 4) := by omega
    rw [max_eq_right hle]
    omega

/-- **Binary decomposition role separation**: for every degree $d \ge 1$, the canonical dyadic
decomposition $d = h D$ with $h = \mathrm{dyadicPow}(d) = 2^{\nu_2(d)}$ and
$D = \mathrm{oddPart}(d)$ odd separates the block length $h$ (at least $2$ for even $d$, equal
to $1$ for odd $d$) from the $1$-block positions ($D \preceq_2 t$). -/
theorem dyadic_decomposition_role_separation {d : ℕ} (hd1 : 1 ≤ d) :
    let h := dyadicPow d
    let D := oddPart d
    d = h * D ∧ h = 2 ^ d.factorization 2 ∧ Odd D ∧
      (Even d → 2 ≤ h) ∧ (Odd d → h = 1) ∧
      (∀ w : ℕ, elemSymmSeq d w = decide (D ⪯₂ w / h)) ∧
      (∀ t v : ℕ, v < h → elemSymmSeq d (h * t + v) = decide (D ⪯₂ t)) := by
  have hd0 : d ≠ 0 := by omega
  refine ⟨(dyadicPow_mul_oddPart_eq d).symm, dyadicPow_def d, odd_oddPart hd0,
    fun he ↦ two_le_dyadicPow_of_even hd0 he, fun ho ↦ dyadicPow_eq_one_of_odd ho,
    fun w ↦ ?_, fun t v hv ↦ ?_⟩
  · rw [elemSymmSeq_eq_chiMask_div, chiMask_def]
  · rw [elemSymmSeq_mul_add hv, chiMask_def]

end RelationWithEarlierFormulas

/-! ### Three-Pattern Realization and Earlier-Formula Witnesses -/

section Witnesses

/-- **Three-pattern realization witnesses**: concrete elementary symmetric Boolean functions
realizing Pattern (I) ($\sigma_{6,3}$ and $\sigma_{14,6}$), Pattern (II) ($\sigma_{10,6}$), and
Pattern (III) ($\sigma_{12,6}$). -/
theorem three_pattern_realization_witness :
    (booleanSensitivity (elemSymmBool 6 3) = 6 ∧
        blockSensitivity (elemSymmBool 6 3) = 6 ∧
        certificateComplexity (elemSymmBool 6 3) = 6) ∧
      (booleanSensitivity (elemSymmBool 14 6) = 14 ∧
        blockSensitivity (elemSymmBool 14 6) = 14 ∧
        certificateComplexity (elemSymmBool 14 6) = 14) ∧
      (booleanSensitivity (elemSymmBool 10 6) = 8 ∧
        blockSensitivity (elemSymmBool 10 6) = 8 ∧
        certificateComplexity (elemSymmBool 10 6) = 9) ∧
      (booleanSensitivity (elemSymmBool 12 6) = 8 ∧
        blockSensitivity (elemSymmBool 12 6) = 9 ∧
        certificateComplexity (elemSymmBool 12 6) = 11) := by
  have h1 := blockSensitivity_eq_certificateComplexity_odd (n := 6) (d := 3)
    (by decide) (by decide) (by decide)
  have h2 := all_three_eq_of_preceqTwo (n := 14) (d := 6) (c := 1) (D := 3) (h := 2) (q := 7)
    (u := 0) (by decide) (by decide) (by decide) rfl rfl (by decide) rfl (by decide)
    (Or.inl (by decide))
  have h2C : certificateComplexity (elemSymmBool 14 6) = 14 := h2.2.2.1
  have h2bs : blockSensitivity (elemSymmBool 14 6) = 14 := h2.2.1.trans h2C
  have h2s : booleanSensitivity (elemSymmBool 14 6) = 14 := h2.1.trans h2bs
  have h3 := bs_lt_certificateComplexity_family_full (m := 1) (by decide)
  have h4 := full_separation_family (m := 1) (by decide)
  exact ⟨h1, ⟨h2s, h2bs, h2C⟩, ⟨h3.1, h3.2.1, h3.2.2.1⟩, ⟨h4.1, h4.2.1, h4.2.2.1⟩⟩

/-- Concrete check witnesses for Section 7 formulas: power-of-two collapse on $\sigma_{12,4}$,
modulo-$16$ evaluations for $d = 10$ ($\sigma_{22, 10}$, $\sigma_{29, 10}$) and $d = 12$
($\sigma_{20, 12}$, $\sigma_{29, 12}$), and strict-hierarchy verification on $\sigma_{12, 6}$. -/
theorem earlier_formulas_witness :
    (booleanSensitivity (elemSymmBool 12 4) = 12 ∧ blockSensitivity (elemSymmBool 12 4) = 12 ∧
        certificateComplexity (elemSymmBool 12 4) = 12) ∧
      booleanSensitivity (elemSymmBool 22 10) = 16 ∧
      booleanSensitivity (elemSymmBool 29 10) = 28 ∧
      booleanSensitivity (elemSymmBool 20 12) = 16 ∧
      booleanSensitivity (elemSymmBool 29 12) = 28 ∧
      (booleanSensitivity (elemSymmBool 12 6) < blockSensitivity (elemSymmBool 12 6) ∧
        blockSensitivity (elemSymmBool 12 6) < certificateComplexity (elemSymmBool 12 6)) := by
  have h2pow := two_pow_all_three_eq (n := 12) (k := 2) (by decide)
  have h10a := booleanSensitivity_elemSymmBool_ten_mod_sixteen (n := 22) (a := 1) (r := 6)
    (by decide) rfl (by decide)
  have h10b := booleanSensitivity_elemSymmBool_ten_mod_sixteen (n := 29) (a := 1) (r := 13)
    (by decide) rfl (by decide)
  have h10b' : booleanSensitivity (elemSymmBool 29 10) = 28 := by
    simpa [show ¬ (13 ≤ 9) by decide, show ¬ Even 13 by decide] using h10b
  have h12a := booleanSensitivity_elemSymmBool_twelve_mod_sixteen (n := 20) (a := 1) (r := 4)
    (by decide) rfl (by decide)
  have h12b := booleanSensitivity_elemSymmBool_twelve_mod_sixteen (n := 29) (a := 1) (r := 13)
    (by decide) rfl (by decide)
  have hhier := (strict_hierarchy_iff_of_decomp (n := 12) (d := 6) (c := 1) (D := 3) (h := 2)
    (q := 6) (u := 0) (by decide) (by decide) (by decide) rfl rfl (by decide) rfl
    (by decide)).mpr (by decide)
  exact ⟨by simpa using h2pow, by simpa using h10a, h10b', by simpa using h12a,
    by simpa using h12b, hhier⟩

end Witnesses

end BooleanFunction.ElemSymm
