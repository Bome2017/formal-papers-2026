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

public import Papers.arxiv_2609_23781.Prelims

/-!
# Sensitivity and Average Sensitivity of Elementary Symmetric Boolean Functions (`arXiv:2609.23781`)

This module formalizes Section 4 (`Sensitivity for arbitrary degree`, including Subsection 4.1
`Examples`) and Section 5 (`Average sensitivity for arbitrary degree`) of Yuan Li and Jing Zhang,
*Sensitivity and Block Sensitivity of Elementary Symmetric Boolean Functions of Arbitrary Degree*
(`arXiv:2609.23781`, `Sensitivity-Li-Zhang-Sept20_2026.tex`).

Using the binary block structure and local sensitivity characterizations from `Prelims`, we prove:
- for odd degree $1 \le d \le n$, $s(\sigma_{n,d}) = n$ attained at Hamming weight $d$;
- for even degree $2 \le d \le n$ with dyadic decomposition $d = h D$ ($h = 2^c$, $D$ odd) and
  $n = h q + u$ ($0 \le u < h$),
  $s(\sigma_{n,d}) = \max(n - d + 1,\; h \min(q, R_D(q) + 1)) = \max(n - d + 1,\; h \tau_D(q))$,
  where $R_D(q)$ is the last supermask of $D$ at most $q$ and $\tau_D(q)$ is the last transition
  in $\mathcal{T}_D(q)$;
- the boundary-transition and power-of-two corollaries, together with the explicit degree-$6$,
  degree-$10$, and degree-$12$ examples;
- the exact binomial edge-sum formulas for average sensitivity $\overline{s}(\sigma_{n,d})$ for
  every $1 \le d \le n$.

## Main declarations

- `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_odd`: odd-degree sensitivity
  $s(\sigma_{n,d}) = n$ for odd $1 \le d \le n$.
- `BooleanFunction.ElemSymm.lastSupermask`, `BooleanFunction.ElemSymm.lastSupermask_def`,
  `BooleanFunction.ElemSymm.lastSupermask_le`, `BooleanFunction.ElemSymm.preceqTwo_lastSupermask`,
  `BooleanFunction.ElemSymm.le_lastSupermask_of_preceqTwo`,
  `BooleanFunction.ElemSymm.le_lastSupermask_self`,
  `BooleanFunction.ElemSymm.lastSupermask_eq_self`,
  `BooleanFunction.ElemSymm.lastSupermask_eq_lastSupermask_pred`,
  `BooleanFunction.ElemSymm.lastSupermask_lt_of_not_preceqTwo`: last supermask $R_D(q)$ and its
  extremal API.
- `BooleanFunction.ElemSymm.lastTransition`, `BooleanFunction.ElemSymm.lastTransition_def`,
  `BooleanFunction.ElemSymm.mem_transitionSet_lastTransition`,
  `BooleanFunction.ElemSymm.le_lastTransition`, `BooleanFunction.ElemSymm.le_lastTransition_self`,
  `BooleanFunction.ElemSymm.lastTransition_le`, `BooleanFunction.ElemSymm.lastTransition_eq_self`,
  `BooleanFunction.ElemSymm.lastTransition_eq_min`: last transition $\tau_D(q)$ and its API.
- `BooleanFunction.ElemSymm.div_dyadicPow_ge_oddPart`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_even`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_even_transition`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_even_of_decomp`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_even_transition_of_decomp`: exact
  sensitivity formulas for arbitrary even degree in canonical dyadic and decomposed forms.
- `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_of_preceqTwo`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_of_preceqTwo'`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_two_pow`: end-transition and
  power-of-two sensitivity corollaries.
- `BooleanFunction.ElemSymm.preceqTwo_three_iff_mod_four`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_six`,
  `BooleanFunction.ElemSymm.preceqTwo_five_iff_mod_sixteen`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_ten`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_twelve`: degree-$6$, degree-$10$, and
  degree-$12$ examples.
- `BooleanFunction.ElemSymm.averageSensitivity_elemSymmBool`,
  `BooleanFunction.ElemSymm.averageSensitivity_elemSymmBool_dual`,
  `BooleanFunction.ElemSymm.averageSensitivity_elemSymmBool_of_decomp`,
  `BooleanFunction.ElemSymm.averageSensitivity_elemSymmBool_of_decomp_dual`: exact average
  sensitivity formulas for arbitrary degree $1 \le d \le n$.
- `BooleanFunction.ElemSymm.sensitivity_odd_six_witness`,
  `BooleanFunction.ElemSymm.lastSupermask_lastTransition_witness`,
  `BooleanFunction.ElemSymm.sensitivity_examples_witness`,
  `BooleanFunction.ElemSymm.averageSensitivity_witness`: concrete non-vacuity and sanity-check
  witnesses.

## Source correspondence

- Section 4, Theorem `\label{thm:odd}`:
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_odd`.
- Section 4, Definition `\label{def:R}`:
  `BooleanFunction.ElemSymm.lastSupermask`, `BooleanFunction.ElemSymm.lastSupermask_def`,
  `BooleanFunction.ElemSymm.lastSupermask_le`, `BooleanFunction.ElemSymm.preceqTwo_lastSupermask`,
  `BooleanFunction.ElemSymm.le_lastSupermask_of_preceqTwo`,
  `BooleanFunction.ElemSymm.le_lastSupermask_self`,
  `BooleanFunction.ElemSymm.lastSupermask_eq_self`,
  `BooleanFunction.ElemSymm.lastSupermask_eq_lastSupermask_pred`,
  `BooleanFunction.ElemSymm.lastSupermask_lt_of_not_preceqTwo`.
- Section 4, Theorem `\label{thm:main-s}`, Equations `\label{eq:main-s}` and
  `\label{eq:main-s-transition}`:
  `BooleanFunction.ElemSymm.lastTransition`, `BooleanFunction.ElemSymm.lastTransition_def`,
  `BooleanFunction.ElemSymm.mem_transitionSet_lastTransition`,
  `BooleanFunction.ElemSymm.le_lastTransition`, `BooleanFunction.ElemSymm.le_lastTransition_self`,
  `BooleanFunction.ElemSymm.lastTransition_le`, `BooleanFunction.ElemSymm.lastTransition_eq_self`,
  `BooleanFunction.ElemSymm.lastTransition_eq_min`,
  `BooleanFunction.ElemSymm.div_dyadicPow_ge_oddPart`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_even`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_even_transition`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_even_of_decomp`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_even_transition_of_decomp`.
- Section 4, Corollary `\label{cor:end-transition}`:
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_of_preceqTwo`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_of_preceqTwo'`.
- Section 4, Corollary `\label{cor:power2}`:
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_two_pow`.
- Subsection 4.1 (`Examples`):
  `BooleanFunction.ElemSymm.preceqTwo_three_iff_mod_four`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_six`,
  `BooleanFunction.ElemSymm.preceqTwo_five_iff_mod_sixteen`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_ten`,
  `BooleanFunction.ElemSymm.booleanSensitivity_elemSymmBool_twelve`.
- Section 5, Theorem `\label{thm:average}`, Equations `\label{eq:average}` and
  `\label{eq:average2}`:
  `BooleanFunction.ElemSymm.averageSensitivity_elemSymmBool`,
  `BooleanFunction.ElemSymm.averageSensitivity_elemSymmBool_dual`,
  `BooleanFunction.ElemSymm.averageSensitivity_elemSymmBool_of_decomp`,
  `BooleanFunction.ElemSymm.averageSensitivity_elemSymmBool_of_decomp_dual`.

## Formalization Notes

None.
-/

@[expose] public section

namespace BooleanFunction.ElemSymm

/-! ### Odd-Degree Sensitivity -/

/-- For odd degree $d$ with $1 \le d \le n$, the global sensitivity of $\sigma_{n,d}$ is $n$,
attained at Hamming weight $d$. -/
theorem booleanSensitivity_elemSymmBool_odd {n d : ℕ} (hd : Odd d) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    booleanSensitivity (elemSymmBool n d) = n := by
  refine le_antisymm ?_ ?_
  · simpa [Fintype.card_fin] using booleanSensitivity_le (elemSymmBool n d)
  · have hpt : pointwiseSensitivity (elemSymmBool n d) (weightVec n d) = n := by
      have hcard : (boolSupport (weightVec n d)).card = d := card_boolSupport_weightVec_of_le hdn
      rw [pointwiseSensitivity_elemSymmBool, hcard]
      have hleft : 0 < d ∧ elemSymmSeq d d ≠ elemSymmSeq d (d - 1) := by
        refine ⟨hd1, ?_⟩
        rw [elemSymmSeq_self, elemSymmSeq_eq_false_of_lt (Nat.sub_lt hd1 Nat.zero_lt_one)]
        decide
      rw [ite_eq_left hleft]
      by_cases hlt : d < n
      · have hright : d < n ∧ elemSymmSeq d d ≠ elemSymmSeq d (d + 1) := by
          refine ⟨hlt, ?_⟩
          have hfalse : elemSymmSeq d (d + 1) = false := by
            rw [elemSymmSeq_eq_false_iff, odd_choose_iff_preceqTwo]
            exact not_preceqTwo_add_one_of_preceqTwo hd (preceqTwo_refl d)
          rw [elemSymmSeq_self, hfalse]
          decide
        rw [ite_eq_left hright]
        omega
      · have hnot : ¬ (d < n ∧ elemSymmSeq d d ≠ elemSymmSeq d (d + 1)) := fun h ↦ hlt h.1
        rw [ite_eq_right hnot]
        omega
    calc
      n = pointwiseSensitivity (elemSymmBool n d) (weightVec n d) := hpt.symm
      _ ≤ booleanSensitivity (elemSymmBool n d) :=
        pointwiseSensitivity_le_booleanSensitivity (elemSymmBool n d) (weightVec n d)

/-! ### Last Supermask $R_D(q)$ and Last Transition $\tau_D(q)$ -/

/-- Last supermask $R_D(q) := \max \{r \le q \mid D \preceq_2 r\}$ (returning `0` when no such
`r ≤ q` exists). -/
def lastSupermask (D q : ℕ) : ℕ :=
  ((Finset.range (q + 1)).filter (fun r ↦ D ⪯₂ r)).sup id

/-- Definitional expansion of `BooleanFunction.ElemSymm.lastSupermask`. -/
theorem lastSupermask_def (D q : ℕ) :
    lastSupermask D q = ((Finset.range (q + 1)).filter (fun r ↦ D ⪯₂ r)).sup id :=
  rfl

/-- `lastSupermask D q` is at most `q`. -/
theorem lastSupermask_le (D q : ℕ) : lastSupermask D q ≤ q := by
  rw [lastSupermask_def]
  exact Finset.sup_le fun r hr ↦
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)

private lemma mem_filter_lastSupermask_self {D q : ℕ} (hDq : D ≤ q) :
    D ∈ (Finset.range (q + 1)).filter (fun r ↦ D ⪯₂ r) :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hDq), preceqTwo_refl D⟩

/-- When `D ≤ q`, `D` is binary-contained in `lastSupermask D q`. -/
theorem preceqTwo_lastSupermask {D q : ℕ} (hDq : D ≤ q) : D ⪯₂ lastSupermask D q := by
  obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_sup
    ((Finset.range (q + 1)).filter (fun r ↦ D ⪯₂ r)) ⟨D, mem_filter_lastSupermask_self hDq⟩ id
  rw [lastSupermask_def, hreq]
  exact (Finset.mem_filter.mp hr).2

/-- Any `r ≤ q` with `D ⪯₂ r` satisfies `r ≤ lastSupermask D q`. -/
theorem le_lastSupermask_of_preceqTwo {D q r : ℕ} (hrq : r ≤ q) (hDr : D ⪯₂ r) :
    r ≤ lastSupermask D q := by
  rw [lastSupermask_def]
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hrq), hDr⟩)

/-- When `D ≤ q`, `D ≤ lastSupermask D q`. -/
theorem le_lastSupermask_self {D q : ℕ} (hDq : D ≤ q) : D ≤ lastSupermask D q :=
  le_lastSupermask_of_preceqTwo hDq (preceqTwo_refl D)

/-- If `D ⪯₂ q`, then `lastSupermask D q = q`. -/
theorem lastSupermask_eq_self {D q : ℕ} (hDq : D ⪯₂ q) : lastSupermask D q = q :=
  le_antisymm (lastSupermask_le D q) (le_lastSupermask_of_preceqTwo le_rfl hDq)

/-- When `D` is odd, `D ≤ q`, and `¬ D ⪯₂ q`, `lastSupermask D q` coincides with
`lastSupermask D (q - 1)`. -/
theorem lastSupermask_eq_lastSupermask_pred {D q : ℕ} (hD : Odd D) (hDq : D ≤ q)
    (hnot : ¬ D ⪯₂ q) : lastSupermask D q = lastSupermask D (q - 1) := by
  have hq1 : 1 ≤ q := Nat.lt_of_lt_of_le hD.pos hDq
  rw [lastSupermask_def, lastSupermask_def]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hrlt, hDr⟩
    have hrne : r ≠ q := fun hrq ↦ hnot (hrq ▸ hDr)
    exact ⟨by omega, hDr⟩
  · rintro ⟨hrlt, hDr⟩
    exact ⟨by omega, hDr⟩

/-- When `¬ D ⪯₂ q`, `D` is odd, and `D ≤ q`, `lastSupermask D q` is strictly less than `q`. -/
theorem lastSupermask_lt_of_not_preceqTwo {D q : ℕ} (hnot : ¬ D ⪯₂ q) (hD : Odd D)
    (hDq : D ≤ q) : lastSupermask D q < q := by
  have hq1 : 1 ≤ q := Nat.lt_of_lt_of_le hD.pos hDq
  rw [lastSupermask_eq_lastSupermask_pred hD hDq hnot]
  exact Nat.lt_of_le_pred hq1 (lastSupermask_le D (q - 1))

/-- Last transition index $\tau_D(q) := \max \mathcal{T}_D(q)$ (returning `0` when
$\mathcal{T}_D(q)$ is empty). -/
def lastTransition (D q : ℕ) : ℕ :=
  (transitionSet D q).sup id

/-- Definitional expansion of `BooleanFunction.ElemSymm.lastTransition`. -/
theorem lastTransition_def (D q : ℕ) :
    lastTransition D q = (transitionSet D q).sup id :=
  rfl

/-- When `D` is odd and `D ≤ q`, `lastTransition D q` belongs to `transitionSet D q`. -/
theorem mem_transitionSet_lastTransition {D q : ℕ} (hD : Odd D) (hDq : D ≤ q) :
    lastTransition D q ∈ transitionSet D q := by
  obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_sup (transitionSet D q)
    (transitionSet_nonempty_of_le hD hDq) id
  rw [lastTransition_def, hteq]
  exact ht

/-- Every `t ∈ transitionSet D q` satisfies `t ≤ lastTransition D q`. -/
theorem le_lastTransition {D q t : ℕ} (ht : t ∈ transitionSet D q) :
    t ≤ lastTransition D q := by
  rw [lastTransition_def]
  exact Finset.le_sup (f := id) ht

/-- When `D` is odd and `D ≤ q`, `D ≤ lastTransition D q`. -/
theorem le_lastTransition_self {D q : ℕ} (hD : Odd D) (hDq : D ≤ q) :
    D ≤ lastTransition D q :=
  le_lastTransition (mem_transitionSet_self hD hDq)

/-- `lastTransition D q` is at most `q`. -/
theorem lastTransition_le (D q : ℕ) : lastTransition D q ≤ q := by
  rw [lastTransition_def]
  exact Finset.sup_le fun t ht ↦ (mem_transitionSet_iff.mp ht).2.1

/-- When `D` is odd, `D ≤ q`, and `D ⪯₂ q ∨ D ⪯₂ (q - 1)`, `lastTransition D q` equals `q`. -/
theorem lastTransition_eq_self {D q : ℕ} (hD : Odd D) (hDq : D ≤ q)
    (hq : D ⪯₂ q ∨ D ⪯₂ (q - 1)) : lastTransition D q = q := by
  have hmem : q ∈ transitionSet D q :=
    (mem_transitionSet_iff_or hD).mpr ⟨Nat.lt_of_lt_of_le hD.pos hDq, le_rfl, hq⟩
  exact le_antisymm (lastTransition_le D q) (le_lastTransition hmem)

/-- Relation between the last transition and the last supermask: when `D` is odd and `D ≤ q`,
`lastTransition D q = min q (lastSupermask D q + 1)`. -/
theorem lastTransition_eq_min {D q : ℕ} (hD : Odd D) (hDq : D ≤ q) :
    lastTransition D q = min q (lastSupermask D q + 1) := by
  by_cases hpre : D ⪯₂ q
  · rw [lastSupermask_eq_self hpre, min_eq_left (Nat.le_succ q)]
    exact lastTransition_eq_self hD hDq (Or.inl hpre)
  · have hr_lt : lastSupermask D q < q := lastSupermask_lt_of_not_preceqTwo hpre hD hDq
    rw [min_eq_right hr_lt]
    refine le_antisymm ?_ ?_
    · rw [lastTransition_def]
      refine Finset.sup_le fun t ht ↦ ?_
      dsimp only [id_eq]
      obtain ⟨ht1, htq, hDt | hDt1⟩ := (mem_transitionSet_iff_or hD).mp ht
      · exact (le_lastSupermask_of_preceqTwo htq hDt).trans (Nat.le_succ _)
      · have hle : t - 1 ≤ lastSupermask D q :=
          le_lastSupermask_of_preceqTwo ((Nat.sub_le t 1).trans htq) hDt1
        omega
    · have hmem : lastSupermask D q + 1 ∈ transitionSet D q := by
        refine (mem_transitionSet_iff_or hD).mpr ⟨Nat.succ_pos _, hr_lt, Or.inr ?_⟩
        simpa [Nat.add_sub_cancel] using preceqTwo_lastSupermask hDq
      exact le_lastTransition hmem

/-! ### Sensitivity for Arbitrary Even Degree -/

/-- When `d ≤ n`, the block index `n / dyadicPow d` is at least `oddPart d`. -/
theorem div_dyadicPow_ge_oddPart {n d : ℕ} (hdn : d ≤ n) : oddPart d ≤ n / dyadicPow d := by
  refine (Nat.le_div_iff_mul_le (dyadicPow_pos d)).mpr ?_
  rw [Nat.mul_comm, dyadicPow_mul_oddPart_eq]
  exact hdn

/-- **Sensitivity for arbitrary even degree** (transition form, canonical dyadic decomposition):
for even $d$ with $2 \le d \le n$,
`booleanSensitivity (elemSymmBool n d)` equals
`max (n - d + 1) (dyadicPow d * lastTransition (oddPart d) (n / dyadicPow d))`. -/
theorem booleanSensitivity_elemSymmBool_even_transition {n d : ℕ} (he : Even d) (hd2 : 2 ≤ d)
    (hdn : d ≤ n) :
    booleanSensitivity (elemSymmBool n d) =
      max (n - d + 1) (dyadicPow d * lastTransition (oddPart d) (n / dyadicPow d)) := by
  have hd_ne : d ≠ 0 := by omega
  have hD : Odd (oddPart d) := odd_oddPart hd_ne
  have hDq : oddPart d ≤ n / dyadicPow d := div_dyadicPow_ge_oddPart hdn
  have hτ_mem : lastTransition (oddPart d) (n / dyadicPow d) ∈
      transitionSet (oddPart d) (n / dyadicPow d) :=
    mem_transitionSet_lastTransition hD hDq
  have hD_mem : oddPart d ∈ transitionSet (oddPart d) (n / dyadicPow d) :=
    mem_transitionSet_self hD hDq
  refine le_antisymm ?_ ?_
  · rw [booleanSensitivity_def]
    refine Finset.sup_le fun x _ ↦ ?_
    set w := (boolSupport x).card
    have hwn : w ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (boolSupport x)
    by_cases hw0 : w = 0
    · rw [pointwiseSensitivity_elemSymmBool_eq_zero_of_zero hd_ne he hw0]
      exact Nat.zero_le _
    · have hw_pos : 0 < w := Nat.pos_of_ne_zero hw0
      by_cases hdvd : dyadicPow d ∣ w
      · rw [pointwiseSensitivity_elemSymmBool_eq_ite_of_dvd hd_ne he hw_pos hdvd]
        split_ifs with hmem
        · have hdiv_le : w / dyadicPow d ≤ lastTransition (oddPart d) (n / dyadicPow d) :=
            le_lastTransition hmem
          have hle : w ≤ dyadicPow d * lastTransition (oddPart d) (n / dyadicPow d) := by
            calc
              w = dyadicPow d * (w / dyadicPow d) := (Nat.mul_div_cancel' hdvd).symm
              _ ≤ dyadicPow d * lastTransition (oddPart d) (n / dyadicPow d) :=
                Nat.mul_le_mul_left _ hdiv_le
          exact hle.trans (le_max_right _ _)
        · exact Nat.zero_le _
      · by_cases hdvd_succ : dyadicPow d ∣ (w + 1)
        · rw [pointwiseSensitivity_elemSymmBool_eq_ite_of_dvd_succ hd_ne he hdvd_succ]
          split_ifs with hmem
          · have htD : oddPart d ≤ (w + 1) / dyadicPow d := lt_of_mem_transitionSet hD hmem
            have hmul : d ≤ w + 1 := by
              calc
                d = dyadicPow d * oddPart d := (dyadicPow_mul_oddPart_eq d).symm
                _ ≤ dyadicPow d * ((w + 1) / dyadicPow d) := Nat.mul_le_mul_left _ htD
                _ = w + 1 := Nat.mul_div_cancel' hdvd_succ
            have hle : n - w ≤ n - d + 1 := by omega
            exact hle.trans (le_max_left _ _)
          · exact Nat.zero_le _
        · rw [pointwiseSensitivity_elemSymmBool_eq_zero_of_not_dvd hdvd hdvd_succ]
          exact Nat.zero_le _
  · refine max_le ?_ ?_
    · have hw_le : d - 1 ≤ n := by omega
      have hcard : (boolSupport (weightVec n (d - 1))).card = dyadicPow d * oddPart d - 1 := by
        rw [card_boolSupport_weightVec_of_le hw_le, dyadicPow_mul_oddPart_eq]
      have hpt := pointwiseSensitivity_elemSymmBool_at_pred_transition hd_ne he hD_mem hcard
      rw [dyadicPow_mul_oddPart_eq] at hpt
      rw [← hpt]
      exact pointwiseSensitivity_le_booleanSensitivity (elemSymmBool n d) (weightVec n (d - 1))
    · have hτ_le_q : lastTransition (oddPart d) (n / dyadicPow d) ≤ n / dyadicPow d :=
        lastTransition_le (oddPart d) (n / dyadicPow d)
      have hmul_le : dyadicPow d * lastTransition (oddPart d) (n / dyadicPow d) ≤ n :=
        (Nat.mul_le_mul_left _ hτ_le_q).trans (Nat.mul_div_le n (dyadicPow d))
      have hcard : (boolSupport (weightVec n
          (dyadicPow d * lastTransition (oddPart d) (n / dyadicPow d)))).card =
          dyadicPow d * lastTransition (oddPart d) (n / dyadicPow d) :=
        card_boolSupport_weightVec_of_le hmul_le
      have hpt := pointwiseSensitivity_elemSymmBool_at_transition hd_ne he hτ_mem hcard
      rw [← hpt]
      exact pointwiseSensitivity_le_booleanSensitivity (elemSymmBool n d) _

/-- **Sensitivity for arbitrary even degree** (last-supermask form, canonical dyadic
decomposition): for even $d$ with $2 \le d \le n$, `booleanSensitivity (elemSymmBool n d)` equals
`max (n - d + 1) (dyadicPow d * min (n / dyadicPow d) (lastSupermask (oddPart d) q + 1))`
where `q = n / dyadicPow d`. -/
theorem booleanSensitivity_elemSymmBool_even {n d : ℕ} (he : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n) :
    booleanSensitivity (elemSymmBool n d) =
      max (n - d + 1) (dyadicPow d *
        min (n / dyadicPow d) (lastSupermask (oddPart d) (n / dyadicPow d) + 1)) := by
  have hd_ne : d ≠ 0 := by omega
  rw [booleanSensitivity_elemSymmBool_even_transition he hd2 hdn,
    lastTransition_eq_min (odd_oddPart hd_ne) (div_dyadicPow_ge_oddPart hdn)]

private lemma dyadic_decomp_eq {n d c D h q u : ℕ} (hd : d = h * D) (hh : h = 2 ^ c)
    (hD : Odd D) (hn : n = h * q + u) (hu : u < h) :
    dyadicPow d = h ∧ oddPart d = D ∧ n / h = q := by
  have hd_pow : d = 2 ^ c * D := hh ▸ hd
  have hh_dy : dyadicPow d = h := (dyadicPow_eq_of_eq_mul_odd hd_pow hD).trans hh.symm
  have hD_odd : oddPart d = D := oddPart_eq_of_eq_mul_odd hd_pow hD
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hq : n / h = q := by
    rw [hn, Nat.mul_add_div hpos, Nat.div_eq_of_lt hu, add_zero]
  exact ⟨hh_dy, hD_odd, hq⟩

/-- **Sensitivity for arbitrary even degree** (transition form, parameterized dyadic
decomposition): for even $d = h D$ with $2 \le d \le n$, $h = 2^c$, $D$ odd, and $n = h q + u$
with $u < h$, `booleanSensitivity (elemSymmBool n d) = max (n - d + 1) (h * lastTransition D q)`. -/
theorem booleanSensitivity_elemSymmBool_even_transition_of_decomp {n d c D h q u : ℕ}
    (he : Even d) (hd2 : 2 ≤ d) (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D)
    (hn : n = h * q + u) (hu : u < h) :
    booleanSensitivity (elemSymmBool n d) = max (n - d + 1) (h * lastTransition D q) := by
  obtain ⟨hh_dy, hD_odd, hq⟩ := dyadic_decomp_eq hd hh hD hn hu
  have hmain := booleanSensitivity_elemSymmBool_even_transition he hd2 hdn
  rwa [hh_dy, hD_odd, hq] at hmain

/-- **Sensitivity for arbitrary even degree** (last-supermask form, parameterized dyadic
decomposition): for even $d = h D$ with $2 \le d \le n$, $h = 2^c$, $D$ odd, and $n = h q + u$
with $u < h$, `booleanSensitivity (elemSymmBool n d)` equals
`max (n - d + 1) (h * min q (lastSupermask D q + 1))`. -/
theorem booleanSensitivity_elemSymmBool_even_of_decomp {n d c D h q u : ℕ} (he : Even d)
    (hd2 : 2 ≤ d) (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D)
    (hn : n = h * q + u) (hu : u < h) :
    booleanSensitivity (elemSymmBool n d) =
      max (n - d + 1) (h * min q (lastSupermask D q + 1)) := by
  obtain ⟨hh_dy, hD_odd, hq⟩ := dyadic_decomp_eq hd hh hD hn hu
  have hDq : D ≤ q := by
    rw [← hD_odd, ← hq, ← hh_dy]
    exact div_dyadicPow_ge_oddPart hdn
  rw [booleanSensitivity_elemSymmBool_even_transition_of_decomp he hd2 hdn hd hh hD hn hu,
    lastTransition_eq_min hD hDq]

/-! ### Corollaries and Degree Examples -/

/-- End-transition sensitivity corollary: when `d = h * D` is even with `2 ≤ d ≤ n`, `h = 2 ^ c`,
`D` odd, `n = h * q + u` (`u < h`), and `D ⪯₂ q ∨ D ⪯₂ (q - 1)`,
`booleanSensitivity (elemSymmBool n d) = max (n - d + 1) (h * q)`. -/
theorem booleanSensitivity_elemSymmBool_of_preceqTwo {n d c D h q u : ℕ} (he : Even d)
    (hd2 : 2 ≤ d) (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D)
    (hn : n = h * q + u) (hu : u < h) (hq : D ⪯₂ q ∨ D ⪯₂ (q - 1)) :
    booleanSensitivity (elemSymmBool n d) = max (n - d + 1) (h * q) := by
  obtain ⟨hh_dy, hD_odd, hdiv⟩ := dyadic_decomp_eq hd hh hD hn hu
  have hDq : D ≤ q := by
    rw [← hD_odd, ← hdiv, ← hh_dy]
    exact div_dyadicPow_ge_oddPart hdn
  rw [booleanSensitivity_elemSymmBool_even_transition_of_decomp he hd2 hdn hd hh hD hn hu,
    lastTransition_eq_self hD hDq hq]

/-- Remainder form of `booleanSensitivity_elemSymmBool_of_preceqTwo`:
`booleanSensitivity (elemSymmBool n d) = max (n - d + 1) (n - u)`. -/
theorem booleanSensitivity_elemSymmBool_of_preceqTwo' {n d c D h q u : ℕ} (he : Even d)
    (hd2 : 2 ≤ d) (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D)
    (hn : n = h * q + u) (hu : u < h) (hq : D ⪯₂ q ∨ D ⪯₂ (q - 1)) :
    booleanSensitivity (elemSymmBool n d) = max (n - d + 1) (n - u) := by
  rw [booleanSensitivity_elemSymmBool_of_preceqTwo he hd2 hdn hd hh hD hn hu hq,
    show h * q = n - u by omega]

/-- **Power-of-two sensitivity corollary**: for every $k : \mathbb{N}$ with $2^k \le n$,
`booleanSensitivity (elemSymmBool n (2 ^ k)) = 2 ^ k * (n / 2 ^ k)`. -/
theorem booleanSensitivity_elemSymmBool_two_pow {n k : ℕ} (hk : 2 ^ k ≤ n) :
    booleanSensitivity (elemSymmBool n (2 ^ k)) = 2 ^ k * (n / 2 ^ k) := by
  rcases k with _ | m
  · simp only [pow_zero, Nat.div_one, one_mul]
    exact booleanSensitivity_elemSymmBool_odd odd_one le_rfl (by simpa using hk)
  · have hk_ne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have he : Even (2 ^ (m + 1)) := by
      rw [pow_succ']
      exact even_two_mul (2 ^ m)
    have hd2 : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow hk_ne 2
    have hpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
    have hq_pos : 1 ≤ n / 2 ^ (m + 1) := Nat.div_pos hk hpos
    have hpre : 1 ⪯₂ (n / 2 ^ (m + 1)) ∨ 1 ⪯₂ (n / 2 ^ (m + 1) - 1) := by
      rw [preceqTwo_one_left_iff, preceqTwo_one_left_iff]
      rcases Nat.even_or_odd (n / 2 ^ (m + 1)) with hq_even | hq_odd
      · right
        obtain ⟨t, ht⟩ := hq_even
        have ht1 : 1 ≤ t := by omega
        refine ⟨t - 1, ?_⟩
        omega
      · exact Or.inl hq_odd
    have hmain := booleanSensitivity_elemSymmBool_of_preceqTwo (n := n) (d := 2 ^ (m + 1))
      (c := m + 1) (D := 1) (h := 2 ^ (m + 1)) (q := n / 2 ^ (m + 1)) (u := n % 2 ^ (m + 1))
      he hd2 hk (mul_one _).symm rfl odd_one (Nat.div_add_mod n (2 ^ (m + 1))).symm
      (Nat.mod_lt n hpos) hpre
    have hmod_lt : n % 2 ^ (m + 1) < 2 ^ (m + 1) := Nat.mod_lt n hpos
    have hdiv_add : 2 ^ (m + 1) * (n / 2 ^ (m + 1)) + n % 2 ^ (m + 1) = n :=
      Nat.div_add_mod n (2 ^ (m + 1))
    rw [hmain]
    exact max_eq_right (by omega)

private lemma preceqTwo_iff_mod_two_pow {k a t : ℕ} (ha : a < 2 ^ k) :
    a ⪯₂ t ↔ a ⪯₂ t % 2 ^ k := by
  have hbit : ∀ i : ℕ, a.testBit i = true → ((t % 2 ^ k).testBit i ↔ t.testBit i) := by
    intro i hi
    have hik : i < k := by
      by_contra hge
      have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_gt hge)
      have hali : a < 2 ^ i := lt_of_lt_of_le ha hpow
      rw [Nat.testBit_lt_two_pow hali] at hi
      exact Bool.false_ne_true hi
    rw [Nat.testBit_mod_two_pow, decide_eq_true hik, Bool.true_and]
  rw [preceqTwo_iff, preceqTwo_iff]
  constructor
  · intro h i hi
    exact (hbit i hi).mpr (h i hi)
  · intro h i hi
    exact (hbit i hi).mp (h i hi)

/-- Binary containment characterization for $D = 3$: `3 ⪯₂ t ↔ t % 4 = 3`. -/
theorem preceqTwo_three_iff_mod_four {t : ℕ} : 3 ⪯₂ t ↔ t % 4 = 3 := by
  rw [preceqTwo_iff_mod_two_pow (k := 2) (by decide)]
  have hlt : t % 4 < 4 := Nat.mod_lt t (by decide)
  interval_cases h : t % 4 <;> decide

private lemma lastSupermask_three_of_mod_le_two {a m : ℕ} (ha : 1 ≤ a) (hm : m ≤ 2) :
    lastSupermask 3 (4 * a + m) = 4 * a - 1 := by
  have h3_le : 3 ≤ 4 * a - 1 := by omega
  have hpre_sub : 3 ⪯₂ (4 * a - 1) := preceqTwo_three_iff_mod_four.mpr (by omega)
  have hlo : 4 * a - 1 ≤ lastSupermask 3 (4 * a + m) :=
    le_lastSupermask_of_preceqTwo (by omega) hpre_sub
  have hhi_le : lastSupermask 3 (4 * a + m) ≤ 4 * a + m := lastSupermask_le 3 (4 * a + m)
  have hpre_last : 3 ⪯₂ lastSupermask 3 (4 * a + m) := preceqTwo_lastSupermask (by omega)
  have hmod : lastSupermask 3 (4 * a + m) % 4 = 3 := preceqTwo_three_iff_mod_four.mp hpre_last
  omega

/-- **Degree-6 sensitivity formula**: for $n \ge 6$ written as $n = 8 a + r$ with $r \le 7$,
$s(\sigma_{n,6}) = 8 a$ when $0 \le r \le 5$, $s(\sigma_{n,6}) = n$ when $r = 6$, and
$s(\sigma_{n,6}) = n - 1$ when $r = 7$. -/
theorem booleanSensitivity_elemSymmBool_six {n a r : ℕ} (hn6 : 6 ≤ n) (hn : n = 8 * a + r)
    (hr : r ≤ 7) :
    booleanSensitivity (elemSymmBool n 6) =
      if r ≤ 5 then 8 * a else if r = 6 then n else n - 1 := by
  have hn_decomp : n = 2 * (4 * a + r / 2) + r % 2 := by omega
  have hu : r % 2 < 2 := Nat.mod_lt r (by decide)
  rw [booleanSensitivity_elemSymmBool_even_of_decomp (by decide) (by decide) hn6
    (c := 1) (D := 3) (h := 2) (q := 4 * a + r / 2) (u := r % 2)
    rfl rfl (by decide) hn_decomp hu]
  by_cases hr5 : r ≤ 5
  · have ha : 1 ≤ a := by omega
    have hm : r / 2 ≤ 2 := by omega
    rw [lastSupermask_three_of_mod_le_two ha hm, ite_eq_left hr5]
    have hmin : min (4 * a + r / 2) (4 * a - 1 + 1) = 4 * a := by omega
    rw [hmin]
    have hle : n - 6 + 1 ≤ 2 * (4 * a) := by omega
    rw [max_eq_right hle]
    omega
  · rw [ite_eq_right hr5]
    have hpre : 3 ⪯₂ (4 * a + r / 2) := preceqTwo_three_iff_mod_four.mpr (by omega)
    rw [lastSupermask_eq_self hpre, min_eq_left (Nat.le_succ _)]
    have hle : n - 6 + 1 ≤ 2 * (4 * a + r / 2) := by omega
    rw [max_eq_right hle]
    split_ifs <;> omega

/-- Binary containment characterization for $D = 5$ modulo $16$:
`5 ⪯₂ t ↔ t % 16 = 5 ∨ t % 16 = 7 ∨ t % 16 = 13 ∨ t % 16 = 15`. -/
theorem preceqTwo_five_iff_mod_sixteen {t : ℕ} :
    5 ⪯₂ t ↔ t % 16 = 5 ∨ t % 16 = 7 ∨ t % 16 = 13 ∨ t % 16 = 15 := by
  rw [preceqTwo_iff_mod_two_pow (k := 4) (by decide)]
  have hlt : t % 16 < 16 := Nat.mod_lt t (by decide)
  interval_cases h : t % 16 <;> decide

/-- **Degree-10 sensitivity formula**: for $n \ge 10$,
`booleanSensitivity (elemSymmBool n 10) = max (n - 9) (2 * lastTransition 5 (n / 2))`. -/
theorem booleanSensitivity_elemSymmBool_ten {n : ℕ} (hn10 : 10 ≤ n) :
    booleanSensitivity (elemSymmBool n 10) = max (n - 9) (2 * lastTransition 5 (n / 2)) := by
  have hmain := booleanSensitivity_elemSymmBool_even_transition_of_decomp (n := n) (d := 10)
    (c := 1) (D := 5) (h := 2) (q := n / 2) (u := n % 2)
    (by decide) (by decide) hn10 rfl rfl (by decide) (Nat.div_add_mod n 2).symm
    (Nat.mod_lt n (by decide))
  rwa [show n - 10 + 1 = n - 9 by omega] at hmain

/-- **Degree-12 sensitivity formula**: for $n \ge 12$,
`booleanSensitivity (elemSymmBool n 12) = max (n - 11) (4 * lastTransition 3 (n / 4))`. -/
theorem booleanSensitivity_elemSymmBool_twelve {n : ℕ} (hn12 : 12 ≤ n) :
    booleanSensitivity (elemSymmBool n 12) = max (n - 11) (4 * lastTransition 3 (n / 4)) := by
  have hmain := booleanSensitivity_elemSymmBool_even_transition_of_decomp (n := n) (d := 12)
    (c := 2) (D := 3) (h := 4) (q := n / 4) (u := n % 4)
    (by decide) (by decide) hn12 rfl rfl (by decide) (Nat.div_add_mod n 4).symm
    (Nat.mod_lt n (by decide))
  rwa [show n - 12 + 1 = n - 11 by omega] at hmain

/-! ### Average Sensitivity for Arbitrary Degree -/

private lemma sum_filter_elemSymmSeq_adj_ne {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (g : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 n, if elemSymmSeq d (k - 1) ≠ elemSymmSeq d k then g k else 0) =
      ∑ t ∈ transitionSet (oddPart d) (n / dyadicPow d), g (dyadicPow d * t) := by
  have hsplit : Finset.Ico 1 d ∪ Finset.Icc d n = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Ico 1 d) (Finset.Icc d n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hk1 hk2
    omega
  have hzero :
      ∑ k ∈ Finset.Ico 1 d, (if elemSymmSeq d (k - 1) ≠ elemSymmSeq d k then g k else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkd : k < d := (Finset.mem_Ico.mp hk).2
    have hpred : elemSymmSeq d (k - 1) = false := elemSymmSeq_eq_false_of_lt (by omega)
    have hcur : elemSymmSeq d k = false := elemSymmSeq_eq_false_of_lt hkd
    simp [hpred, hcur]
  rw [← hsplit, Finset.sum_union hdisj, hzero, zero_add, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun t _ ↦ dyadicPow d * t) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro t ht
    have htq : t ≤ n / dyadicPow d := (mem_transitionSet_iff.mp ht).2.1
    have hpos : 0 < dyadicPow d := dyadicPow_pos d
    have hD : Odd (oddPart d) := odd_oddPart (by omega)
    have htD : oddPart d ≤ t := lt_of_mem_transitionSet hD ht
    have hdk : d ≤ dyadicPow d * t := by
      calc
        d = dyadicPow d * oddPart d := (dyadicPow_mul_oddPart_eq d).symm
        _ ≤ dyadicPow d * t := Nat.mul_le_mul_left _ htD
    have hkn : dyadicPow d * t ≤ n :=
      (Nat.mul_le_mul_left _ htq).trans (Nat.mul_div_le n (dyadicPow d))
    have hk1 : 1 ≤ dyadicPow d * t := hd1.trans hdk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdk, hkn⟩, ?_⟩
    exact (elemSymmSeq_adj_ne_iff hd1 hk1 hkn).mpr
      ⟨dvd_mul_right _ _, by rwa [Nat.mul_div_right t hpos]⟩
  · intro t₁ _ t₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left (dyadicPow_pos d) heq
  · intro k hk
    obtain ⟨hkIcc, hne⟩ := Finset.mem_filter.mp hk
    obtain ⟨hdk, hkn⟩ := Finset.mem_Icc.mp hkIcc
    have hk1 : 1 ≤ k := hd1.trans hdk
    obtain ⟨hdvd, ht⟩ := (elemSymmSeq_adj_ne_iff hd1 hk1 hkn).mp hne
    exact ⟨k / dyadicPow d, ht, Nat.mul_div_cancel' hdvd⟩

/-- **Average sensitivity for arbitrary degree** (canonical dyadic decomposition): for
$1 \le d \le n$,
$\overline{s}(\sigma_{n,d}) = 2^{1 - n} \sum_{t \in \mathcal{T}_D(q)} h t \binom{n}{h t}$ where
$h = \mathrm{dyadicPow}(d)$, $D = \mathrm{oddPart}(d)$, and $q = \lfloor n / h \rfloor$. -/
theorem averageSensitivity_elemSymmBool {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    averageSensitivity (elemSymmBool n d) =
      (2 : ℝ) ^ (1 - (n : ℤ)) *
        ∑ t ∈ transitionSet (oddPart d) (n / dyadicPow d),
          ((dyadicPow d * t * n.choose (dyadicPow d * t) : ℕ) : ℝ) := by
  rw [averageSensitivity_of_isWeightSeq (isWeightSeq_elemSymmBool n d), Fintype.card_fin]
  congr 1
  exact sum_filter_elemSymmSeq_adj_ne hd1 hdn (fun k ↦ ((k * n.choose k : ℕ) : ℝ))

/-- **Average sensitivity for arbitrary degree** (dual binomial form, canonical dyadic
decomposition): for $1 \le d \le n$,
$\overline{s}(\sigma_{n,d}) = 2^{1 - n} \sum_{t \in \mathcal{T}_D(q)} (n - h t + 1)
\binom{n}{h t - 1}$ where $h = \mathrm{dyadicPow}(d)$, $D = \mathrm{oddPart}(d)$, and
$q = \lfloor n / h \rfloor$. -/
theorem averageSensitivity_elemSymmBool_dual {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    averageSensitivity (elemSymmBool n d) =
      (2 : ℝ) ^ (1 - (n : ℤ)) *
        ∑ t ∈ transitionSet (oddPart d) (n / dyadicPow d),
          (((n - dyadicPow d * t + 1) * n.choose (dyadicPow d * t - 1) : ℕ) : ℝ) := by
  rw [averageSensitivity_of_isWeightSeq_dual (isWeightSeq_elemSymmBool n d), Fintype.card_fin]
  congr 1
  exact sum_filter_elemSymmSeq_adj_ne hd1 hdn (fun k ↦ (((n - k + 1) * n.choose (k - 1) : ℕ) : ℝ))

/-- **Average sensitivity for arbitrary degree** (parameterized dyadic decomposition): for
$1 \le d \le n$ with $d = h D$, $h = 2^c$, $D$ odd, and $n = h q + u$ ($u < h$),
$\overline{s}(\sigma_{n,d}) = 2^{1 - n} \sum_{t \in \mathcal{T}_D(q)} h t \binom{n}{h t}$. -/
theorem averageSensitivity_elemSymmBool_of_decomp {n d c D h q u : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u) (hu : u < h) :
    averageSensitivity (elemSymmBool n d) =
      (2 : ℝ) ^ (1 - (n : ℤ)) *
        ∑ t ∈ transitionSet D q, ((h * t * n.choose (h * t) : ℕ) : ℝ) := by
  obtain ⟨hh_dy, hD_odd, hq⟩ := dyadic_decomp_eq hd hh hD hn hu
  have hmain := averageSensitivity_elemSymmBool hd1 hdn
  rwa [hh_dy, hD_odd, hq] at hmain

/-- **Average sensitivity for arbitrary degree** (dual binomial form, parameterized dyadic
decomposition): for $1 \le d \le n$ with $d = h D$, $h = 2^c$, $D$ odd, and $n = h q + u$
($u < h$),
$\overline{s}(\sigma_{n,d}) = 2^{1 - n} \sum_{t \in \mathcal{T}_D(q)} (n - h t + 1)
\binom{n}{h t - 1}$. -/
theorem averageSensitivity_elemSymmBool_of_decomp_dual {n d c D h q u : ℕ} (hd1 : 1 ≤ d)
    (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u)
    (hu : u < h) :
    averageSensitivity (elemSymmBool n d) =
      (2 : ℝ) ^ (1 - (n : ℤ)) *
        ∑ t ∈ transitionSet D q, (((n - h * t + 1) * n.choose (h * t - 1) : ℕ) : ℝ) := by
  obtain ⟨hh_dy, hD_odd, hq⟩ := dyadic_decomp_eq hd hh hD hn hu
  have hmain := averageSensitivity_elemSymmBool_dual hd1 hdn
  rwa [hh_dy, hD_odd, hq] at hmain

/-! ### Concrete Non-Vacuity and Sanity-Check Witnesses -/

/-- Concrete odd-degree sensitivity witness: $s(\sigma_{6,3}) = 6$ and $s(\sigma_{5,1}) = 5$. -/
theorem sensitivity_odd_six_witness :
    booleanSensitivity (elemSymmBool 6 3) = 6 ∧ booleanSensitivity (elemSymmBool 5 1) = 5 :=
  ⟨booleanSensitivity_elemSymmBool_odd (by decide) (by decide) (by decide),
    booleanSensitivity_elemSymmBool_odd (by decide) (by decide) (by decide)⟩

/-- Concrete supermask and transition witnesses for $D = 3$ and $D = 5$:
$R_3(2) = 0$, $R_3(6) = 3$, $\tau_3(6) = 4$, $R_3(7) = 7$, $\tau_3(7) = 7$,
$R_5(10) = 7$, and $\tau_5(10) = 8$. -/
theorem lastSupermask_lastTransition_witness :
    lastSupermask 3 2 = 0 ∧
      lastSupermask 3 6 = 3 ∧
      lastTransition 3 6 = 4 ∧
      lastSupermask 3 7 = 7 ∧
      lastTransition 3 7 = 7 ∧
      lastSupermask 5 10 = 7 ∧
      lastTransition 5 10 = 8 := by
  decide

/-- Concrete sensitivity witnesses covering power-of-two, degree-$6$ (all three remainder
regimes), degree-$10$, and degree-$12$ formulas: $s(\sigma_{12,4}) = 12$, $s(\sigma_{12,6}) = 8$,
$s(\sigma_{14,6}) = 14$, $s(\sigma_{15,6}) = 14$, $s(\sigma_{14,10}) = 14$, and
$s(\sigma_{16,12}) = 16$. -/
theorem sensitivity_examples_witness :
    booleanSensitivity (elemSymmBool 12 4) = 12 ∧
      booleanSensitivity (elemSymmBool 12 6) = 8 ∧
      booleanSensitivity (elemSymmBool 14 6) = 14 ∧
      booleanSensitivity (elemSymmBool 15 6) = 14 ∧
      booleanSensitivity (elemSymmBool 14 10) = 14 ∧
      booleanSensitivity (elemSymmBool 16 12) = 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := booleanSensitivity_elemSymmBool_two_pow (n := 12) (k := 2) (by decide)
    norm_num at h
    exact h
  · have h := booleanSensitivity_elemSymmBool_six (n := 12) (a := 1) (r := 4)
      (by decide) rfl (by decide)
    norm_num at h
    exact h
  · have h := booleanSensitivity_elemSymmBool_six (n := 14) (a := 1) (r := 6)
      (by decide) rfl (by decide)
    norm_num at h
    exact h
  · have h := booleanSensitivity_elemSymmBool_six (n := 15) (a := 1) (r := 7)
      (by decide) rfl (by decide)
    norm_num at h
    exact h
  · have h := booleanSensitivity_elemSymmBool_ten (n := 14) (by decide)
    have hlt : lastTransition 5 7 = 7 := by decide
    simpa [hlt] using h
  · have h := booleanSensitivity_elemSymmBool_twelve (n := 16) (by decide)
    have hlt : lastTransition 3 4 = 4 := by decide
    simpa [hlt] using h

/-- Concrete average-sensitivity witnesses:
$\overline{s}(\sigma_{6,6}) = 3 / 16$ and $\overline{s}(\sigma_{6,3}) = 15 / 4$. -/
theorem averageSensitivity_witness :
    averageSensitivity (elemSymmBool 6 6) = 3 / 16 ∧
      averageSensitivity (elemSymmBool 6 3) = 15 / 4 := by
  refine ⟨?_, ?_⟩
  · have h := averageSensitivity_elemSymmBool_of_decomp (n := 6) (d := 6) (c := 1) (D := 3)
      (h := 2) (q := 3) (u := 0) (by decide) (by decide) rfl rfl (by decide) rfl (by decide)
    have ht : transitionSet 3 3 = {3} := by decide
    have hch : (6 : ℕ).choose 6 = 1 := by decide
    rw [h, ht, Finset.sum_singleton, show 2 * 3 = 6 by decide, hch]
    norm_num
  · have h := averageSensitivity_elemSymmBool_of_decomp (n := 6) (d := 3) (c := 0) (D := 3)
      (h := 1) (q := 6) (u := 0) (by decide) (by decide) rfl rfl (by decide) rfl (by decide)
    have ht : transitionSet 3 6 = {3, 4} := transitionSet_three_six_witness.2.2.2.2
    have hch3 : (6 : ℕ).choose 3 = 20 := by decide
    have hch4 : (6 : ℕ).choose 4 = 15 := by decide
    rw [h, ht, Finset.sum_pair (by decide)]
    simp only [one_mul, hch3, hch4]
    norm_num

end BooleanFunction.ElemSymm
