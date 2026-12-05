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

public import Papers.arxiv_2609_23781.Sensitivity
public import Papers.arxiv_2609_23781.SymmetricHierarchy

/-!
# Block Sensitivity of Elementary Symmetric Boolean Functions (`arXiv:2609.23781`)

This module formalizes Section 6 (`Block sensitivity from binary constant intervals`, prior to
Subsection 6.1) of Yuan Li and Jing Zhang, *Sensitivity and Block Sensitivity of Elementary
Symmetric Boolean Functions of Arbitrary Degree* (`arXiv:2609.23781`,
`Sensitivity-Li-Zhang-Sept20_2026.tex`).

Combining the general symmetric-function run formulas (`BooleanFunction.runBsContrib` and
`BooleanFunction.blockSensitivity_le_iff_forall_isMaxConstInterval` from
`PaperLib.Combinatorics.BooleanFunction.Symmetric`) with the exhaustive interval classification
`BooleanFunction.ElemSymm.isMaxConstInterval_elemSymmSeq_iff` from `SymmetricHierarchy`, we:
- express `blockSensitivity (elemSymmBool n d)` as the supremum of `runBsContrib` over the five
  types of maximal constant intervals and compute exact endpoint contributions for the initial
  $0$-run and every complete $1$-run;
- prove that every internal $0$-run between consecutive supermasks of $D$ is dominated by its
  adjacent $1$-runs;
- define the final-run candidate `BooleanFunction.ElemSymm.finalRunCandidate` ($E_{n,d}$), prove
  the endpoint identity $\mathrm{bs}(\sigma_{n,n}) = n$, and reduce global block sensitivity for
  every $1 \le d \le n$ to at most four explicit candidates (`I`, `E`, `P`, `Q`);
- deduce $\mathrm{bs}(\sigma_{n,d}) = n$ for odd $d$, characterize $s(\sigma_{n,d}) <
  \mathrm{bs}(\sigma_{n,d})$ vs. $s(\sigma_{n,d}) = \mathrm{bs}(\sigma_{n,d})$ for even $d$,
  record the binary-spacing simplifications (including $E_{n,d} \le s(\sigma_{n,d})$ for all
  $1 \le d \le n$), and verify the infinite growing-degree separation family
  $d_k = 2^{k+1} - 2$, $n_k = 2^{k+1} + 4$ ($k \ge 2$).

## Main declarations

- `BooleanFunction.ElemSymm.blockSensitivity_elemSymmBool_le_iff`: characterization of
  $\mathrm{bs}(\sigma_{n,d}) \le k$ over the maximal constant intervals of `elemSymmSeq d`.
- `BooleanFunction.ElemSymm.runBsContrib_initial_eq`,
  `BooleanFunction.ElemSymm.runBsContrib_complete_one_eq`: exact `runBsContrib` formulas for the
  initial $0$-run $[0, d - 1]$ and any complete $1$-run $[hr, h(r+1) - 1]$.
- `BooleanFunction.ElemSymm.zeroRun_dominated_of_consecutive`: domination of internal $0$-runs
  by their neighboring $1$-runs.
- `BooleanFunction.ElemSymm.finalRunCandidate`,
  `BooleanFunction.ElemSymm.finalRunCandidate_def`,
  `BooleanFunction.ElemSymm.finalRunCandidate_eq_of_decomp`,
  `BooleanFunction.ElemSymm.finalRunCandidate_eq_runBsContrib`: final-run candidate $E_{n,d}$ and
  its identification with `runBsContrib` of the final constant interval.
- `BooleanFunction.ElemSymm.blockSensitivity_elemSymmBool_self`,
  `BooleanFunction.ElemSymm.blockSensitivity_elemSymmBool_of_decomp`,
  `BooleanFunction.ElemSymm.blockSensitivity_elemSymmBool`: endpoint identity at $d = n$ and
  explicit four-candidate block-sensitivity formula for arbitrary $1 \le d \le n$.
- `BooleanFunction.ElemSymm.blockSensitivity_elemSymmBool_odd`,
  `BooleanFunction.ElemSymm.booleanSensitivity_lt_blockSensitivity_iff_of_decomp`,
  `BooleanFunction.ElemSymm.booleanSensitivity_eq_blockSensitivity_iff_of_decomp`,
  `BooleanFunction.ElemSymm.booleanSensitivity_lt_blockSensitivity_iff`,
  `BooleanFunction.ElemSymm.booleanSensitivity_eq_blockSensitivity_iff`: odd-degree block
  sensitivity and exact equality-versus-separation criteria for even degree.
- `BooleanFunction.ElemSymm.first_one_run_sub_initial_eq`,
  `BooleanFunction.ElemSymm.finalRunCandidate_le_mul_of_preceqTwo`,
  `BooleanFunction.ElemSymm.finalRunCandidate_eq_left_of_not_preceqTwo`,
  `BooleanFunction.ElemSymm.finalRunCandidate_le_booleanSensitivity`,
  `BooleanFunction.ElemSymm.last_one_run_sub_last_transition_eq`: binary-spacing simplifications.
- `BooleanFunction.ElemSymm.growing_separation_family`: infinite growing-degree family
  $s(\sigma_{2^{k+1}+4,\, 2^{k+1}-2}) = 2^{k+1} < 2^{k+1} + 1 =
  \mathrm{bs}(\sigma_{2^{k+1}+4,\, 2^{k+1}-2})$ for all $k \ge 2$.
- `BooleanFunction.ElemSymm.blockSensitivity_witness`: concrete check witnesses for
  $\mathrm{bs}(\sigma_{10,6}) = 8$, $\mathrm{bs}(\sigma_{12,6}) = 9$, and $s = \mathrm{bs}$ vs.
  $s < \mathrm{bs}$ evaluations.

## Source correspondence

- Section 6, Proposition `\label{prop:bs-run}` and Equation `\label{eq:bs-general}` (building on
  `\label{lem:local-bs}` and `\label{prop:run-bs}` in
  `PaperLib.Combinatorics.BooleanFunction.Symmetric`):
  `BooleanFunction.ElemSymm.blockSensitivity_elemSymmBool_le_iff`,
  `BooleanFunction.ElemSymm.runBsContrib_initial_eq`,
  `BooleanFunction.ElemSymm.runBsContrib_complete_one_eq`.
- Section 6, Lemma `\label{lem:zero-run-dominated}`:
  `BooleanFunction.ElemSymm.zeroRun_dominated_of_consecutive`.
- Section 6, Definition `\label{def:final-candidate}`:
  `BooleanFunction.ElemSymm.finalRunCandidate`,
  `BooleanFunction.ElemSymm.finalRunCandidate_def`,
  `BooleanFunction.ElemSymm.finalRunCandidate_eq_of_decomp`,
  `BooleanFunction.ElemSymm.finalRunCandidate_eq_runBsContrib`.
- Section 6, endpoint case $d = n$:
  `BooleanFunction.ElemSymm.blockSensitivity_elemSymmBool_self`.
- Section 6, Theorem `\label{thm:bs-explicit}`:
  `BooleanFunction.ElemSymm.blockSensitivity_elemSymmBool_of_decomp`,
  `BooleanFunction.ElemSymm.blockSensitivity_elemSymmBool`.
- Section 6, odd-degree corollary:
  `BooleanFunction.ElemSymm.blockSensitivity_elemSymmBool_odd`.
- Section 6, Corollary `\label{cor:equality-separation}`:
  `BooleanFunction.ElemSymm.booleanSensitivity_lt_blockSensitivity_iff_of_decomp`,
  `BooleanFunction.ElemSymm.booleanSensitivity_eq_blockSensitivity_iff_of_decomp`,
  `BooleanFunction.ElemSymm.booleanSensitivity_lt_blockSensitivity_iff`,
  `BooleanFunction.ElemSymm.booleanSensitivity_eq_blockSensitivity_iff`.
- Section 6, Remark `\label{rem:separation-simplifications}`:
  `BooleanFunction.ElemSymm.first_one_run_sub_initial_eq`,
  `BooleanFunction.ElemSymm.finalRunCandidate_le_mul_of_preceqTwo`,
  `BooleanFunction.ElemSymm.finalRunCandidate_eq_left_of_not_preceqTwo`,
  `BooleanFunction.ElemSymm.finalRunCandidate_le_booleanSensitivity`,
  `BooleanFunction.ElemSymm.last_one_run_sub_last_transition_eq`.
- Section 6, Corollary `\label{cor:s-bs-growing-family}`:
  `BooleanFunction.ElemSymm.growing_separation_family`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib.BooleanFunction

namespace BooleanFunction.ElemSymm

/-! ### Run Formula and Internal Zero-Run Domination -/

section RunFormula

private lemma dyadic_decomp_params {n d c D h q u : ℕ} (hd : d = h * D) (hh : h = 2 ^ c)
    (hD : Odd D) (hn : n = h * q + u) (hu : u < h) :
    dyadicPow d = h ∧ oddPart d = D ∧ n / h = q ∧ n % h = u := by
  have hd_pow : d = 2 ^ c * D := hh ▸ hd
  have hh_dy : dyadicPow d = h := (dyadicPow_eq_of_eq_mul_odd hd_pow hD).trans hh.symm
  have hD_odd : oddPart d = D := oddPart_eq_of_eq_mul_odd hd_pow hD
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hq : n / h = q := by
    rw [hn, Nat.mul_add_div hpos, Nat.div_eq_of_lt hu, add_zero]
  have hu_mod : n % h = u := by
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  exact ⟨hh_dy, hD_odd, hq, hu_mod⟩

/-- **Run formula for $\sigma_{n,d}$**: for $1 \le d \le n$ with dyadic decomposition $d = h D$
($h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$), $\mathrm{bs}(\sigma_{n,d}) \le k$ if and only
if every maximal constant interval of `elemSymmSeq d` on $[0, n]$ (initial $0$-run, complete
$1$-runs, final $1$- or $0$-run, and internal $0$-runs) has `runBsContrib` at most $k$. -/
theorem blockSensitivity_elemSymmBool_le_iff {n d c D h q u k : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u) (hu : u < h) :
    blockSensitivity (elemSymmBool n d) ≤ k ↔
      runBsContrib n 0 (d - 1) ≤ k ∧
      (∀ r : ℕ, r < q → D ⪯₂ r → runBsContrib n (h * r) (h * (r + 1) - 1) ≤ k) ∧
      (D ⪯₂ q → runBsContrib n (h * q) n ≤ k) ∧
      (∀ r : ℕ, ¬ D ⪯₂ q → r ≤ q → D ⪯₂ r → (∀ t, r < t → t ≤ q → ¬ D ⪯₂ t) →
        runBsContrib n (h * (r + 1)) n ≤ k) ∧
      (∀ r s : ℕ, r < s → s ≤ q → D ⪯₂ r → D ⪯₂ s → (∀ t, r < t → t < s → ¬ D ⪯₂ t) →
        runBsContrib n (h * (r + 1)) (h * s - 1) ≤ k) := by
  rw [blockSensitivity_le_iff_forall_isMaxConstInterval (isWeightSeq_elemSymmBool n d),
    Fintype.card_fin]
  constructor
  · intro hforall
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hforall 0 (d - 1) (isMaxConstInterval_elemSymmSeq_initial hd1 hdn)
    · exact fun r hr hDr ↦
        hforall _ _ (isMaxConstInterval_elemSymmSeq_complete_one hd hh hD hn hu hr hDr)
    · exact fun hDq ↦
        hforall _ _ (isMaxConstInterval_elemSymmSeq_final_one hd hh hD hn hu hDq)
    · exact fun r hDq hrq hDr hmax ↦
        hforall _ _ (isMaxConstInterval_elemSymmSeq_final_zero hd hh hD hn hu hDq hrq hDr hmax)
    · exact fun r s hrs hsq hDr hDs hgap ↦
        hforall _ _ (isMaxConstInterval_elemSymmSeq_internal_zero hd hh hD hn hu hrs hsq hDr hDs
          hgap)
  · rintro ⟨hinit, hcomp, hfin1, hfin0, hint⟩ a b hab
    rcases (isMaxConstInterval_elemSymmSeq_iff hd1 hdn hd hh hD hn hu).mp hab with
      ⟨rfl, rfl⟩ | ⟨r, hr, hDr, rfl, rfl⟩ | ⟨hDq, rfl, rfl⟩ |
        ⟨r, hDq, hrq, hDr, hmax, rfl, rfl⟩ | ⟨r, s, hrs, hsq, hDr, hDs, hgap, rfl, rfl⟩
    · exact hinit
    · exact hcomp r hr hDr
    · exact hfin1 hDq
    · exact hfin0 r hDq hrq hDr hmax
    · exact hint r s hrs hsq hDr hDs hgap

/-- Exact `runBsContrib` of the initial $0$-run $[0, d - 1]$ when $1 \le d \le n$:
`runBsContrib n 0 (d - 1) = n - d + 1`. -/
theorem runBsContrib_initial_eq {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    runBsContrib n 0 (d - 1) = n - d + 1 := by
  rw [runBsContrib_def, Nat.sub_zero, Nat.sub_zero, Nat.zero_add, Nat.sub_add_cancel hd1,
    Nat.div_eq_of_lt (Nat.sub_lt hd1 Nat.zero_lt_one), add_zero]
  have hsplit : n = (n - d) + d := by omega
  have hdiv : n / d ≤ n - d + 1 := by
    conv_lhs => arg 1; rw [hsplit]
    rw [Nat.add_div_right _ hd1]
    exact Nat.add_le_add_right (Nat.div_le_self _ _) 1
  rw [show n - (d - 1) = n - d + 1 by omega]
  exact max_eq_right hdiv

/-- Exact `runBsContrib` of a complete $1$-run $[h r, h (r + 1) - 1]$ for $r < q$ when
$h = 2^c$ and $n = h q + u$ with $u < h$:
`runBsContrib n (h * r) (h * (r + 1) - 1) = max (q + (h - 1) * r) (n - h + 1 - (h - 1) * r)`. -/
theorem runBsContrib_complete_one_eq {n c h q u r : ℕ} (hh : h = 2 ^ c) (hn : n = h * q + u)
    (hu : u < h) (hr : r < q) :
    runBsContrib n (h * r) (h * (r + 1) - 1) =
      max (q + (h - 1) * r) (n - h + 1 - (h - 1) * r) := by
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hmul_sub : h * (r + 1) - 1 - h * r + 1 = h := by
    rw [Nat.mul_add, mul_one]
    omega
  have hleft_div : (n - h * r) / h = q - r := by
    have hsplit : n - h * r = h * (q - r) + u := by
      have h1 : h * r ≤ h * q := Nat.mul_le_mul_left h hr.le
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [hsplit, Nat.mul_add_div hpos, Nat.div_eq_of_lt hu, add_zero]
  have hright_div : (h * (r + 1) - 1) / h = r := by
    have hsplit : h * (r + 1) - 1 = h * r + (h - 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    rw [hsplit, Nat.mul_add_div hpos, Nat.div_eq_of_lt (Nat.sub_lt hpos Nat.zero_lt_one),
      add_zero]
  have hleft_eq : h * r + (n - h * r) / h = q + (h - 1) * r := by
    rw [hleft_div, Nat.sub_one_mul]
    have hle1 : r ≤ h * r := Nat.le_mul_of_pos_left r hpos
    omega
  have hright_eq : n - (h * (r + 1) - 1) + (h * (r + 1) - 1) / h =
      n - h + 1 - (h - 1) * r := by
    rw [hright_div, Nat.mul_add, mul_one, Nat.sub_one_mul]
    have hmul_le : h * r + h ≤ n := by
      have h1 : h * (r + 1) ≤ h * q := Nat.mul_le_mul_left h hr
      rw [Nat.mul_add, mul_one] at h1
      omega
    have hle1 : r ≤ h * r := Nat.le_mul_of_pos_left r hpos
    omega
  rw [runBsContrib_def, hmul_sub, hleft_eq, hright_eq]

/-- **Internal zero-run domination**: when $d = h D$ ($h = 2^c$, $D$ odd), $n = h q + u$
($u < h$), and $r < s \le q$ satisfy $D \preceq_2 r$, $D \preceq_2 s$, and
$\forall t,\, r < t < s \implies D \npreceq_2 t$, the interval $[h (r + 1), h s - 1]$ is a maximal
constant interval of `elemSymmSeq d` on $[0, n]$ whose `runBsContrib` is bounded above by
`max (n - h + 1 - (h - 1) * r) (q + (h - 1) * s)` and hence by the maximum of the
`runBsContrib` values of the two adjacent $1$-runs at $r$ and $s$. -/
theorem zeroRun_dominated_of_consecutive {n d c D h q u r s : ℕ} (hd : d = h * D) (hh : h = 2 ^ c)
    (hD : Odd D) (hn : n = h * q + u) (hu : u < h) (hrs : r < s) (hsq : s ≤ q) (hDr : D ⪯₂ r)
    (hDs : D ⪯₂ s) (hgap : ∀ t, r < t → t < s → ¬ D ⪯₂ t) :
    runBsContrib n (h * (r + 1)) (h * s - 1) ≤
        max (n - h + 1 - (h - 1) * r) (q + (h - 1) * s) ∧
      runBsContrib n (h * (r + 1)) (h * s - 1) ≤
        max (runBsContrib n (h * r) (h * (r + 1) - 1))
          (runBsContrib n (h * s) (min n (h * (s + 1) - 1))) ∧
      IsMaxConstInterval (elemSymmSeq d) n (h * (r + 1)) (h * s - 1) := by
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hrs2 : r + 1 < s := lt_of_le_of_ne hrs fun heq ↦
    not_preceqTwo_add_one_of_preceqTwo hD hDr (heq ▸ hDs)
  set g := s - r - 1
  have hg1 : 1 ≤ g := by omega
  have hg_pos : 0 < h * g := Nat.mul_pos hpos hg1
  have hlen : h * s - 1 - h * (r + 1) + 1 = h * g := by
    have hs_eq : s = (r + 1) + g := by omega
    rw [hs_eq, Nat.mul_add, show h * (r + 1) + h * g - 1 - h * (r + 1) + 1 = h * g by
      have h1 : 1 ≤ h * g := hg_pos
      omega]
  have hZL_div : (n - h * (r + 1)) / (h * g) ≤ q - s + 1 := by
    refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hg_pos).mpr ?_)
    have hs_eq : s = r + 1 + g := by omega
    have hmul_qs : h * (q - s) ≤ h * (q - s) * g := Nat.le_mul_of_pos_right _ hg1
    have hmul_g : h ≤ h * g := Nat.le_mul_of_pos_right h hg1
    have h1 : n - h * (r + 1) = h * (q - s) + h * g + u := by
      have hle_rq : r + 1 ≤ q := by omega
      have hmul_le : h * (r + 1) ≤ h * q := Nat.mul_le_mul_left h hle_rq
      have hs_mul : h * q = h * (q - s) + h * (r + 1) + h * g := by
        calc
          h * q = h * ((q - s) + (r + 1 + g)) := by congr 1; omega
          _ = h * (q - s) + h * (r + 1) + h * g := by rw [Nat.mul_add, Nat.mul_add]; ring
      omega
    have h2 : (q - s + 2) * (h * g) = h * (q - s) * g + 2 * (h * g) := by ring
    nlinarith
  have hZL : h * (r + 1) + (n - h * (r + 1)) / (h * g) ≤ q + (h - 1) * s := by
    rw [Nat.sub_one_mul]
    have hle_hs : s ≤ h * s := Nat.le_mul_of_pos_left s hpos
    have hmul_g : h ≤ h * g := Nat.le_mul_of_pos_right h hg1
    have hhs_eq : h * s = h * (r + 1) + h * g := by
      calc
        h * s = h * ((r + 1) + g) := by congr 1; omega
        _ = h * (r + 1) + h * g := Nat.mul_add _ _ _
    omega
  have hZR_div : (h * s - 1) / (h * g) ≤ r + h * g := by
    have h1 : (h * s - 1) / (h * g) ≤ (h * s - 1) / h :=
      Nat.div_le_div_left (Nat.le_mul_of_pos_right h hg1) hpos
    have hs1 : 1 ≤ s := Nat.zero_lt_of_lt hrs
    have hsplit : h * s - 1 = h * (s - 1) + (h - 1) := by
      calc
        h * s - 1 = h * ((s - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hs1]
        _ = h * (s - 1) + h - 1 := by rw [Nat.mul_add, mul_one]
        _ = h * (s - 1) + (h - 1) := by omega
    have h2 : (h * s - 1) / h = s - 1 := by
      rw [hsplit, Nat.mul_add_div hpos, Nat.div_eq_of_lt (Nat.sub_lt hpos Nat.zero_lt_one),
        add_zero]
    have h3 : s - 1 = r + g := by omega
    have hg_le : g ≤ h * g := Nat.le_mul_of_pos_left g hpos
    omega
  have hZR : n - (h * s - 1) + (h * s - 1) / (h * g) ≤ n - h + 1 - (h - 1) * r := by
    rw [Nat.sub_one_mul]
    have hle_hr : r ≤ h * r := Nat.le_mul_of_pos_left r hpos
    have hsq_mul : h * s ≤ h * q := Nat.mul_le_mul_left h hsq
    have hs1 : 1 ≤ h * s := Nat.mul_pos hpos (Nat.zero_lt_of_lt hrs)
    have hhs_eq : h * s = h * r + h + h * g := by
      calc
        h * s = h * (r + 1 + g) := by congr 1; omega
        _ = h * r + h + h * g := by rw [Nat.mul_add, Nat.mul_add, mul_one]
    omega
  have hdom : runBsContrib n (h * (r + 1)) (h * s - 1) ≤
      max (n - h + 1 - (h - 1) * r) (q + (h - 1) * s) := by
    rw [runBsContrib_def, hlen]
    exact max_le (hZL.trans (le_max_right _ _)) (hZR.trans (le_max_left _ _))
  refine ⟨hdom, hdom.trans (max_le ?_ ?_),
    isMaxConstInterval_elemSymmSeq_internal_zero hd hh hD hn hu hrs hsq hDr hDs hgap⟩
  · have hrq : r < q := lt_of_lt_of_le hrs hsq
    rw [runBsContrib_complete_one_eq hh hn hu hrq]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · rcases lt_or_eq_of_le hsq with hlt | rfl
    · have hmin : min n (h * (s + 1) - 1) = h * (s + 1) - 1 := by
        have hmul : h * (s + 1) ≤ h * q := Nat.mul_le_mul_left h hlt
        exact min_eq_right (by omega)
      rw [hmin, runBsContrib_complete_one_eq hh hn hu hlt]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · have hmin : min n (h * (s + 1) - 1) = n := by
        have hmul : n < h * (s + 1) := by
          rw [hn, Nat.mul_add, mul_one]
          omega
        exact min_eq_left (by omega)
      rw [hmin]
      conv_rhs =>
        arg 2
        rw [runBsContrib_def, Nat.sub_self, zero_add, Nat.div_eq_of_lt (Nat.lt_succ_self _),
          add_zero]
      have hq_eq : s + (h - 1) * s = h * s := by
        rw [Nat.sub_one_mul]
        have hle : s ≤ h * s := Nat.le_mul_of_pos_left s hpos
        omega
      rw [hq_eq]
      exact (le_max_left _ _).trans (le_max_right _ _)

end RunFormula

/-! ### Final-Run Candidate, Endpoint Case, and Explicit Four-Candidate Formula -/

section FinalCandidateAndExplicit

/-- Final-run block-sensitivity candidate $E_{n,d}$: when $D \preceq_2 q$ (final $1$-run
$[h q, n]$ of length $u + 1$), $\max\{h q, \lfloor n / (u + 1) \rfloor\}$; when $D \npreceq_2 q$
(final $0$-run $[A, n]$ starting at $A = h(R_D(q) + 1)$), $\max\{A, \lfloor n / (n - A + 1)
\rfloor\}$. -/
def finalRunCandidate (n d : ℕ) : ℕ :=
  let h := dyadicPow d
  let D := oddPart d
  let q := n / h
  let u := n % h
  if D ⪯₂ q then max (h * q) (n / (u + 1))
  else
    let A := h * (lastSupermask D q + 1)
    max A (n / (n - A + 1))

/-- Definitional expansion of `BooleanFunction.ElemSymm.finalRunCandidate`. -/
theorem finalRunCandidate_def (n d : ℕ) :
    finalRunCandidate n d =
      let h := dyadicPow d
      let D := oddPart d
      let q := n / h
      let u := n % h
      if D ⪯₂ q then max (h * q) (n / (u + 1))
      else
        let A := h * (lastSupermask D q + 1)
        max A (n / (n - A + 1)) :=
  rfl

/-- Parameterized evaluation of `BooleanFunction.ElemSymm.finalRunCandidate` under a dyadic
decomposition $d = h D$ ($h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$). -/
theorem finalRunCandidate_eq_of_decomp {n d c D h q u : ℕ} (hd : d = h * D) (hh : h = 2 ^ c)
    (hD : Odd D) (hn : n = h * q + u) (hu : u < h) :
    finalRunCandidate n d =
      if D ⪯₂ q then max (h * q) (n / (u + 1))
      else
        max (h * (lastSupermask D q + 1)) (n / (n - h * (lastSupermask D q + 1) + 1)) := by
  obtain ⟨hh_dy, hD_odd, hq, hu_mod⟩ := dyadic_decomp_params hd hh hD hn hu
  rw [finalRunCandidate_def]
  dsimp only
  rw [hh_dy, hD_odd, hq, hu_mod]

/-- Identification of `BooleanFunction.ElemSymm.finalRunCandidate` with `runBsContrib` of the
final maximal constant interval $[A_{\mathrm{final}}, n]$ for $1 \le d \le n$. -/
theorem finalRunCandidate_eq_runBsContrib {n d c D h q u : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u) (hu : u < h) :
    IsMaxConstInterval (elemSymmSeq d) n
        (if D ⪯₂ q then h * q else h * (lastSupermask D q + 1)) n ∧
      finalRunCandidate n d =
        runBsContrib n (if D ⪯₂ q then h * q else h * (lastSupermask D q + 1)) n := by
  obtain ⟨hh_dy, hD_odd, hq, _⟩ := dyadic_decomp_params hd hh hD hn hu
  have hDq_le : D ≤ q := by
    rw [← hD_odd, ← hq, ← hh_dy]
    exact div_dyadicPow_ge_oddPart hdn
  refine ⟨?_, ?_⟩
  · by_cases hDq : D ⪯₂ q
    · rw [ite_eq_left hDq]
      exact (isMaxConstInterval_elemSymmSeq_iff hd1 hdn hd hh hD hn hu).mpr
        (Or.inr (Or.inr (Or.inl ⟨hDq, rfl, rfl⟩)))
    · rw [ite_eq_right hDq]
      refine (isMaxConstInterval_elemSymmSeq_iff hd1 hdn hd hh hD hn hu).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨lastSupermask D q, hDq, lastSupermask_le D q,
          preceqTwo_lastSupermask hDq_le, fun t hrt htq htD ↦ ?_, rfl, rfl⟩))))
      have hle := le_lastSupermask_of_preceqTwo htq htD
      omega
  · rw [finalRunCandidate_eq_of_decomp hd hh hD hn hu]
    split_ifs with hDq
    · rw [runBsContrib_def, Nat.sub_self, zero_add, Nat.div_eq_of_lt (Nat.lt_succ_self _),
        add_zero]
      have hsub : n - h * q = u := by omega
      rw [hsub]
    · rw [runBsContrib_def, Nat.sub_self, zero_add, Nat.div_eq_of_lt (Nat.lt_succ_self _),
        add_zero]

/-- Endpoint case $d = n$: for every $n \ge 1$, $\mathrm{bs}(\sigma_{n,n}) = n$. -/
theorem blockSensitivity_elemSymmBool_self {n : ℕ} (hn : 1 ≤ n) :
    blockSensitivity (elemSymmBool n n) = n := by
  have hpt : pointwiseSensitivity (elemSymmBool n n) (weightVec n n) = n := by
    have hw : (boolSupport (weightVec n n)).card = n := card_boolSupport_weightVec_of_le le_rfl
    have hne : elemSymmSeq n n ≠ elemSymmSeq n (n - 1) := by
      rw [elemSymmSeq_self, elemSymmSeq_eq_false_of_lt (Nat.sub_lt hn Nat.zero_lt_one)]
      decide
    rw [pointwiseSensitivity_elemSymmBool, hw, ite_eq_left ⟨hn, hne⟩,
      ite_eq_right (fun h ↦ (Nat.lt_irrefl n) h.1), add_zero]
  have hge := pointwiseSensitivity_le_booleanSensitivity (elemSymmBool n n) (weightVec n n)
  rw [hpt] at hge
  have hs_eq : booleanSensitivity (elemSymmBool n n) = n :=
    le_antisymm (by simpa [Fintype.card_fin] using booleanSensitivity_le (elemSymmBool n n)) hge
  have h1 := booleanSensitivity_le_blockSensitivity (elemSymmBool n n)
  have h2 : blockSensitivity (elemSymmBool n n) ≤ n := by
    simpa [Fintype.card_fin] using blockSensitivity_le_card (elemSymmBool n n)
  omega

/-- **Explicit block sensitivity for arbitrary degree (parameterized dyadic form)**: for
$1 \le d \le n$ with $d = h D$ ($h = 2^c$, $D$ odd) and $n = h q + u$ ($u < h$),
$\mathrm{bs}(\sigma_{n,d}) = \max\{I, E_{n,d}\}$ when $q = D$, and
$\max\{I, E_{n,d}, P, Q\}$ when $q > D$, where $I = n - d + 1$, $E_{n,d} =
\mathrm{finalRunCandidate}\,n\,d$, $\rho = R_D(q - 1)$, $P = n - h + 1 - (h - 1) D$, and
$Q = q + (h - 1) \rho$. -/
theorem blockSensitivity_elemSymmBool_of_decomp {n d c D h q u : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u) (hu : u < h) :
    blockSensitivity (elemSymmBool n d) =
      let I := n - d + 1
      let E := finalRunCandidate n d
      if q = D then max I E
      else
        let ρ := lastSupermask D (q - 1)
        let P := n - h + 1 - (h - 1) * D
        let Q := q + (h - 1) * ρ
        max (max I E) (max P Q) := by
  obtain ⟨hh_dy, hD_odd, hq, _⟩ := dyadic_decomp_params hd hh hD hn hu
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hDq_le : D ≤ q := by
    rw [← hD_odd, ← hq, ← hh_dy]
    exact div_dyadicPow_ge_oddPart hdn
  have hupper := (blockSensitivity_elemSymmBool_le_iff hd1 hdn hd hh hD hn hu).mp le_rfl
  have hinit_le : n - d + 1 ≤ blockSensitivity (elemSymmBool n d) := by
    rw [← runBsContrib_initial_eq hd1 hdn]
    exact hupper.1
  have hE_le : finalRunCandidate n d ≤ blockSensitivity (elemSymmBool n d) := by
    rw [(finalRunCandidate_eq_runBsContrib hd1 hdn hd hh hD hn hu).2]
    split_ifs with hDq
    · exact hupper.2.2.1 hDq
    · exact hupper.2.2.2.1 (lastSupermask D q) hDq (lastSupermask_le D q)
        (preceqTwo_lastSupermask hDq_le) fun t hrt htq htD ↦ by
          have hle := le_lastSupermask_of_preceqTwo htq htD
          omega
  by_cases hqD : q = D
  · rw [ite_eq_left hqD]
    refine le_antisymm ?_ (max_le hinit_le hE_le)
    refine (blockSensitivity_elemSymmBool_le_iff hd1 hdn hd hh hD hn hu).mpr
      ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [runBsContrib_initial_eq hd1 hdn]
      exact le_max_left _ _
    · intro r hr hDr
      have hDr_le : D ≤ r := preceqTwo_le hDr
      omega
    · intro hDq
      have hE_eq := (finalRunCandidate_eq_runBsContrib hd1 hdn hd hh hD hn hu).2
      rw [ite_eq_left hDq] at hE_eq
      rw [← hE_eq]
      exact le_max_right _ _
    · intro r hDq _ hDr _
      exfalso
      exact hDq (hqD.symm ▸ preceqTwo_refl D)
    · intro r s hrs hsq hDr _ _
      have hDr_le : D ≤ r := preceqTwo_le hDr
      omega
  · rw [ite_eq_right hqD]
    have hDq_lt : D < q := lt_of_le_of_ne hDq_le (Ne.symm hqD)
    have hD_comp : runBsContrib n (h * D) (h * (D + 1) - 1) ≤
        blockSensitivity (elemSymmBool n d) :=
      hupper.2.1 D hDq_lt (preceqTwo_refl D)
    rw [runBsContrib_complete_one_eq hh hn hu hDq_lt] at hD_comp
    have hP_le : n - h + 1 - (h - 1) * D ≤ blockSensitivity (elemSymmBool n d) :=
      (le_max_right _ _).trans hD_comp
    have hDq1 : D ≤ q - 1 := by omega
    have hρ_lt : lastSupermask D (q - 1) < q := by
      have h1 := lastSupermask_le D (q - 1)
      omega
    have hρ_comp : runBsContrib n (h * lastSupermask D (q - 1))
        (h * (lastSupermask D (q - 1) + 1) - 1) ≤ blockSensitivity (elemSymmBool n d) :=
      hupper.2.1 _ hρ_lt (preceqTwo_lastSupermask hDq1)
    rw [runBsContrib_complete_one_eq hh hn hu hρ_lt] at hρ_comp
    have hQ_le : q + (h - 1) * lastSupermask D (q - 1) ≤ blockSensitivity (elemSymmBool n d) :=
      (le_max_left _ _).trans hρ_comp
    refine le_antisymm ?_ (max_le (max_le hinit_le hE_le) (max_le hP_le hQ_le))
    refine (blockSensitivity_elemSymmBool_le_iff hd1 hdn hd hh hD hn hu).mpr
      ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [runBsContrib_initial_eq hd1 hdn]
      exact (le_max_left _ _).trans (le_max_left _ _)
    · intro r hr hDr
      rw [runBsContrib_complete_one_eq hh hn hu hr]
      have hrD : D ≤ r := preceqTwo_le hDr
      have hrρ : r ≤ lastSupermask D (q - 1) := le_lastSupermask_of_preceqTwo (by omega) hDr
      have h1 : q + (h - 1) * r ≤ q + (h - 1) * lastSupermask D (q - 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hrρ) q
      have h2 : n - h + 1 - (h - 1) * r ≤ n - h + 1 - (h - 1) * D :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hrD) _
      exact max_le (h1.trans ((le_max_right _ _).trans (le_max_right _ _)))
        (h2.trans ((le_max_left _ _).trans (le_max_right _ _)))
    · intro hDq
      have hE_eq := (finalRunCandidate_eq_runBsContrib hd1 hdn hd hh hD hn hu).2
      rw [ite_eq_left hDq] at hE_eq
      rw [← hE_eq]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · intro r hDq hrq hDr hmax
      have hr_eq : r = lastSupermask D q := by
        refine le_antisymm (le_lastSupermask_of_preceqTwo hrq hDr) ?_
        by_contra! hlt
        exact hmax (lastSupermask D q) hlt (lastSupermask_le D q) (preceqTwo_lastSupermask hDq_le)
      subst hr_eq
      have hE_eq := (finalRunCandidate_eq_runBsContrib hd1 hdn hd hh hD hn hu).2
      rw [ite_eq_right hDq] at hE_eq
      rw [← hE_eq]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · intro r s hrs hsq hDr hDs hgap
      have hdom := (zeroRun_dominated_of_consecutive hd hh hD hn hu hrs hsq hDr hDs hgap).1
      refine hdom.trans (max_le ?_ ?_)
      · have hrD : D ≤ r := preceqTwo_le hDr
        have h2 : n - h + 1 - (h - 1) * r ≤ n - h + 1 - (h - 1) * D :=
          Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hrD) _
        exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
      · rcases lt_or_eq_of_le hsq with hslt | hs_eq
        · have hsρ : s ≤ lastSupermask D (q - 1) :=
            le_lastSupermask_of_preceqTwo (by omega) hDs
          have h1 : q + (h - 1) * s ≤ q + (h - 1) * lastSupermask D (q - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hsρ) q
          exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
        · subst hs_eq
          have hq_eq : s + (h - 1) * s = h * s := by
            rw [Nat.sub_one_mul]
            have hle : s ≤ h * s := Nat.le_mul_of_pos_left s hpos
            omega
          have hE_ge : h * s ≤ finalRunCandidate n d := by
            rw [finalRunCandidate_eq_of_decomp hd hh hD hn hu, ite_eq_left hDs]
            exact le_max_left _ _
          rw [hq_eq]
          exact hE_ge.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- **Explicit block sensitivity for arbitrary degree (canonical dyadic form)**: for $1 \le d \le n$
with $h = \mathrm{dyadicPow}(d)$, $D = \mathrm{oddPart}(d)$, and $q = \lfloor n / h \rfloor$,
`blockSensitivity (elemSymmBool n d)` equals `max (n - d + 1) (finalRunCandidate n d)` when
$q = D$, and `max (max (n - d + 1) (finalRunCandidate n d)) (max (n - h + 1 - (h - 1) * D)
(q + (h - 1) * lastSupermask D (q - 1)))` when $q > D$. -/
theorem blockSensitivity_elemSymmBool {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    blockSensitivity (elemSymmBool n d) =
      if n / dyadicPow d = oddPart d then
        max (n - d + 1) (finalRunCandidate n d)
      else
        max (max (n - d + 1) (finalRunCandidate n d))
          (max (n - dyadicPow d + 1 - (dyadicPow d - 1) * oddPart d)
            (n / dyadicPow d + (dyadicPow d - 1) *
              lastSupermask (oddPart d) (n / dyadicPow d - 1))) :=
  blockSensitivity_elemSymmBool_of_decomp hd1 hdn (dyadicPow_mul_oddPart_eq d).symm rfl
    (odd_oddPart (by omega)) (Nat.div_add_mod n (dyadicPow d)).symm
    (Nat.mod_lt n (dyadicPow_pos d))

end FinalCandidateAndExplicit

/-! ### Odd-Degree Corollary, Equality vs. Separation, and Simplifications -/

section EqualitySeparationAndSimplifications

/-- **Odd-degree block sensitivity**: for odd $d$ with $1 \le d \le n$,
$\mathrm{bs}(\sigma_{n,d}) = n$. -/
theorem blockSensitivity_elemSymmBool_odd {n d : ℕ} (hd : Odd d) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    blockSensitivity (elemSymmBool n d) = n := by
  have hs := booleanSensitivity_elemSymmBool_odd hd hd1 hdn
  have h1 := booleanSensitivity_le_blockSensitivity (elemSymmBool n d)
  have h2 : blockSensitivity (elemSymmBool n d) ≤ n := by
    simpa [Fintype.card_fin] using blockSensitivity_le_card (elemSymmBool n d)
  omega

/-- **Equality vs. strict separation (parameterized dyadic form)**: for even $d = h D$ with
$2 \le d \le n$, $h = 2^c$, $D$ odd, and $n = h q + u$ ($u < h$), let
$S = \max(n - d + 1,\, h \min(q, R_D(q) + 1)) = s(\sigma_{n,d})$,
$E = \mathrm{finalRunCandidate}\,n\,d$, $P = n - h + 1 - (h - 1) D$, and
$Q = q + (h - 1) R_D(q - 1)$. Then $s(\sigma_{n,d}) < \mathrm{bs}(\sigma_{n,d})$ if and only if
$S < E \lor (D < q \land (S < P \lor S < Q))$. -/
theorem booleanSensitivity_lt_blockSensitivity_iff_of_decomp {n d c D h q u : ℕ} (he : Even d)
    (hd2 : 2 ≤ d) (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D)
    (hn : n = h * q + u) (hu : u < h) :
    booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d) ↔
      let S := max (n - d + 1) (h * min q (lastSupermask D q + 1))
      let E := finalRunCandidate n d
      let P := n - h + 1 - (h - 1) * D
      let Q := q + (h - 1) * lastSupermask D (q - 1)
      S < E ∨ (D < q ∧ (S < P ∨ S < Q)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hh_dy, hD_odd, hq, _⟩ := dyadic_decomp_params hd hh hD hn hu
  have hDq_le : D ≤ q := by
    rw [← hD_odd, ← hq, ← hh_dy]
    exact div_dyadicPow_ge_oddPart hdn
  rw [booleanSensitivity_elemSymmBool_even_of_decomp he hd2 hdn hd hh hD hn hu,
    blockSensitivity_elemSymmBool_of_decomp hd1 hdn hd hh hD hn hu]
  dsimp only
  by_cases hqD : q = D
  · rw [ite_eq_left hqD]
    have hlt_iff : ¬ (D < q) := by omega
    have hnot_I : ¬ (max (n - d + 1) (h * min q (lastSupermask D q + 1)) < n - d + 1) := by
      exact not_lt_of_ge (le_max_left _ _)
    rw [lt_max_iff]
    tauto
  · rw [ite_eq_right hqD]
    have hDq_lt : D < q := lt_of_le_of_ne hDq_le (Ne.symm hqD)
    have hnot_I : ¬ (max (n - d + 1) (h * min q (lastSupermask D q + 1)) < n - d + 1) := by
      exact not_lt_of_ge (le_max_left _ _)
    rw [lt_max_iff, lt_max_iff, lt_max_iff]
    tauto

/-- **Equality vs. strict separation (equality characterization, parameterized dyadic form)**:
for even $d = h D$ with $2 \le d \le n$, $h = 2^c$, $D$ odd, and $n = h q + u$ ($u < h$),
$s(\sigma_{n,d}) = \mathrm{bs}(\sigma_{n,d})$ if and only if
$E \le S \land (D < q \to P \le S \land Q \le S)$. -/
theorem booleanSensitivity_eq_blockSensitivity_iff_of_decomp {n d c D h q u : ℕ} (he : Even d)
    (hd2 : 2 ≤ d) (hdn : d ≤ n) (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D)
    (hn : n = h * q + u) (hu : u < h) :
    booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ↔
      let S := max (n - d + 1) (h * min q (lastSupermask D q + 1))
      let E := finalRunCandidate n d
      let P := n - h + 1 - (h - 1) * D
      let Q := q + (h - 1) * lastSupermask D (q - 1)
      E ≤ S ∧ (D < q → P ≤ S ∧ Q ≤ S) := by
  have hle := booleanSensitivity_le_blockSensitivity (elemSymmBool n d)
  have hlt := booleanSensitivity_lt_blockSensitivity_iff_of_decomp he hd2 hdn hd hh hD hn hu
  have heq_iff : booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ↔
      ¬ (booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d)) := by
    omega
  rw [heq_iff, hlt]
  dsimp only
  omega

/-- **Equality vs. strict separation (canonical dyadic form)**: for even $d$ with $2 \le d \le n$,
`booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d)` holds if and only
if the canonical candidates `E`, `P`, or `Q` exceed `S = s(elemSymmBool n d)`. -/
theorem booleanSensitivity_lt_blockSensitivity_iff {n d : ℕ} (he : Even d) (hd2 : 2 ≤ d)
    (hdn : d ≤ n) :
    booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d) ↔
      let h := dyadicPow d
      let D := oddPart d
      let q := n / h
      let S := max (n - d + 1) (h * min q (lastSupermask D q + 1))
      let E := finalRunCandidate n d
      let P := n - h + 1 - (h - 1) * D
      let Q := q + (h - 1) * lastSupermask D (q - 1)
      S < E ∨ (D < q ∧ (S < P ∨ S < Q)) :=
  booleanSensitivity_lt_blockSensitivity_iff_of_decomp he hd2 hdn
    (dyadicPow_mul_oddPart_eq d).symm rfl (odd_oddPart (by omega))
    (Nat.div_add_mod n (dyadicPow d)).symm (Nat.mod_lt n (dyadicPow_pos d))

/-- **Equality vs. strict separation (equality characterization, canonical dyadic form)**: for
even $d$ with $2 \le d \le n$, $s(\sigma_{n,d}) = \mathrm{bs}(\sigma_{n,d})$ if and only if
every applicable block-sensitivity candidate is at most $S = s(\sigma_{n,d})$. -/
theorem booleanSensitivity_eq_blockSensitivity_iff {n d : ℕ} (he : Even d) (hd2 : 2 ≤ d)
    (hdn : d ≤ n) :
    booleanSensitivity (elemSymmBool n d) = blockSensitivity (elemSymmBool n d) ↔
      let h := dyadicPow d
      let D := oddPart d
      let q := n / h
      let S := max (n - d + 1) (h * min q (lastSupermask D q + 1))
      let E := finalRunCandidate n d
      let P := n - h + 1 - (h - 1) * D
      let Q := q + (h - 1) * lastSupermask D (q - 1)
      E ≤ S ∧ (D < q → P ≤ S ∧ Q ≤ S) :=
  booleanSensitivity_eq_blockSensitivity_iff_of_decomp he hd2 hdn
    (dyadicPow_mul_oddPart_eq d).symm rfl (odd_oddPart (by omega))
    (Nat.div_add_mod n (dyadicPow d)).symm (Nat.mod_lt n (dyadicPow_pos d))

/-- **First $1$-run vs. initial-run simplification**: when $d = h D$ ($h = 2^c$, $D$ odd),
$n = h q + u$, and $D < q$, we have $P - I = D - h$ in $\mathbb{Z}$, so $I < P \iff h < D$. -/
theorem first_one_run_sub_initial_eq {n d c D h q u : ℕ} (hd : d = h * D) (hh : h = 2 ^ c)
    (hD : Odd D) (hn : n = h * q + u) (hDq : D < q) :
    (((n - h + 1 - (h - 1) * D : ℕ) : ℤ) - ((n - d + 1 : ℕ) : ℤ) = (D : ℤ) - (h : ℤ)) ∧
      (n - d + 1 < n - h + 1 - (h - 1) * D ↔ h < D) := by
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hDpos : 0 < D := hD.pos
  have hd_add : d + h ≤ n := by
    have hmul : h * (D + 1) ≤ h * q := Nat.mul_le_mul_left h hDq
    rw [Nat.mul_add, mul_one, ← hd] at hmul
    omega
  have hsub_le : (h - 1) * D ≤ n - h + 1 := by
    rw [Nat.sub_one_mul]
    have h1 : D ≤ h * D := Nat.le_mul_of_pos_left D hpos
    omega
  have hle_hn : h ≤ n := le_trans (Nat.le_add_left h d) hd_add
  have hle_dn : d ≤ n := le_trans (Nat.le_add_right d h) hd_add
  have hdiff : ((n - h + 1 - (h - 1) * D : ℕ) : ℤ) - ((n - d + 1 : ℕ) : ℤ) =
      (D : ℤ) - (h : ℤ) := by
    zify [hsub_le, hle_hn, hle_dn]
    have hd_z : (d : ℤ) = (h : ℤ) * (D : ℤ) := by exact_mod_cast hd
    rw [Nat.cast_sub (by omega : 1 ≤ h)]
    push_cast
    linarith
  refine ⟨hdiff, ?_⟩
  zify [hsub_le, hle_hn, hle_dn]
  omega

/-- **Final-run bound when $D \preceq_2 q$**: under $d = h D$ ($h = 2^c$, $D$ odd),
$n = h q + u$ ($u < h$), $d \le n$, and $D \preceq_2 q$, the final-run candidate satisfies
`finalRunCandidate n d ≤ h * q` and `finalRunCandidate n d ≤ booleanSensitivity (elemSymmBool n d)`.
-/
theorem finalRunCandidate_le_mul_of_preceqTwo {n d c D h q u : ℕ} (hdn : d ≤ n)
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u) (hu : u < h)
    (hDq : D ⪯₂ q) :
    finalRunCandidate n d ≤ h * q ∧
      finalRunCandidate n d ≤ booleanSensitivity (elemSymmBool n d) := by
  have hdiv_le : n / (u + 1) ≤ h * q := by
    refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.succ_pos u)).mpr ?_)
    have hmul : (h * q + 1) * (u + 1) = h * q * u + h * q + u + 1 := by ring
    have hnonneg : 0 ≤ h * q * u := Nat.zero_le _
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one]
    omega
  have hE_le : finalRunCandidate n d ≤ h * q := by
    rw [finalRunCandidate_eq_of_decomp hd hh hD hn hu, ite_eq_left hDq]
    exact max_le le_rfl hdiv_le
  refine ⟨hE_le, hE_le.trans ?_⟩
  rcases Nat.even_or_odd d with he | hd_odd
  · have hd2 : 2 ≤ d := by
      obtain ⟨k, hk⟩ := he
      have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
      have hd1 : 1 ≤ d := hd ▸ Nat.mul_pos hpos hD.pos
      omega
    rw [booleanSensitivity_elemSymmBool_of_preceqTwo he hd2 hdn hd hh hD hn hu (Or.inl hDq)]
    exact le_max_right _ _
  · have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
    have hc0 : c = 0 := by
      by_contra hne
      have h2d : 2 ∣ d := by
        rw [hd, hh]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 hne) D
      exact Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr h2d)
    have hh1 : h = 1 := by rw [hh, hc0, pow_zero]
    have hu0 : u = 0 := by omega
    have hd1 : 1 ≤ d := hd_odd.pos
    rw [booleanSensitivity_elemSymmBool_odd hd_odd hd1 hdn]
    omega

/-- **Final-run simplification when $D \npreceq_2 q$**: under $d = h D$ ($h = 2^c$, $D$ odd),
$n = h q + u$ ($u < h$), $d \le n$, and $D \npreceq_2 q$, `finalRunCandidate n d` equals its left
branch $h (R_D(q) + 1) = h \tau_D(q)$. -/
theorem finalRunCandidate_eq_left_of_not_preceqTwo {n d c D h q u : ℕ} (hdn : d ≤ n)
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u) (hu : u < h)
    (hDq : ¬ D ⪯₂ q) :
    finalRunCandidate n d = h * (lastSupermask D q + 1) := by
  obtain ⟨hh_dy, hD_odd, hq, _⟩ := dyadic_decomp_params hd hh hD hn hu
  have hDq_le : D ≤ q := by
    rw [← hD_odd, ← hq, ← hh_dy]
    exact div_dyadicPow_ge_oddPart hdn
  have hr_lt : lastSupermask D q < q := lastSupermask_lt_of_not_preceqTwo hDq hD hDq_le
  set A := h * (lastSupermask D q + 1)
  have hA_le : A ≤ n := by
    have h1 : h * (lastSupermask D q + 1) ≤ h * q := Nat.mul_le_mul_left h hr_lt
    omega
  have hdiv_le : n / (n - A + 1) ≤ A := by
    refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr ?_)
    have hmul : (A + 1) * (n - A + 1) = A * (n - A) + n + 1 := by
      calc
        (A + 1) * (n - A + 1) = A * (n - A) + (A + (n - A)) + 1 := by ring
        _ = A * (n - A) + n + 1 := by rw [Nat.add_sub_cancel' hA_le]
    nlinarith
  rw [finalRunCandidate_eq_of_decomp hd hh hD hn hu, ite_eq_right hDq]
  exact max_eq_left hdiv_le

/-- **Universal domination of the final-run candidate by sensitivity**: for every $1 \le d \le n$,
`finalRunCandidate n d ≤ booleanSensitivity (elemSymmBool n d)`. -/
theorem finalRunCandidate_le_booleanSensitivity {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    finalRunCandidate n d ≤ booleanSensitivity (elemSymmBool n d) := by
  set h := dyadicPow d
  set D := oddPart d
  set q := n / h
  set u := n % h
  have hd : d = h * D := (dyadicPow_mul_oddPart_eq d).symm
  have hD : Odd D := odd_oddPart (by omega)
  have hn : n = h * q + u := (Nat.div_add_mod n h).symm
  have hu : u < h := Nat.mod_lt n (dyadicPow_pos d)
  by_cases hDq : D ⪯₂ q
  · exact (finalRunCandidate_le_mul_of_preceqTwo hdn hd rfl hD hn hu hDq).2
  · rw [finalRunCandidate_eq_left_of_not_preceqTwo hdn hd rfl hD hn hu hDq]
    have hDq_le : D ≤ q := div_dyadicPow_ge_oddPart hdn
    have hr_lt : lastSupermask D q < q := lastSupermask_lt_of_not_preceqTwo hDq hD hDq_le
    rcases Nat.even_or_odd d with he | hd_odd
    · have hd2 : 2 ≤ d := by
        obtain ⟨k, hk⟩ := he
        omega
      rw [booleanSensitivity_elemSymmBool_even he hd2 hdn]
      have hmin : min q (lastSupermask D q + 1) = lastSupermask D q + 1 := min_eq_right hr_lt
      exact (le_of_eq (by dsimp only [h, D, q]; rw [hmin])).trans (le_max_right _ _)
    · rw [booleanSensitivity_elemSymmBool_odd hd_odd hd1 hdn]
      have hh1 : h = 1 := dyadicPow_eq_one_of_odd hd_odd
      have hq_eq : q = n := by dsimp only [q]; rw [hh1, Nat.div_one]
      have hmul : h * (lastSupermask D q + 1) ≤ h * q := Nat.mul_le_mul_left h hr_lt
      omega

/-- **Last $1$-run vs. last-transition simplification**: when $h = 2^c$, $D$ is odd, $D \le q$,
and $D \npreceq_2 q$, writing $\rho = R_D(q - 1)$ and $\tau = \tau_D(q)$, we have
$Q - h \tau = q - \rho - h$ in $\mathbb{Z}$, so $h \tau < Q \iff h < q - \rho$. -/
theorem last_one_run_sub_last_transition_eq {c D h q : ℕ} (hh : h = 2 ^ c) (hD : Odd D)
    (hDq_le : D ≤ q) (hDq_not : ¬ D ⪯₂ q) :
    (((q + (h - 1) * lastSupermask D (q - 1) : ℕ) : ℤ) -
        ((h * lastTransition D q : ℕ) : ℤ) =
        (q : ℤ) - (lastSupermask D (q - 1) : ℤ) - (h : ℤ)) ∧
      (h * lastTransition D q < q + (h - 1) * lastSupermask D (q - 1) ↔
        h < q - lastSupermask D (q - 1)) := by
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hr_eq : lastSupermask D q = lastSupermask D (q - 1) :=
    lastSupermask_eq_lastSupermask_pred hD hDq_le hDq_not
  have hr_lt : lastSupermask D q < q := lastSupermask_lt_of_not_preceqTwo hDq_not hD hDq_le
  have hτ_eq : lastTransition D q = lastSupermask D (q - 1) + 1 := by
    rw [lastTransition_eq_min hD hDq_le, min_eq_right hr_lt, hr_eq]
  have hdiff : (((q + (h - 1) * lastSupermask D (q - 1) : ℕ) : ℤ) -
      ((h * lastTransition D q : ℕ) : ℤ) =
      (q : ℤ) - (lastSupermask D (q - 1) : ℤ) - (h : ℤ)) := by
    rw [hτ_eq]
    push_cast
    rw [Nat.cast_sub hpos]
    push_cast
    ring
  refine ⟨hdiff, ?_⟩
  have hρ_le : lastSupermask D (q - 1) ≤ q := (hr_eq ▸ hr_lt).le
  zify [hρ_le]
  omega

end EqualitySeparationAndSimplifications

/-! ### Infinite Growing-Degree Separation Family and Concrete Witnesses -/

section GrowingFamilyAndWitnesses

private lemma preceqTwo_two_pow_sub_one_iff {k r : ℕ} :
    2 ^ k - 1 ⪯₂ r ↔ r % 2 ^ k = 2 ^ k - 1 := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hbit : ∀ i : ℕ, (2 ^ k - 1).testBit i = true →
      ((r % 2 ^ k).testBit i ↔ r.testBit i) := by
    intro i hi
    have hik : i < k := by
      by_contra hge
      have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_gt hge)
      have hlt : 2 ^ k - 1 < 2 ^ i := by omega
      rw [Nat.testBit_lt_two_pow hlt] at hi
      exact Bool.false_ne_true hi
    rw [Nat.testBit_mod_two_pow, decide_eq_true hik, Bool.true_and]
  constructor
  · intro hr
    have hpre_mod : 2 ^ k - 1 ⪯₂ r % 2 ^ k := by
      rw [preceqTwo_iff]
      intro i hi
      exact (hbit i hi).mpr (hr i hi)
    have hle := preceqTwo_le hpre_mod
    have hmod_lt : r % 2 ^ k < 2 ^ k := Nat.mod_lt r hpos
    omega
  · intro hmod
    rw [preceqTwo_iff]
    intro i hi
    exact (hbit i hi).mp (hmod ▸ hi)

/-- **Infinite growing-degree separation family**: for every integer $k \ge 2$, setting
$d_k = 2^{k+1} - 2$ and $n_k = 2^{k+1} + 4$ gives
$s(\sigma_{n_k, d_k}) = 2^{k+1} < 2^{k+1} + 1 = \mathrm{bs}(\sigma_{n_k, d_k})$. -/
theorem growing_separation_family {k : ℕ} (hk : 2 ≤ k) :
    let d := 2 ^ (k + 1) - 2
    let n := 2 ^ (k + 1) + 4
    booleanSensitivity (elemSymmBool n d) = 2 ^ (k + 1) ∧
      blockSensitivity (elemSymmBool n d) = 2 ^ (k + 1) + 1 ∧
      booleanSensitivity (elemSymmBool n d) < blockSensitivity (elemSymmBool n d) := by
  dsimp only
  set d := 2 ^ (k + 1) - 2
  set n := 2 ^ (k + 1) + 4
  set D := 2 ^ k - 1
  set q := 2 ^ k + 2
  have hpow_ge : 4 ≤ 2 ^ k := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  have hd_eq : d = 2 * D := by dsimp only [d, D]; omega
  have he : Even d := hd_eq ▸ even_two_mul D
  have hd2 : 2 ≤ d := by dsimp only [d]; omega
  have hdn : d ≤ n := by dsimp only [d, n]; omega
  have hD : Odd D := by
    have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hsub1 : 1 ≤ 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
    exact ⟨2 ^ (k - 1) - 1, by dsimp only [D]; omega⟩
  have hn_eq : n = 2 * q + 0 := by dsimp only [n, q]; omega
  have honly : ∀ r : ℕ, r ≤ q → D ⪯₂ r → r = D := by
    intro r hrq hDr
    have hDr_le : D ≤ r := preceqTwo_le hDr
    by_contra hne
    have hr_ge : 2 ^ k ≤ r := by
      dsimp only [D] at hDr_le hne
      omega
    have hr_lt : r - 2 ^ k < 2 ^ k := by
      dsimp only [q] at hrq
      omega
    have hmod : r % 2 ^ k = r - 2 ^ k := by
      have hsplit : r = 2 ^ k * 1 + (r - 2 ^ k) := by omega
      conv_lhs => rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hmod_eq : r % 2 ^ k = D := preceqTwo_two_pow_sub_one_iff.mp hDr
    dsimp only [D, q] at hmod_eq hpow_ge hrq
    omega
  have hnot_q : ¬ D ⪯₂ q := fun h ↦ by
    have heq := honly q le_rfl h
    dsimp only [D, q] at heq
    omega
  have hlast_q : lastSupermask D q = D := by
    refine le_antisymm ?_ (le_lastSupermask_self (by dsimp only [D, q]; omega))
    rw [lastSupermask_def]
    refine Finset.sup_le fun r hr ↦ ?_
    obtain ⟨hr_lt, hDr⟩ := Finset.mem_filter.mp hr
    exact (honly r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_lt)) hDr).le
  have hlast_q1 : lastSupermask D (q - 1) = D := by
    rw [← lastSupermask_eq_lastSupermask_pred hD (by dsimp only [D, q]; omega) hnot_q, hlast_q]
  have hs_eq : booleanSensitivity (elemSymmBool n d) = 2 ^ (k + 1) := by
    rw [booleanSensitivity_elemSymmBool_even_of_decomp (c := 1) he hd2 hdn hd_eq rfl hD hn_eq
        (by decide),
      hlast_q]
    have hmin : min q (D + 1) = 2 ^ k := by
      dsimp only [q, D]
      omega
    rw [hmin]
    have hle : n - d + 1 ≤ 2 * 2 ^ k := by
      dsimp only [n, d]
      omega
    rw [max_eq_right hle, ← hpow1]
  have hE_eq : finalRunCandidate n d = 2 ^ (k + 1) := by
    rw [finalRunCandidate_eq_left_of_not_preceqTwo (c := 1) hdn hd_eq rfl hD hn_eq (by decide)
        hnot_q,
      hlast_q]
    dsimp only [D]
    omega
  have hbs_eq : blockSensitivity (elemSymmBool n d) = 2 ^ (k + 1) + 1 := by
    rw [blockSensitivity_elemSymmBool_of_decomp (c := 1) (by omega) hdn hd_eq rfl hD hn_eq
        (by decide),
      ite_eq_right (by dsimp only [q, D]; omega)]
    dsimp only
    rw [hE_eq, hlast_q1]
    have hI : n - d + 1 = 7 := by dsimp only [n, d]; omega
    have hP : n - 2 + 1 - (2 - 1) * D = 2 ^ k + 4 := by dsimp only [n, D]; omega
    have hQ : q + (2 - 1) * D = 2 ^ (k + 1) + 1 := by dsimp only [q, D]; omega
    rw [hI, hP, hQ]
    omega
  exact ⟨hs_eq, hbs_eq, by omega⟩

/-- Concrete block-sensitivity and equality-vs.-separation witnesses:
$\mathrm{bs}(\sigma_{10,6}) = 8 = s(\sigma_{10,6})$,
$\mathrm{bs}(\sigma_{12,6}) = 9 > 8 = s(\sigma_{12,6})$,
$\mathrm{bs}(\sigma_{6,6}) = 6$, and $\mathrm{bs}(\sigma_{7,3}) = 7$. -/
theorem blockSensitivity_witness :
    booleanSensitivity (elemSymmBool 10 6) = 8 ∧
      blockSensitivity (elemSymmBool 10 6) = 8 ∧
      booleanSensitivity (elemSymmBool 10 6) = blockSensitivity (elemSymmBool 10 6) ∧
      booleanSensitivity (elemSymmBool 12 6) = 8 ∧
      blockSensitivity (elemSymmBool 12 6) = 9 ∧
      booleanSensitivity (elemSymmBool 12 6) < blockSensitivity (elemSymmBool 12 6) ∧
      blockSensitivity (elemSymmBool 6 6) = 6 ∧
      blockSensitivity (elemSymmBool 7 3) = 7 := by
  have hs10 : booleanSensitivity (elemSymmBool 10 6) = 8 := by
    simpa using booleanSensitivity_elemSymmBool_six (n := 10) (a := 1) (r := 2)
      (by decide) rfl (by decide)
  have hbs10 : blockSensitivity (elemSymmBool 10 6) = 8 := by
    have h := blockSensitivity_elemSymmBool_of_decomp (n := 10) (d := 6) (c := 1) (D := 3)
      (h := 2) (q := 5) (u := 0) (by decide) (by decide) rfl rfl (by decide) rfl (by decide)
    have hR5 : lastSupermask 3 5 = 3 := by decide
    have hR4 : lastSupermask 3 4 = 3 := by decide
    have hE := finalRunCandidate_eq_left_of_not_preceqTwo (n := 10) (d := 6) (c := 1) (D := 3)
      (h := 2) (q := 5) (u := 0) (by decide) rfl rfl (by decide) rfl (by decide) (by decide)
    rw [hR5] at hE
    simpa [hE, hR4] using h
  have hfam := growing_separation_family (k := 2) (by decide)
  norm_num at hfam
  exact ⟨hs10, hbs10, hs10.trans hbs10.symm, hfam.1, hfam.2.1, hfam.2.2,
    blockSensitivity_elemSymmBool_self (n := 6) (by decide),
    blockSensitivity_elemSymmBool_odd (n := 7) (d := 3) (by decide) (by decide) (by decide)⟩

end GrowingFamilyAndWitnesses

end BooleanFunction.ElemSymm
