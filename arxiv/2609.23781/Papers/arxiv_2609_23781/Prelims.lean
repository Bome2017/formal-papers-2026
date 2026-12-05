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

public import PaperLib.Combinatorics.BooleanFunction.Symmetric
public import Papers.arxiv_2609_23781.BinaryBlock
public import Mathlib.Data.ZMod.Basic

/-!
# Elementary Symmetric Boolean Functions, Symmetry, and Local Sensitivity (`arXiv:2609.23781`)

This module defines the elementary symmetric Boolean function $\sigma_{n,d}$ on
$\mathrm{Fin}\,n \to \mathrm{Bool}$, proves its Hamming-weight binomial identity
$\sigma_{n,d}(x) = \binom{|S(x)|}{d} \bmod 2$, establishes symmetry and non-constancy for
$1 \le d \le n$, characterizes adjacent transitions of its Hamming-weight value sequence in terms
of `BooleanFunction.ElemSymm.transitionSet`, and evaluates local sensitivity at interior and
transition weights for even degrees.

## Main declarations

- `BooleanFunction.ElemSymm.elemSymmBool`, `BooleanFunction.ElemSymm.elemSymmBool_def`,
  `BooleanFunction.ElemSymm.elemSymmBool_eq_decide_odd_choose`,
  `BooleanFunction.ElemSymm.elemSymmBool_eq_true_iff`,
  `BooleanFunction.ElemSymm.elemSymmBool_eq_false_iff`,
  `BooleanFunction.ElemSymm.elemSymmBool_eq_decide_preceqTwo`,
  `BooleanFunction.ElemSymm.elemSymmBool_eq_chiMask_div`: elementary symmetric Boolean function
  $\sigma_{n,d}$ and its Hamming-weight binomial, Lucas, and block-indicator characterizations.
- `BooleanFunction.ElemSymm.elemSymmSeq`, `BooleanFunction.ElemSymm.elemSymmSeq_def`,
  `BooleanFunction.ElemSymm.elemSymmSeq_eq_true_iff`,
  `BooleanFunction.ElemSymm.elemSymmSeq_eq_false_iff`,
  `BooleanFunction.ElemSymm.elemSymmSeq_eq_chiMask_div`,
  `BooleanFunction.ElemSymm.elemSymmSeq_mul_add`,
  `BooleanFunction.ElemSymm.elemSymmSeq_eq_false_of_lt`,
  `BooleanFunction.ElemSymm.elemSymmSeq_self`,
  `BooleanFunction.ElemSymm.elemSymmSeq_mul_add_of_eq`,
  `BooleanFunction.ElemSymm.isWeightSeq_elemSymmBool`,
  `BooleanFunction.ElemSymm.isSymmetric_elemSymmBool`,
  `BooleanFunction.ElemSymm.not_const_elemSymmBool`: Hamming-weight value sequence of
  $\sigma_{n,d}$, symmetry on the Boolean hypercube, and non-constancy for $1 \le d \le n$.
- `BooleanFunction.ElemSymm.elemSymmSeq_sub_one_eq_of_not_dvd`,
  `BooleanFunction.ElemSymm.elemSymmSeq_adj_ne_iff`,
  `BooleanFunction.ElemSymm.elemSymmSeq_adj_ne_iff_of_decomp`,
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool`,
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool_eq_zero_of_not_dvd`,
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool_eq_ite_of_dvd`,
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool_eq_ite_of_dvd_succ`,
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool_eq_zero_of_zero`,
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool_at_pred_transition`,
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool_at_transition`,
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool_at_pred_transition_of_decomp`,
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool_at_transition_of_decomp`:
  adjacent transition characterization and exact local sensitivity formulas for even degree.
- `BooleanFunction.ElemSymm.elemSymmBool_three_two_witness`,
  `BooleanFunction.ElemSymm.elemSymmBool_six_twelve_witness`: concrete non-vacuity witnesses.

## Source correspondence

- Section 2, Equation `\label{eq:value}`:
  `BooleanFunction.ElemSymm.elemSymmBool`, `BooleanFunction.ElemSymm.elemSymmBool_def`,
  `BooleanFunction.ElemSymm.elemSymmBool_eq_decide_odd_choose`,
  `BooleanFunction.ElemSymm.elemSymmBool_eq_true_iff`,
  `BooleanFunction.ElemSymm.elemSymmBool_eq_false_iff`,
  `BooleanFunction.ElemSymm.elemSymmBool_eq_decide_preceqTwo`,
  `BooleanFunction.ElemSymm.elemSymmBool_eq_chiMask_div`,
  `BooleanFunction.ElemSymm.elemSymmSeq`,
  `BooleanFunction.ElemSymm.isWeightSeq_elemSymmBool`,
  `BooleanFunction.ElemSymm.isSymmetric_elemSymmBool`,
  `BooleanFunction.ElemSymm.not_const_elemSymmBool`.
- Section 2, Lemma `\label{lem:local-s}` (specialized to $\sigma_{n,d}$):
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool`.
- Section 3, Lemma `\label{lem:block}` and Equation `\label{eq:transition-set}`:
  `BooleanFunction.ElemSymm.elemSymmSeq_eq_chiMask_div`,
  `BooleanFunction.ElemSymm.elemSymmSeq_mul_add`,
  `BooleanFunction.ElemSymm.elemSymmSeq_mul_add_of_eq`,
  `BooleanFunction.ElemSymm.elemSymmSeq_adj_ne_iff`,
  `BooleanFunction.ElemSymm.elemSymmSeq_adj_ne_iff_of_decomp`.
- Section 4, Theorem `\label{thm:main-s}` (local sensitivity at non-boundary and boundary weights):
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool_eq_zero_of_not_dvd`,
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool_at_pred_transition`,
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool_at_transition`,
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool_at_pred_transition_of_decomp`,
  `BooleanFunction.ElemSymm.pointwiseSensitivity_elemSymmBool_at_transition_of_decomp`.
- Section 5, Theorem `\label{thm:average}` (boundary transition equivalence):
  `BooleanFunction.ElemSymm.elemSymmSeq_adj_ne_iff`,
  `BooleanFunction.ElemSymm.elemSymmSeq_adj_ne_iff_of_decomp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace BooleanFunction.ElemSymm

/-! ### Elementary Symmetric Boolean Function ($\sigma_{n,d}$) -/

/-- The elementary symmetric Boolean function $\sigma_{n,d} : (\mathrm{Fin}\,n \to
\mathrm{Bool}) \to \mathrm{Bool}$ of degree $d$ on $n$ variables, defined as the $\mathbb{F}_2$
sum of all degree-$d$ monomials $\prod_{i \in S} x_i$ over $d$-element subsets
$S \subseteq \mathrm{Fin}\,n$. -/
def elemSymmBool (n d : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
    ∏ i ∈ S, (if x i then (1 : ZMod 2) else 0)) = 1)

/-- Definitional expansion of `BooleanFunction.ElemSymm.elemSymmBool`. -/
theorem elemSymmBool_def (n d : ℕ) (x : Fin n → Bool) :
    elemSymmBool n d x =
      decide ((∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ∏ i ∈ S, (if x i then (1 : ZMod 2) else 0)) = 1) :=
  rfl

private lemma prod_ite_zmod_eq_ite_subset {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) :
    (∏ i ∈ S, (if x i then (1 : ZMod 2) else 0)) = if S ⊆ boolSupport x then 1 else 0 := by
  split_ifs with hS
  · refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [mem_boolSupport_iff.mp (hS hi)]
    rfl
  · obtain ⟨i, hiS, hi_not⟩ := Finset.not_subset.mp hS
    refine Finset.prod_eq_zero hiS ?_
    have hxi : x i = false := Bool.eq_false_iff.mpr (mt mem_boolSupport_iff.mpr hi_not)
    rw [hxi]
    rfl

private lemma zmod_two_natCast_eq_one_iff (m : ℕ) : (m : ZMod 2) = 1 ↔ Odd m := by
  have h : (m : ZMod 2) = ((1 : ℕ) : ZMod 2) ↔ m % 2 = 1 % 2 := by
    simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff m 1 2)
  simpa [Nat.odd_iff] using h

/-- Hamming-weight binomial identity for $\sigma_{n,d}$:
$\sigma_{n,d}(x) = \mathrm{decide}\bigl(\mathrm{Odd}\,\binom{|S(x)|}{d}\bigr)$. -/
theorem elemSymmBool_eq_decide_odd_choose (n d : ℕ) (x : Fin n → Bool) :
    elemSymmBool n d x = decide (Odd ((boolSupport x).card.choose d)) := by
  rw [elemSymmBool_def]
  have hsum :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ∏ i ∈ S, (if x i then (1 : ZMod 2) else 0)) =
        (((boolSupport x).card.choose d : ℕ) : ZMod 2) := by
    calc
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          ∏ i ∈ S, (if x i then (1 : ZMod 2) else 0))
        = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
            if S ⊆ boolSupport x then (1 : ZMod 2) else 0 :=
          Finset.sum_congr rfl fun S _ ↦ prod_ite_zmod_eq_ite_subset x S
      _ = ((((Finset.univ : Finset (Fin n)).powersetCard d).filter
            (fun S ↦ S ⊆ boolSupport x)).card : ZMod 2) := by
          simp [Finset.sum_boole]
      _ = (((boolSupport x).powersetCard d).card : ZMod 2) := by
          congr 2
          ext S
          simp [Finset.mem_powersetCard, Finset.subset_univ, and_comm]
      _ = (((boolSupport x).card.choose d : ℕ) : ZMod 2) := by
          rw [Finset.card_powersetCard]
  rw [hsum]
  exact decide_eq_decide.mpr (zmod_two_natCast_eq_one_iff ((boolSupport x).card.choose d))

/-- Characterization of `elemSymmBool n d x = true`. -/
@[simp, grind =]
theorem elemSymmBool_eq_true_iff {n d : ℕ} {x : Fin n → Bool} :
    elemSymmBool n d x = true ↔ Odd ((boolSupport x).card.choose d) := by
  rw [elemSymmBool_eq_decide_odd_choose, decide_eq_true_iff]

/-- Characterization of `elemSymmBool n d x = false`. -/
theorem elemSymmBool_eq_false_iff {n d : ℕ} {x : Fin n → Bool} :
    elemSymmBool n d x = false ↔ ¬ Odd ((boolSupport x).card.choose d) := by
  rw [elemSymmBool_eq_decide_odd_choose, decide_eq_false_iff_not]

/-- Binary-containment form of `BooleanFunction.ElemSymm.elemSymmBool`:
$\sigma_{n,d}(x) = \mathrm{decide}(d \preceq_2 |S(x)|)$. -/
theorem elemSymmBool_eq_decide_preceqTwo (n d : ℕ) (x : Fin n → Bool) :
    elemSymmBool n d x = decide (d ⪯₂ (boolSupport x).card) := by
  rw [elemSymmBool_eq_decide_odd_choose]
  exact decide_eq_decide.mpr odd_choose_iff_preceqTwo

/-- Block-indicator form of `BooleanFunction.ElemSymm.elemSymmBool`:
$\sigma_{n,d}(x) = \chi_{\mathrm{oddPart}(d)}(\lfloor |S(x)| / \mathrm{dyadicPow}(d) \rfloor)$. -/
theorem elemSymmBool_eq_chiMask_div (n d : ℕ) (x : Fin n → Bool) :
    elemSymmBool n d x = chiMask (oddPart d) ((boolSupport x).card / dyadicPow d) := by
  rw [elemSymmBool_eq_decide_odd_choose, chiMask_def]
  exact decide_eq_decide.mpr odd_choose_iff_preceqTwo_div

/-! ### Hamming-Weight Value Sequence, Symmetry, and Non-Constancy -/

/-- The infinite Hamming-weight value sequence of $\sigma_{n,d}$:
$w \mapsto \mathrm{decide}\bigl(\mathrm{Odd}\,\binom{w}{d}\bigr)$. -/
def elemSymmSeq (d w : ℕ) : Bool :=
  decide (Odd (w.choose d))

/-- Definitional expansion of `BooleanFunction.ElemSymm.elemSymmSeq`. -/
theorem elemSymmSeq_def (d w : ℕ) : elemSymmSeq d w = decide (Odd (w.choose d)) :=
  rfl

/-- Characterization of `elemSymmSeq d w = true`. -/
@[simp, grind =]
theorem elemSymmSeq_eq_true_iff {d w : ℕ} : elemSymmSeq d w = true ↔ Odd (w.choose d) :=
  decide_eq_true_iff

/-- Characterization of `elemSymmSeq d w = false`. -/
theorem elemSymmSeq_eq_false_iff {d w : ℕ} : elemSymmSeq d w = false ↔ ¬ Odd (w.choose d) :=
  decide_eq_false_iff_not

/-- Block-indicator form of `BooleanFunction.ElemSymm.elemSymmSeq`:
`elemSymmSeq d w = chiMask (oddPart d) (w / dyadicPow d)`. -/
theorem elemSymmSeq_eq_chiMask_div (d w : ℕ) :
    elemSymmSeq d w = chiMask (oddPart d) (w / dyadicPow d) := by
  rw [elemSymmSeq_def, chiMask_def]
  exact decide_eq_decide.mpr odd_choose_iff_preceqTwo_div

/-- Canonical binary-block evaluation of `BooleanFunction.ElemSymm.elemSymmSeq`: when
`v < dyadicPow d`, `elemSymmSeq d (dyadicPow d * t + v) = chiMask (oddPart d) t`. -/
theorem elemSymmSeq_mul_add {d t v : ℕ} (hv : v < dyadicPow d) :
    elemSymmSeq d (dyadicPow d * t + v) = chiMask (oddPart d) t := by
  rw [elemSymmSeq_def, chiMask_def]
  exact decide_eq_decide.mpr (odd_choose_dyadicPow_mul_add_iff hv)

/-- Below degree $d$, the Hamming-weight value sequence `elemSymmSeq d w` is `false`. -/
theorem elemSymmSeq_eq_false_of_lt {d w : ℕ} (hw : w < d) : elemSymmSeq d w = false := by
  rw [elemSymmSeq_eq_false_iff, Nat.choose_eq_zero_of_lt hw]
  exact Nat.not_odd_zero

/-- At weight $d$, the Hamming-weight value sequence `elemSymmSeq d d` is `true`. -/
theorem elemSymmSeq_self (d : ℕ) : elemSymmSeq d d = true := by
  rw [elemSymmSeq_eq_true_iff, Nat.choose_self]
  exact odd_one

/-- Parameterized binary-block evaluation of `BooleanFunction.ElemSymm.elemSymmSeq`: when
`d = h * D`, `h = 2 ^ c`, and `v < h`, `elemSymmSeq d (h * t + v) = chiMask D t`. -/
theorem elemSymmSeq_mul_add_of_eq {d c D h t v : ℕ} (hd : d = h * D) (hh : h = 2 ^ c)
    (hv : v < h) : elemSymmSeq d (h * t + v) = chiMask D t := by
  have hd' : d = 2 ^ c * D := hh ▸ hd
  rw [elemSymmSeq_def, chiMask_def]
  exact decide_odd_choose_mul_add_eq hd' hh hv

/-- `BooleanFunction.ElemSymm.elemSymmSeq d` is a Hamming-weight value sequence for
`BooleanFunction.ElemSymm.elemSymmBool n d`. -/
theorem isWeightSeq_elemSymmBool (n d : ℕ) :
    IsWeightSeq (elemSymmBool n d) (elemSymmSeq d) := by
  rw [isWeightSeq_def]
  intro x
  rw [elemSymmBool_eq_decide_odd_choose, elemSymmSeq_def]

/-- The elementary symmetric Boolean function `BooleanFunction.ElemSymm.elemSymmBool n d` is
symmetric on `Fin n → Bool`. -/
theorem isSymmetric_elemSymmBool (n d : ℕ) : IsSymmetric (elemSymmBool n d) :=
  (isWeightSeq_elemSymmBool n d).isSymmetric

/-- For $1 \le d \le n$, the elementary symmetric Boolean function $\sigma_{n,d}$ is non-constant,
taking value `false` at weight $0$ and `true` at weight $d$. -/
theorem not_const_elemSymmBool {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ∃ x y : Fin n → Bool, elemSymmBool n d x ≠ elemSymmBool n d y := by
  refine ⟨weightVec n 0, weightVec n d, ?_⟩
  rw [isWeightSeq_elemSymmBool n d, isWeightSeq_elemSymmBool n d,
    card_boolSupport_weightVec_of_le (Nat.zero_le n), card_boolSupport_weightVec_of_le hdn,
    elemSymmSeq_eq_false_of_lt hd, elemSymmSeq_self d]
  decide

/-! ### Adjacent Transition Characterization and Local Sensitivity -/

private lemma div_sub_one_of_not_dvd {h k : ℕ} (hh : 0 < h) (hk : 1 ≤ k) (hndvd : ¬ h ∣ k) :
    (k - 1) / h = k / h := by
  have hmod_ne : k % h ≠ 0 := mt Nat.dvd_of_mod_eq_zero hndvd
  have hmod_lt : k % h < h := Nat.mod_lt k hh
  have hsplit : k = h * (k / h) + k % h := (Nat.div_add_mod k h).symm
  have hk1 : k - 1 = h * (k / h) + (k % h - 1) := by omega
  have hrem_lt : k % h - 1 < h := by omega
  rw [hk1, Nat.mul_add_div hh, Nat.div_eq_of_lt hrem_lt, add_zero]

private lemma div_sub_one_of_dvd {h k : ℕ} (hh : 0 < h) (hk : 1 ≤ k) (hdvd : h ∣ k) :
    (k - 1) / h = k / h - 1 := by
  obtain ⟨t, rfl⟩ := hdvd
  have ht1 : 1 ≤ t := by
    by_contra ht0
    have htz : t = 0 := by omega
    subst htz
    simp at hk
  have hsplit : h * t - 1 = h * (t - 1) + (h - 1) := by
    have ht_eq : h * t = h * (t - 1) + h := by
      calc
        h * t = h * ((t - 1) + 1) := by rw [Nat.sub_add_cancel ht1]
        _ = h * (t - 1) + h := by rw [Nat.mul_add, mul_one]
    omega
  rw [hsplit, Nat.mul_add_div hh, Nat.div_eq_of_lt (Nat.sub_lt hh Nat.zero_lt_one), add_zero,
    Nat.mul_div_right t hh]

/-- Inside any `dyadicPow d`-block (when `1 ≤ k` and `¬ dyadicPow d ∣ k`), the value sequence
`elemSymmSeq d` agrees at `k - 1` and `k`. -/
theorem elemSymmSeq_sub_one_eq_of_not_dvd {d k : ℕ} (hk : 1 ≤ k) (hndvd : ¬ dyadicPow d ∣ k) :
    elemSymmSeq d (k - 1) = elemSymmSeq d k := by
  rw [elemSymmSeq_eq_chiMask_div, elemSymmSeq_eq_chiMask_div,
    div_sub_one_of_not_dvd (dyadicPow_pos d) hk hndvd]

/-- **Adjacent Transition Characterization**: for $1 \le d$ and $1 \le k \le n$, the value sequence
of $\sigma_{n,d}$ transitions between weights $k - 1$ and $k$ if and only if
$\mathrm{dyadicPow}(d) \mid k$ and $k / \mathrm{dyadicPow}(d) \in
\mathcal{T}_{\mathrm{oddPart}(d)}(\lfloor n / \mathrm{dyadicPow}(d) \rfloor)$. -/
theorem elemSymmSeq_adj_ne_iff {d n k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    elemSymmSeq d (k - 1) ≠ elemSymmSeq d k ↔
      dyadicPow d ∣ k ∧ (k / dyadicPow d) ∈ transitionSet (oddPart d) (n / dyadicPow d) := by
  have hh : 0 < dyadicPow d := dyadicPow_pos d
  have hD : Odd (oddPart d) := odd_oddPart (Nat.ne_of_gt hd)
  rw [elemSymmSeq_eq_chiMask_div, elemSymmSeq_eq_chiMask_div, mem_transitionSet_iff_or hD]
  constructor
  · intro hne
    have hdvd : dyadicPow d ∣ k := by
      by_contra hndvd
      exact hne (congrArg (chiMask (oddPart d)) (div_sub_one_of_not_dvd hh hk1 hndvd))
    have ht1 : 1 ≤ k / dyadicPow d := Nat.div_pos (Nat.le_of_dvd hk1 hdvd) hh
    have htq : k / dyadicPow d ≤ n / dyadicPow d := Nat.div_le_div_right hkn
    rw [div_sub_one_of_dvd hh hk1 hdvd] at hne
    refine ⟨hdvd, ht1, htq, ?_⟩
    cases hct : chiMask (oddPart d) (k / dyadicPow d)
    · have hct1 : chiMask (oddPart d) (k / dyadicPow d - 1) = true := by
        cases hprev : chiMask (oddPart d) (k / dyadicPow d - 1)
        · exact absurd (hprev.trans hct.symm) hne
        · rfl
      exact Or.inr (chiMask_eq_true_iff.mp hct1)
    · exact Or.inl (chiMask_eq_true_iff.mp hct)
  · rintro ⟨hdvd, ht1, _, hdisj⟩
    rw [div_sub_one_of_dvd hh hk1 hdvd]
    rcases hdisj with ht | htprev
    · have hnot : ¬ oddPart d ⪯₂ (k / dyadicPow d - 1) :=
        not_preceqTwo_sub_one_of_preceqTwo hD ht
      rw [chiMask_eq_false_iff.mpr hnot, chiMask_eq_true_iff.mpr ht]
      decide
    · have hnot : ¬ oddPart d ⪯₂ (k / dyadicPow d) := by
        have hadd := not_preceqTwo_add_one_of_preceqTwo hD htprev
        rwa [Nat.sub_add_cancel ht1] at hadd
      rw [chiMask_eq_true_iff.mpr htprev, chiMask_eq_false_iff.mpr hnot]
      decide

/-- Parameterized adjacent transition characterization: when $d = h D$, $h = 2^c$, $D$ is odd,
and $n = h q + u$ with $u < h$, `elemSymmSeq d (k - 1) ≠ elemSymmSeq d k` holds for $1 \le k \le n$
if and only if $h \mid k$ and $k / h \in \mathcal{T}_D(q)$. -/
theorem elemSymmSeq_adj_ne_iff_of_decomp {d c D h n q u k : ℕ} (hd : d = h * D)
    (hh : h = 2 ^ c) (hD : Odd D) (hn : n = h * q + u) (hu : u < h) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    elemSymmSeq d (k - 1) ≠ elemSymmSeq d k ↔ h ∣ k ∧ (k / h) ∈ transitionSet D q := by
  have hd_pow : d = 2 ^ c * D := hh ▸ hd
  have hh_dy : dyadicPow d = h := (dyadicPow_eq_of_eq_mul_odd hd_pow hD).trans hh.symm
  have hD_odd : oddPart d = D := oddPart_eq_of_eq_mul_odd hd_pow hD
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hq : n / h = q := by
    rw [hn, Nat.mul_add_div hpos, Nat.div_eq_of_lt hu, add_zero]
  have hd1 : 1 ≤ d := by
    have hD1 : 1 ≤ D := hD.pos
    rw [hd]
    exact Nat.mul_pos hpos hD1
  have hbase := elemSymmSeq_adj_ne_iff (n := n) (k := k) hd1 hk1 hkn
  rwa [hh_dy, hD_odd, hq] at hbase

/-- Local sensitivity formula for $\sigma_{n,d}$: at any input $x : \mathrm{Fin}\,n \to
\mathrm{Bool}$ of Hamming weight $j = |S(x)|$,
$s(\sigma_{n,d}, x) = j \cdot \mathbf{1}_{j > 0,\, v_j \ne v_{j-1}} +
(n - j) \cdot \mathbf{1}_{j < n,\, v_j \ne v_{j+1}}$ where $v = \mathrm{elemSymmSeq}\,d$. -/
theorem pointwiseSensitivity_elemSymmBool (n d : ℕ) (x : Fin n → Bool) :
    pointwiseSensitivity (elemSymmBool n d) x =
      (if 0 < (boolSupport x).card ∧
          elemSymmSeq d (boolSupport x).card ≠ elemSymmSeq d ((boolSupport x).card - 1)
        then (boolSupport x).card else 0) +
      (if (boolSupport x).card < n ∧
          elemSymmSeq d (boolSupport x).card ≠ elemSymmSeq d ((boolSupport x).card + 1)
        then n - (boolSupport x).card else 0) := by
  rw [pointwiseSensitivity_of_isWeightSeq (isWeightSeq_elemSymmBool n d) x, Fintype.card_fin]

/-- Interior vanishing of local sensitivity for $\sigma_{n,d}$: if neither `dyadicPow d ∣ |S(x)|`
nor `dyadicPow d ∣ (|S(x)| + 1)`, then `pointwiseSensitivity (elemSymmBool n d) x = 0`. -/
theorem pointwiseSensitivity_elemSymmBool_eq_zero_of_not_dvd {n d : ℕ} {x : Fin n → Bool}
    (h1 : ¬ dyadicPow d ∣ (boolSupport x).card)
    (h2 : ¬ dyadicPow d ∣ ((boolSupport x).card + 1)) :
    pointwiseSensitivity (elemSymmBool n d) x = 0 := by
  rw [pointwiseSensitivity_elemSymmBool]
  have hleft : ¬ (0 < (boolSupport x).card ∧
      elemSymmSeq d (boolSupport x).card ≠ elemSymmSeq d ((boolSupport x).card - 1)) := by
    rintro ⟨hpos, hne⟩
    exact hne (elemSymmSeq_sub_one_eq_of_not_dvd hpos h1).symm
  have hright : ¬ ((boolSupport x).card < n ∧
      elemSymmSeq d (boolSupport x).card ≠ elemSymmSeq d ((boolSupport x).card + 1)) := by
    rintro ⟨_, hne⟩
    exact hne (elemSymmSeq_sub_one_eq_of_not_dvd (Nat.succ_pos _) h2)
  rw [ite_eq_right hleft, ite_eq_right hright, add_zero]

private lemma not_dvd_succ_of_dvd {h j : ℕ} (hh : 2 ≤ h) (hdvd : h ∣ j) : ¬ h ∣ (j + 1) := by
  intro hsucc
  have hdvd1 : h ∣ 1 := (Nat.dvd_add_right hdvd).mp hsucc
  exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd1) (by omega)

private lemma not_dvd_of_dvd_succ {h j : ℕ} (hh : 2 ≤ h) (hsucc : h ∣ (j + 1)) : ¬ h ∣ j := by
  intro hdvd
  have hdvd1 : h ∣ 1 := (Nat.dvd_add_right hdvd).mp hsucc
  exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd1) (by omega)

/-- For nonzero even degree $d$, at any input $x$ of positive weight divisible by `dyadicPow d`,
local sensitivity equals `(boolSupport x).card` if `(boolSupport x).card / dyadicPow d` belongs to
`transitionSet (oddPart d) (n / dyadicPow d)`, and `0` otherwise. -/
theorem pointwiseSensitivity_elemSymmBool_eq_ite_of_dvd {n d : ℕ} (hd : d ≠ 0) (he : Even d)
    {x : Fin n → Bool} (hpos : 0 < (boolSupport x).card)
    (hdvd : dyadicPow d ∣ (boolSupport x).card) :
    pointwiseSensitivity (elemSymmBool n d) x =
      if (boolSupport x).card / dyadicPow d ∈ transitionSet (oddPart d) (n / dyadicPow d)
        then (boolSupport x).card
        else 0 := by
  have hh2 : 2 ≤ dyadicPow d := two_le_dyadicPow_of_even hd he
  have hndvd : ¬ dyadicPow d ∣ ((boolSupport x).card + 1) := not_dvd_succ_of_dvd hh2 hdvd
  have hright : ¬ ((boolSupport x).card < n ∧
      elemSymmSeq d (boolSupport x).card ≠ elemSymmSeq d ((boolSupport x).card + 1)) := by
    rintro ⟨_, hne⟩
    exact hne (elemSymmSeq_sub_one_eq_of_not_dvd (Nat.succ_pos _) hndvd)
  have hjn : (boolSupport x).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (boolSupport x)
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hadj := elemSymmSeq_adj_ne_iff (d := d) (n := n) (k := (boolSupport x).card) hd1 hpos hjn
  rw [pointwiseSensitivity_elemSymmBool, ite_eq_right hright, add_zero]
  by_cases ht :
      (boolSupport x).card / dyadicPow d ∈ transitionSet (oddPart d) (n / dyadicPow d)
  · have hne : elemSymmSeq d (boolSupport x).card ≠ elemSymmSeq d ((boolSupport x).card - 1) :=
      (hadj.mpr ⟨hdvd, ht⟩).symm
    rw [ite_eq_left ⟨hpos, hne⟩, ite_eq_left ht]
  · have heq : ¬ (0 < (boolSupport x).card ∧
        elemSymmSeq d (boolSupport x).card ≠ elemSymmSeq d ((boolSupport x).card - 1)) := by
      rintro ⟨_, hne⟩
      exact ht (hadj.mp hne.symm).2
    rw [ite_eq_right heq, ite_eq_right ht]

/-- For nonzero even degree $d$, at any input $x$ with `dyadicPow d ∣ ((boolSupport x).card + 1)`,
local sensitivity equals `n - (boolSupport x).card` if
`((boolSupport x).card + 1) / dyadicPow d ∈ transitionSet (oddPart d) (n / dyadicPow d)`, and `0`
otherwise. -/
theorem pointwiseSensitivity_elemSymmBool_eq_ite_of_dvd_succ {n d : ℕ} (hd : d ≠ 0) (he : Even d)
    {x : Fin n → Bool} (hdvd : dyadicPow d ∣ ((boolSupport x).card + 1)) :
    pointwiseSensitivity (elemSymmBool n d) x =
      if ((boolSupport x).card + 1) / dyadicPow d ∈
          transitionSet (oddPart d) (n / dyadicPow d)
        then n - (boolSupport x).card
        else 0 := by
  have hh2 : 2 ≤ dyadicPow d := two_le_dyadicPow_of_even hd he
  have hndvd : ¬ dyadicPow d ∣ (boolSupport x).card := not_dvd_of_dvd_succ hh2 hdvd
  have hleft : ¬ (0 < (boolSupport x).card ∧
      elemSymmSeq d (boolSupport x).card ≠ elemSymmSeq d ((boolSupport x).card - 1)) := by
    rintro ⟨hpos, hne⟩
    exact hne (elemSymmSeq_sub_one_eq_of_not_dvd hpos hndvd).symm
  have hjn : (boolSupport x).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (boolSupport x)
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  rw [pointwiseSensitivity_elemSymmBool, ite_eq_right hleft, zero_add]
  by_cases hlt : (boolSupport x).card < n
  · have hadj :=
      elemSymmSeq_adj_ne_iff (d := d) (n := n) (k := (boolSupport x).card + 1) hd1 (Nat.succ_pos _)
        hlt
    by_cases ht : ((boolSupport x).card + 1) / dyadicPow d ∈
        transitionSet (oddPart d) (n / dyadicPow d)
    · have hne : elemSymmSeq d (boolSupport x).card ≠ elemSymmSeq d ((boolSupport x).card + 1) := by
        simpa [Nat.add_sub_cancel] using hadj.mpr ⟨hdvd, ht⟩
      rw [ite_eq_left ⟨hlt, hne⟩, ite_eq_left ht]
    · have hnot : ¬ ((boolSupport x).card < n ∧
          elemSymmSeq d (boolSupport x).card ≠ elemSymmSeq d ((boolSupport x).card + 1)) := by
        rintro ⟨_, hne⟩
        have hne' : elemSymmSeq d ((boolSupport x).card + 1 - 1) ≠
            elemSymmSeq d ((boolSupport x).card + 1) := by
          simpa [Nat.add_sub_cancel] using hne
        exact ht (hadj.mp hne').2
      rw [ite_eq_right hnot, ite_eq_right ht]
  · have hjeq : (boolSupport x).card = n := Nat.le_antisymm hjn (Nat.le_of_not_lt hlt)
    have ht_not : ((boolSupport x).card + 1) / dyadicPow d ∉
        transitionSet (oddPart d) (n / dyadicPow d) := by
      intro hmem
      have hle_q : ((boolSupport x).card + 1) / dyadicPow d ≤ n / dyadicPow d :=
        (mem_transitionSet_iff.mp hmem).2.1
      have hmul : dyadicPow d * (((boolSupport x).card + 1) / dyadicPow d) ≤
          dyadicPow d * (n / dyadicPow d) := Nat.mul_le_mul_left _ hle_q
      rw [Nat.mul_div_cancel' hdvd] at hmul
      have hdiv_le : dyadicPow d * (n / dyadicPow d) ≤ n := Nat.mul_div_le n (dyadicPow d)
      omega
    rw [ite_eq_right (fun h ↦ hlt h.1), ite_eq_right ht_not]

/-- For nonzero even degree $d$, local sensitivity of $\sigma_{n,d}$ at the all-`false` input
(weight $0$) is $0$. -/
theorem pointwiseSensitivity_elemSymmBool_eq_zero_of_zero {n d : ℕ} (hd : d ≠ 0) (he : Even d)
    {x : Fin n → Bool} (hx : (boolSupport x).card = 0) :
    pointwiseSensitivity (elemSymmBool n d) x = 0 := by
  have hh2 : 2 ≤ dyadicPow d := two_le_dyadicPow_of_even hd he
  have hndvd : ¬ dyadicPow d ∣ 1 := fun h ↦ absurd (Nat.le_of_dvd Nat.zero_lt_one h) (by omega)
  rw [pointwiseSensitivity_elemSymmBool, hx]
  have hright : ¬ (0 < n ∧ elemSymmSeq d 0 ≠ elemSymmSeq d 1) := by
    rintro ⟨_, hne⟩
    exact hne (elemSymmSeq_sub_one_eq_of_not_dvd le_rfl hndvd)
  rw [ite_eq_right (fun h ↦ (Nat.lt_irrefl 0) h.1), ite_eq_right hright]

/-- Exact local sensitivity at the lower transition weight `j = dyadicPow d * t - 1` for nonzero
even degree $d$ and $t \in \mathcal{T}_{\mathrm{oddPart}(d)}(\lfloor n / \mathrm{dyadicPow}(d)
\rfloor)$: `pointwiseSensitivity (elemSymmBool n d) x = n - dyadicPow d * t + 1`. -/
theorem pointwiseSensitivity_elemSymmBool_at_pred_transition {n d t : ℕ} (hd : d ≠ 0)
    (he : Even d) (ht : t ∈ transitionSet (oddPart d) (n / dyadicPow d)) {x : Fin n → Bool}
    (hx : (boolSupport x).card = dyadicPow d * t - 1) :
    pointwiseSensitivity (elemSymmBool n d) x = n - dyadicPow d * t + 1 := by
  have hh : 0 < dyadicPow d := dyadicPow_pos d
  have ht1 : 1 ≤ t := (mem_transitionSet_iff.mp ht).1
  have htq : t ≤ n / dyadicPow d := (mem_transitionSet_iff.mp ht).2.1
  have hmul1 : 1 ≤ dyadicPow d * t := Nat.mul_pos hh ht1
  have hsucc : (boolSupport x).card + 1 = dyadicPow d * t := by omega
  have hdvd : dyadicPow d ∣ ((boolSupport x).card + 1) := ⟨t, hsucc⟩
  have hdiv : ((boolSupport x).card + 1) / dyadicPow d = t := by
    rw [hsucc, Nat.mul_div_right t hh]
  have hmul_le : dyadicPow d * t ≤ n :=
    (Nat.mul_le_mul_left (dyadicPow d) htq).trans (Nat.mul_div_le n (dyadicPow d))
  rw [pointwiseSensitivity_elemSymmBool_eq_ite_of_dvd_succ hd he hdvd, hdiv, ite_eq_left ht]
  omega

/-- Exact local sensitivity at the upper transition weight `j = dyadicPow d * t` for nonzero even
degree $d$ and $t \in \mathcal{T}_{\mathrm{oddPart}(d)}(\lfloor n / \mathrm{dyadicPow}(d) \rfloor)$:
`pointwiseSensitivity (elemSymmBool n d) x = dyadicPow d * t`. -/
theorem pointwiseSensitivity_elemSymmBool_at_transition {n d t : ℕ} (hd : d ≠ 0) (he : Even d)
    (ht : t ∈ transitionSet (oddPart d) (n / dyadicPow d)) {x : Fin n → Bool}
    (hx : (boolSupport x).card = dyadicPow d * t) :
    pointwiseSensitivity (elemSymmBool n d) x = dyadicPow d * t := by
  have hh : 0 < dyadicPow d := dyadicPow_pos d
  have ht1 : 1 ≤ t := (mem_transitionSet_iff.mp ht).1
  have hpos : 0 < (boolSupport x).card := by
    rw [hx]
    exact Nat.mul_pos hh ht1
  have hdvd : dyadicPow d ∣ (boolSupport x).card := ⟨t, hx⟩
  have hdiv : (boolSupport x).card / dyadicPow d = t := by
    rw [hx, Nat.mul_div_right t hh]
  rw [pointwiseSensitivity_elemSymmBool_eq_ite_of_dvd hd he hpos hdvd, hdiv, ite_eq_left ht, hx]

/-- Parameterized local sensitivity at the lower transition weight `j = h * t - 1` when
$d = h D$ is even, $h = 2^c$, $D$ is odd, $n = h q + u$ with $u < h$, and
$t \in \mathcal{T}_D(q)$: `pointwiseSensitivity (elemSymmBool n d) x = n - h * t + 1`. -/
theorem pointwiseSensitivity_elemSymmBool_at_pred_transition_of_decomp {n d c D h q u t : ℕ}
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (he : Even d) (hn : n = h * q + u)
    (hu : u < h) (ht : t ∈ transitionSet D q) {x : Fin n → Bool}
    (hx : (boolSupport x).card = h * t - 1) :
    pointwiseSensitivity (elemSymmBool n d) x = n - h * t + 1 := by
  have hd_pow : d = 2 ^ c * D := hh ▸ hd
  have hh_dy : dyadicPow d = h := (dyadicPow_eq_of_eq_mul_odd hd_pow hD).trans hh.symm
  have hD_odd : oddPart d = D := oddPart_eq_of_eq_mul_odd hd_pow hD
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hd_ne : d ≠ 0 := by
    rw [hd]
    exact Nat.ne_of_gt (Nat.mul_pos hpos hD.pos)
  have hq : n / dyadicPow d = q := by
    rw [hh_dy, hn, Nat.mul_add_div hpos, Nat.div_eq_of_lt hu, add_zero]
  rw [← hh_dy] at hx ⊢
  rw [← hD_odd, ← hq] at ht
  exact pointwiseSensitivity_elemSymmBool_at_pred_transition hd_ne he ht hx

/-- Parameterized local sensitivity at the upper transition weight `j = h * t` when
$d = h D$ is even, $h = 2^c$, $D$ is odd, $n = h q + u$ with $u < h$, and
$t \in \mathcal{T}_D(q)$: `pointwiseSensitivity (elemSymmBool n d) x = h * t`. -/
theorem pointwiseSensitivity_elemSymmBool_at_transition_of_decomp {n d c D h q u t : ℕ}
    (hd : d = h * D) (hh : h = 2 ^ c) (hD : Odd D) (he : Even d) (hn : n = h * q + u)
    (hu : u < h) (ht : t ∈ transitionSet D q) {x : Fin n → Bool}
    (hx : (boolSupport x).card = h * t) :
    pointwiseSensitivity (elemSymmBool n d) x = h * t := by
  have hd_pow : d = 2 ^ c * D := hh ▸ hd
  have hh_dy : dyadicPow d = h := (dyadicPow_eq_of_eq_mul_odd hd_pow hD).trans hh.symm
  have hD_odd : oddPart d = D := oddPart_eq_of_eq_mul_odd hd_pow hD
  have hpos : 0 < h := hh ▸ Nat.two_pow_pos c
  have hd_ne : d ≠ 0 := by
    rw [hd]
    exact Nat.ne_of_gt (Nat.mul_pos hpos hD.pos)
  have hq : n / dyadicPow d = q := by
    rw [hh_dy, hn, Nat.mul_add_div hpos, Nat.div_eq_of_lt hu, add_zero]
  rw [← hh_dy] at hx ⊢
  rw [← hD_odd, ← hq] at ht
  exact pointwiseSensitivity_elemSymmBool_at_transition hd_ne he ht hx

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete explicit hypercube witness for $\sigma_{3,2}$ at Hamming weights $1$, $2$, and $3$. -/
theorem elemSymmBool_three_two_witness :
    elemSymmBool 3 2 ![true, false, false] = false ∧
      elemSymmBool 3 2 ![true, true, false] = true ∧
      elemSymmBool 3 2 ![true, true, true] = true := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [elemSymmBool_eq_decide_odd_choose]
      decide

/-- Concrete value-sequence and local-sensitivity witness for $\sigma_{12,6}$ ($d = 6 = 2 \cdot 3$,
$h = 2$, $D = 3$, $n = 12 = 2 \cdot 6$) and $\sigma_{12,12}$ ($h = 4$): the only $1$-block for
$\sigma_{12,6}$ on $[0, 12]$ is $\{6, 7\}$, with local sensitivities $7$, $6$, $5$, $8$, and $0$ at
weights $5, 6, 7, 8, 4$ respectively, and $\sigma_{12,12}$ vanishes in sensitivity at weight $1$. -/
theorem elemSymmBool_six_twelve_witness :
    (∀ w ≤ 12, elemSymmBool 12 6 (weightVec 12 w) = decide (w = 6 ∨ w = 7)) ∧
      pointwiseSensitivity (elemSymmBool 12 6) (weightVec 12 5) = 7 ∧
      pointwiseSensitivity (elemSymmBool 12 6) (weightVec 12 6) = 6 ∧
      pointwiseSensitivity (elemSymmBool 12 6) (weightVec 12 7) = 5 ∧
      pointwiseSensitivity (elemSymmBool 12 6) (weightVec 12 8) = 8 ∧
      pointwiseSensitivity (elemSymmBool 12 6) (weightVec 12 4) = 0 ∧
      pointwiseSensitivity (elemSymmBool 12 12) (weightVec 12 1) = 0 := by
  have hseq : ∀ w ≤ 12, elemSymmSeq 6 w = decide (w = 6 ∨ w = 7) := by
    intro w hw
    interval_cases w <;> decide
  have ht3 : 3 ∈ transitionSet 3 6 := transitionSet_three_six_witness.1
  have ht4 : 4 ∈ transitionSet 3 6 := transitionSet_three_six_witness.2.1
  have hdy6 : dyadicPow 6 = 2 := dyadicPow_oddPart_witness.1.1
  have hodd6 : oddPart 6 = 3 := dyadicPow_oddPart_witness.1.2
  have hdy12 : dyadicPow 12 = 4 := dyadicPow_oddPart_witness.2.1
  refine ⟨fun w hw ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isWeightSeq_elemSymmBool 12 6, card_boolSupport_weightVec_of_le hw, hseq w hw]
  · exact pointwiseSensitivity_elemSymmBool_at_pred_transition_of_decomp
      (c := 1) (D := 3) (h := 2) (q := 6) (u := 0) (t := 3)
      rfl rfl (by decide) (by decide) rfl (by decide) ht3
      (card_boolSupport_weightVec_of_le (by omega))
  · exact pointwiseSensitivity_elemSymmBool_at_transition_of_decomp
      (c := 1) (D := 3) (h := 2) (q := 6) (u := 0) (t := 3)
      rfl rfl (by decide) (by decide) rfl (by decide) ht3
      (card_boolSupport_weightVec_of_le (by omega))
  · exact pointwiseSensitivity_elemSymmBool_at_pred_transition_of_decomp
      (c := 1) (D := 3) (h := 2) (q := 6) (u := 0) (t := 4)
      rfl rfl (by decide) (by decide) rfl (by decide) ht4
      (card_boolSupport_weightVec_of_le (by omega))
  · exact pointwiseSensitivity_elemSymmBool_at_transition_of_decomp
      (c := 1) (D := 3) (h := 2) (q := 6) (u := 0) (t := 4)
      rfl rfl (by decide) (by decide) rfl (by decide) ht4
      (card_boolSupport_weightVec_of_le (by omega))
  · have h4_pos : 0 < (boolSupport (weightVec 12 4)).card := by
      rw [card_boolSupport_weightVec_of_le (by omega)]; omega
    have h4_dvd : dyadicPow 6 ∣ (boolSupport (weightVec 12 4)).card := by
      rw [card_boolSupport_weightVec_of_le (by omega), hdy6]; decide
    rw [pointwiseSensitivity_elemSymmBool_eq_ite_of_dvd (by decide) (by decide) h4_pos h4_dvd]
    rw [card_boolSupport_weightVec_of_le (by omega), hdy6, hodd6]
    simp [transitionSet_three_six_witness.2.2.1]
  · refine pointwiseSensitivity_elemSymmBool_eq_zero_of_not_dvd ?_ ?_
    · rw [card_boolSupport_weightVec_of_le (by omega), hdy12]; decide
    · rw [card_boolSupport_weightVec_of_le (by omega), hdy12]; decide

end BooleanFunction.ElemSymm
