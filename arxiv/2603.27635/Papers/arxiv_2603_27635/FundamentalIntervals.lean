module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea Catalina Chitu, Gabriela Ileana
   Sebe, Dan Lascu, "Sharp Hausdorff Dimension Bounds for Sets with Bounded and Growing Digits
   in $N$-expansions", arXiv:2603.27635, https://arxiv.org/abs/2603.27635. Original paper
   Copyright © 2026 Andreea Catalina Chitu, Gabriela Ileana Sebe, Dan Lascu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2603_27635.Convergents

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Positivity

/-!
# Fundamental Intervals, Metric Estimates, and Symbolic Coding

This module formalizes fundamental intervals of order $n$ (Definition 3.2), their Möbius endpoint
characterization (`\eqref{3.1}`), Proposition 3.3 (exact length formula, two-sided bounds in terms
of $q_n^2$, and child-to-parent ratio bounds), uniform diameter decay, 1-Lipschitzness of Möbius
branches, non-adjacent sibling separation, and the symbolic coding map `digitSeqToReal` for
`arXiv:2603.27635`, Section 3.

## Main declarations

- **Fundamental intervals**: `fundamentalInterval`, `fundamentalIntervalLeft`,
  `fundamentalIntervalRight`, `fundamentalIntervalClosed`,
  `fundamentalInterval_eq_Ioo_inter_irrational`, `fundamentalInterval_disjoint_of_ne`,
  `fundamentalIntervalClosed_snoc_subset`, `fundamentalIntervalClosed_sep_of_add_two_le`.
- **Metric estimates (Proposition 3.3)**: `diam_fundamentalInterval`,
  `diam_fundamentalIntervalClosed`, `ediam_fundamentalInterval`, `volume_fundamentalInterval`,
  `fundamentalInterval_diam_bounds`, `fundamentalInterval_diam_ratio_bounds`,
  `diam_fundamentalInterval_le_inv_two_pow`, `lipschitzOnWith_nExpansionMobius`.
- **Symbolic coding**: `digitSeqToReal`, `digitSeqToReal_mem_closed`, `digitSeqToReal_spec`,
  `digitSeqToReal_mem_fundamentalInterval`, `digitSeqToReal_eq_of_mem_closed`,
  `dist_digitSeqToReal_le`.

## Source correspondence

- Section 3, Definition 3.2 (`\label{def.3.2}`, lines 267–272): `fundamentalInterval`.
- Section 3, `\eqref{3.1}` (lines 276–281): `fundamentalIntervalLeft`,
  `fundamentalIntervalRight`, `fundamentalInterval_eq_Ioo_inter_irrational`.
- Section 3, Proposition 3.3(i)–(iii) (`\label{prop:interval-length}`, lines 285–330):
  `diam_fundamentalInterval`, `fundamentalInterval_diam_bounds`,
  `fundamentalInterval_diam_ratio_bounds`.

## Formalization Notes

None. (`diam_fundamentalInterval_le_inv_two_pow` supplies the uniform decay `≤ 2^{-(n-1)}` valid
for all `N ≥ 1`, repairing the `N = 1` decay step in Section 4.1.)
-/

public section

namespace Papers.arxiv_2603_27635

open MeasureTheory

/-! ### Definition 3.2 and endpoints of fundamental intervals -/

/-- The fundamental interval `I_n(w)` of order `n` consisting of irrational numbers in `(0, 1)`
whose first `n` digits in the `N`-expansion match `w : Fin n → ℕ`. -/
def fundamentalInterval (N : ℕ) {n : ℕ} (w : Fin n → ℕ) : Set ℝ :=
  {x ∈ Set.Ioo 0 1 | Irrational x ∧ ∀ i : Fin n, nExpansionDigit N (i.1 + 1) x = w i}

theorem fundamentalInterval_def (N : ℕ) {n : ℕ} (w : Fin n → ℕ) :
    fundamentalInterval N w =
      {x ∈ Set.Ioo 0 1 | Irrational x ∧ ∀ i : Fin n, nExpansionDigit N (i.1 + 1) x = w i} := by
  rfl

@[simp, grind =] theorem mem_fundamentalInterval_iff {N n : ℕ} {w : Fin n → ℕ} {x : ℝ} :
    x ∈ fundamentalInterval N w ↔
      x ∈ Set.Ioo 0 1 ∧ Irrational x ∧ ∀ i : Fin n, nExpansionDigit N (i.1 + 1) x = w i := by
  rfl

/-- The order-0 fundamental interval consists of all irrationals in `(0, 1)`. -/
theorem fundamentalInterval_zero (N : ℕ) (w : Fin 0 → ℕ) :
    fundamentalInterval N w = {x ∈ Set.Ioo 0 1 | Irrational x} := by
  ext x
  simp [mem_fundamentalInterval_iff]

/-- Every fundamental interval is contained in `(0, 1)`. -/
theorem fundamentalInterval_subset_Ioo (N : ℕ) {n : ℕ} (w : Fin n → ℕ) :
    fundamentalInterval N w ⊆ Set.Ioo 0 1 :=
  fun _ hx ↦ (mem_fundamentalInterval_iff.mp hx).1

/-- Appending a digit shrinks the fundamental interval: `I_{n+1}(w, k) ⊆ I_n(w)`. -/
theorem fundamentalInterval_snoc_subset (N : ℕ) {n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    fundamentalInterval N (Fin.snoc w k) ⊆ fundamentalInterval N w := by
  intro x hx
  rcases mem_fundamentalInterval_iff.mp hx with ⟨hx01, hirr, hdig⟩
  refine mem_fundamentalInterval_iff.mpr ⟨hx01, hirr, fun i ↦ ?_⟩
  simpa [Fin.snoc_castSucc] using hdig i.castSucc

/-- Distinct order-`n` words define disjoint fundamental intervals. -/
theorem fundamentalInterval_disjoint_of_ne (N : ℕ) {n : ℕ} {w₁ w₂ : Fin n → ℕ} (hne : w₁ ≠ w₂) :
    Disjoint (fundamentalInterval N w₁) (fundamentalInterval N w₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  exact ((mem_fundamentalInterval_iff.mp hx₁).2.2 i).symm.trans
    ((mem_fundamentalInterval_iff.mp hx₂).2.2 i)

/-- The left endpoint of `I_n(w)`: `p_n / q_n` for even `n`, `(p_n + p_{n-1}) / (q_n + q_{n-1})`
for odd `n`. -/
noncomputable def fundamentalIntervalLeft (N : ℕ) {n : ℕ} (w : Fin n → ℕ) : ℝ :=
  if Even n then nExpansionMobius N (extendWord w) n 0
  else nExpansionMobius N (extendWord w) n 1

/-- The right endpoint of `I_n(w)`: `(p_n + p_{n-1}) / (q_n + q_{n-1})` for even `n`, `p_n / q_n`
for odd `n`. -/
noncomputable def fundamentalIntervalRight (N : ℕ) {n : ℕ} (w : Fin n → ℕ) : ℝ :=
  if Even n then nExpansionMobius N (extendWord w) n 1
  else nExpansionMobius N (extendWord w) n 0

/-- The closed fundamental interval `[a_w, b_w]` spanned by the endpoints of `I_n(w)`. -/
noncomputable def fundamentalIntervalClosed (N : ℕ) {n : ℕ} (w : Fin n → ℕ) : Set ℝ :=
  Set.Icc (fundamentalIntervalLeft N w) (fundamentalIntervalRight N w)

theorem fundamentalIntervalLeft_def (N : ℕ) {n : ℕ} (w : Fin n → ℕ) :
    fundamentalIntervalLeft N w =
      if Even n then nExpansionMobius N (extendWord w) n 0
      else nExpansionMobius N (extendWord w) n 1 := by rfl

theorem fundamentalIntervalRight_def (N : ℕ) {n : ℕ} (w : Fin n → ℕ) :
    fundamentalIntervalRight N w =
      if Even n then nExpansionMobius N (extendWord w) n 1
      else nExpansionMobius N (extendWord w) n 0 := by rfl

theorem fundamentalIntervalClosed_def (N : ℕ) {n : ℕ} (w : Fin n → ℕ) :
    fundamentalIntervalClosed N w =
      Set.Icc (fundamentalIntervalLeft N w) (fundamentalIntervalRight N w) := by rfl

@[simp, grind =] theorem mem_fundamentalIntervalClosed_iff {N n : ℕ} {w : Fin n → ℕ} {x : ℝ} :
    x ∈ fundamentalIntervalClosed N w ↔
      fundamentalIntervalLeft N w ≤ x ∧ x ≤ fundamentalIntervalRight N w := by rfl

@[simp] theorem fundamentalIntervalLeft_zero (N : ℕ) (w : Fin 0 → ℕ) :
    fundamentalIntervalLeft N w = 0 := by
  simp [fundamentalIntervalLeft_def]

@[simp] theorem fundamentalIntervalRight_zero (N : ℕ) (w : Fin 0 → ℕ) :
    fundamentalIntervalRight N w = 1 := by
  simp [fundamentalIntervalRight_def]

/-! ### Monotonicity and image of the Möbius branch (`\eqref{3.1}`) -/

private lemma extendWord_ge {N n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, N ≤ w i) :
    ∀ i < n, N ≤ extendWord w i :=
  fun i hi ↦ by simpa [hi] using hw ⟨i, hi⟩

private lemma extendWord_pos {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ} (hw : ∀ i, N ≤ w i) :
    ∀ i < n, 1 ≤ extendWord w i :=
  fun i hi ↦ hN.trans (extendWord_ge hw i hi)

private lemma snoc_ge {N n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, N ≤ w i) {k : ℕ} (hk : N ≤ k) :
    ∀ i : Fin (n + 1), N ≤ (Fin.snoc w k : Fin (n + 1) → ℕ) i := by
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using hk
  · simpa [Fin.snoc_castSucc] using hw j

private lemma nExpansionMobius_snoc_step (N : ℕ) {n : ℕ} (w : Fin n → ℕ) (k : ℕ) {t : ℝ}
    (hu : (k : ℝ) + t ≠ 0) :
    nExpansionMobius N (extendWord w) n ((N : ℝ) / ((k : ℝ) + t)) =
      nExpansionMobius N (extendWord (Fin.snoc w k)) (n + 1) t := by
  have hcongr := nExpansionMobius_congr (N := N) (n := n)
    (ε := extendWord w) (ε' := extendWord (Fin.snoc w k))
    (fun i hi ↦ by
      rw [extendWord_of_lt _ hi, extendWord_of_lt _ (Nat.lt_succ_of_lt hi)]
      have hcast : (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (n + 1)) = (⟨i, hi⟩ : Fin n).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]) ((N : ℝ) / ((k : ℝ) + t))
  rw [hcongr]
  have hlast : extendWord (Fin.snoc w k) n = k := by
    rw [extendWord_of_lt _ (Nat.lt_succ_self n)]
    have hl : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [hl, Fin.snoc_last]
  have hu' : (extendWord (Fin.snoc w k) n : ℝ) + t ≠ 0 := by rw [hlast]; exact hu
  have hstep := nExpansionMobius_step N (extendWord (Fin.snoc w k)) n hu'
  rwa [hlast] at hstep

/-- Exact length `b_w - a_w = N^n / (q_n (q_n + q_{n-1}))` between the endpoints of `I_n(w)`. -/
theorem fundamentalIntervalRight_sub_left {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ}
    (hw : ∀ i, N ≤ w i) :
    fundamentalIntervalRight N w - fundamentalIntervalLeft N w =
      (N : ℝ) ^ n /
        ((nExpansionDen N (extendWord w) n : ℝ) *
          ((nExpansionDen N (extendWord w) n : ℝ) +
            (nExpansionDenAux N (extendWord w) n : ℝ))) := by
  have hpos := extendWord_pos hN hw
  by_cases he : Even n
  · simp only [fundamentalIntervalRight_def, fundamentalIntervalLeft_def, he, ↓reduceIte]
    rw [nExpansionMobius_sub hpos le_rfl zero_le_one]
    simp [he.neg_pow, mul_comm]
  · simp only [fundamentalIntervalRight_def, fundamentalIntervalLeft_def, he, ↓reduceIte]
    rw [nExpansionMobius_sub hpos zero_le_one le_rfl]
    have hodd : Odd n := Nat.not_even_iff_odd.mp he
    simp [hodd.neg_pow]

/-- For `1 ≤ N` and admissible `w`, the left endpoint is strictly less than the right endpoint. -/
theorem fundamentalIntervalLeft_lt_right {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ}
    (hw : ∀ i, N ≤ w i) : fundamentalIntervalLeft N w < fundamentalIntervalRight N w := by
  have hsub := fundamentalIntervalRight_sub_left hN hw
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hq_pos : (0 : ℝ) < (nExpansionDen N (extendWord w) n : ℝ) := by
    exact_mod_cast nExpansionDen_pos (extendWord_pos hN hw)
  have hqa_nonneg : (0 : ℝ) ≤ (nExpansionDenAux N (extendWord w) n : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < fundamentalIntervalRight N w - fundamentalIntervalLeft N w := by
    rw [hsub]; positivity
  linarith

/-- On `[0, ∞)`, `nExpansionMobius N ε n` is strictly increasing for even `n`. -/
theorem nExpansionMobius_strictMonoOn {N n : ℕ} {ε : ℕ → ℕ} (hN : 1 ≤ N)
    (hε : ∀ i < n, 1 ≤ ε i) (he : Even n) :
    StrictMonoOn (nExpansionMobius N ε n) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hsub := nExpansionMobius_sub (N := N) hε ht₁ ht₂
  have hd₁ := nExpansionMobius_den_pos N hε ht₁
  have hd₂ := nExpansionMobius_den_pos N hε ht₂
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpos : 0 < nExpansionMobius N ε n t₂ - nExpansionMobius N ε n t₁ := by
    rw [hsub, he.neg_pow]
    exact div_pos (mul_pos (pow_pos hN_pos n) (sub_pos.mpr hlt)) (mul_pos hd₂ hd₁)
  linarith

/-- On `[0, ∞)`, `nExpansionMobius N ε n` is strictly decreasing for odd `n`. -/
theorem nExpansionMobius_strictAntiOn {N n : ℕ} {ε : ℕ → ℕ} (hN : 1 ≤ N)
    (hε : ∀ i < n, 1 ≤ ε i) (ho : ¬ Even n) :
    StrictAntiOn (nExpansionMobius N ε n) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hsub := nExpansionMobius_sub (N := N) hε ht₁ ht₂
  have hd₁ := nExpansionMobius_den_pos N hε ht₁
  have hd₂ := nExpansionMobius_den_pos N hε ht₂
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hodd : Odd n := Nat.not_even_iff_odd.mp ho
  have hneg : nExpansionMobius N ε n t₂ - nExpansionMobius N ε n t₁ < 0 := by
    rw [hsub, hodd.neg_pow, neg_mul]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (pow_pos hN_pos n) (sub_pos.mpr hlt)))
      (mul_pos hd₂ hd₁)
  linarith

/-- On `[0, ∞)`, `nExpansionMobius N ε n` is continuous whenever digits are positive. -/
theorem nExpansionMobius_continuousOn {N n : ℕ} {ε : ℕ → ℕ} (hε : ∀ i < n, 1 ≤ ε i) :
    ContinuousOn (nExpansionMobius N ε n) (Set.Ici 0) := by
  have heq : nExpansionMobius N ε n = fun t : ℝ ↦
      ((nExpansionNum N ε n : ℝ) + t * (nExpansionNumAux N ε n : ℝ)) /
        ((nExpansionDen N ε n : ℝ) + t * (nExpansionDenAux N ε n : ℝ)) := by
    funext t; exact nExpansionMobius_def N ε n t
  rw [heq]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦
    (nExpansionMobius_den_pos N hε ht).ne'

/-- Image of `(0, 1)` under the order-`n` Möbius branch is `(a_w, b_w)`. -/
theorem nExpansionMobius_image_Ioo {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ} (hw : ∀ i, N ≤ w i) :
    nExpansionMobius N (extendWord w) n '' Set.Ioo 0 1 =
      Set.Ioo (fundamentalIntervalLeft N w) (fundamentalIntervalRight N w) := by
  have hpos := extendWord_pos hN hw
  have hcont : ContinuousOn (nExpansionMobius N (extendWord w) n) (Set.Icc 0 1) :=
    (nExpansionMobius_continuousOn hpos).mono fun _ hx ↦ hx.1
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases he : Even n
    · have hmono := nExpansionMobius_strictMonoOn hN hpos he
      simp only [Set.mem_Ioo, fundamentalIntervalLeft_def, fundamentalIntervalRight_def, he,
        ↓reduceIte]
      exact ⟨hmono le_rfl ht.1.le ht.1, hmono ht.1.le zero_le_one ht.2⟩
    · have hanti := nExpansionMobius_strictAntiOn hN hpos he
      simp only [Set.mem_Ioo, fundamentalIntervalLeft_def, fundamentalIntervalRight_def, he,
        ↓reduceIte]
      exact ⟨hanti ht.1.le zero_le_one ht.2, hanti le_rfl ht.1.le ht.1⟩
  · intro hx
    by_cases he : Even n
    · simp only [Set.mem_Ioo, fundamentalIntervalLeft_def, fundamentalIntervalRight_def, he,
        ↓reduceIte] at hx
      exact intermediate_value_Ioo zero_le_one hcont hx
    · simp only [Set.mem_Ioo, fundamentalIntervalLeft_def, fundamentalIntervalRight_def, he,
        ↓reduceIte] at hx
      exact intermediate_value_Ioo' zero_le_one hcont hx

/-- Image of `[0, 1]` under the order-`n` Möbius branch is the closed fundamental interval. -/
theorem nExpansionMobius_image_Icc {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ} (hw : ∀ i, N ≤ w i) :
    nExpansionMobius N (extendWord w) n '' Set.Icc 0 1 = fundamentalIntervalClosed N w := by
  have hpos := extendWord_pos hN hw
  have hcont : ContinuousOn (nExpansionMobius N (extendWord w) n) (Set.Icc 0 1) :=
    (nExpansionMobius_continuousOn hpos).mono fun _ hx ↦ hx.1
  ext x
  rw [mem_fundamentalIntervalClosed_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases he : Even n
    · have hmono := (nExpansionMobius_strictMonoOn hN hpos he).monotoneOn
      simp only [fundamentalIntervalLeft_def, fundamentalIntervalRight_def, he, ↓reduceIte]
      exact ⟨hmono le_rfl ht.1 ht.1, hmono ht.1 zero_le_one ht.2⟩
    · have hanti := (nExpansionMobius_strictAntiOn hN hpos he).antitoneOn
      simp only [fundamentalIntervalLeft_def, fundamentalIntervalRight_def, he, ↓reduceIte]
      exact ⟨hanti ht.1 zero_le_one ht.2, hanti le_rfl ht.1 ht.1⟩
  · intro hx
    by_cases he : Even n
    · simp only [fundamentalIntervalLeft_def, fundamentalIntervalRight_def, he, ↓reduceIte] at hx
      exact intermediate_value_Icc zero_le_one hcont hx
    · simp only [fundamentalIntervalLeft_def, fundamentalIntervalRight_def, he, ↓reduceIte] at hx
      exact intermediate_value_Icc' zero_le_one hcont hx

/-- Equation (3.1) on irrationals: `I_n(w) = (a_w, b_w) ∩ {x | Irrational x}`. -/
theorem fundamentalInterval_eq_Ioo_inter_irrational {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ}
    (hw : ∀ i, N ≤ w i) :
    fundamentalInterval N w =
      Set.Ioo (fundamentalIntervalLeft N w) (fundamentalIntervalRight N w) ∩
        {x | Irrational x} := by
  ext x
  rw [mem_fundamentalInterval_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    ← nExpansionMobius_image_Ioo hN hw]
  constructor
  · rintro ⟨hx01, hirr, hdig⟩
    refine ⟨⟨(nExpansionMap N)^[n] x, iterate_nExpansionMap_mem_Ioo hN hx01 hirr n, ?_⟩, hirr⟩
    exact (eq_nExpansionMobius_iterate hN hx01 hirr fun i hi ↦ by
      simpa [hi] using hdig ⟨i, hi⟩).symm
  · rintro ⟨⟨t, ht, rfl⟩, hirr⟩
    have hge := extendWord_ge hw
    refine ⟨nExpansionMobius_mem_Ioo hN hge ht, hirr, fun i ↦ ?_⟩
    simpa [extendWord_fin] using nExpansionDigit_nExpansionMobius hN hge ht i.2

/-- Every fundamental interval is contained in its closed interval. -/
theorem fundamentalInterval_subset_closed {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ}
    (hw : ∀ i, N ≤ w i) : fundamentalInterval N w ⊆ fundamentalIntervalClosed N w := by
  rw [fundamentalInterval_eq_Ioo_inter_irrational hN hw, fundamentalIntervalClosed_def]
  exact Set.inter_subset_left.trans Set.Ioo_subset_Icc_self

/-- Every admissible fundamental interval is nonempty. -/
theorem fundamentalInterval_nonempty {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ} (hw : ∀ i, N ≤ w i) :
    (fundamentalInterval N w).Nonempty := by
  rw [fundamentalInterval_eq_Ioo_inter_irrational hN hw]
  obtain ⟨x, hirr, h1, h2⟩ := exists_irrational_btwn (fundamentalIntervalLeft_lt_right hN hw)
  exact ⟨x, ⟨h1, h2⟩, hirr⟩

/-- Appending an admissible digit `k ≥ N` nests closed fundamental intervals. -/
theorem fundamentalIntervalClosed_snoc_subset {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ}
    (hw : ∀ i, N ≤ w i) {k : ℕ} (hk : N ≤ k) :
    fundamentalIntervalClosed N (Fin.snoc w k) ⊆ fundamentalIntervalClosed N w := by
  rw [← nExpansionMobius_image_Icc hN (snoc_ge hw hk), ← nExpansionMobius_image_Icc hN hw]
  rintro x ⟨t, ht, rfl⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hk_le : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hu_pos : 0 < (k : ℝ) + t := by linarith [ht.1]
  refine ⟨(N : ℝ) / ((k : ℝ) + t), ⟨div_nonneg hN_pos.le hu_pos.le,
    (div_le_one hu_pos).mpr (by linarith [ht.1])⟩, nExpansionMobius_snoc_step N w k hu_pos.ne'⟩

/-- Left endpoints increase when appending a digit. -/
theorem fundamentalIntervalLeft_le_snoc {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ}
    (hw : ∀ i, N ≤ w i) {k : ℕ} (hk : N ≤ k) :
    fundamentalIntervalLeft N w ≤ fundamentalIntervalLeft N (Fin.snoc w k) := by
  have hmem : fundamentalIntervalLeft N (Fin.snoc w k) ∈ fundamentalIntervalClosed N w :=
    fundamentalIntervalClosed_snoc_subset hN hw hk
      (mem_fundamentalIntervalClosed_iff.mpr
        ⟨le_rfl, (fundamentalIntervalLeft_lt_right hN (snoc_ge hw hk)).le⟩)
  exact (mem_fundamentalIntervalClosed_iff.mp hmem).1

/-- Right endpoints decrease when appending a digit. -/
theorem fundamentalIntervalRight_snoc_le {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ}
    (hw : ∀ i, N ≤ w i) {k : ℕ} (hk : N ≤ k) :
    fundamentalIntervalRight N (Fin.snoc w k) ≤ fundamentalIntervalRight N w := by
  have hmem : fundamentalIntervalRight N (Fin.snoc w k) ∈ fundamentalIntervalClosed N w :=
    fundamentalIntervalClosed_snoc_subset hN hw hk
      (mem_fundamentalIntervalClosed_iff.mpr
        ⟨(fundamentalIntervalLeft_lt_right hN (snoc_ge hw hk)).le, le_rfl⟩)
  exact (mem_fundamentalIntervalClosed_iff.mp hmem).2

/-- Open fundamental intervals of distinct admissible order-`n` words are disjoint. -/
theorem fundamentalInterval_Ioo_disjoint_of_ne {N n : ℕ} (hN : 1 ≤ N) {w₁ w₂ : Fin n → ℕ}
    (hw₁ : ∀ i, N ≤ w₁ i) (hw₂ : ∀ i, N ≤ w₂ i) (hne : w₁ ≠ w₂) :
    Disjoint (Set.Ioo (fundamentalIntervalLeft N w₁) (fundamentalIntervalRight N w₁))
      (Set.Ioo (fundamentalIntervalLeft N w₂) (fundamentalIntervalRight N w₂)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hlt : max (fundamentalIntervalLeft N w₁) (fundamentalIntervalLeft N w₂) <
      min (fundamentalIntervalRight N w₁) (fundamentalIntervalRight N w₂) :=
    lt_min (max_lt (hx₁.1.trans hx₁.2) (hx₂.1.trans hx₁.2))
      (max_lt (hx₁.1.trans hx₂.2) (hx₂.1.trans hx₂.2))
  obtain ⟨y, hirr, hy1, hy2⟩ := exists_irrational_btwn hlt
  have h1 : y ∈ fundamentalInterval N w₁ := by
    rw [fundamentalInterval_eq_Ioo_inter_irrational hN hw₁]
    exact ⟨⟨(le_max_left _ _).trans_lt hy1, hy2.trans_le (min_le_left _ _)⟩, hirr⟩
  have h2 : y ∈ fundamentalInterval N w₂ := by
    rw [fundamentalInterval_eq_Ioo_inter_irrational hN hw₂]
    exact ⟨⟨(le_max_right _ _).trans_lt hy1, hy2.trans_le (min_le_right _ _)⟩, hirr⟩
  exact Set.disjoint_left.mp (fundamentalInterval_disjoint_of_ne N hne) h1 h2

/-! ### Proposition 3.3: exact lengths, bounds, ratio estimates, and uniform decay -/

/-- Exact diameter of `(a, b) ∩ {x | Irrational x}` equals `b - a` when `a < b`. -/
private lemma diam_Ioo_inter_irrational {a b : ℝ} (hab : a < b) :
    Metric.diam (Set.Ioo a b ∩ {x : ℝ | Irrational x}) = b - a := by
  have hbd : Bornology.IsBounded (Set.Ioo a b ∩ {x : ℝ | Irrational x}) :=
    (Metric.isBounded_Icc a b).subset (Set.inter_subset_left.trans Set.Ioo_subset_Icc_self)
  apply le_antisymm
  · calc Metric.diam (Set.Ioo a b ∩ {x : ℝ | Irrational x})
        ≤ Metric.diam (Set.Icc a b) :=
          Metric.diam_mono (Set.inter_subset_left.trans Set.Ioo_subset_Icc_self)
            (Metric.isBounded_Icc a b)
      _ = b - a := Real.diam_Icc hab.le
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 2) ((b - a) / 4)
    have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
    have hδ_le : 2 * δ ≤ ε := by have := min_le_left (ε / 2) ((b - a) / 4); linarith
    have hδ_lt : a + δ < b - δ := by have := min_le_right (ε / 2) ((b - a) / 4); linarith
    obtain ⟨x, hxi, hx1, hx2⟩ := exists_irrational_btwn (by linarith : a < a + δ)
    obtain ⟨y, hyi, hy1, hy2⟩ := exists_irrational_btwn (by linarith : b - δ < b)
    have hxS : x ∈ Set.Ioo a b ∩ {z : ℝ | Irrational z} := ⟨⟨hx1, by linarith⟩, hxi⟩
    have hyS : y ∈ Set.Ioo a b ∩ {z : ℝ | Irrational z} := ⟨⟨by linarith, hy2⟩, hyi⟩
    have hdist : b - a - 2 * δ ≤ dist x y := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    have hdiam := Metric.dist_le_diam_of_mem hbd hxS hyS
    linarith

/-- Proposition 3.3(i): exact diameter formula `|I_n(w)| = N^n / (q_n (q_n + q_{n-1}))`. -/
theorem diam_fundamentalInterval {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ} (hw : ∀ i, N ≤ w i) :
    Metric.diam (fundamentalInterval N w) =
      (N : ℝ) ^ n /
        ((nExpansionDen N (extendWord w) n : ℝ) *
          ((nExpansionDen N (extendWord w) n : ℝ) +
            (nExpansionDenAux N (extendWord w) n : ℝ))) := by
  rw [fundamentalInterval_eq_Ioo_inter_irrational hN hw,
    diam_Ioo_inter_irrational (fundamentalIntervalLeft_lt_right hN hw),
    fundamentalIntervalRight_sub_left hN hw]

/-- Diameter of the closed fundamental interval equals that of `I_n(w)`. -/
theorem diam_fundamentalIntervalClosed {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ}
    (hw : ∀ i, N ≤ w i) :
    Metric.diam (fundamentalIntervalClosed N w) = Metric.diam (fundamentalInterval N w) := by
  rw [fundamentalIntervalClosed_def, Real.diam_Icc (fundamentalIntervalLeft_lt_right hN hw).le,
    fundamentalIntervalRight_sub_left hN hw, diam_fundamentalInterval hN hw]

/-- Diameter of `I_0` equals `1`. -/
@[simp] theorem diam_fundamentalInterval_zero {N : ℕ} (hN : 1 ≤ N) (w : Fin 0 → ℕ) :
    Metric.diam (fundamentalInterval N w) = 1 := by
  rw [diam_fundamentalInterval hN (fun i ↦ Fin.elim0 i)]
  simp

/-- Positivity of the diameter of any admissible fundamental interval. -/
theorem diam_fundamentalInterval_pos {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ} (hw : ∀ i, N ≤ w i) :
    0 < Metric.diam (fundamentalInterval N w) := by
  rw [diam_fundamentalInterval hN hw, ← fundamentalIntervalRight_sub_left hN hw]
  exact sub_pos.mpr (fundamentalIntervalLeft_lt_right hN hw)

/-- Extended diameter of `I_n(w)` equals `ENNReal.ofReal (Metric.diam (I_n(w)))`. -/
theorem ediam_fundamentalInterval (N : ℕ) {n : ℕ} (w : Fin n → ℕ) :
    Metric.ediam (fundamentalInterval N w) =
      ENNReal.ofReal (Metric.diam (fundamentalInterval N w)) := by
  have hbd : Bornology.IsBounded (fundamentalInterval N w) :=
    (Metric.isBounded_Icc 0 1).subset
      ((fundamentalInterval_subset_Ioo N w).trans Set.Ioo_subset_Icc_self)
  rw [Metric.diam, ENNReal.ofReal_toReal hbd.ediam_ne_top]

/-- Lebesgue measure of `I_n(w)` equals `ENNReal.ofReal (Metric.diam (I_n(w)))`. -/
theorem volume_fundamentalInterval {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ} (hw : ∀ i, N ≤ w i) :
    volume (fundamentalInterval N w) = ENNReal.ofReal (Metric.diam (fundamentalInterval N w)) := by
  rw [diam_fundamentalInterval hN hw, ← fundamentalIntervalRight_sub_left hN hw,
    fundamentalInterval_eq_Ioo_inter_irrational hN hw]
  have hrat : volume {x : ℝ | ¬ Irrational x} = 0 := by
    have hset : {x : ℝ | ¬ Irrational x} = Set.range ((↑) : ℚ → ℝ) := by
      ext x; simp [Irrational]
    rw [hset]
    exact (Set.countable_range _).measure_zero volume
  have hdiff : Set.Ioo (fundamentalIntervalLeft N w) (fundamentalIntervalRight N w) ∩
      {x : ℝ | Irrational x} =
      Set.Ioo (fundamentalIntervalLeft N w) (fundamentalIntervalRight N w) \
        {x : ℝ | ¬ Irrational x} := by
    ext x; simp
  rw [hdiff, measure_sdiff_null hrat, Real.volume_Ioo]

/-- Proposition 3.3(ii) (`\eqref{eq:interval-bounds}`): two-sided bounds
`N^(n+1) / ((1 + N) q_n^2) ≤ |I_n(w)| ≤ N^n / q_n^2`. -/
theorem fundamentalInterval_diam_bounds {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ}
    (hw : ∀ i, N ≤ w i) :
    (N : ℝ) ^ (n + 1) / ((1 + (N : ℝ)) * (nExpansionDen N (extendWord w) n : ℝ) ^ 2) ≤
        Metric.diam (fundamentalInterval N w) ∧
      Metric.diam (fundamentalInterval N w) ≤
        (N : ℝ) ^ n / (nExpansionDen N (extendWord w) n : ℝ) ^ 2 := by
  rw [diam_fundamentalInterval hN hw]
  set q : ℝ := (nExpansionDen N (extendWord w) n : ℝ)
  set qa : ℝ := (nExpansionDenAux N (extendWord w) n : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hq_pos : 0 < q := Nat.cast_pos.mpr (nExpansionDen_pos (extendWord_pos hN hw))
  have hqa_nonneg : 0 ≤ qa := Nat.cast_nonneg _
  have hNqa : (N : ℝ) * qa ≤ q := by
    dsimp [q, qa]
    exact_mod_cast mul_nExpansionDenAux_le_den (N := N) (extendWord_ge hw)
  constructor
  · have hden_le : q * (q + qa) ≤ ((1 + (N : ℝ)) / (N : ℝ)) * q ^ 2 := by
      have h1 : q + qa ≤ ((1 + (N : ℝ)) / (N : ℝ)) * q := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hN_pos]
        nlinarith
      calc q * (q + qa) ≤ q * (((1 + (N : ℝ)) / (N : ℝ)) * q) :=
            mul_le_mul_of_nonneg_left h1 hq_pos.le
        _ = ((1 + (N : ℝ)) / (N : ℝ)) * q ^ 2 := by ring
    have heq : (N : ℝ) ^ (n + 1) / ((1 + (N : ℝ)) * q ^ 2) =
        (N : ℝ) ^ n / (((1 + (N : ℝ)) / (N : ℝ)) * q ^ 2) := by
      rw [pow_succ]; field_simp [hN_pos.ne', hq_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left (pow_nonneg hN_pos.le n) (mul_pos hq_pos (by linarith)) hden_le
  · have hden_ge : q ^ 2 ≤ q * (q + qa) := by nlinarith
    exact div_le_div_of_nonneg_left (pow_nonneg hN_pos.le n) (pow_pos hq_pos 2) hden_ge

/-- Proposition 3.3(iii) (`\eqref{3.3}`): child-to-parent length ratio bounds
`N / (3 k^2) ≤ |I_{n+1}(w, k)| / |I_n(w)| ≤ 2 N / k^2` for `k ≥ N`. -/
theorem fundamentalInterval_diam_ratio_bounds {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ}
    (hw : ∀ i, N ≤ w i) {k : ℕ} (hk : N ≤ k) :
    (N : ℝ) / (3 * (k : ℝ) ^ 2) ≤
        Metric.diam (fundamentalInterval N (Fin.snoc w k)) /
          Metric.diam (fundamentalInterval N w) ∧
      Metric.diam (fundamentalInterval N (Fin.snoc w k)) /
          Metric.diam (fundamentalInterval N w) ≤
        2 * (N : ℝ) / (k : ℝ) ^ 2 := by
  rw [diam_fundamentalInterval hN (snoc_ge hw hk), diam_fundamentalInterval hN hw,
    nExpansionDenAux_succ, nExpansionDen_extendWord_snoc_prev, nExpansionDen_extendWord_snoc]
  set q : ℝ := (nExpansionDen N (extendWord w) n : ℝ)
  set qa : ℝ := (nExpansionDenAux N (extendWord w) n : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hk_le : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hN_pos hk_le
  have hq_pos : 0 < q := Nat.cast_pos.mpr (nExpansionDen_pos (extendWord_pos hN hw))
  have hqa_nonneg : 0 ≤ qa := Nat.cast_nonneg _
  have hNqa : (N : ℝ) * qa ≤ q := by
    dsimp [q, qa]
    exact_mod_cast mul_nExpansionDenAux_le_den (N := N) (extendWord_ge hw)
  have hqa_le_q : qa ≤ q := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hcast1 : ((k * nExpansionDen N (extendWord w) n +
      N * nExpansionDenAux N (extendWord w) n : ℕ) : ℝ) = (k : ℝ) * q + (N : ℝ) * qa := by
    push_cast; rfl
  rw [hcast1]
  have hA_pos : 0 < (k : ℝ) * q + (N : ℝ) * qa := by positivity
  have hB_pos : 0 < (k : ℝ) * q + (N : ℝ) * qa + q := by positivity
  have hratio : ((N : ℝ) ^ (n + 1) / (((k : ℝ) * q + (N : ℝ) * qa) *
      ((k : ℝ) * q + (N : ℝ) * qa + q))) / ((N : ℝ) ^ n / (q * (q + qa))) =
      (N : ℝ) * (q * (q + qa)) /
        (((k : ℝ) * q + (N : ℝ) * qa) * ((k : ℝ) * q + (N : ℝ) * qa + q)) := by
    rw [pow_succ]; field_simp [hN_pos.ne', hq_pos.ne', hA_pos.ne', hB_pos.ne']
  rw [hratio]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (mul_pos hA_pos hB_pos)]
    have h1 : (k : ℝ) * q + (N : ℝ) * qa ≤ (k : ℝ) * (q + qa) := by nlinarith
    have h2 : (k : ℝ) * q + (N : ℝ) * qa + q ≤ 3 * (k : ℝ) * q := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hN.trans hk
      nlinarith
    have h3 : ((k : ℝ) * q + (N : ℝ) * qa) * ((k : ℝ) * q + (N : ℝ) * qa + q) ≤
        ((k : ℝ) * (q + qa)) * (3 * (k : ℝ) * q) :=
      mul_le_mul h1 h2 hB_pos.le (by positivity)
    nlinarith
  · rw [div_le_div_iff₀ (mul_pos hA_pos hB_pos) (by positivity)]
    have h1 : (k : ℝ) * q ≤ (k : ℝ) * q + (N : ℝ) * qa := by
      linarith [mul_nonneg hN_pos.le hqa_nonneg]
    have h2 : (k : ℝ) * q ≤ (k : ℝ) * q + (N : ℝ) * qa + q := by
      linarith [mul_nonneg hN_pos.le hqa_nonneg]
    have h3 : ((k : ℝ) * q) * ((k : ℝ) * q) ≤
        ((k : ℝ) * q + (N : ℝ) * qa) * ((k : ℝ) * q + (N : ℝ) * qa + q) :=
      mul_le_mul h1 h2 (by positivity) hA_pos.le
    have h4 : (N : ℝ) * (q * (q + qa)) * (k : ℝ) ^ 2 ≤
        2 * (N : ℝ) * (((k : ℝ) * q) * ((k : ℝ) * q)) := by
      have hq2 : q + qa ≤ 2 * q := by linarith
      have hk2q : 0 ≤ (N : ℝ) * q * (k : ℝ) ^ 2 := by positivity
      calc (N : ℝ) * (q * (q + qa)) * (k : ℝ) ^ 2
          = ((N : ℝ) * q * (k : ℝ) ^ 2) * (q + qa) := by ring
        _ ≤ ((N : ℝ) * q * (k : ℝ) ^ 2) * (2 * q) := mul_le_mul_of_nonneg_left hq2 hk2q
        _ = 2 * (N : ℝ) * (((k : ℝ) * q) * ((k : ℝ) * q)) := by ring
    nlinarith

/-- Uniform exponential diameter decay `|I_n(w)| ≤ 2^{-(n-1)}` valid for all `1 ≤ N`
(including `N = 1`) and `1 ≤ n`. -/
theorem diam_fundamentalInterval_le_inv_two_pow {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {w : Fin n → ℕ} (hw : ∀ i, N ≤ w i) :
    Metric.diam (fundamentalInterval N w) ≤ ((2 : ℝ)⁻¹) ^ (n - 1) := by
  have hup := (fundamentalInterval_diam_bounds hN hw).2
  have hsq : (N : ℝ) ^ n * (2 : ℝ) ^ (n - 1) ≤ (nExpansionDen N (extendWord w) n : ℝ) ^ 2 := by
    exact_mod_cast pow_mul_two_pow_pred_le_sq_nExpansionDen hN hn (extendWord_ge hw)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  calc Metric.diam (fundamentalInterval N w)
      ≤ (N : ℝ) ^ n / (nExpansionDen N (extendWord w) n : ℝ) ^ 2 := hup
    _ ≤ (N : ℝ) ^ n / ((N : ℝ) ^ n * (2 : ℝ) ^ (n - 1)) :=
        div_le_div_of_nonneg_left (pow_nonneg hN_pos.le n) (by positivity) hsq
    _ = ((2 : ℝ)⁻¹) ^ (n - 1) := by
        rw [div_mul_eq_div_div, div_self (pow_pos hN_pos n).ne', inv_pow, one_div]

/-- Every order-`n` Möbius branch is `1`-Lipschitz on `[0, 1]`. -/
theorem lipschitzOnWith_nExpansionMobius {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ}
    (hw : ∀ i, N ≤ w i) :
    LipschitzOnWith 1 (nExpansionMobius N (extendWord w) n) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, Real.dist_eq, nExpansionMobius_sub (extendWord_pos hN hw) ht₂.1 ht₁.1]
  have hq_ge : (N : ℝ) ^ n ≤ (nExpansionDen N (extendWord w) n : ℝ) := by
    exact_mod_cast pow_le_nExpansionDen_extendWord w hw
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNn_pos : 0 < (N : ℝ) ^ n := pow_pos hN_pos n
  have hqa_nonneg : (0 : ℝ) ≤ (nExpansionDenAux N (extendWord w) n : ℝ) := Nat.cast_nonneg _
  have hd1 : (N : ℝ) ^ n ≤ (nExpansionDen N (extendWord w) n : ℝ) +
      t₁ * (nExpansionDenAux N (extendWord w) n : ℝ) := by
    linarith [mul_nonneg ht₁.1 hqa_nonneg]
  have hd2 : (1 : ℝ) ≤ (nExpansionDen N (extendWord w) n : ℝ) +
      t₂ * (nExpansionDenAux N (extendWord w) n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hN)
    linarith [mul_nonneg ht₂.1 hqa_nonneg]
  have hden_ge : (N : ℝ) ^ n ≤
      ((nExpansionDen N (extendWord w) n : ℝ) +
        t₁ * (nExpansionDenAux N (extendWord w) n : ℝ)) *
      ((nExpansionDen N (extendWord w) n : ℝ) +
        t₂ * (nExpansionDenAux N (extendWord w) n : ℝ)) := by
    nlinarith
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hN_pos,
    abs_of_pos (lt_of_lt_of_le hNn_pos hden_ge)]
  calc (N : ℝ) ^ n * |t₁ - t₂| /
        (((nExpansionDen N (extendWord w) n : ℝ) +
            t₁ * (nExpansionDenAux N (extendWord w) n : ℝ)) *
          ((nExpansionDen N (extendWord w) n : ℝ) +
            t₂ * (nExpansionDenAux N (extendWord w) n : ℝ)))
      ≤ (N : ℝ) ^ n * |t₁ - t₂| / (N : ℝ) ^ n :=
        div_le_div_of_nonneg_left (mul_nonneg hNn_pos.le (abs_nonneg _)) hNn_pos hden_ge
    _ = |t₁ - t₂| := mul_div_cancel_left₀ _ hNn_pos.ne'

/-- Non-adjacent sibling separation: if `N ≤ k₁` and `k₁ + 2 ≤ k₂`, the closed child intervals
`I_{n+1}(w, k₁)` and `I_{n+1}(w, k₂)` are separated by at least `|I_{n+1}(w, k₁ + 1)|`. -/
theorem fundamentalIntervalClosed_sep_of_add_two_le {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ}
    (hw : ∀ i, N ≤ w i) {k₁ k₂ : ℕ} (hk₁ : N ≤ k₁) (hsep : k₁ + 2 ≤ k₂)
    {x y : ℝ} (hx : x ∈ fundamentalIntervalClosed N (Fin.snoc w k₁))
    (hy : y ∈ fundamentalIntervalClosed N (Fin.snoc w k₂)) :
    Metric.diam (fundamentalInterval N (Fin.snoc w (k₁ + 1))) ≤ |x - y| := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpos := extendWord_pos hN hw
  have hstep_img : ∀ k : ℕ, N ≤ k → ∀ z ∈ fundamentalIntervalClosed N (Fin.snoc w k),
      ∃ u ∈ Set.Icc ((N : ℝ) / ((k : ℝ) + 1)) ((N : ℝ) / (k : ℝ)),
        nExpansionMobius N (extendWord w) n u = z := by
    intro k hk z hz
    rw [← nExpansionMobius_image_Icc hN (snoc_ge hw hk)] at hz
    rcases hz with ⟨t, ht, rfl⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hN.trans hk
    have hu_pos : 0 < (k : ℝ) + t := by linarith [ht.1]
    exact ⟨(N : ℝ) / ((k : ℝ) + t),
      ⟨div_le_div_of_nonneg_left hN_pos.le hu_pos (by linarith [ht.2]),
       div_le_div_of_nonneg_left hN_pos.le hk_pos (by linarith [ht.1])⟩,
      nExpansionMobius_snoc_step N w k hu_pos.ne'⟩
  obtain ⟨u₁, hu₁, rfl⟩ := hstep_img k₁ hk₁ x hx
  obtain ⟨u₂, hu₂, rfl⟩ := hstep_img k₂ (by omega) y hy
  set a : ℝ := (N : ℝ) / ((k₁ : ℝ) + 2)
  set b : ℝ := (N : ℝ) / ((k₁ : ℝ) + 1)
  have ha_pos : 0 ≤ a := by positivity
  have hab : a ≤ b := div_le_div_of_nonneg_left hN_pos.le (by positivity) (by linarith)
  have hu₂_le_a : u₂ ≤ a := hu₂.2.trans
    (div_le_div_of_nonneg_left hN_pos.le (by positivity) (by exact_mod_cast hsep))
  have hb_le_u₁ : b ≤ u₁ := hu₁.1
  have hu₂_nonneg : 0 ≤ u₂ := le_trans (by positivity) hu₂.1
  have hmid : |nExpansionMobius N (extendWord w) n b - nExpansionMobius N (extendWord w) n a| =
      Metric.diam (fundamentalInterval N (Fin.snoc w (k₁ + 1))) := by
    have hwk1 := snoc_ge hw (k := k₁ + 1) (by omega)
    have hb_eq : nExpansionMobius N (extendWord w) n b =
        nExpansionMobius N (extendWord (Fin.snoc w (k₁ + 1))) (n + 1) 0 := by
      have hb' : b = (N : ℝ) / (((k₁ + 1 : ℕ) : ℝ) + 0) := by simp [b]
      rw [hb']
      exact nExpansionMobius_snoc_step N w (k₁ + 1) (by positivity)
    have ha_eq : nExpansionMobius N (extendWord w) n a =
        nExpansionMobius N (extendWord (Fin.snoc w (k₁ + 1))) (n + 1) 1 := by
      have ha' : a = (N : ℝ) / (((k₁ + 1 : ℕ) : ℝ) + 1) := by
        simp only [a, Nat.cast_add, Nat.cast_one]; ring_nf
      rw [ha']
      exact nExpansionMobius_snoc_step N w (k₁ + 1) (by positivity)
    rw [hb_eq, ha_eq, diam_fundamentalInterval hN hwk1, ← fundamentalIntervalRight_sub_left hN hwk1]
    have hlt := fundamentalIntervalLeft_lt_right hN hwk1
    by_cases he : Even (n + 1)
    · simp only [fundamentalIntervalRight_def, fundamentalIntervalLeft_def, he, ↓reduceIte] at hlt ⊢
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    · simp only [fundamentalIntervalRight_def, fundamentalIntervalLeft_def, he, ↓reduceIte] at hlt ⊢
      rw [abs_of_pos (sub_pos.mpr hlt)]
  rw [← hmid]
  by_cases he : Even n
  · have hmono := (nExpansionMobius_strictMonoOn hN hpos he).monotoneOn
    have h1 := hmono hu₂_nonneg ha_pos hu₂_le_a
    have h2 := hmono ha_pos (ha_pos.trans hab) hab
    have h3 := hmono (ha_pos.trans hab) (ha_pos.trans (hab.trans hb_le_u₁)) hb_le_u₁
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have hanti := (nExpansionMobius_strictAntiOn hN hpos he).antitoneOn
    have h1 := hanti hu₂_nonneg ha_pos hu₂_le_a
    have h2 := hanti ha_pos (ha_pos.trans hab) hab
    have h3 := hanti (ha_pos.trans hab) (ha_pos.trans (hab.trans hb_le_u₁)) hb_le_u₁
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-! ### Symbolic coding map `digitSeqToReal` -/

/-- Maps an infinite digit sequence `ω : ℕ → ℕ` to the nested intersection point
`⨆ n, fundamentalIntervalLeft N (ω|_n)`. -/
noncomputable def digitSeqToReal (N : ℕ) (ω : ℕ → ℕ) : ℝ :=
  ⨆ n : ℕ, fundamentalIntervalLeft N (fun i : Fin n ↦ ω i.1)

theorem digitSeqToReal_def (N : ℕ) (ω : ℕ → ℕ) :
    digitSeqToReal N ω = ⨆ n : ℕ, fundamentalIntervalLeft N (fun i : Fin n ↦ ω i.1) := by rfl

private lemma wordPrefix_snoc (ω : ℕ → ℕ) (n : ℕ) :
    (fun i : Fin (n + 1) ↦ ω i.1) = Fin.snoc (fun i : Fin n ↦ ω i.1) (ω n) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp [Fin.snoc_castSucc]

/-- For every admissible digit sequence `ω` (`∀ i, N ≤ ω i`), `digitSeqToReal N ω` lies in every
closed fundamental interval `fundamentalIntervalClosed N (ω|_n)`. -/
theorem digitSeqToReal_mem_closed {N : ℕ} (hN : 1 ≤ N) {ω : ℕ → ℕ} (hω : ∀ i, N ≤ ω i) (n : ℕ) :
    digitSeqToReal N ω ∈ fundamentalIntervalClosed N (fun i : Fin n ↦ ω i.1) := by
  have ha_mono : Monotone fun k : ℕ ↦ fundamentalIntervalLeft N (fun i : Fin k ↦ ω i.1) :=
    monotone_nat_of_le_succ fun k ↦ by
      rw [wordPrefix_snoc ω k]
      exact fundamentalIntervalLeft_le_snoc hN (fun i ↦ hω i.1) (hω k)
  have hb_anti : Antitone fun k : ℕ ↦ fundamentalIntervalRight N (fun i : Fin k ↦ ω i.1) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [wordPrefix_snoc ω k]
      exact fundamentalIntervalRight_snoc_le hN (fun i ↦ hω i.1) (hω k)
  have hle : ∀ k : ℕ, fundamentalIntervalLeft N (fun i : Fin k ↦ ω i.1) ≤
      fundamentalIntervalRight N (fun i : Fin k ↦ ω i.1) :=
    fun k ↦ (fundamentalIntervalLeft_lt_right hN (fun i ↦ hω i.1)).le
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ fundamentalIntervalLeft N (fun i : Fin k ↦ ω i.1)) :=
    ⟨fundamentalIntervalRight N (fun i : Fin 0 ↦ ω i.1), by
      rintro _ ⟨k, rfl⟩; exact (hle k).trans (hb_anti (Nat.zero_le k))⟩
  rw [mem_fundamentalIntervalClosed_iff, digitSeqToReal_def]
  refine ⟨le_ciSup hbdd n, ciSup_le fun k ↦ ?_⟩
  rcases le_total k n with hkn | hnk
  · exact (ha_mono hkn).trans (hle n)
  · exact (hle k).trans (hb_anti hnk)

/-- Two steps of nesting force a closed fundamental interval strictly inside the open parent. -/
private lemma fundamentalIntervalClosed_add_two_subset_Ioo {N : ℕ} (hN : 1 ≤ N) {ω : ℕ → ℕ}
    (hω : ∀ i, N ≤ ω i) (n : ℕ) :
    fundamentalIntervalClosed N (fun i : Fin (n + 2) ↦ ω i.1) ⊆
      Set.Ioo (fundamentalIntervalLeft N (fun i : Fin n ↦ ω i.1))
        (fundamentalIntervalRight N (fun i : Fin n ↦ ω i.1)) := by
  have hw0 : ∀ i : Fin n, N ≤ ω i.1 := fun i ↦ hω i.1
  have hw2 : ∀ i : Fin (n + 2), N ≤ ω i.1 := fun i ↦ hω i.1
  rw [← nExpansionMobius_image_Icc hN hw2, ← nExpansionMobius_image_Ioo hN hw0]
  rintro x ⟨u, hu, rfl⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : (N : ℝ) ≤ (ω n : ℝ) := by exact_mod_cast hω n
  have h2 : (N : ℝ) ≤ (ω (n + 1) : ℝ) := by exact_mod_cast hω (n + 1)
  have hu2_pos : 0 < (ω (n + 1) : ℝ) + u := by linarith [hu.1]
  set t' : ℝ := (N : ℝ) / ((ω (n + 1) : ℝ) + u)
  have ht'_pos : 0 < t' := div_pos hN_pos hu2_pos
  have ht'_le : t' ≤ 1 := (div_le_one hu2_pos).mpr (by linarith [hu.1])
  have hu1_pos : 0 < (ω n : ℝ) + t' := by linarith
  set t : ℝ := (N : ℝ) / ((ω n : ℝ) + t')
  have ht : t ∈ Set.Ioo 0 1 := ⟨div_pos hN_pos hu1_pos, (div_lt_one hu1_pos).mpr (by linarith)⟩
  refine ⟨t, ht, ?_⟩
  have hcongr1 : nExpansionMobius N (extendWord (fun i : Fin n ↦ ω i.1)) n t =
      nExpansionMobius N (extendWord (fun i : Fin (n + 2) ↦ ω i.1)) n t :=
    nExpansionMobius_congr (fun i hi ↦ by
      rw [extendWord_of_lt _ hi, extendWord_of_lt _ (by omega : i < n + 2)]) t
  rw [hcongr1]
  have he1 : extendWord (fun i : Fin (n + 2) ↦ ω i.1) n = ω n :=
    extendWord_of_lt _ (by omega)
  have he2 : extendWord (fun i : Fin (n + 2) ↦ ω i.1) (n + 1) = ω (n + 1) :=
    extendWord_of_lt _ (by omega)
  have hstep1 : nExpansionMobius N (extendWord (fun i : Fin (n + 2) ↦ ω i.1)) n t =
      nExpansionMobius N (extendWord (fun i : Fin (n + 2) ↦ ω i.1)) (n + 1) t' := by
    have hu1' : (extendWord (fun i : Fin (n + 2) ↦ ω i.1) n : ℝ) + t' ≠ 0 := by
      rw [he1]; exact hu1_pos.ne'
    simpa [t, he1] using nExpansionMobius_step N (extendWord (fun i : Fin (n + 2) ↦ ω i.1)) n hu1'
  have hstep2 : nExpansionMobius N (extendWord (fun i : Fin (n + 2) ↦ ω i.1)) (n + 1) t' =
      nExpansionMobius N (extendWord (fun i : Fin (n + 2) ↦ ω i.1)) (n + 2) u := by
    have hu2' : (extendWord (fun i : Fin (n + 2) ↦ ω i.1) (n + 1) : ℝ) + u ≠ 0 := by
      rw [he2]; exact hu2_pos.ne'
    simpa [t', he2] using
      nExpansionMobius_step N (extendWord (fun i : Fin (n + 2) ↦ ω i.1)) (n + 1) hu2'
  exact hstep1.trans hstep2

/-- Complete specification of `digitSeqToReal`: for every admissible sequence `ω`,
`digitSeqToReal N ω` lies in `(0, 1)`, is irrational, and has digits `ε_{i+1} = ω i`. -/
theorem digitSeqToReal_spec {N : ℕ} (hN : 1 ≤ N) {ω : ℕ → ℕ} (hω : ∀ i, N ≤ ω i) :
    digitSeqToReal N ω ∈ Set.Ioo 0 1 ∧ Irrational (digitSeqToReal N ω) ∧
      ∀ i : ℕ, nExpansionDigit N (i + 1) (digitSeqToReal N ω) = ω i := by
  have hIoo : ∀ n : ℕ, digitSeqToReal N ω ∈
      Set.Ioo (fundamentalIntervalLeft N (fun i : Fin n ↦ ω i.1))
        (fundamentalIntervalRight N (fun i : Fin n ↦ ω i.1)) :=
    fun n ↦ fundamentalIntervalClosed_add_two_subset_Ioo hN hω n
      (digitSeqToReal_mem_closed hN hω (n + 2))
  have hmob : ∀ n : ℕ, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      nExpansionMobius N (extendWord (fun i : Fin n ↦ ω i.1)) n t = digitSeqToReal N ω := by
    intro n
    have h := hIoo n
    rwa [← nExpansionMobius_image_Ioo hN (fun i ↦ hω i.1)] at h
  have hiter : ∀ n : ℕ, (nExpansionMap N)^[n] (digitSeqToReal N ω) ∈ Set.Ioo 0 1 := fun n ↦ by
    obtain ⟨t, ht, hteq⟩ := hmob n
    rw [← hteq, iterate_nExpansionMap_nExpansionMobius hN
      (extendWord_ge (fun i : Fin n ↦ hω i.1)) ht]
    exact ht
  have hx01 : digitSeqToReal N ω ∈ Set.Ioo 0 1 := by simpa using hiter 0
  have hirr : Irrational (digitSeqToReal N ω) := irrational_of_forall_iterate_mem_Ioo hiter
  refine ⟨hx01, hirr, fun i ↦ ?_⟩
  obtain ⟨t, ht, hteq⟩ := hmob (i + 1)
  rw [← hteq]
  simpa [extendWord_of_lt _ (Nat.lt_succ_self i)] using
    nExpansionDigit_nExpansionMobius hN (extendWord_ge (fun j : Fin (i + 1) ↦ hω j.1)) ht
      (Nat.lt_succ_self i)

/-- `digitSeqToReal N ω` belongs to every prefix fundamental interval `I_n(ω|_n)`. -/
theorem digitSeqToReal_mem_fundamentalInterval {N : ℕ} (hN : 1 ≤ N) {ω : ℕ → ℕ}
    (hω : ∀ i, N ≤ ω i) (n : ℕ) :
    digitSeqToReal N ω ∈ fundamentalInterval N (fun i : Fin n ↦ ω i.1) := by
  obtain ⟨hx01, hirr, hdig⟩ := digitSeqToReal_spec hN hω
  exact mem_fundamentalInterval_iff.mpr ⟨hx01, hirr, fun i ↦ hdig i.1⟩

/-- Uniqueness of the nested intersection point: any `x` belonging to all closed fundamental
intervals `fundamentalIntervalClosed N (ω|_n)` equals `digitSeqToReal N ω`. -/
theorem digitSeqToReal_eq_of_mem_closed {N : ℕ} (hN : 1 ≤ N) {ω : ℕ → ℕ} (hω : ∀ i, N ≤ ω i)
    {x : ℝ} (hx : ∀ n : ℕ, x ∈ fundamentalIntervalClosed N (fun i : Fin n ↦ ω i.1)) :
    x = digitSeqToReal N ω := by
  refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  have h1 := mem_fundamentalIntervalClosed_iff.mp (hx (n + 1))
  have h2 := mem_fundamentalIntervalClosed_iff.mp (digitSeqToReal_mem_closed hN hω (n + 1))
  have hdiam : fundamentalIntervalRight N (fun i : Fin (n + 1) ↦ ω i.1) -
      fundamentalIntervalLeft N (fun i : Fin (n + 1) ↦ ω i.1) ≤ ((2 : ℝ)⁻¹) ^ n := by
    rw [fundamentalIntervalRight_sub_left hN (fun i ↦ hω i.1),
      ← diam_fundamentalInterval hN (fun i ↦ hω i.1)]
    simpa using diam_fundamentalInterval_le_inv_two_pow hN (Nat.succ_pos n) (fun i ↦ hω i.1)
  have habs : |x - digitSeqToReal N ω| ≤
      fundamentalIntervalRight N (fun i : Fin (n + 1) ↦ ω i.1) -
        fundamentalIntervalLeft N (fun i : Fin (n + 1) ↦ ω i.1) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact habs.trans (hdiam.trans hn.le)

/-- Distance bound for sequences agreeing on their first `n` digits (`1 ≤ n`). -/
theorem dist_digitSeqToReal_le {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) {ω₁ ω₂ : ℕ → ℕ}
    (hω₁ : ∀ i, N ≤ ω₁ i) (hω₂ : ∀ i, N ≤ ω₂ i) (hagree : ∀ i < n, ω₁ i = ω₂ i) :
    dist (digitSeqToReal N ω₁) (digitSeqToReal N ω₂) ≤ ((2 : ℝ)⁻¹) ^ (n - 1) := by
  have heq : (fun i : Fin n ↦ ω₁ i.1) = (fun i : Fin n ↦ ω₂ i.1) := by
    ext i; exact hagree i.1 i.2
  have h1 := mem_fundamentalIntervalClosed_iff.mp (digitSeqToReal_mem_closed hN hω₁ n)
  have h2 := mem_fundamentalIntervalClosed_iff.mp (heq ▸ digitSeqToReal_mem_closed hN hω₂ n)
  rw [Real.dist_eq]
  have habs : |digitSeqToReal N ω₁ - digitSeqToReal N ω₂| ≤
      fundamentalIntervalRight N (fun i : Fin n ↦ ω₁ i.1) -
        fundamentalIntervalLeft N (fun i : Fin n ↦ ω₁ i.1) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [fundamentalIntervalRight_sub_left hN (fun i ↦ hω₁ i.1),
    ← diam_fundamentalInterval hN (fun i ↦ hω₁ i.1)] at habs
  exact habs.trans (diam_fundamentalInterval_le_inv_two_pow hN hn fun i ↦ hω₁ i.1)

end Papers.arxiv_2603_27635

end
