module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selma Benouadah, Mojtaba Vaezi, Ruizhan
   Shen, Hamid Jafarkhani, "End-to-End NOMA with Perfect and Quantized CSI Over Rayleigh Fading
   Channels", arXiv:2602.13446 (v1), https://arxiv.org/abs/2602.13446. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fairness-Weighted and Multi-SNR Floor-Mitigation Training Losses

This module formalizes the two training objectives introduced in `arXiv:2602.13446v1` for an
end-to-end two-user NOMA autoencoder over Rayleigh fading channels:

1. **Conditional user-fairness weighted loss**:
   $$\mathcal{L}(\gamma) = w \max(\mathcal{L}_1, \mathcal{L}_2)
     + \min(\mathcal{L}_1, \mathcal{L}_2),$$
   which reduces to the unweighted sum $\mathcal{L}_1 + \mathcal{L}_2$ at $w = 1$, decomposes as
   $(\mathcal{L}_1 + \mathcal{L}_2) + (w - 1)\max(\mathcal{L}_1, \mathcal{L}_2)$, is monotone in
   $w$ on nonnegative user losses, and for $w > 1$ assigns strictly greater marginal weight ($w$
   versus $1$) to the user experiencing the larger loss.
2. **Multi-SNR floor-mitigation batch loss**:
   $$\mathcal{L}_F = \sum_{i \in \mathcal{S}}
     \frac{\gamma_i}{\sum_{j \in \mathcal{S}} \gamma_j}\,\mathcal{L}(\gamma_i),$$
   a convex combination of per-SNR losses weighted proportionally to positive representative SNR
   values $\gamma_i > 0$, together with the concrete five-point representative SNR grid
   $\mathcal{S} = \{1, 5, 10, 15, 20\}$ whose normalized weights are
   $(1/51, 5/51, 10/51, 15/51, 20/51)$.

## Main declarations

* `Papers.arxiv_2602_13446.fairnessLoss`: conditional user-fairness weighted loss
  $w \max(L_1, L_2) + \min(L_1, L_2)$.
* `Papers.arxiv_2602_13446.fairnessLoss_comm`, `fairnessLoss_one`,
  `fairnessLoss_eq_sum_add_excess`, `fairnessLoss_mono_weight`,
  `fairnessLoss_strict_prioritizes_worse_user`: symmetry, $w = 1$ reduction, excess-over-sum
  decomposition, weight monotonicity, and strict prioritization of the worse user for $w > 1$.
* `Papers.arxiv_2602_13446.snrNormalizedWeight`: SNR-proportional batch weight
  $\gamma_i / \sum_{j \in S} \gamma_j$.
* `Papers.arxiv_2602_13446.floorMitigationLoss`: multi-SNR floor-mitigation batch loss
  $\sum_{i \in S} (\gamma_i / \sum_{j \in S} \gamma_j) L_i$.
* `Papers.arxiv_2602_13446.snrNormalizedWeight_pos`,
  `sum_snrNormalizedWeight_eq_one`, `snrNormalizedWeight_lt_of_lt`,
  `floorMitigationLoss_const`, `floorMitigationLoss_le_sup`,
  `inf_le_floorMitigationLoss`: simplex, strict SNR-monotonicity, constant-preservation, and
  convex-hull bounds.
* `Papers.arxiv_2602_13446.defaultSnrGrid`, `sum_defaultSnrGrid`,
  `snrNormalizedWeight_defaultSnrGrid`: the five-point representative SNR grid
  $![1, 5, 10, 15, 20]$ with sum $51$ and exact normalized weights.

## Source correspondence

* `fairnessLoss` and its algebraic and order properties — `arXiv:2602.13446v1`, Section III-B,
  `\eqref{Eq:loss_f}` (`main.tex` lines 157–165).
* `snrNormalizedWeight`, `floorMitigationLoss`, and `defaultSnrGrid` — `arXiv:2602.13446v1`,
  Section IV-E, floor-mitigation batch loss `\mathcal{L}_F` and representative SNR set
  `\mathcal{S} = \{1, 5, 10, 15, 20\}` (`main.tex` lines 285–290).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_13446

/-! ### Conditional user-fairness weighted loss -/

/-- Conditional user-fairness weighted two-user training loss
$w \max(L_1, L_2) + \min(L_1, L_2)$, assigning weight $w$ to the larger user loss and unit weight
to the smaller user loss. -/
def fairnessLoss (w L₁ L₂ : ℝ) : ℝ :=
  w * max L₁ L₂ + min L₁ L₂

theorem fairnessLoss_def :
    fairnessLoss = fun w L₁ L₂ ↦ w * max L₁ L₂ + min L₁ L₂ := by
  rfl

@[simp]
theorem fairnessLoss_apply (w L₁ L₂ : ℝ) :
    fairnessLoss w L₁ L₂ = w * max L₁ L₂ + min L₁ L₂ := by
  rfl

/-- `fairnessLoss` is symmetric in the two user losses $L_1$ and $L_2$. -/
theorem fairnessLoss_comm (w L₁ L₂ : ℝ) :
    fairnessLoss w L₁ L₂ = fairnessLoss w L₂ L₁ := by
  simp [max_comm, min_comm]

/-- At unit fairness weight $w = 1$, `fairnessLoss` reduces to the unweighted sum $L_1 + L_2$. -/
theorem fairnessLoss_one (L₁ L₂ : ℝ) :
    fairnessLoss 1 L₁ L₂ = L₁ + L₂ := by
  rw [fairnessLoss_apply, one_mul, max_add_min]

/-- `fairnessLoss` decomposes into the total loss $L_1 + L_2$ plus $(w - 1) \max(L_1, L_2)$. -/
theorem fairnessLoss_eq_sum_add_excess (w L₁ L₂ : ℝ) :
    fairnessLoss w L₁ L₂ = (L₁ + L₂) + (w - 1) * max L₁ L₂ := by
  have hsum : max L₁ L₂ + min L₁ L₂ = L₁ + L₂ := max_add_min L₁ L₂
  rw [fairnessLoss_apply]
  linarith

/-- On nonnegative user losses $0 \le L_1, L_2$ with nonnegative weight $0 \le w$,
`fairnessLoss w L₁ L₂` is nonnegative. -/
theorem fairnessLoss_nonneg {w L₁ L₂ : ℝ} (hw : 0 ≤ w) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    0 ≤ fairnessLoss w L₁ L₂ := by
  rw [fairnessLoss_apply]
  exact add_nonneg (mul_nonneg hw (le_trans hL₁ (le_max_left L₁ L₂))) (le_min hL₁ hL₂)

/-- For nonnegative user losses $0 \le L_1$ and $0 \le L_2$, `fairnessLoss` is monotone in the
fairness weight $w$. -/
theorem fairnessLoss_mono_weight {w₁ w₂ L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hw : w₁ ≤ w₂) :
    fairnessLoss w₁ L₁ L₂ ≤ fairnessLoss w₂ L₁ L₂ := by
  rcases le_total L₁ L₂ with h | h
  · rw [fairnessLoss_apply, fairnessLoss_apply, max_eq_right h]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hw hL₂) _
  · rw [fairnessLoss_apply, fairnessLoss_apply, max_eq_left h]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hw hL₁) _

/-- When $1 < w$ and $L_1 < L_2$, `fairnessLoss w L₁ L₂` evaluates to $w L_2 + L_1$ and strictly
exceeds the reversed weighting $w L_1 + L_2$ by $(w - 1)(L_2 - L_1) > 0$, assigning marginal
sensitivity $w$ to the worse user's loss versus $1$ to the better user's loss. -/
theorem fairnessLoss_strict_prioritizes_worse_user {w L₁ L₂ : ℝ}
    (hw : 1 < w) (hL : L₁ < L₂) :
    fairnessLoss w L₁ L₂ = w * L₂ + L₁ ∧ 0 < (w - 1) * (L₂ - L₁) := by
  refine ⟨?_, mul_pos (sub_pos.mpr hw) (sub_pos.mpr hL)⟩
  rw [fairnessLoss_apply, max_eq_right (le_of_lt hL), min_eq_left (le_of_lt hL)]

/-- Adding an increment $\delta > 0$ (with $L_1 + \delta \le L_2$) to the worse user's loss $L_2$
increases `fairnessLoss` by $w \delta$, strictly more than the increment $\delta$ produced by
adding $\delta$ to the better user's loss $L_1$ whenever $1 < w$. -/
theorem fairnessLoss_marginal_increment_worse_user {w L₁ L₂ δ : ℝ}
    (hw : 1 < w) (hδ : 0 < δ) (hL : L₁ + δ ≤ L₂) :
    fairnessLoss w (L₁ + δ) L₂ - fairnessLoss w L₁ L₂ = δ ∧
      fairnessLoss w L₁ (L₂ + δ) - fairnessLoss w L₁ L₂ = w * δ ∧
      fairnessLoss w (L₁ + δ) L₂ < fairnessLoss w L₁ (L₂ + δ) := by
  have hL₀ : L₁ ≤ L₂ := by linarith
  have hL₂ : L₁ ≤ L₂ + δ := by linarith
  have h1 : fairnessLoss w L₁ L₂ = w * L₂ + L₁ := by
    rw [fairnessLoss_apply, max_eq_right hL₀, min_eq_left hL₀]
  have h2 : fairnessLoss w (L₁ + δ) L₂ = w * L₂ + (L₁ + δ) := by
    rw [fairnessLoss_apply, max_eq_right hL, min_eq_left hL]
  have h3 : fairnessLoss w L₁ (L₂ + δ) = w * (L₂ + δ) + L₁ := by
    rw [fairnessLoss_apply, max_eq_right hL₂, min_eq_left hL₂]
  refine ⟨by linarith, by linarith, ?_⟩
  have hwδ : δ < w * δ := lt_mul_of_one_lt_left hδ hw
  linarith

/-! ### Multi-SNR floor-mitigation batch loss -/

/-- Normalized SNR weight $\gamma_i / \sum_{j \in S} \gamma_j$ associated with index $i$ relative
to a finite set $S$ of representative training SNRs. -/
def snrNormalizedWeight {ι : Type*} (S : Finset ι) (γ : ι → ℝ) (i : ι) : ℝ :=
  γ i / ∑ j ∈ S, γ j

theorem snrNormalizedWeight_def {ι : Type*} (S : Finset ι) (γ : ι → ℝ) :
    snrNormalizedWeight S γ = fun i ↦ γ i / ∑ j ∈ S, γ j := by
  rfl

@[simp]
theorem snrNormalizedWeight_apply {ι : Type*} (S : Finset ι) (γ : ι → ℝ) (i : ι) :
    snrNormalizedWeight S γ i = γ i / ∑ j ∈ S, γ j := by
  rfl

/-- Multi-SNR floor-mitigation batch loss
$\sum_{i \in S} (\gamma_i / \sum_{j \in S} \gamma_j)\,L_i$ combining per-SNR losses $L_i$ over a
finite set $S$ of representative training SNRs. -/
def floorMitigationLoss {ι : Type*} (S : Finset ι) (γ : ι → ℝ) (L : ι → ℝ) : ℝ :=
  ∑ i ∈ S, snrNormalizedWeight S γ i * L i

theorem floorMitigationLoss_def {ι : Type*} (S : Finset ι) (γ : ι → ℝ) :
    floorMitigationLoss S γ = fun L ↦ ∑ i ∈ S, snrNormalizedWeight S γ i * L i := by
  rfl

@[simp]
theorem floorMitigationLoss_apply {ι : Type*} (S : Finset ι) (γ : ι → ℝ) (L : ι → ℝ) :
    floorMitigationLoss S γ L = ∑ i ∈ S, snrNormalizedWeight S γ i * L i := by
  rfl

/-- When all representative SNRs on $S$ are strictly positive, every member $i \in S$ receives a
strictly positive normalized weight. -/
theorem snrNormalizedWeight_pos {ι : Type*} {S : Finset ι} {γ : ι → ℝ} {i : ι}
    (hγ : ∀ j ∈ S, 0 < γ j) (hi : i ∈ S) :
    0 < snrNormalizedWeight S γ i := by
  rw [snrNormalizedWeight_apply]
  exact div_pos (hγ i hi) (Finset.sum_pos hγ ⟨i, hi⟩)

/-- On any nonempty finite index set $S$ with strictly positive SNR values, the SNR-normalized
weights sum to $1$. -/
theorem sum_snrNormalizedWeight_eq_one {ι : Type*} {S : Finset ι} {γ : ι → ℝ}
    (hS : S.Nonempty) (hγ : ∀ j ∈ S, 0 < γ j) :
    ∑ i ∈ S, snrNormalizedWeight S γ i = 1 := by
  simp only [snrNormalizedWeight_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos hγ hS))

/-- On a nonempty finite set $S$ of strictly positive training SNRs, a strictly larger SNR receives
a strictly larger normalized batch weight. -/
theorem snrNormalizedWeight_lt_of_lt {ι : Type*} {S : Finset ι} {γ : ι → ℝ} {i₁ i₂ : ι}
    (hS : S.Nonempty) (hγ : ∀ j ∈ S, 0 < γ j) (hlt : γ i₁ < γ i₂) :
    snrNormalizedWeight S γ i₁ < snrNormalizedWeight S γ i₂ := by
  rw [snrNormalizedWeight_apply, snrNormalizedWeight_apply]
  exact div_lt_div_of_pos_right hlt (Finset.sum_pos hγ hS)

/-- On a nonempty finite set $S$ of strictly positive training SNRs, `snrNormalizedWeight S γ`
preserves and reflects strict SNR order. -/
theorem snrNormalizedWeight_lt_iff_lt {ι : Type*} {S : Finset ι} {γ : ι → ℝ} {i₁ i₂ : ι}
    (hS : S.Nonempty) (hγ : ∀ j ∈ S, 0 < γ j) :
    snrNormalizedWeight S γ i₁ < snrNormalizedWeight S γ i₂ ↔ γ i₁ < γ i₂ := by
  rw [snrNormalizedWeight_apply, snrNormalizedWeight_apply]
  exact div_lt_div_iff_of_pos_right (Finset.sum_pos hγ hS)

/-- If all per-SNR losses on a nonempty set $S$ of positive SNRs equal a constant $c$, then
`floorMitigationLoss S γ L` equals $c$. -/
theorem floorMitigationLoss_const {ι : Type*} {S : Finset ι} {γ L : ι → ℝ} {c : ℝ}
    (hS : S.Nonempty) (hγ : ∀ j ∈ S, 0 < γ j) (hL : ∀ i ∈ S, L i = c) :
    floorMitigationLoss S γ L = c := by
  rw [floorMitigationLoss_apply]
  calc
    ∑ i ∈ S, snrNormalizedWeight S γ i * L i
        = ∑ i ∈ S, snrNormalizedWeight S γ i * c :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hL i hi]
    _ = (∑ i ∈ S, snrNormalizedWeight S γ i) * c := (Finset.sum_mul S _ c).symm
    _ = 1 * c := by rw [sum_snrNormalizedWeight_eq_one hS hγ]
    _ = c := one_mul c

/-- Convex-hull upper bound: on a nonempty set $S$ of strictly positive SNRs,
`floorMitigationLoss S γ L` is bounded above by the maximum per-SNR loss on $S$. -/
theorem floorMitigationLoss_le_sup {ι : Type*} {S : Finset ι} {γ : ι → ℝ} (L : ι → ℝ)
    (hS : S.Nonempty) (hγ : ∀ j ∈ S, 0 < γ j) :
    floorMitigationLoss S γ L ≤ S.sup' hS L := by
  rw [floorMitigationLoss_apply]
  calc
    ∑ i ∈ S, snrNormalizedWeight S γ i * L i
        ≤ ∑ i ∈ S, snrNormalizedWeight S γ i * S.sup' hS L := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' L hi)
        (le_of_lt (snrNormalizedWeight_pos hγ hi))
    _ = (∑ i ∈ S, snrNormalizedWeight S γ i) * S.sup' hS L := (Finset.sum_mul S _ _).symm
    _ = 1 * S.sup' hS L := by rw [sum_snrNormalizedWeight_eq_one hS hγ]
    _ = S.sup' hS L := one_mul _

/-- Convex-hull lower bound: on a nonempty set $S$ of strictly positive SNRs,
`floorMitigationLoss S γ L` is bounded below by the minimum per-SNR loss on $S$. -/
theorem inf_le_floorMitigationLoss {ι : Type*} {S : Finset ι} {γ : ι → ℝ} (L : ι → ℝ)
    (hS : S.Nonempty) (hγ : ∀ j ∈ S, 0 < γ j) :
    S.inf' hS L ≤ floorMitigationLoss S γ L := by
  rw [floorMitigationLoss_apply]
  calc
    S.inf' hS L = 1 * S.inf' hS L := (one_mul _).symm
    _ = (∑ i ∈ S, snrNormalizedWeight S γ i) * S.inf' hS L := by
      rw [sum_snrNormalizedWeight_eq_one hS hγ]
    _ = ∑ i ∈ S, snrNormalizedWeight S γ i * S.inf' hS L := Finset.sum_mul S _ _
    _ ≤ ∑ i ∈ S, snrNormalizedWeight S γ i * L i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le L hi)
        (le_of_lt (snrNormalizedWeight_pos hγ hi))

/-- Composing `floorMitigationLoss` with per-SNR `fairnessLoss` preserves monotonicity in the
fairness weight $w$ whenever all representative SNRs on $S$ are positive and all per-SNR user
losses are nonnegative. -/
theorem floorMitigationLoss_fairnessLoss_mono_weight {ι : Type*} {S : Finset ι}
    {γ L₁ L₂ : ι → ℝ} {w₁ w₂ : ℝ} (hγ : ∀ j ∈ S, 0 < γ j)
    (hL₁ : ∀ i ∈ S, 0 ≤ L₁ i) (hL₂ : ∀ i ∈ S, 0 ≤ L₂ i) (hw : w₁ ≤ w₂) :
    floorMitigationLoss S γ (fun i ↦ fairnessLoss w₁ (L₁ i) (L₂ i)) ≤
      floorMitigationLoss S γ (fun i ↦ fairnessLoss w₂ (L₁ i) (L₂ i)) := by
  rw [floorMitigationLoss_apply, floorMitigationLoss_apply]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (fairnessLoss_mono_weight (hL₁ i hi) (hL₂ i hi) hw)
    (le_of_lt (snrNormalizedWeight_pos hγ hi))

/-! ### Five-point representative SNR grid -/

/-- Five-point representative training SNR grid $![1, 5, 10, 15, 20]$ used for high-SNR BER floor
mitigation. -/
def defaultSnrGrid : Fin 5 → ℝ :=
  ![1, 5, 10, 15, 20]

theorem defaultSnrGrid_def :
    defaultSnrGrid = ![1, 5, 10, 15, 20] := by
  rfl

@[simp]
theorem defaultSnrGrid_zero : defaultSnrGrid 0 = 1 := by
  rfl

@[simp]
theorem defaultSnrGrid_one : defaultSnrGrid 1 = 5 := by
  rfl

@[simp]
theorem defaultSnrGrid_two : defaultSnrGrid 2 = 10 := by
  rfl

@[simp]
theorem defaultSnrGrid_three : defaultSnrGrid 3 = 15 := by
  rfl

@[simp]
theorem defaultSnrGrid_four : defaultSnrGrid 4 = 20 := by
  rfl

/-- Every entry of `defaultSnrGrid` is strictly positive. -/
theorem defaultSnrGrid_pos (i : Fin 5) : 0 < defaultSnrGrid i := by
  fin_cases i <;> norm_num

/-- `defaultSnrGrid` is strictly increasing across the five representative SNR indices. -/
theorem defaultSnrGrid_strictMono : StrictMono defaultSnrGrid := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num

/-- The five representative SNRs in `defaultSnrGrid` sum to $51$. -/
theorem sum_defaultSnrGrid : ∑ j : Fin 5, defaultSnrGrid j = 51 := by
  rw [Fin.sum_univ_five]
  norm_num

/-- On `defaultSnrGrid`, the SNR-normalized batch weights over `Finset.univ` evaluate to
$(1/51, 5/51, 10/51, 15/51, 20/51)$. -/
theorem snrNormalizedWeight_defaultSnrGrid :
    snrNormalizedWeight Finset.univ defaultSnrGrid =
      ![1 / 51, 5 / 51, 10 / 51, 15 / 51, 20 / 51] := by
  ext i
  fin_cases i <;> simp [sum_defaultSnrGrid]

/-- Pointwise evaluation of the SNR-normalized weights on `defaultSnrGrid`. -/
theorem snrNormalizedWeight_defaultSnrGrid_apply (i : Fin 5) :
    snrNormalizedWeight Finset.univ defaultSnrGrid i = defaultSnrGrid i / 51 := by
  rw [snrNormalizedWeight_apply, sum_defaultSnrGrid]

/-- The five normalized weights on `defaultSnrGrid` are strictly increasing and sum to $1$. -/
theorem defaultSnrGrid_weights_strictMono_and_sum_eq_one :
    StrictMono (snrNormalizedWeight Finset.univ defaultSnrGrid) ∧
      ∑ i : Fin 5, snrNormalizedWeight Finset.univ defaultSnrGrid i = 1 := by
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · exact snrNormalizedWeight_lt_of_lt Finset.univ_nonempty
      (fun k _ ↦ defaultSnrGrid_pos k) (defaultSnrGrid_strictMono hij)
  · exact sum_snrNormalizedWeight_eq_one Finset.univ_nonempty
      (fun k _ ↦ defaultSnrGrid_pos k)

end Papers.arxiv_2602_13446

end
