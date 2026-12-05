module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharina Kormann, Murtazo Nazarov, Junjie
   Wen, "A second-order structure- and positivity-preserving convex limiting method for the
   Vlasov equations", arXiv:2609.28412, https://arxiv.org/abs/2609.28412. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28412.ArtificialViscosity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservative Convex Limiting and Extrema Relaxation for the Vlasov Equations

Algebraic antidiffusive flux decomposition, symmetric Zalesak--Guermond convex limiter,
total mass conservation, local discrete maximum principle, positivity preservation, and
second-order extrema relaxation for the Vlasov advection discretization.

## Main declarations

* `antidiffusiveFlux`, `antidiffusiveFlux_self`, `antidiffusiveFlux_skew`,
  `highOrder_eq_lowOrder_add_sum_antidiffusiveFlux`: antidiffusive flux matrix
  `A_{ij}^{n+1}` (`\eqref{eq:co_Aij}`) and algebraic decomposition relating the high-order
  and low-order updates.
* `stencilBaryWeight`, `candidateCorrectionState`, `localMinBound`, `localMaxBound`,
  `directionalLimiter`, `symmetricLimiter`, `convexLimitedStep`: convex-combination weights
  `\lambda_j(i)`, auxiliary states `P_{ij}^{n+1}`, local bounds (`\eqref{eq:minmax}`),
  directional limiter `\ell_j^i` (`\eqref{eq:lj}`), symmetric limiter `\ell_{ij}`
  (`\eqref{eq:co_lij}`), and limited update (`\eqref{eq:cl_solution}`).
* `convexLimitedStep_eq_convex_comb`: equivalence between `\eqref{eq:cl_solution}` and the
  convex-combination form `\eqref{eq:conv_comb}`.
* `convexLimitedStep_mass_conserving`, `convexLimitedStep_discrete_max_principle`,
  `convexLimitedStep_nonneg`: main theorem of Subsection 3.3 proving total mass conservation,
  local discrete maximum principle, and positivity preservation.
* `nodalLaplacianDiff`, `averagedLaplacianDiff`, `relaxedMaxBound`, `relaxedMinBound`,
  `relaxedBounds_properties`, `relaxedConvexLimitedStep_positivity_preserving`: extrema
  relaxation (`\eqref{eq:relaxation}`) preserving mass, relaxed local bounds, and positivity
  when `0 ≤ r_h ≤ 1`.

## Source correspondence

Corresponds to `vlasov_arxiv.tex` (`arXiv:2609.28412`),
Section , Subsection 3.3 (Equations `\eqref{eq:co_Aij}`,
`\eqref{eq:cl_solution}`, `\eqref{eq:conv_comb}`, `\eqref{eq:minmax}`, `\eqref{eq:lj}`,
`\eqref{eq:co_lij}`, main theorem of Subsection 3.3, and Remark on extrema relaxation
`\eqref{eq:relaxation}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_28412

open Finset

/-! ### 1. Antidiffusive Flux Decomposition (`\eqref{eq:co_Aij}`) -/

section AntidiffusiveFlux

variable {ι : Type*}

/-- Antidiffusive flux coefficient `A_{ij}^{n+1}` (`\eqref{eq:co_Aij}`):
`A_{ij}^{n+1} = m_{ij} ((f_i^{H,n+1} - f_i^n) - (f_j^{H,n+1} - f_j^n)) +
\tau_n (d_{ij}^H - d_{ij}^L)(f_j^n - f_i^n)`. -/
def antidiffusiveFlux (m dL dH : ι → ι → ℝ) (τ : ℝ) (f fH : ι → ℝ) (i j : ι) : ℝ :=
  m i j * ((fH i - f i) - (fH j - f j)) + τ * (dH i j - dL i j) * (f j - f i)

/-- Diagonal vanishing `A_{ii}^{n+1} = 0`. -/
@[simp] lemma antidiffusiveFlux_self (m dL dH : ι → ι → ℝ) (τ : ℝ) (f fH : ι → ℝ) (i : ι) :
    antidiffusiveFlux m dL dH τ f fH i i = 0 := by
  simp [antidiffusiveFlux]

/-- Skew-symmetry `A_{ij}^{n+1} = -A_{ji}^{n+1}` when `m`, `dL`, and `dH` are symmetric. -/
lemma antidiffusiveFlux_skew {m dL dH : ι → ι → ℝ}
    (hm_symm : ∀ i j, m i j = m j i)
    (hdL_symm : ∀ i j, dL i j = dL j i)
    (hdH_symm : ∀ i j, dH i j = dH j i)
    (τ : ℝ) (f fH : ι → ℝ) (i j : ι) :
    antidiffusiveFlux m dL dH τ f fH i j = -antidiffusiveFlux m dL dH τ f fH j i := by
  simp only [antidiffusiveFlux, hm_symm i j, hdL_symm i j, hdH_symm i j]
  ring

/-- **Algebraic decomposition relating high-order and low-order updates**:
`m_i f_i^{H, n+1} = m_i f_i^{L, n+1} + \sum_{j \in \mathcal{I}(i)} A_{ij}^{n+1}`. -/
theorem highOrder_eq_lowOrder_add_sum_antidiffusiveFlux [DecidableEq ι]
    (S : GraphStencil ι) (m c : ι → ι → ℝ) (R : ι → ℝ) (normFactor τ : ℝ)
    (f fH : ι → ℝ) (i : ι)
    (hm : lumpedMass S m i ≠ 0)
    (hHO : IsHighOrderStep S m c (highOrderViscosity S m c R normFactor) τ f fH) :
    lumpedMass S m i * fH i =
      lumpedMass S m i * lowOrderStep S m c τ f i +
        ∑ j ∈ S.stencil i,
          antidiffusiveFlux m (lowOrderViscosity S c)
            (highOrderViscosity S m c R normFactor) τ f fH i j := by
  let dL := lowOrderViscosity S c
  let dH := highOrderViscosity S m c R normFactor
  have hd_diff_zero : ∑ j ∈ S.stencil i, (dH i j - dL i j) * f i = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_highOrderViscosity_row,
      sum_lowOrderViscosity_row, sub_self, zero_mul]
  have hd_diff_shift : ∑ j ∈ S.stencil i, (dH i j - dL i j) * (f j - f i) =
      ∑ j ∈ S.stencil i, dH i j * f j - ∑ j ∈ S.stencil i, dL i j * f j := by
    calc
      ∑ j ∈ S.stencil i, (dH i j - dL i j) * (f j - f i)
          = ∑ j ∈ S.stencil i, (dH i j - dL i j) * f j -
              ∑ j ∈ S.stencil i, (dH i j - dL i j) * f i := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j ∈ S.stencil i, (dH i j - dL i j) * f j := by rw [hd_diff_zero, sub_zero]
      _ = ∑ j ∈ S.stencil i, dH i j * f j - ∑ j ∈ S.stencil i, dL i j * f j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hA_sum : ∑ j ∈ S.stencil i, antidiffusiveFlux m dL dH τ f fH i j =
      (lumpedMass S m i * (fH i - f i) -
        (∑ j ∈ S.stencil i, m i j * fH j - ∑ j ∈ S.stencil i, m i j * f j)) +
      τ * (∑ j ∈ S.stencil i, dH i j * f j - ∑ j ∈ S.stencil i, dL i j * f j) := by
    simp only [antidiffusiveFlux, Finset.sum_add_distrib]
    simp_rw [mul_assoc τ]
    rw [← Finset.mul_sum, hd_diff_shift]
    congr 1
    simp only [lumpedMass_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hLO_mul : lumpedMass S m i * lowOrderStep S m c τ f i =
      lumpedMass S m i * f i +
        τ * (∑ j ∈ S.stencil i, dL i j * f j - ∑ j ∈ S.stencil i, c i j * f j) := by
    simp only [lowOrderStep_def]
    calc
      lumpedMass S m i * (f i + τ / lumpedMass S m i *
          (∑ j ∈ S.stencil i, dL i j * f j - ∑ j ∈ S.stencil i, c i j * f j))
          = lumpedMass S m i * f i + (lumpedMass S m i * (τ / lumpedMass S m i)) *
              (∑ j ∈ S.stencil i, dL i j * f j - ∑ j ∈ S.stencil i, c i j * f j) := by ring
      _ = lumpedMass S m i * f i + τ *
              (∑ j ∈ S.stencil i, dL i j * f j - ∑ j ∈ S.stencil i, c i j * f j) := by
            rw [mul_div_cancel₀ _ hm]
  rw [hLO_mul, hA_sum, hHO i]
  ring

end AntidiffusiveFlux

/-! ### 2. Convex Limiter Construction (`\eqref{eq:cl_solution}`--`\eqref{eq:co_lij}`) -/

section ConvexLimiter

variable {ι : Type*} [DecidableEq ι]

/-- Barycentric stencil weight `\lambda_j(i) = (\mathrm{card}(\mathcal{I}(i)) - 1)^{-1}`
for off-diagonal stencil neighbors (`\eqref{eq:conv_comb}`). -/
def stencilBaryWeight (S : GraphStencil ι) (i : ι) : ℝ :=
  (((S.stencil i).card : ℝ) - 1)⁻¹

/-- Sum of `stencilBaryWeight S i` over `j \in \mathcal{I}(i) \setminus \{i\}` equals `1`
whenever `\mathrm{card}(\mathcal{I}(i)) ≥ 2`. -/
lemma sum_stencilBaryWeight_erase (S : GraphStencil ι) (i : ι)
    (hcard : 2 ≤ (S.stencil i).card) :
    ∑ _j ∈ (S.stencil i).erase i, stencilBaryWeight S i = 1 := by
  have herase : ((S.stencil i).erase i).card = (S.stencil i).card - 1 :=
    Finset.card_erase_of_mem (S.mem_self i)
  have hne : ((S.stencil i).card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (S.stencil i).card := Nat.cast_le.mpr hcard
    linarith
  rw [Finset.sum_const, herase, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one,
    stencilBaryWeight, mul_inv_cancel₀ hne]

/-- Positivity of `stencilBaryWeight S i` when `\mathrm{card}(\mathcal{I}(i)) ≥ 2`. -/
lemma stencilBaryWeight_pos (S : GraphStencil ι) (i : ι) (hcard : 2 ≤ (S.stencil i).card) :
    0 < stencilBaryWeight S i := by
  rw [stencilBaryWeight, inv_pos]
  have : (2 : ℝ) ≤ (S.stencil i).card := Nat.cast_le.mpr hcard
  linarith

/-- Auxiliary candidate correction state `P_{ij}^{n+1} = (\lambda_j(i) m_i)^{-1} A_{ij}^{n+1}`
(`\eqref{eq:conv_comb}`). -/
def candidateCorrectionState (S : GraphStencil ι) (m : ι → ι → ℝ)
    (A : ι → ι → ℝ) (i j : ι) : ℝ :=
  A i j / (stencilBaryWeight S i * lumpedMass S m i)

/-- Local nodal minimum `f_i^{n, \min} = \min_{j \in \mathcal{I}(i)} f_j^n`
(`\eqref{eq:minmax}`). -/
def localMinBound (S : GraphStencil ι) (f : ι → ℝ) (i : ι) : ℝ :=
  (S.stencil i).inf' (S.stencil_nonempty i) f

/-- Local nodal maximum `f_i^{n, \max} = \max_{j \in \mathcal{I}(i)} f_j^n`
(`\eqref{eq:minmax}`). -/
def localMaxBound (S : GraphStencil ι) (f : ι → ℝ) (i : ι) : ℝ :=
  (S.stencil i).sup' (S.stencil_nonempty i) f

/-- Guard parameter `\epsilon_i = 10^{-14} \max_{k} |f_k^n|` (`\eqref{eq:lj}`). -/
def limiterDivisionGuard [Fintype ι] [Nonempty ι] (f : ι → ℝ) : ℝ :=
  (10 : ℝ) ^ (-14 : ℤ) * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |f k|)

omit [DecidableEq ι] in
/-- Non-negativity of `limiterDivisionGuard`. -/
lemma limiterDivisionGuard_nonneg [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    0 ≤ limiterDivisionGuard f :=
  mul_nonneg (by positivity)
    ((Finset.le_sup' (fun k ↦ |f k|)
      (Finset.mem_univ (Classical.arbitrary ι))).trans' (abs_nonneg _))

/-- Directional convex limiter `\ell_j^i` (`\eqref{eq:lj}`) relative to local bounds
`[f^{\min}_i, f^{\max}_i]` and safety parameter `\epsilon_i ≥ 0`. -/
def directionalLimiter (fL fMin fMax P eps : ℝ) : ℝ :=
  if fL + P < fMin then
    min (|fMin - fL| / (|P| + eps)) 1
  else if fMax < fL + P then
    min (|fMax - fL| / (|P| + eps)) 1
  else
    1

/-- Symmetric convex limiter `\ell_{ij} = \min(\ell_j^i, \ell_i^j)` (`\eqref{eq:co_lij}`). -/
def symmetricLimiter (S : GraphStencil ι) (m : ι → ι → ℝ) (A : ι → ι → ℝ)
    (fL fMin fMax : ι → ℝ) (eps : ℝ) (i j : ι) : ℝ :=
  min
    (directionalLimiter (fL i) (fMin i) (fMax i) (candidateCorrectionState S m A i j) eps)
    (directionalLimiter (fL j) (fMin j) (fMax j) (candidateCorrectionState S m A j i) eps)

/-- Symmetry `\ell_{ij} = \ell_{ji}` of `symmetricLimiter`. -/
lemma symmetricLimiter_symm (S : GraphStencil ι) (m : ι → ι → ℝ) (A : ι → ι → ℝ)
    (fL fMin fMax : ι → ℝ) (eps : ℝ) (i j : ι) :
    symmetricLimiter S m A fL fMin fMax eps i j =
      symmetricLimiter S m A fL fMin fMax eps j i :=
  min_comm _ _

/-- Convex-limited update `f_i^{n+1}` (`\eqref{eq:cl_solution}`):
`f_i^{n+1} = f_i^{L, n+1} + m_i^{-1} \sum_{j \in \mathcal{I}(i)} \ell_{ij} A_{ij}^{n+1}`. -/
def convexLimitedStep (S : GraphStencil ι) (m : ι → ι → ℝ)
    (limiter A : ι → ι → ℝ) (fL : ι → ℝ) (i : ι) : ℝ :=
  fL i + (lumpedMass S m i)⁻¹ * ∑ j ∈ S.stencil i, limiter i j * A i j

/-- **Convex-combination decomposition (`\eqref{eq:conv_comb}`)**:
whenever `A_{ii} = 0` and `\mathrm{card}(\mathcal{I}(i)) ≥ 2`, the limited update
`\eqref{eq:cl_solution}` equals the convex combination
`f_i^{n+1} = \sum_{j \in \mathcal{I}(i) \setminus \{i\}}
\lambda_j(i) (f_i^{L, n+1} + \ell_{ij} P_{ij}^{n+1})`. -/
theorem convexLimitedStep_eq_convex_comb (S : GraphStencil ι) (m : ι → ι → ℝ)
    (limiter A : ι → ι → ℝ) (fL : ι → ℝ) (i : ι)
    (hcard : 2 ≤ (S.stencil i).card) (hA_diag : A i i = 0) :
    convexLimitedStep S m limiter A fL i =
      ∑ j ∈ (S.stencil i).erase i,
        stencilBaryWeight S i * (fL i + limiter i j * candidateCorrectionState S m A i j) := by
  have hsum_w := sum_stencilBaryWeight_erase S i hcard
  have hw_pos := stencilBaryWeight_pos S i hcard
  have hsplit_sum : ∑ j ∈ S.stencil i, limiter i j * A i j =
      ∑ j ∈ (S.stencil i).erase i, limiter i j * A i j := by
    rw [S.sum_stencil_eq_add_erase (fun j ↦ limiter i j * A i j) i, hA_diag, mul_zero, zero_add]
  rw [convexLimitedStep, hsplit_sum]
  have hrhs : ∑ j ∈ (S.stencil i).erase i,
      stencilBaryWeight S i * (fL i + limiter i j * candidateCorrectionState S m A i j) =
      (∑ _j ∈ (S.stencil i).erase i, stencilBaryWeight S i) * fL i +
      ∑ j ∈ (S.stencil i).erase i,
        stencilBaryWeight S i * (limiter i j * candidateCorrectionState S m A i j) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hrhs, hsum_w, one_mul]
  refine congrArg (fL i + ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [candidateCorrectionState]
  rw [div_eq_mul_inv, mul_inv_rev]
  calc
    (lumpedMass S m i)⁻¹ * (limiter i j * A i j)
        = (stencilBaryWeight S i * (stencilBaryWeight S i)⁻¹) *
            ((lumpedMass S m i)⁻¹ * (limiter i j * A i j)) := by
          rw [mul_inv_cancel₀ hw_pos.ne', one_mul]
    _ = stencilBaryWeight S i *
          (limiter i j * (A i j * ((lumpedMass S m i)⁻¹ * (stencilBaryWeight S i)⁻¹))) := by
          ring

/-! ### 3. Main Theorem of Subsection 3.3: Mass Conservation and Discrete Maximum Principle -/

/-- **Directional limiter interval containment**:
if `f^{\min} ≤ f^L ≤ f^{\max}` and `0 ≤ \epsilon`, then `0 ≤ \ell_j^i ≤ 1` and
`f^{\min} ≤ f^L + \ell_j^i P ≤ f^{\max}`. -/
theorem directionalLimiter_bounds {fL fMin fMax P eps : ℝ}
    (hfL_min : fMin ≤ fL) (hfL_max : fL ≤ fMax) (heps : 0 ≤ eps) :
    0 ≤ directionalLimiter fL fMin fMax P eps ∧
      directionalLimiter fL fMin fMax P eps ≤ 1 ∧
      fMin ≤ fL + directionalLimiter fL fMin fMax P eps * P ∧
      fL + directionalLimiter fL fMin fMax P eps * P ≤ fMax := by
  unfold directionalLimiter
  split_ifs with hlow hhigh
  · -- Step 2: `fL + P < fMin`
    have hP_neg : P < 0 := by linarith
    have habsP : |P| = -P := abs_of_neg hP_neg
    have hdenom_pos : 0 < |P| + eps := by linarith [abs_pos.mpr hP_neg.ne]
    have hnum_nonneg : 0 ≤ |fMin - fL| := abs_nonneg _
    have hratio_nonneg : 0 ≤ |fMin - fL| / (|P| + eps) := div_nonneg hnum_nonneg hdenom_pos.le
    have hmin_nonneg : 0 ≤ min (|fMin - fL| / (|P| + eps)) 1 := le_min hratio_nonneg zero_le_one
    have hmin_le_one : min (|fMin - fL| / (|P| + eps)) 1 ≤ 1 := min_le_right _ _
    have hmin_le_exact : min (|fMin - fL| / (|P| + eps)) 1 ≤ (fL - fMin) / (-P) := by
      refine (min_le_left _ _).trans ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hfL_min), neg_sub]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hfL_min) (by linarith) (by linarith)
    refine ⟨hmin_nonneg, hmin_le_one, ?_, ?_⟩
    · have hmul : ((fL - fMin) / (-P)) * P ≤
          min (|fMin - fL| / (|P| + eps)) 1 * P :=
        mul_le_mul_of_nonpos_right hmin_le_exact hP_neg.le
      have hexact : fL + ((fL - fMin) / (-P)) * P = fMin := by
        field_simp [hP_neg.ne]
        ring
      linarith
    · have hnonpos : min (|fMin - fL| / (|P| + eps)) 1 * P ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hmin_nonneg hP_neg.le
      linarith
  · -- Step 3: `fMax < fL + P`
    have hP_pos : 0 < P := by linarith
    have habsP : |P| = P := abs_of_pos hP_pos
    have hdenom_pos : 0 < |P| + eps := by linarith
    have hnum_nonneg : 0 ≤ |fMax - fL| := abs_nonneg _
    have hratio_nonneg : 0 ≤ |fMax - fL| / (|P| + eps) := div_nonneg hnum_nonneg hdenom_pos.le
    have hmin_nonneg : 0 ≤ min (|fMax - fL| / (|P| + eps)) 1 := le_min hratio_nonneg zero_le_one
    have hmin_le_one : min (|fMax - fL| / (|P| + eps)) 1 ≤ 1 := min_le_right _ _
    have hmin_le_exact : min (|fMax - fL| / (|P| + eps)) 1 ≤ (fMax - fL) / P := by
      refine (min_le_left _ _).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hfL_max)]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hfL_max) hP_pos (by linarith)
    refine ⟨hmin_nonneg, hmin_le_one, ?_, ?_⟩
    · have hnonneg : 0 ≤ min (|fMax - fL| / (|P| + eps)) 1 * P :=
        mul_nonneg hmin_nonneg hP_pos.le
      linarith
    · have hmul : min (|fMax - fL| / (|P| + eps)) 1 * P ≤ ((fMax - fL) / P) * P :=
        mul_le_mul_of_nonneg_right hmin_le_exact hP_pos.le
      have hexact : fL + ((fMax - fL) / P) * P = fMax := by
        field_simp [hP_pos.ne']
        ring
      linarith
  · -- Step 1: `fMin ≤ fL + P ≤ fMax`
    push Not at hlow hhigh
    refine ⟨zero_le_one, le_rfl, ?_, ?_⟩ <;> linarith

/-- **Symmetric limiter interval containment**:
since `0 ≤ \ell_{ij} = \min(\ell_j^i, \ell_i^j) ≤ \ell_j^i`, the point
`f_i^L + \ell_{ij} P_{ij}` is a convex combination of `f_i^L` and `f_i^L + \ell_j^i P_{ij}`
and therefore remains inside `[f_i^{\min}, f_i^{\max}]`. -/
theorem symmetricLimiter_candidate_bounds (S : GraphStencil ι) (m : ι → ι → ℝ) (A : ι → ι → ℝ)
    (fL fMin fMax : ι → ℝ) {eps : ℝ} (heps : 0 ≤ eps)
    (hfL : ∀ k : ι, fMin k ≤ fL k ∧ fL k ≤ fMax k) (i j : ι) :
    0 ≤ symmetricLimiter S m A fL fMin fMax eps i j ∧
      symmetricLimiter S m A fL fMin fMax eps i j ≤ 1 ∧
      fMin i ≤ fL i + symmetricLimiter S m A fL fMin fMax eps i j *
        candidateCorrectionState S m A i j ∧
      fL i + symmetricLimiter S m A fL fMin fMax eps i j *
        candidateCorrectionState S m A i j ≤ fMax i := by
  have hi := directionalLimiter_bounds (hfL i).1 (hfL i).2 heps
    (P := candidateCorrectionState S m A i j)
  have hj := directionalLimiter_bounds (hfL j).1 (hfL j).2 heps
    (P := candidateCorrectionState S m A j i)
  let lij := symmetricLimiter S m A fL fMin fMax eps i j
  let lji := directionalLimiter (fL i) (fMin i) (fMax i)
    (candidateCorrectionState S m A i j) eps
  let Pij := candidateCorrectionState S m A i j
  have hlij_nonneg : 0 ≤ lij := le_min hi.1 hj.1
  have hlij_le_lji : lij ≤ lji := min_le_left _ _
  have hlij_le_one : lij ≤ 1 := hlij_le_lji.trans hi.2.1
  refine ⟨hlij_nonneg, hlij_le_one, ?_, ?_⟩
  · by_cases hlji0 : lji = 0
    · have hlij0 : lij = 0 := le_antisymm (hlij_le_lji.trans_eq hlji0) hlij_nonneg
      simp [lij, hlij0, (hfL i).1]
    · have hlji_pos : 0 < lji := lt_of_le_of_ne hi.1 (Ne.symm hlji0)
      let θ := lij / lji
      have hθ0 : 0 ≤ θ := div_nonneg hlij_nonneg hlji_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hlji_pos).mpr hlij_le_lji
      have hcomb : fL i + lij * Pij = (1 - θ) * fL i + θ * (fL i + lji * Pij) := by
        simp only [θ]
        field_simp [hlji_pos.ne']
        ring
      rw [hcomb]
      nlinarith [(hfL i).1, hi.2.2.1]
  · by_cases hlji0 : lji = 0
    · have hlij0 : lij = 0 := le_antisymm (hlij_le_lji.trans_eq hlji0) hlij_nonneg
      simp [lij, hlij0, (hfL i).2]
    · have hlji_pos : 0 < lji := lt_of_le_of_ne hi.1 (Ne.symm hlji0)
      let θ := lij / lji
      have hθ0 : 0 ≤ θ := div_nonneg hlij_nonneg hlji_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hlji_pos).mpr hlij_le_lji
      have hcomb : fL i + lij * Pij = (1 - θ) * fL i + θ * (fL i + lji * Pij) := by
        simp only [θ]
        field_simp [hlji_pos.ne']
        ring
      rw [hcomb]
      nlinarith [(hfL i).2, hi.2.2.2]

/-- **Total mass conservation of the convex limiting scheme** (Subsection 3.3, Theorem):
for any symmetric limiter `\ell_{ij} = \ell_{ji}` and skew-symmetric antidiffusive flux
`A_{ij} = -A_{ji}` with `A_{ii} = 0`, `\sum_i m_i f_i^{n+1} = \sum_i m_i f_i^{L, n+1}`
(and hence equals `\sum_i m_i f_i^n` when the low-order scheme conserves mass). -/
theorem convexLimitedStep_mass_conserving [Fintype ι] (S : GraphStencil ι) (m : ι → ι → ℝ)
    (limiter A : ι → ι → ℝ) (fL : ι → ℝ)
    (hm : ∀ i : ι, lumpedMass S m i ≠ 0)
    (hlim_symm : ∀ i j, limiter i j = limiter j i)
    (hA_skew : ∀ i j, A i j = -A j i) :
    ∑ i : ι, lumpedMass S m i * convexLimitedStep S m limiter A fL i =
      ∑ i : ι, lumpedMass S m i * fL i := by
  have hterm : ∀ i : ι, lumpedMass S m i * convexLimitedStep S m limiter A fL i =
      lumpedMass S m i * fL i + ∑ j ∈ S.stencil i, limiter i j * A i j := by
    intro i
    simp only [convexLimitedStep, mul_add]
    rw [← mul_assoc, mul_inv_cancel₀ (hm i), one_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hflux_zero : ∑ i : ι, ∑ j ∈ S.stencil i, limiter i j * A i j = 0 := by
    have hdouble : (∑ i : ι, ∑ j ∈ S.stencil i, limiter i j * A i j) +
        (∑ i : ι, ∑ j ∈ S.stencil i, limiter i j * A i j) = 0 := by
      conv_lhs =>
        arg 2
        rw [S.sum_sum_stencil_swap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hlim_symm j i, hA_skew j i]
      ring
    linarith
  rw [hflux_zero, add_zero]

/-- **Combined total mass conservation from `f^n` to `f^{n+1}`** (Subsection 3.3, Theorem):
`\sum_{i=1}^N m_i f_i^{n+1} = \sum_{i=1}^N m_i f_i^n` when the low-order step uses
`f_i^{L, n+1} = \mathrm{lowOrderStep}\,S\,m\,c\,\tau\,f\,i` and
`\sum_{i \in \mathcal{I}(j)} c_{ij} = 0`. -/
theorem convexLimitedStep_total_mass_conserving [Fintype ι] (S : GraphStencil ι) (m c : ι → ι → ℝ)
    (limiter A : ι → ι → ℝ) (τ : ℝ) (f : ι → ℝ)
    (hm : ∀ i : ι, lumpedMass S m i ≠ 0)
    (hc_col : ∀ j : ι, ∑ i ∈ S.stencil j, c i j = 0)
    (hlim_symm : ∀ i j, limiter i j = limiter j i)
    (hA_skew : ∀ i j, A i j = -A j i) :
    ∑ i : ι, lumpedMass S m i *
        convexLimitedStep S m limiter A (lowOrderStep S m c τ f) i =
      ∑ i : ι, lumpedMass S m i * f i := by
  rw [convexLimitedStep_mass_conserving S m limiter A _ hm hlim_symm hA_skew,
    lowOrderStep_mass_conserving S m c τ f hm hc_col]

/-- **Discrete maximum principle for the convex limiting scheme** (Subsection 3.3, Theorem):
given any local lower and upper bounds `f^{\min}_i ≤ f^{\max}_i` bracketing `f^{L, n+1}_i`,
the convex-limited update `f_i^{n+1}` satisfies `f^{\min}_i ≤ f_i^{n+1} ≤ f^{\max}_i`.
In particular, with `f^{\min}_i = \min_{j \in \mathcal{I}(i)} f_j^n` and
`f^{\max}_i = \max_{j \in \mathcal{I}(i)} f_j^n`, the local discrete maximum principle holds. -/
theorem convexLimitedStep_bounds (S : GraphStencil ι) (m : ι → ι → ℝ) (A : ι → ι → ℝ)
    (fL fMin fMax : ι → ℝ) {eps : ℝ} (heps : 0 ≤ eps)
    (hcard : ∀ i : ι, 2 ≤ (S.stencil i).card)
    (hA_diag : ∀ i : ι, A i i = 0)
    (hfL : ∀ k : ι, fMin k ≤ fL k ∧ fL k ≤ fMax k) (i : ι) :
    fMin i ≤
      convexLimitedStep S m (symmetricLimiter S m A fL fMin fMax eps) A fL i ∧
    convexLimitedStep S m (symmetricLimiter S m A fL fMin fMax eps) A fL i ≤
      fMax i := by
  rw [convexLimitedStep_eq_convex_comb S m _ A fL i (hcard i) (hA_diag i)]
  have hsum_w := sum_stencilBaryWeight_erase S i (hcard i)
  have hw_nonneg := (stencilBaryWeight_pos S i (hcard i)).le
  refine ⟨?_, ?_⟩
  · calc
      fMin i = (∑ _j ∈ (S.stencil i).erase i, stencilBaryWeight S i) * fMin i := by
            rw [hsum_w, one_mul]
      _ = ∑ _j ∈ (S.stencil i).erase i, stencilBaryWeight S i * fMin i :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ (S.stencil i).erase i,
            stencilBaryWeight S i *
              (fL i + symmetricLimiter S m A fL fMin fMax eps i j *
                candidateCorrectionState S m A i j) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (symmetricLimiter_candidate_bounds S m A fL fMin fMax heps hfL i j).2.2.1 hw_nonneg
  · calc
      ∑ j ∈ (S.stencil i).erase i,
          stencilBaryWeight S i *
            (fL i + symmetricLimiter S m A fL fMin fMax eps i j *
              candidateCorrectionState S m A i j)
          ≤ ∑ _j ∈ (S.stencil i).erase i, stencilBaryWeight S i * fMax i :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (symmetricLimiter_candidate_bounds S m A fL fMin fMax heps hfL i j).2.2.2 hw_nonneg
      _ = (∑ _j ∈ (S.stencil i).erase i, stencilBaryWeight S i) * fMax i :=
            (Finset.sum_mul _ _ _).symm
      _ = fMax i := by rw [hsum_w, one_mul]

/-- **Local discrete maximum principle**
(`\min_{j \in \mathcal{I}(i)} f_j^n ≤ f_i^{n+1} ≤ \max_{j \in \mathcal{I}(i)} f_j^n`)
for the unrelaxed convex limiter (`\eqref{eq:minmax}`). -/
theorem convexLimitedStep_discrete_max_principle (S : GraphStencil ι) (m : ι → ι → ℝ)
    (A : ι → ι → ℝ) (f fL : ι → ℝ) {eps : ℝ} (heps : 0 ≤ eps)
    (hcard : ∀ i : ι, 2 ≤ (S.stencil i).card)
    (hA_diag : ∀ i : ι, A i i = 0)
    (hfL : ∀ k : ι, localMinBound S f k ≤ fL k ∧ fL k ≤ localMaxBound S f k) (i : ι) :
    localMinBound S f i ≤
      convexLimitedStep S m (symmetricLimiter S m A fL (localMinBound S f) (localMaxBound S f) eps)
        A fL i ∧
    convexLimitedStep S m (symmetricLimiter S m A fL (localMinBound S f) (localMaxBound S f) eps)
        A fL i ≤
      localMaxBound S f i :=
  convexLimitedStep_bounds S m A fL (localMinBound S f) (localMaxBound S f) heps hcard hA_diag
    hfL i

/-- **Positivity preservation (`f^n ≥ 0 \implies f^{n+1} ≥ 0`)** for the convex-limited scheme. -/
theorem convexLimitedStep_nonneg (S : GraphStencil ι) (m : ι → ι → ℝ)
    (A : ι → ι → ℝ) (f fL : ι → ℝ) {eps : ℝ} (heps : 0 ≤ eps)
    (hcard : ∀ i : ι, 2 ≤ (S.stencil i).card)
    (hA_diag : ∀ i : ι, A i i = 0)
    (hfL : ∀ k : ι, localMinBound S f k ≤ fL k ∧ fL k ≤ localMaxBound S f k)
    (hf_nonneg : ∀ j : ι, 0 ≤ f j) (i : ι) :
    0 ≤ convexLimitedStep S m
      (symmetricLimiter S m A fL (localMinBound S f) (localMaxBound S f) eps) A fL i := by
  have hmin : 0 ≤ localMinBound S f i := (Finset.le_inf'_iff _ _).mpr fun j _ ↦ hf_nonneg j
  exact hmin.trans
    (convexLimitedStep_discrete_max_principle S m A f fL heps hcard hA_diag hfL i).1

/-! ### 4. Extrema Relaxation (`\eqref{eq:relaxation}`) -/

/-- Discrete nodal undivided Laplacian
`\Delta^2 f_i^n = \sum_{j \in \mathcal{I}(i) \setminus \{i\}} (f_i^n - f_j^n)`
(Remark on extrema relaxation, Subsection 3.3). -/
def nodalLaplacianDiff (S : GraphStencil ι) (f : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ (S.stencil i).erase i, (f i - f j)

/-- Stencil-averaged second difference
`\overline{\Delta^2 f_i^n} = (2 \, \mathrm{card}(\mathcal{I}(i)))^{-1}
\sum_{j \in \mathcal{I}(i) \setminus \{i\}}
(\frac{1}{2} \Delta^2 f_i^n + \frac{1}{2} \Delta^2 f_j^n)`. -/
def averagedLaplacianDiff (S : GraphStencil ι) (f : ι → ℝ) (i : ι) : ℝ :=
  (2 * ((S.stencil i).card : ℝ))⁻¹ *
    ∑ j ∈ (S.stencil i).erase i,
      ((1 / 2) * nodalLaplacianDiff S f i + (1 / 2) * nodalLaplacianDiff S f j)

/-- Relaxed upper bound
`\overline{f_i^{n, \max}} =
\min((1 + r_h) f_i^{n, \max}, f_i^{n, \max} + |\overline{\Delta^2 f_i^n}|)`
(`\eqref{eq:relaxation}`). -/
def relaxedMaxBound (S : GraphStencil ι) (r : ι → ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  min ((1 + r i) * localMaxBound S f i)
    (localMaxBound S f i + |averagedLaplacianDiff S f i|)

/-- Relaxed lower bound
`\overline{f_i^{n, \min}} =
\max((1 - r_h) f_i^{n, \min}, f_i^{n, \min} - |\overline{\Delta^2 f_i^n}|)`
(`\eqref{eq:relaxation}`). -/
def relaxedMinBound (S : GraphStencil ι) (r : ι → ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  max ((1 - r i) * localMinBound S f i)
    (localMinBound S f i - |averagedLaplacianDiff S f i|)

/-- Whenever `r_i ≥ 0` and `f ≥ 0` on `\mathcal{I}(i)`, the relaxed bounds widen the local
extrema (`\overline{f_i^{\min}} ≤ f_i^{\min} ≤ f_i^{\max} ≤ \overline{f_i^{\max}}`), and when
`r_i ≤ 1` positivity is preserved (`0 ≤ (1 - r_i) f_i^{\min} ≤ \overline{f_i^{\min}}`). -/
theorem relaxedBounds_properties (S : GraphStencil ι) (r : ι → ℝ) (f : ι → ℝ) (i : ι)
    (hr_nonneg : 0 ≤ r i) (hf_nonneg : ∀ j ∈ S.stencil i, 0 ≤ f j) :
    relaxedMinBound S r f i ≤ localMinBound S f i ∧
      localMaxBound S f i ≤ relaxedMaxBound S r f i ∧
      (r i ≤ 1 → 0 ≤ relaxedMinBound S r f i) := by
  have hmin_nonneg : 0 ≤ localMinBound S f i := (Finset.le_inf'_iff _ _).mpr hf_nonneg
  have hmax_nonneg : 0 ≤ localMaxBound S f i :=
    (hf_nonneg i (S.mem_self i)).trans (Finset.le_sup' f (S.mem_self i))
  refine ⟨?_, ?_, ?_⟩
  · apply max_le
    · nlinarith
    · linarith [abs_nonneg (averagedLaplacianDiff S f i)]
  · apply le_min
    · nlinarith
    · linarith [abs_nonneg (averagedLaplacianDiff S f i)]
  · intro hr_le
    exact le_max_of_le_left (mul_nonneg (sub_nonneg.mpr hr_le) hmin_nonneg)

/-- **Positivity and bound preservation under extrema relaxation (`\eqref{eq:relaxation}`)**:
whenever `0 ≤ r_i ≤ 1` and `f^n ≥ 0`, the relaxed convex-limited update preserves mass, satisfies
`\overline{f_i^{n, \min}} ≤ f_i^{n+1} ≤ \overline{f_i^{n, \max}}`, and remains non-negative
(`f_i^{n+1} ≥ 0`). -/
theorem relaxedConvexLimitedStep_positivity_preserving (S : GraphStencil ι) (m : ι → ι → ℝ)
    (A : ι → ι → ℝ) (r f fL : ι → ℝ) {eps : ℝ} (heps : 0 ≤ eps)
    (hcard : ∀ i : ι, 2 ≤ (S.stencil i).card)
    (hA_diag : ∀ i : ι, A i i = 0)
    (hr : ∀ i : ι, 0 ≤ r i ∧ r i ≤ 1)
    (hf_nonneg : ∀ j : ι, 0 ≤ f j)
    (hfL : ∀ k : ι, localMinBound S f k ≤ fL k ∧ fL k ≤ localMaxBound S f k) (i : ι) :
    relaxedMinBound S r f i ≤
      convexLimitedStep S m
        (symmetricLimiter S m A fL (relaxedMinBound S r f) (relaxedMaxBound S r f) eps)
        A fL i ∧
    convexLimitedStep S m
        (symmetricLimiter S m A fL (relaxedMinBound S r f) (relaxedMaxBound S r f) eps)
        A fL i ≤
      relaxedMaxBound S r f i ∧
    0 ≤ convexLimitedStep S m
      (symmetricLimiter S m A fL (relaxedMinBound S r f) (relaxedMaxBound S r f) eps) A fL i := by
  have hrel : ∀ k : ι, relaxedMinBound S r f k ≤ fL k ∧ fL k ≤ relaxedMaxBound S r f k := by
    intro k
    have hp := relaxedBounds_properties S r f k (hr k).1 (fun j _ ↦ hf_nonneg j)
    exact ⟨hp.1.trans (hfL k).1, (hfL k).2.trans hp.2.1⟩
  have hb := convexLimitedStep_bounds S m A fL (relaxedMinBound S r f) (relaxedMaxBound S r f)
    heps hcard hA_diag hrel i
  have hpos := (relaxedBounds_properties S r f i (hr i).1 (fun j _ ↦ hf_nonneg j)).2.2 (hr i).2
  exact ⟨hb.1, hb.2, hpos.trans hb.1⟩

end ConvexLimiter

end Papers.arxiv_2609_28412
