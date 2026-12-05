module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31969.HeatFlowAnalytic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Infinite-Level Limit Theorem for Truncated Thermometers

This module formalizes the infinite-level limit theorem of Joye and
Merkli, *The contact temperature of arbitrary quantum states* (`arXiv:2606.31969v1`), Subsection
3.2 and Appendix A.2: as the thermometer cutoff $K \to \infty$, the finite-level transition matrix
$G_K(\beta)$ converges entrywise to $G^+(\beta)$ ($\beta > 0$), $G^-(\beta)$ ($\beta < 0$), and
$1/d$ ($\beta = 0$), and the finite-level heat flow converges to $\bar Q_{\mathrm{A}}(\beta)$ under
both uniform thermal processes `(G)` and Haar-random thermal processes `(R)`.

## Main declarations

- `tendsto_truncatedTransitionMatrix`: entrywise limit of $[G_K(\beta)]_{jj'}$ as $K \to \infty$.
- `tendsto_truncatedHeatFlowVec`: vector-level limit of the finite-$K$ transition-matrix heat flow.
- `tendsto_truncatedHeatFlow_of_uniform`: infinite-level limit under uniform thermal processes
  `(G)`.
- `tendsto_haarExpectation_truncatedHeatFlow`: infinite-level limit under Haar-random thermal
  processes `(R)`.

## Source correspondence

Corresponds to Subsection 3.2 and its proof in Appendix A.2 of
`arXiv:2606.31969v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Topology TensorProduct
open Filter MeasureTheory

namespace Papers.arxiv_2606_31969

section InfiniteLevelLimit

private lemma tendsto_finset_sum_nhds {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {l : Filter α} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_exp_neg_mul_succ_div_atTop {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) :
    Tendsto (fun K : ℕ ↦ Real.exp (-β * (K + 1 : ℝ) / (N : ℝ))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun K : ℕ ↦ -β * (K + 1 : ℝ) / (N : ℝ)) atTop atBot := by
    have h1 : Tendsto (fun K : ℕ ↦ (K : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun x : ℝ ↦ (-β / (N : ℝ)) * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg
        (div_neg_of_neg_of_pos (neg_neg_of_pos hβ) (Nat.cast_pos.mpr hN))
        tendsto_id
    convert h2.comp h1 using 1
    ext K; dsimp; ring
  exact Real.tendsto_exp_atBot.comp hlin

private lemma tendsto_exp_pos_mul_succ_div_atTop {β : ℝ} (hβ : β < 0) {N : ℕ} (hN : 0 < N) :
    Tendsto (fun K : ℕ ↦ Real.exp (β * (K + 1 : ℝ) / (N : ℝ))) atTop (𝓝 0) := by
  have hneg : 0 < -β := neg_pos.mpr hβ
  simpa using tendsto_exp_neg_mul_succ_div_atTop hneg hN

/-- Entrywise convergence of the finite-level transition matrix $[G_K(\beta)]_{jj'}$ as
$K \to \infty$ to $G^+_{jj'}(\beta)$ ($\beta > 0$), $G^-_{jj'}(\beta)$ ($\beta < 0$), and
$1 / d$ ($\beta = 0$). -/
theorem tendsto_truncatedTransitionMatrix {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) {l : Fin d → ℕ} (hl : StrictMono l) (hl0 : l 0 = 0)
    {N : ℕ} (hN : 0 < N) (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ))
    (β : ℝ) (j j' : Fin d) :
    Tendsto (fun K ↦ truncatedTransitionMatrix ε l N K β j j') atTop
      (𝓝 (if 0 < β then upperTransitionMatrix ε β j j'
        else lowerTransitionMatrix ε β j j')) := by
  rcases lt_trichotomy β 0 with hβ | rfl | hβ
  · have hnot : ¬ 0 < β := not_lt.mpr hβ.le
    simp only [hnot, ↓reduceIte]
    have hev : ∀ᶠ K : ℕ in atTop,
        truncatedTransitionMatrix ε l N K β j j' =
          (Real.exp (β * ε j') / (Real.exp (β * (K + 1 : ℝ) / (N : ℝ)) - 1)) *
            (Real.exp (β * (K + 1 : ℝ) / (N : ℝ)) *
              (∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
                ((s.1 + 1 : ℝ)⁻¹) *
                  (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) +
            ((d : ℝ)⁻¹) *
              (Real.exp (β * (K + 1 : ℝ) / (N : ℝ)) * Real.exp (-β * ε (lastIdx d)) -
                Real.exp (-β * ε 0)) +
            ∑ s : Fin d, if h : s.1 < (min j j').1 then
              ((d - 1 - s.1 : ℝ)⁻¹) *
                (Real.exp (-β * ε s) -
                  Real.exp (-β * ε
                    ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩))
            else 0) := by
      refine (eventually_gt_atTop (l (lastIdx d))).mono fun K hK ↦ ?_
      rw [truncatedTransitionMatrix_eq_of_ne_zero hl hl0 hN hcomm hK hβ.ne j j']
      set E : ℝ := Real.exp (-β * (K + 1 : ℝ) / (N : ℝ))
      have hE_pos : 0 < E := Real.exp_pos _
      have hE_inv : Real.exp (β * (K + 1 : ℝ) / (N : ℝ)) = E⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hE_inv]
      field_simp [hE_pos.ne']
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hE0 := tendsto_exp_pos_mul_succ_div_atTop hβ hN
    have hlim : (Real.exp (β * ε j') / (0 - 1)) *
        (0 * (∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
            ((s.1 + 1 : ℝ)⁻¹) *
              (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) +
          ((d : ℝ)⁻¹) * (0 * Real.exp (-β * ε (lastIdx d)) - Real.exp (-β * ε 0)) +
          ∑ s : Fin d, if h : s.1 < (min j j').1 then
            ((d - 1 - s.1 : ℝ)⁻¹) *
              (Real.exp (-β * ε s) -
                Real.exp (-β * ε
                  ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩))
          else 0) =
        lowerTransitionMatrix ε β j j' := by
      rw [lowerTransitionMatrix_apply]; ring
    rw [← hlim]
    refine Tendsto.mul
      (tendsto_const_nhds.div (hE0.sub tendsto_const_nhds) (by norm_num))
      (((hE0.mul tendsto_const_nhds).add
        (tendsto_const_nhds.mul ((hE0.mul tendsto_const_nhds).sub tendsto_const_nhds))).add
        tendsto_const_nhds)
  · simp only [lt_irrefl, ↓reduceIte, lowerTransitionMatrix_zero]
    have hev : ∀ᶠ K : ℕ in atTop,
        truncatedTransitionMatrix ε l N K 0 j j' =
          ((K + 1 : ℝ)⁻¹) *
            ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
              ((ε ⟨s.1 + 1, h.2⟩ - ε s) * (N : ℝ)) / (s.1 + 1 : ℝ) else 0) -
            ((ε (lastIdx d) - ε 0) * (N : ℝ)) / (d : ℝ) +
            ∑ s : Fin d, if h : s.1 < (min j j').1 then
              ((ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩ - ε s) *
                (N : ℝ)) / (d - 1 - s.1 : ℝ) else 0) +
          (d : ℝ)⁻¹ := by
      refine (eventually_gt_atTop (l (lastIdx d))).mono fun K hK ↦ ?_
      rw [truncatedTransitionMatrix_zero hl hl0 hN hcomm hK j j']
      set S1 := ∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
        ((ε ⟨s.1 + 1, h.2⟩ - ε s) * (N : ℝ)) / (s.1 + 1 : ℝ) else 0
      set S2 := ∑ s : Fin d, if h : s.1 < (min j j').1 then
        ((ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩ - ε s) *
          (N : ℝ)) / (d - 1 - s.1 : ℝ) else 0
      have hK1 : (K + 1 : ℝ) ≠ 0 := by positivity
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      field_simp [hK1, hd0]; ring
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hKinv : Tendsto (fun K : ℕ ↦ (K + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (hKinv.mul_const _).add tendsto_const_nhds
  · simp only [hβ, ↓reduceIte]
    have hev : ∀ᶠ K : ℕ in atTop,
        truncatedTransitionMatrix ε l N K β j j' =
          (Real.exp (β * ε j') / (1 - Real.exp (-β * (K + 1 : ℝ) / (N : ℝ)))) *
            ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
              ((s.1 + 1 : ℝ)⁻¹) *
                 (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) +
            ((d : ℝ)⁻¹) *
              (Real.exp (-β * ε (lastIdx d)) -
                Real.exp (-β * (K + 1 : ℝ) / (N : ℝ)) * Real.exp (-β * ε 0)) +
            Real.exp (-β * (K + 1 : ℝ) / (N : ℝ)) *
              ∑ s : Fin d, if h : s.1 < (min j j').1 then
                ((d - 1 - s.1 : ℝ)⁻¹) *
                  (Real.exp (-β * ε s) -
                    Real.exp (-β * ε
                      ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩))
              else 0) :=
      (eventually_gt_atTop (l (lastIdx d))).mono fun K hK ↦
        truncatedTransitionMatrix_eq_of_ne_zero hl hl0 hN hcomm hK hβ.ne' j j'
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hE0 := tendsto_exp_neg_mul_succ_div_atTop hβ hN
    have hlim : (Real.exp (β * ε j') / (1 - 0)) *
        ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
            ((s.1 + 1 : ℝ)⁻¹) *
              (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) +
          ((d : ℝ)⁻¹) * (Real.exp (-β * ε (lastIdx d)) - 0 * Real.exp (-β * ε 0)) +
          0 * ∑ s : Fin d, if h : s.1 < (min j j').1 then
            ((d - 1 - s.1 : ℝ)⁻¹) *
              (Real.exp (-β * ε s) -
                Real.exp (-β * ε
                  ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩))
          else 0) =
        upperTransitionMatrix ε β j j' := by
      rw [upperTransitionMatrix_apply]; ring
    rw [← hlim]
    refine Tendsto.mul
      (tendsto_const_nhds.div (tendsto_const_nhds.sub hE0) (by norm_num))
      ((tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub (hE0.mul tendsto_const_nhds)))).add
        (hE0.mul tendsto_const_nhds))

/-- Vector-level infinite-level limit: for every $\beta \in \mathbb{R}$, the finite-$K$
transition-matrix heat flow converges to `extendedHeatFlow ε p β` as $K \to \infty$. -/
theorem tendsto_truncatedHeatFlowVec {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) {l : Fin d → ℕ} (hl : StrictMono l) (hl0 : l 0 = 0)
    {N : ℕ} (hN : 0 < N) (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ))
    (p : Fin d → ℝ) (β : ℝ) :
    Tendsto
      (fun K ↦ ∑ j : Fin d, ∑ j' : Fin d,
        ε j * truncatedTransitionMatrix ε l N K β j j' * p j' -
        ∑ j : Fin d, ε j * p j)
      atTop (𝓝 (extendedHeatFlow ε p β)) := by
  have hlim : extendedHeatFlow ε p β =
      (∑ j : Fin d, ∑ j' : Fin d,
        ε j * (if 0 < β then upperTransitionMatrix ε β j j'
          else lowerTransitionMatrix ε β j j') * p j') -
        ∑ j : Fin d, ε j * p j := by
    by_cases hβ : 0 < β
    · simp only [hβ, ↓reduceIte, extendedHeatFlow_of_pos,
        sum_upperTransitionMatrix_eq_upperHeatFlow]
    · simp only [hβ, ↓reduceIte, extendedHeatFlow_of_nonpos _ _ (not_lt.mp hβ),
        sum_lowerTransitionMatrix_eq_lowerHeatFlow]
  rw [hlim]
  refine Tendsto.sub (tendsto_finset_sum_nhds _ fun j _ ↦ tendsto_finset_sum_nhds _ fun j' _ ↦ ?_)
    tendsto_const_nhds
  exact (tendsto_const_nhds.mul
    (tendsto_truncatedTransitionMatrix ε hl hl0 hN hcomm β j j')).mul tendsto_const_nhds

/-- **Infinite-level limit under uniform thermal processes `(G)`**: for every $\beta \in
\mathbb{R}$ and any family of uniform thermal processes $U_K$, the finite-$K$ truncated heat flow
converges to $\bar Q_{\mathrm{A}}(\beta)$ as $K \to \infty$. -/
theorem tendsto_truncatedHeatFlow_of_uniform {d : ℕ} [NeZero d]
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    {ε : Fin d → ℝ} (hε : StrictMono ε)
    {l : Fin d → ℕ} (hl : StrictMono l) (hl0 : l 0 = 0)
    {N : ℕ} (hN : 0 < N) (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (U : ∀ K : ℕ,
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) ≃ₗᵢ[ℂ]
        (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))))
    (hU : ∀ K : ℕ, IsUniformTruncatedThermalProcess ψA ε l N K (U K))
    (β : ℝ) :
    Tendsto (fun K ↦ truncatedHeatFlow ψA ε N K (U K) ρ β) atTop
      (𝓝 (extendedHeatFlow ε (fun j ↦ RCLike.re (ρ j j)) β)) := by
  simp_rw [fun K ↦ truncatedHeatFlow_eq_of_uniform ψA hε hl hN hcomm K (U K) (hU K) hρ β]
  exact tendsto_truncatedHeatFlowVec ε hl hl0 hN hcomm (fun j ↦ RCLike.re (ρ j j)) β

/-- **Infinite-level limit under Haar-random thermal processes `(R)`**: for every $\beta \in
\mathbb{R}$, the Haar expectation of the finite-$K$ truncated heat flow converges to
$\bar Q_{\mathrm{A}}(\beta)$ as $K \to \infty$. -/
theorem tendsto_haarExpectation_truncatedHeatFlow {d : ℕ} [NeZero d]
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    {ε : Fin d → ℝ} (hε : StrictMono ε)
    {l : Fin d → ℕ} (hl : StrictMono l) (hl0 : l 0 = 0)
    {N : ℕ} (hN : 0 < N) (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (β : ℝ) :
    Tendsto
      (fun K ↦ ∫ V, truncatedHeatFlow ψA ε N K (blockShellUnitary ψA l K V) ρ β
        ∂haarShellMeasure l K)
      atTop
      (𝓝 (extendedHeatFlow ε (fun j ↦ RCLike.re (ρ j j)) β)) := by
  simp_rw [fun K ↦ haarExpectation_truncatedHeatFlow_eq ψA hε hl hN hcomm K hρ β]
  exact tendsto_truncatedHeatFlowVec ε hl hl0 hN hcomm (fun j ↦ RCLike.re (ρ j j)) β

end InfiniteLevelLimit

end Papers.arxiv_2606_31969

end
