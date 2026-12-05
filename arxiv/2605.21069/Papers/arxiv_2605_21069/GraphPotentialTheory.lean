module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bartmann, Matthias Keller, "The
   complex property of the boundary operator on simplicial complexes", arXiv:2605.21069,
   https://arxiv.org/abs/2605.21069v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21069.GraphPotentialTruncated

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Recurrence and Transience Potential Theory on Weighted Graphs

This module completes the formalization of Keller, Lenz, and Wojciechowski, *Graphs and Discrete
Dirichlet Spaces*, Theorem 6.1, used in Section 4 of Bartmann and Keller, *The complex property of
the boundary operator on simplicial complexes* (`arXiv:2605.21069`):

- If a connected component `C` of a locally summable weighted graph is recurrent, there exists a
  sequence `φ_n : V → ℝ` of finitely supported functions supported in `C` with `0 ≤ φ_n ≤ 1`,
  `φ_n → 1_C` pointwise, and `𝒬(φ_n) → 0`.
- If a connected component `C` is not recurrent (transient), there exist `v₀ ∈ C` and a real-valued
  finite-energy monopole `u : V → ℝ` solving `ℒ u = 1_{v₀}`.

## Main declarations

- `Papers.arxiv_2605_21069.WeightedGraph.exists_cutoff_seq_of_isRecurrentComponent`,
  `Papers.arxiv_2605_21069.WeightedGraph.exists_monopole_of_not_isRecurrentComponent`.

## Source correspondence

- `Recurrence_26_05_19.tex`, Section 4 (lines 227–231, 245, 254, 308, 445), citing `[KLW, Thm 6.1]`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter ProbabilityTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2605_21069

open scoped Papers.arxiv_2605_21069

namespace WeightedGraph

variable {V : Type*} (G : WeightedGraph V)

private theorem exists_cutoff_seq_of_isRecurrent_infinite {C : Set V}
    (hC : G.IsConnectedComponent C) (hnt : ¬ Subsingleton C) (hinf : ¬ Finite C)
    (hrec : G.IsRecurrentComponent C) :
    ∃ φ : ℕ → (V → ℝ),
      (∀ n, Function.support (φ n) ⊆ C ∧ (Function.support (φ n)).Finite) ∧
      (∀ n x, 0 ≤ φ n x ∧ φ n x ≤ 1) ∧
      (∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 (C.indicator 1 x))) ∧
      Tendsto (fun n ↦ G.graphEnergy (fun x ↦ (φ n x : ℂ))) atTop (𝓝 0) := by
  classical
  have : Countable C := G.countable_of_isConnectedComponent hC
  have hC_copy := hC
  obtain ⟨x₀, hx₀, hCeq⟩ := hC_copy
  let v₀ : C := ⟨x₀, hx₀⟩
  obtain ⟨F, hv₀0, hFmono, hFcov⟩ := G.exists_exhaustion_of_isConnectedComponent hC v₀
  have hv₀F : ∀ k : ℕ, v₀ ∈ F k := fun k ↦ hFmono (Nat.zero_le k) hv₀0
  let uF : ℕ → V → ℝ := fun k ↦ extendFin (F k) (G.greenFin hC hinf (F k) ⟨v₀, hv₀F k⟩)
  have huF_diag_pos : ∀ k : ℕ, 0 < uF k x₀ := fun k ↦ by
    dsimp [uF]
    rw [extendFin_apply_mem (F k) _ ⟨v₀, hv₀F k⟩]
    exact G.greenFin_diag_pos hC hinf (F k) ⟨v₀, hv₀F k⟩
  have hrec_v₀ : (G.componentKernel hC hnt).IsRecurrent v₀ := by
    simp only [IsRecurrentComponent_def, hC, ↓reduceDIte, hnt] at hrec
    exact hrec v₀
  have hsum_top : ∑' n : ℕ, ((G.componentKernel hC hnt) ^ n) v₀ {v₀} = ⊤ :=
    ProbabilityTheory.Kernel.isRecurrent_iff_tsum_eq_top.mp hrec_v₀
  have hnot_summable : ¬ Summable (fun n : ℕ ↦ G.iterP hC hnt n v₀ v₀) := by
    intro hs
    have heq : (∑' n : ℕ, ((G.componentKernel hC hnt) ^ n) v₀ {v₀}) =
        ENNReal.ofReal (∑' n : ℕ, G.iterP hC hnt n v₀ v₀) := by
      simp_rw [G.pow_componentKernel_apply_singleton hC hnt]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ G.iterP_nonneg hC hnt n v₀ v₀) hs).symm
    rw [heq] at hsum_top
    exact ENNReal.ofReal_ne_top hsum_top
  have hiterPF_tendsto : ∀ n : ℕ, ∀ x y : C,
      Tendsto (fun k ↦ if hx : x ∈ F k then if hy : y ∈ F k then
        G.iterPF (F k) n ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0) atTop (𝓝 (G.iterP hC hnt n x y)) := by
    intro n
    induction n with
    | zero =>
      intro x y
      obtain ⟨kx, hkx⟩ := hFcov x
      obtain ⟨ky, hky⟩ := hFcov y
      refine tendsto_atTop_of_eventually_const (i₀ := max kx ky) fun k hk ↦ ?_
      have hx : x ∈ F k := hFmono (le_trans (le_max_left _ _) hk) hkx
      have hy : y ∈ F k := hFmono (le_trans (le_max_right _ _) hk) hky
      simp only [hx, hy, ↓reduceDIte, iterPF_zero, iterP_zero]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hxy' : (⟨x, hx⟩ : F k) ≠ ⟨y, hy⟩ := fun h ↦ hxy (Subtype.ext_iff.mp h)
        simp only [hxy, hxy', ↓reduceIte]
    | succ n ih =>
      intro x y
      obtain ⟨kx, hkx⟩ := hFcov x
      obtain ⟨ky, hky⟩ := hFcov y
      have hdom : Summable (fun z : C ↦ G.iterP hC hnt n x z * (G.b z.1 y.1 / G.deg z.1)) := by
        refine Summable.of_nonneg_of_le
          (fun z ↦ mul_nonneg (G.iterP_nonneg hC hnt n x z)
            (div_nonneg (G.b_nonneg _ _) (G.deg_nonneg _)))
          (fun z ↦ ?_) (G.iterP_summable_and_tsum_eq_one hC hnt n x).1
        have hdeg := G.deg_pos_of_nontrivial hC hnt z.2
        have hle1 : G.b z.1 y.1 / G.deg z.1 ≤ 1 := by
          rw [div_le_one hdeg]
          exact Summable.le_tsum (G.b_summable z.1) y.1 (fun w _ ↦ G.b_nonneg z.1 w)
        exact mul_le_of_le_one_right (G.iterP_nonneg hC hnt n x z) hle1
      have hterm_tendsto : ∀ z : C, Tendsto
          (fun k ↦ if hx : x ∈ F k then if hy : y ∈ F k then if hz : z ∈ F k then
            G.iterPF (F k) n ⟨x, hx⟩ ⟨z, hz⟩ * (G.b z.1 y.1 / G.deg z.1) else 0 else 0 else 0)
          atTop (𝓝 (G.iterP hC hnt n x z * (G.b z.1 y.1 / G.deg z.1))) := by
        intro z
        obtain ⟨kz, hkz⟩ := hFcov z
        have h1 := (ih x z).mul_const (G.b z.1 y.1 / G.deg z.1)
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop (max (max kx ky) kz)] with k hk
        have hx : x ∈ F k :=
          hFmono (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk) hkx
        have hy : y ∈ F k :=
          hFmono (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk) hky
        have hz : z ∈ F k := hFmono (le_trans (le_max_right _ _) hk) hkz
        simp [hx, hy, hz]
      have htsum_tendsto := tendsto_tsum_of_dominated_convergence hdom hterm_tendsto
        (Eventually.of_forall fun k z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · split_ifs with hx hy hz
            · exact mul_le_mul_of_nonneg_right (G.iterPF_le_iterP hC hnt (F k) n ⟨x, hx⟩ ⟨z, hz⟩)
                (div_nonneg (G.b_nonneg _ _) (G.deg_nonneg _))
            · exact mul_nonneg (G.iterP_nonneg hC hnt n x z)
                (div_nonneg (G.b_nonneg _ _) (G.deg_nonneg _))
            · exact mul_nonneg (G.iterP_nonneg hC hnt n x z)
                (div_nonneg (G.b_nonneg _ _) (G.deg_nonneg _))
            · exact mul_nonneg (G.iterP_nonneg hC hnt n x z)
                (div_nonneg (G.b_nonneg _ _) (G.deg_nonneg _))
          · split_ifs
            · exact mul_nonneg (G.iterPF_nonneg _ _ _ _)
                (div_nonneg (G.b_nonneg _ _) (G.deg_nonneg _))
            · exact le_rfl
            · exact le_rfl
            · exact le_rfl)
      refine htsum_tendsto.congr' ?_
      filter_upwards [eventually_ge_atTop (max kx ky)] with k hk
      have hx : x ∈ F k := hFmono (le_trans (le_max_left _ _) hk) hkx
      have hy : y ∈ F k := hFmono (le_trans (le_max_right _ _) hk) hky
      simp only [hx, hy, ↓reduceDIte, iterPF_succ]
      have hfin_sum : (∑' z : C,
          if hz : z ∈ F k then
            G.iterPF (F k) n ⟨x, hx⟩ ⟨z, hz⟩ * (G.b z.1 y.1 / G.deg z.1)
          else 0) =
          ∑ z ∈ F k, if hz : z ∈ F k then
            G.iterPF (F k) n ⟨x, hx⟩ ⟨z, hz⟩ * (G.b z.1 y.1 / G.deg z.1) else 0 :=
        tsum_eq_sum fun z hz ↦ by simp [hz]
      rw [hfin_sum, ← Finset.sum_attach (s := F k)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp [z.2]
  have hdiag_tendsto : Tendsto (fun k ↦ uF k x₀) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    have hdegx₀ := G.deg_pos_of_nontrivial hC hnt hx₀
    have hmx₀ := G.m_pos x₀
    let M : ℝ := max 1 ((G.deg x₀ / G.m x₀) * (B + 1))
    have hexN : ∃ N : ℕ, M < ∑ n ∈ Finset.range N, G.iterP hC hnt n v₀ v₀ := by
      by_contra hall
      push Not at hall
      exact hnot_summable (summable_of_sum_range_le
        (fun n ↦ G.iterP_nonneg hC hnt n v₀ v₀) hall)
    obtain ⟨N, hN⟩ := hexN
    have hsum_tendsto : Tendsto
        (fun k ↦ ∑ n ∈ Finset.range N, G.iterPF (F k) n ⟨v₀, hv₀F k⟩ ⟨v₀, hv₀F k⟩)
        atTop (𝓝 (∑ n ∈ Finset.range N, G.iterP hC hnt n v₀ v₀)) := by
      clear hN
      induction N with
      | zero => simp
      | succ m ihm =>
        simp_rw [Finset.sum_range_succ]
        exact ihm.add ((hiterPF_tendsto m v₀ v₀).congr fun k ↦ by simp [hv₀F k])
    filter_upwards [hsum_tendsto.eventually (lt_mem_nhds hN)] with k hk
    have hlow := G.sum_iterPF_le_greenFin hC hnt hinf (F k) ⟨v₀, hv₀F k⟩ N
    have huFk : G.greenFin hC hinf (F k) ⟨v₀, hv₀F k⟩ ⟨v₀, hv₀F k⟩ = uF k x₀ :=
      (extendFin_apply_mem (F k) _ ⟨v₀, hv₀F k⟩).symm
    rw [huFk] at hlow
    have hM2 : (G.deg x₀ / G.m x₀) * (B + 1) ≤ M := le_max_right _ _
    have hlt : (G.deg x₀ / G.m x₀) * (B + 1) < (G.deg x₀ / G.m x₀) * uF k x₀ := by linarith
    have hbu : B + 1 < uF k x₀ := lt_of_mul_lt_mul_left hlt (div_pos hdegx₀ hmx₀).le
    linarith
  let φ : ℕ → V → ℝ := fun k x ↦ uF k x / uF k x₀
  have henergy_tendsto : Tendsto (fun k ↦ G.graphEnergy (fun x ↦ (φ k x : ℂ))) atTop (𝓝 0) := by
    have he_eq : ∀ k : ℕ, G.graphEnergy (fun x ↦ (φ k x : ℂ)) =
        ENNReal.ofReal (G.m x₀ / uF k x₀) := by
      intro k
      have hpos := huF_diag_pos k
      have hfn : φ k =
          extendFin (F k) (fun y : F k ↦ G.greenFin hC hinf (F k) ⟨v₀, hv₀F k⟩ y / uF k x₀) := by
        ext x
        by_cases hx : ∃ hC' : x ∈ C, (⟨x, hC'⟩ : C) ∈ F k
        · obtain ⟨hC', hF'⟩ := hx
          dsimp [φ, uF]
          rw [extendFin_apply_mem (F k) _ ⟨⟨x, hC'⟩, hF'⟩,
            extendFin_apply_mem (F k) _ ⟨⟨x, hC'⟩, hF'⟩]
        · dsimp [φ, uF]
          rw [extendFin_apply_notMem (F k) _ hx, extendFin_apply_notMem (F k) _ hx, zero_div]
      rw [hfn, G.graphEnergy_extendFin]
      congr 1
      have hscale : G.finEnergy (F k)
          (fun y : F k ↦ G.greenFin hC hinf (F k) ⟨v₀, hv₀F k⟩ y / uF k x₀) =
          (uF k x₀)⁻¹ ^ 2 * G.finEnergy (F k) (G.greenFin hC hinf (F k) ⟨v₀, hv₀F k⟩) := by
        simp only [finEnergy_def, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          ring
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
      rw [hscale, G.finEnergy_greenFin]
      have huFk : G.greenFin hC hinf (F k) ⟨v₀, hv₀F k⟩ ⟨v₀, hv₀F k⟩ = uF k x₀ :=
        (extendFin_apply_mem (F k) _ ⟨v₀, hv₀F k⟩).symm
      rw [huFk]
      dsimp [v₀]
      field_simp [hpos.ne']
    simp_rw [he_eq]
    have hdiv_tendsto : Tendsto (fun k ↦ G.m x₀ / uF k x₀) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hdiag_tendsto
    simpa using ENNReal.tendsto_ofReal hdiv_tendsto
  refine ⟨φ, ?_, ?_, ?_, henergy_tendsto⟩
  · intro k
    refine ⟨?_, ((F k).image Subtype.val).finite_toSet.subset ?_⟩
    · intro x hx
      simp only [φ, Function.mem_support, div_ne_zero_iff] at hx
      by_contra hxC
      have hnot : ¬ ∃ hC' : x ∈ C, (⟨x, hC'⟩ : C) ∈ F k := fun ⟨hC', _⟩ ↦ hxC hC'
      exact hx.1 (extendFin_apply_notMem (F k) _ hnot)
    · intro x hx
      simp only [φ, Function.mem_support, div_ne_zero_iff] at hx
      by_contra hxF
      have hnot : ¬ ∃ hC' : x ∈ C, (⟨x, hC'⟩ : C) ∈ F k := fun ⟨hC', hF'⟩ ↦
        hxF (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨x, hC'⟩, hF', rfl⟩))
      exact hx.1 (extendFin_apply_notMem (F k) _ hnot)
  · intro k x
    have hpos := huF_diag_pos k
    have hnn : 0 ≤ uF k x := by
      by_cases hx : ∃ hC' : x ∈ C, (⟨x, hC'⟩ : C) ∈ F k
      · obtain ⟨hC', hF'⟩ := hx
        dsimp [uF]
        rw [extendFin_apply_mem (F k) _ ⟨⟨x, hC'⟩, hF'⟩]
        exact G.greenFin_nonneg hC hinf (F k) ⟨v₀, hv₀F k⟩ ⟨⟨x, hC'⟩, hF'⟩
      · dsimp [uF]; rw [extendFin_apply_notMem (F k) _ hx]
    have hle : uF k x ≤ uF k x₀ := by
      by_cases hx : ∃ hC' : x ∈ C, (⟨x, hC'⟩ : C) ∈ F k
      · obtain ⟨hC', hF'⟩ := hx
        dsimp [uF]
        rw [extendFin_apply_mem (F k) _ ⟨⟨x, hC'⟩, hF'⟩,
          extendFin_apply_mem (F k) _ ⟨v₀, hv₀F k⟩]
        exact G.greenFin_le_diag hC hinf (F k) ⟨v₀, hv₀F k⟩ ⟨⟨x, hC'⟩, hF'⟩
      · dsimp [uF]
        rw [extendFin_apply_notMem (F k) _ hx, extendFin_apply_mem (F k) _ ⟨v₀, hv₀F k⟩]
        exact G.greenFin_nonneg hC hinf (F k) ⟨v₀, hv₀F k⟩ ⟨v₀, hv₀F k⟩
    exact ⟨div_nonneg hnn hpos.le, (div_le_one hpos).mpr hle⟩
  · intro x
    by_cases hxC : x ∈ C
    · rw [Set.indicator_of_mem hxC, Pi.one_apply]
      have hx₀ : Tendsto (fun k ↦ φ k x₀) atTop (𝓝 1) := by
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ ?_
        simp [φ, div_self (huF_diag_pos k).ne']
      have hreach : G.Reachable x₀ x := by simpa [hCeq] using hxC
      induction hreach with
      | refl => exact hx₀
      | @tail a b hxa hab ih =>
        have haC : a ∈ C := by rw [hCeq]; exact hxa
        have hih := ih haC
        have hdiff_tendsto : Tendsto (fun k ↦ (φ k a - φ k b) ^ 2) atTop (𝓝 0) := by
          have hb_pos : 0 < G.b a b := hab
          have hle_energy : ∀ k : ℕ, ENNReal.ofReal (G.b a b * (φ k a - φ k b) ^ 2) ≤
              2 * G.graphEnergy (fun z ↦ (φ k z : ℂ)) := by
            intro k
            rw [graphEnergy_def, ← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]
            have hhalf : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
            rw [hhalf, ENNReal.ofReal_one, one_mul]
            have hterm : ENNReal.ofReal (G.b a b * (φ k a - φ k b) ^ 2) =
                ENNReal.ofReal (G.b a b * ‖(φ k a : ℂ) - (φ k b : ℂ)‖ ^ 2) := by
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            rw [hterm]
            exact le_tsum (fun p : V × V ↦
              ENNReal.ofReal (G.b p.1 p.2 * ‖(φ k p.1 : ℂ) - (φ k p.2 : ℂ)‖ ^ 2)) (a, b)
          have h0 :
              Tendsto (fun k ↦ ENNReal.ofReal (G.b a b * (φ k a - φ k b) ^ 2)) atTop (𝓝 0) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa using ENNReal.Tendsto.const_mul henergy_tendsto (Or.inr (by norm_num)))
              (fun _ ↦ bot_le) hle_energy
          have hreal0 : Tendsto (fun k ↦ G.b a b * (φ k a - φ k b) ^ 2) atTop (𝓝 0) := by
            simpa [Function.comp_def,
              ENNReal.toReal_ofReal (mul_nonneg (G.b_nonneg a b) (sq_nonneg _))] using
              (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
          simpa [hb_pos.ne'] using hreal0.const_mul (G.b a b)⁻¹
        have habs_tendsto : Tendsto (fun k ↦ |φ k a - φ k b|) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero] at hdiff_tendsto ⊢
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using hdiff_tendsto.sqrt) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          rw [Real.norm_eq_abs, abs_abs, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
        have hsub0 : Tendsto (fun k ↦ φ k a - φ k b) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using habs_tendsto)
        simpa using hih.sub hsub0
    · rw [Set.indicator_of_notMem hxC]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ ?_
      have hnot : ¬ ∃ hC' : x ∈ C, (⟨x, hC'⟩ : C) ∈ F k := fun ⟨hC', _⟩ ↦ hxC hC'
      dsimp [φ, uF]
      rw [extendFin_apply_notMem (F k) _ hnot, zero_div]

private theorem exists_monopole_of_not_isRecurrent_infinite {C : Set V}
    (hC : G.IsConnectedComponent C) (hnt : ¬ Subsingleton C) (hinf : ¬ Finite C)
    (htrans : ¬ G.IsRecurrentComponent C) (v₀ : C) :
    ∃ u : V → ℝ,
      (fun x ↦ (u x : ℂ)) ∈ G.finiteEnergySpace ∧
      ∀ x : V, G.formalLaplacian (fun y ↦ (u y : ℂ)) x =
        by classical exact if x = v₀.1 then 1 else 0 := by
  classical
  have : Countable C := G.countable_of_isConnectedComponent hC
  have hv₀_not_rec : ¬ (G.componentKernel hC hnt).IsRecurrent v₀ := by
    intro hv₀_rec
    apply htrans
    simp only [IsRecurrentComponent_def, hC, ↓reduceDIte, hnt]
    intro x
    exact (ProbabilityTheory.Kernel.Communicates.isRecurrent_iff
      (G.componentKernel_communicates hC hnt v₀ x)).mp hv₀_rec
  have hsum_ne_top : ∑' n : ℕ, ((G.componentKernel hC hnt) ^ n) v₀ {v₀} ≠ ⊤ := fun htop ↦
    hv₀_not_rec (ProbabilityTheory.Kernel.isRecurrent_iff_tsum_eq_top.mpr htop)
  have hs_iterP : Summable (fun n : ℕ ↦ G.iterP hC hnt n v₀ v₀) := by
    refine summable_of_sum_range_le
      (c := (∑' n : ℕ, ((G.componentKernel hC hnt) ^ n) v₀ {v₀}).toReal)
      (fun n ↦ G.iterP_nonneg hC hnt n v₀ v₀) fun N ↦ ?_
    have hle_enn : ENNReal.ofReal (∑ n ∈ Finset.range N, G.iterP hC hnt n v₀ v₀) ≤
        ∑' n : ℕ, ((G.componentKernel hC hnt) ^ n) v₀ {v₀} := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ G.iterP_nonneg hC hnt n v₀ v₀)]
      simp_rw [← G.pow_componentKernel_apply_singleton hC hnt]
      exact sum_le_tsum (Finset.range N)
    have htoReal := ENNReal.toReal_mono hsum_ne_top hle_enn
    rwa [ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun n _ ↦ G.iterP_nonneg hC hnt n v₀ v₀)] at htoReal
  obtain ⟨F, hv₀0, hFmono, hFcov⟩ := G.exists_exhaustion_of_isConnectedComponent hC v₀
  have hv₀F : ∀ k : ℕ, v₀ ∈ F k := fun k ↦ hFmono (Nat.zero_le k) hv₀0
  let uF : ℕ → V → ℝ := fun k ↦ extendFin (F k) (G.greenFin hC hinf (F k) ⟨v₀, hv₀F k⟩)
  let M : ℝ := (G.m v₀.1 / G.deg v₀.1) * ∑' n : ℕ, G.iterP hC hnt n v₀ v₀
  have hdegv₀ := G.deg_pos_of_nontrivial hC hnt v₀.2
  have hmv₀ := G.m_pos v₀.1
  have huF_bound : ∀ k : ℕ, ∀ x : V, 0 ≤ uF k x ∧ uF k x ≤ M := by
    intro k x
    have hnn : 0 ≤ uF k x := by
      by_cases hx : ∃ hC' : x ∈ C, (⟨x, hC'⟩ : C) ∈ F k
      · obtain ⟨hC', hF'⟩ := hx
        dsimp [uF]
        rw [extendFin_apply_mem (F k) _ ⟨⟨x, hC'⟩, hF'⟩]
        exact G.greenFin_nonneg hC hinf (F k) ⟨v₀, hv₀F k⟩ ⟨⟨x, hC'⟩, hF'⟩
      · dsimp [uF]; rw [extendFin_apply_notMem (F k) _ hx]
    have hdiag_le : uF k v₀.1 ≤ M := by
      have hup := G.greenFin_le_tsum_iterP hC hnt hinf (F k) ⟨v₀, hv₀F k⟩ hs_iterP
      have huFk : G.greenFin hC hinf (F k) ⟨v₀, hv₀F k⟩ ⟨v₀, hv₀F k⟩ = uF k v₀.1 :=
        (extendFin_apply_mem (F k) _ ⟨v₀, hv₀F k⟩).symm
      rw [huFk] at hup
      dsimp [M]
      have hmul := mul_le_mul_of_nonneg_left hup (div_pos hmv₀ hdegv₀).le
      have hcancel :
          (G.m v₀.1 / G.deg v₀.1) * ((G.deg v₀.1 / G.m v₀.1) * uF k v₀.1) = uF k v₀.1 := by
        field_simp [hdegv₀.ne', hmv₀.ne']
      linarith
    have hle_diag : uF k x ≤ uF k v₀.1 := by
      by_cases hx : ∃ hC' : x ∈ C, (⟨x, hC'⟩ : C) ∈ F k
      · obtain ⟨hC', hF'⟩ := hx
        dsimp [uF]
        rw [extendFin_apply_mem (F k) _ ⟨⟨x, hC'⟩, hF'⟩,
          extendFin_apply_mem (F k) _ ⟨v₀, hv₀F k⟩]
        exact G.greenFin_le_diag hC hinf (F k) ⟨v₀, hv₀F k⟩ ⟨⟨x, hC'⟩, hF'⟩
      · dsimp [uF]
        rw [extendFin_apply_notMem (F k) _ hx, extendFin_apply_mem (F k) _ ⟨v₀, hv₀F k⟩]
        exact G.greenFin_nonneg hC hinf (F k) ⟨v₀, hv₀F k⟩ ⟨v₀, hv₀F k⟩
    exact ⟨hnn, hle_diag.trans hdiag_le⟩
  have huF_mono : ∀ x : V, Monotone (fun k ↦ uF k x) := fun x a b hab ↦
    G.extendFin_greenFin_mono hC hinf (hFmono hab) v₀ (hv₀F a) x
  let u : V → ℝ := fun x ↦ ⨆ k : ℕ, uF k x
  have hu_tendsto : ∀ x : V, Tendsto (fun k ↦ uF k x) atTop (𝓝 (u x)) := fun x ↦
    tendsto_atTop_ciSup (huF_mono x) ⟨M, Set.forall_mem_range.mpr fun k ↦ (huF_bound k x).2⟩
  have hu_bound : ∀ x : V, 0 ≤ u x ∧ u x ≤ M := fun x ↦
    ⟨le_csSup_of_le ⟨M, Set.forall_mem_range.mpr fun k ↦ (huF_bound k x).2⟩ ⟨0, rfl⟩
      (huF_bound 0 x).1,
     csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun k ↦ (huF_bound k x).2)⟩
  refine ⟨u, ?_, ?_⟩
  · rw [mem_finiteEnergySpace_iff]
    have hterm_real : ∀ p : V × V,
        G.b p.1 p.2 * ‖(u p.1 : ℂ) - (u p.2 : ℂ)‖ ^ 2 = G.b p.1 p.2 * (u p.1 - u p.2) ^ 2 := by
      intro p; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm_real]
    refine summable_of_sum_le (fun p ↦ mul_nonneg (G.b_nonneg _ _) (sq_nonneg _))
      (fun S ↦ ?_) (c := 2 * (G.m v₀.1 * M))
    have hsum_tendsto : Tendsto
        (fun k ↦ ∑ p ∈ S, G.b p.1 p.2 * (uF k p.1 - uF k p.2) ^ 2)
        atTop (𝓝 (∑ p ∈ S, G.b p.1 p.2 * (u p.1 - u p.2) ^ 2)) := by
      induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((((hu_tendsto a.1).sub (hu_tendsto a.2)).pow 2).const_mul (G.b a.1 a.2)).add ih
    refine le_of_tendsto' hsum_tendsto fun k ↦ ?_
    have hek : G.graphEnergy (fun x ↦ (uF k x : ℂ)) =
        ENNReal.ofReal (G.m v₀.1 * uF k v₀.1) := by
      rw [G.graphEnergy_extendFin, G.finEnergy_greenFin]
      have huFk : G.greenFin hC hinf (F k) ⟨v₀, hv₀F k⟩ ⟨v₀, hv₀F k⟩ = uF k v₀.1 :=
        (extendFin_apply_mem (F k) _ ⟨v₀, hv₀F k⟩).symm
      rw [huFk]
    have hfin_le : (∑ p ∈ S, ENNReal.ofReal (G.b p.1 p.2 * (uF k p.1 - uF k p.2) ^ 2)) ≤
        ENNReal.ofReal (2 * (G.m v₀.1 * uF k v₀.1)) := by
      have h1 : (∑ p ∈ S, ENNReal.ofReal (G.b p.1 p.2 * (uF k p.1 - uF k p.2) ^ 2)) ≤
          2 * G.graphEnergy (fun x ↦ (uF k x : ℂ)) := by
        rw [graphEnergy_def, ← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        have hhalf : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [hhalf, ENNReal.ofReal_one, one_mul]
        have htr : ∀ p : V × V,
            ENNReal.ofReal (G.b p.1 p.2 * (uF k p.1 - uF k p.2) ^ 2) =
              ENNReal.ofReal (G.b p.1 p.2 * ‖(uF k p.1 : ℂ) - (uF k p.2 : ℂ)‖ ^ 2) := by
          intro p; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp_rw [htr]
        exact sum_le_tsum S
      rw [hek, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)] at h1
      exact h1
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun p _ ↦ mul_nonneg (G.b_nonneg _ _) (sq_nonneg _))] at hfin_le
    have hreal_le := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
      (mul_nonneg hmv₀.le (huF_bound k v₀.1).1))).mp hfin_le
    nlinarith [(huF_bound k v₀.1).2]
  · intro x
    by_cases hxC : x ∈ C
    · obtain ⟨kx, hkx⟩ := hFcov ⟨x, hxC⟩
      have hdom : Summable (fun y : V ↦ G.b x y * (2 * M)) :=
        (G.b_summable x).mul_right (2 * M)
      have hterm_tendsto : ∀ y : V, Tendsto
          (fun k ↦ G.b x y * (uF k x - uF k y))
          atTop (𝓝 (G.b x y * (u x - u y))) := fun y ↦
        ((hu_tendsto x).sub (hu_tendsto y)).const_mul (G.b x y)
      have htsum_tendsto : Tendsto
          (fun k ↦ ∑' y : V, G.b x y * (uF k x - uF k y))
          atTop (𝓝 (∑' y : V, G.b x y * (u x - u y))) := by
        refine tendsto_tsum_of_dominated_convergence hdom hterm_tendsto
          (Eventually.of_forall fun k y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G.b_nonneg _ _)]
        refine mul_le_mul_of_nonneg_left ?_ (G.b_nonneg _ _)
        have h1 := huF_bound k x
        have h2 := huF_bound k y
        rw [abs_le]
        constructor <;> linarith
      have hconst : ∀ k ≥ kx, (∑' y : V, G.b x y * (uF k x - uF k y)) =
          if x = v₀.1 then G.m v₀.1 else 0 := by
        intro k hk
        have hxk : (⟨x, hxC⟩ : C) ∈ F k := hFmono hk hkx
        let yx : F k := ⟨⟨x, hxC⟩, hxk⟩
        have hL1 := G.finDirichletOp_eq_formalLaplacian (F k)
          (G.greenFin hC hinf (F k) ⟨v₀, hv₀F k⟩) yx
        have hL2 := G.finDirichletOp_greenFin hC hinf (F k) ⟨v₀, hv₀F k⟩ yx
        rw [hL1] at hL2
        have hre : (G.formalLaplacian (fun z ↦ (uF k z : ℂ)) x).re =
            (G.m x)⁻¹ * ∑' y : V, G.b x y * (uF k x - uF k y) := by
          rw [formalLaplacian_def, mul_re, ← Complex.ofReal_inv, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          congr 1
          have hs : Summable (fun y : V ↦ (G.b x y : ℂ) * ((uF k x : ℂ) - (uF k y : ℂ))) := by
            refine Summable.of_norm_bounded ((G.b_summable x).mul_right (2 * M)) fun y ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (G.b_nonneg _ _),
              ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (G.b_nonneg _ _)
            have h1 := huF_bound k x
            have h2 := huF_bound k y
            rw [abs_le]; constructor <;> linarith
          rw [Complex.re_tsum hs]
          refine tsum_congr fun y ↦ ?_
          rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
        have h1 : G.m x * ((G.m x)⁻¹ * ∑' y : V, G.b x y * (uF k x - uF k y)) =
            ∑' y : V, G.b x y * (uF k x - uF k y) := by
          rw [← mul_assoc, mul_inv_cancel₀ (G.m_ne_zero x), one_mul]
        have hyx_eq : (yx = ⟨v₀, hv₀F k⟩) ↔ (x = v₀.1) := by
          simp [yx, Subtype.ext_iff]
        change G.m x * (G.formalLaplacian (fun z ↦ (uF k z : ℂ)) x).re =
          if yx = ⟨v₀, hv₀F k⟩ then G.m v₀.1 else 0 at hL2
        rw [hre, h1] at hL2
        by_cases hxv : x = v₀.1
        · rw [ite_eq_left hxv]
          rw [ite_eq_left (hyx_eq.mpr hxv)] at hL2
          exact hL2
        · rw [ite_eq_right hxv]
          rw [ite_eq_right (mt hyx_eq.mp hxv)] at hL2
          exact hL2
      have htsum_eq : (∑' y : V, G.b x y * (u x - u y)) = if x = v₀.1 then G.m v₀.1 else 0 :=
        tendsto_nhds_unique htsum_tendsto
          (tendsto_atTop_of_eventually_const (i₀ := kx) hconst)
      rw [formalLaplacian_def]
      have hcomplex : (∑' y : V, (G.b x y : ℂ) * ((u x : ℂ) - (u y : ℂ))) =
          ((∑' y : V, G.b x y * (u x - u y) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum (fun y : V ↦ G.b x y * (u x - u y))]
        refine tsum_congr fun y ↦ by push_cast; ring
      rw [hcomplex, htsum_eq]
      by_cases hxv : x = v₀.1
      · subst hxv
        simp [Complex.ofReal_ne_zero.mpr (G.m_ne_zero _)]
      · simp [hxv]
    · have hxv : x ≠ v₀.1 := fun h ↦ hxC (h ▸ v₀.2)
      rw [ite_eq_right hxv, formalLaplacian_def]
      have hux : u x = 0 := by
        have hconst : (fun k ↦ uF k x) = fun _ ↦ 0 := by
          ext k
          have hnot : ¬ ∃ hC' : x ∈ C, (⟨x, hC'⟩ : C) ∈ F k := fun ⟨hC', _⟩ ↦ hxC hC'
          exact extendFin_apply_notMem (F k) _ hnot
        simp [u, hconst]
      have hterm0 : ∀ y : V, (G.b x y : ℂ) * ((u x : ℂ) - (u y : ℂ)) = 0 := by
        intro y
        by_cases hyC : y ∈ C
        · rcases hC with ⟨r, _, hCeq⟩
          have hb0 : G.b x y = 0 := G.b_eq_zero_of_not_reachable fun hxy ↦ hxC (by
            rw [hCeq]
            exact G.reachable_trans (by simpa [hCeq] using hyC) (G.reachable_symm hxy))
          simp [hb0]
        · have huy : u y = 0 := by
            have hconst : (fun k ↦ uF k y) = fun _ ↦ 0 := by
              ext k
              have hnot : ¬ ∃ hC' : y ∈ C, (⟨y, hC'⟩ : C) ∈ F k := fun ⟨hC', _⟩ ↦ hyC hC'
              exact extendFin_apply_notMem (F k) _ hnot
            simp [u, hconst]
          simp [hux, huy]
      simp [hterm0]

/-- Characterization of recurrence of a connected component (`[KLW, Theorem 6.1]`):
if `C` is recurrent, there exists a sequence of finitely supported functions `φ_n : V → ℝ`
supported in `C` with `0 ≤ φ_n ≤ 1`, `φ_n → 1_C` pointwise, and `𝒬(φ_n) → 0`. -/
theorem exists_cutoff_seq_of_isRecurrentComponent {C : Set V}
    (hC : G.IsConnectedComponent C) (hrec : G.IsRecurrentComponent C) :
    ∃ φ : ℕ → (V → ℝ),
      (∀ n, Function.support (φ n) ⊆ C ∧ (Function.support (φ n)).Finite) ∧
      (∀ n x, 0 ≤ φ n x ∧ φ n x ≤ 1) ∧
      (∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 (C.indicator 1 x))) ∧
      Tendsto (fun n ↦ G.graphEnergy (fun x ↦ (φ n x : ℂ))) atTop (𝓝 0) := by
  by_cases hfin : Finite C
  · -- Finite component `C`: take the constant sequence `φ n = C.indicator 1`
    let indC : V → ℝ := C.indicator 1
    refine ⟨fun _ ↦ indC, ?_, ?_, ?_, ?_⟩
    · intro _
      have hsub : Function.support indC ⊆ C := by
        intro x hx
        rw [Function.mem_support, ne_eq] at hx
        by_contra hx0
        exact hx (Set.indicator_of_notMem hx0 _)
      exact ⟨hsub, (Set.toFinite C).subset hsub⟩
    · intro _ x
      by_cases hx : x ∈ C <;> simp [indC, hx]
    · intro x
      exact tendsto_const_nhds
    · have henergy0 : G.graphEnergy (fun x ↦ (indC x : ℂ)) = 0 := by
        rw [graphEnergy_def]
        have hterm : ∀ p : V × V,
            ENNReal.ofReal (G.b p.1 p.2 * ‖(indC p.1 : ℂ) - (indC p.2 : ℂ)‖ ^ 2) = 0 := by
          intro ⟨u, v⟩
          rcases hC with ⟨r, _, hCeq⟩
          by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
          · simp [indC, hu, hv]
          · have hb : G.b u v = 0 := G.b_eq_zero_of_not_reachable fun h ↦ hv (by
              rw [hCeq]
              exact G.reachable_trans (by simpa [hCeq] using hu) h)
            rw [hb]; simp
          · have hb : G.b u v = 0 := G.b_eq_zero_of_not_reachable fun h ↦ hu (by
              rw [hCeq]
              exact G.reachable_trans (by simpa [hCeq] using hv) (G.reachable_symm h))
            rw [hb]; simp
          · simp [indC, hu, hv]
        simp [hterm]
      dsimp only
      rw [henergy0]
      exact tendsto_const_nhds
  · -- Infinite recurrent component: finite-exhaustion potentials yield cutoff sequences
    have hsub : ¬ Subsingleton C := fun hsub ↦ hfin (Finite.of_subsingleton)
    exact G.exists_cutoff_seq_of_isRecurrent_infinite hC hsub hfin hrec

/-- Characterization of transience of a connected component (`[KLW, Theorem 6.1]`):
if `C` is not recurrent and `v₀ ∈ C`, there exists a real-valued finite-energy monopole `u`
with `ℒ u = 1_{v₀}`. -/
theorem exists_monopole_at_of_not_isRecurrentComponent {C : Set V}
    (hC : G.IsConnectedComponent C) (htrans : ¬ G.IsRecurrentComponent C)
    {v₀ : V} (hv₀ : v₀ ∈ C) :
    ∃ u : V → ℝ,
      (fun x ↦ (u x : ℂ)) ∈ G.finiteEnergySpace ∧
      ∀ x : V, G.formalLaplacian (fun y ↦ (u y : ℂ)) x =
        by classical exact if x = v₀ then 1 else 0 := by
  classical
  have hsub : ¬ Subsingleton C := by
    intro hsub
    apply htrans
    simp only [IsRecurrentComponent_def, hC, ↓reduceDIte, hsub]
  have hinf : ¬ Finite C := by
    intro hfin
    have : Finite C := hfin
    have hC_copy := hC
    obtain ⟨x₀, hx₀, _⟩ := hC_copy
    have : Nonempty C := ⟨⟨x₀, hx₀⟩⟩
    obtain ⟨y, hy⟩ := ProbabilityTheory.Kernel.exists_isRecurrent (κ := G.componentKernel hC hsub)
    apply htrans
    simp only [IsRecurrentComponent_def, hC, ↓reduceDIte, hsub]
    intro x
    exact (ProbabilityTheory.Kernel.Communicates.isRecurrent_iff
      (G.componentKernel_communicates hC hsub y x)).mp hy
  exact G.exists_monopole_of_not_isRecurrent_infinite hC hsub hinf htrans ⟨v₀, hv₀⟩

/-- Existence of a pole vertex `v₀ ∈ C` and finite-energy monopole `u` with `ℒ u = 1_{v₀}` on any
transient connected component `C` (`[KLW, Theorem 6.1]`). -/
theorem exists_monopole_of_not_isRecurrentComponent {C : Set V}
    (hC : G.IsConnectedComponent C) (htrans : ¬ G.IsRecurrentComponent C) :
    ∃ v₀ ∈ C, ∃ u : V → ℝ,
      (fun x ↦ (u x : ℂ)) ∈ G.finiteEnergySpace ∧
      ∀ x : V, G.formalLaplacian (fun y ↦ (u y : ℂ)) x =
        by classical exact if x = v₀ then 1 else 0 := by
  have hC_copy := hC
  obtain ⟨v₀, hv₀, _⟩ := hC_copy
  exact ⟨v₀, hv₀, G.exists_monopole_at_of_not_isRecurrentComponent hC htrans hv₀⟩

end WeightedGraph

end Papers.arxiv_2605_21069
