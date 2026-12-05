module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03738.Model

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Downward-Jump Barbalat Criterion and Uniform Lipschitz Estimates

Provides the piecewise-Lipschitz downward-jump Barbalat vanishing criterion and uniform
Lipschitz bounds for the opinions, network weights, and opinion right-hand sides used in Section
3.2 (`Logistic weight dynamics`, `main.tex:255-302`) of Nugent, Calatayud Fernández, and Gomes
(`arXiv:2602.03738v1`).

## Main declarations

- `tendsto_zero_of_piecewise_lipschitz_downward_jumps`: Barbalat-type vanishing criterion for
  nonnegative integrable functions on $[0, \infty)$ with bounded upward slope (`main.tex:259-268`).
- `opinionRhs`, `subsetOpinionRhs`: full and subset opinion drift right-hand sides.
- `exists_lipschitzOnWith_weight`, `exists_lipschitzOnWith_opinionRhs`: uniform Lipschitz bounds
  on $w_{ij}(t)$ and $\dot{x}_i(t)$ over $[0, \infty)$.
-/

open Filter MeasureTheory Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2602_03738

public section

/-- Barbalat-type vanishing criterion for nonnegative integrable functions on $[0, \infty)$ whose
upward increments satisfy $g(t) - g(s) \le L(t - s)$ for $0 \le s \le t$ (allowing arbitrary
downward jumps, `main.tex:259-268`). -/
theorem tendsto_zero_of_piecewise_lipschitz_downward_jumps
    {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hg_int : IntegrableOn g (Set.Ici 0) volume)
    (hg_up : ∀ s t, 0 ≤ s → s ≤ t → g t - g s ≤ L * (t - s)) :
    Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (L + 1))
  have hδ_pos : 0 < δ := by positivity
  have htail : Tendsto (fun n : ℕ ↦ ∫ s in Set.Ici (n : ℝ), g s) atTop (𝓝 0) := by
    have hL' : Tendsto (fun n : ℕ ↦ ∫ s in Set.Ici (n : ℝ), g s) atTop
        (𝓝 (∫ s in ⋂ n : ℕ, Set.Ici (n : ℝ), g s)) := by
      refine tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_Ici) ?_ ?_
      · intro m n hmn
        exact Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn)
      · exact ⟨0, by simpa using hg_int⟩
    have hinter : (⋂ n : ℕ, Set.Ici (n : ℝ)) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt x
      have hx' : (n : ℝ) ≤ x := Set.mem_iInter.mp hx n
      linarith
    simpa [hinter] using hL'
  obtain ⟨N, hN⟩ := (tendsto_order.1 htail).2 (ε * δ / 2) (by positivity) |>.exists
  refine ⟨(N : ℝ) + δ, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg t ht0)]
  by_contra hnot
  have hge : ε ≤ g t := not_lt.mp hnot
  have hsub : Set.Icc (t - δ) t ⊆ Set.Ici (N : ℝ) := fun s hs ↦ by
    have h1 : t - δ ≤ s := hs.1
    have h2 : (N : ℝ) + δ ≤ t := ht
    exact show (N : ℝ) ≤ s by linarith
  have hsub0 : Set.Icc (t - δ) t ⊆ Set.Ici (0 : ℝ) :=
    hsub.trans (Set.Ici_subset_Ici.mpr (Nat.cast_nonneg N))
  have hprod : (L + 1) * δ = ε / 2 := by
    dsimp [δ]
    field_simp
  have hlb : ∀ s ∈ Set.Icc (t - δ) t, ε / 2 ≤ g s := fun s hs ↦ by
    have hup := hg_up s t (hsub0 hs) hs.2
    have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hts_le : t - s ≤ δ := by linarith [hs.1]
    have hmul : L * (t - s) ≤ (L + 1) * δ := by
      calc L * (t - s) ≤ (L + 1) * (t - s) := by nlinarith
        _ ≤ (L + 1) * δ := by nlinarith
    linarith [hge, hup, hmul, hprod]
  have hle_int : ε * δ / 2 ≤ ∫ s in Set.Icc (t - δ) t, g s := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ ε / 2) (Set.Icc (t - δ) t) volume :=
      integrableOn_const (by simp)
    have hmono : ∫ _ in Set.Icc (t - δ) t, (ε / 2) ≤ ∫ s in Set.Icc (t - δ) t, g s :=
      setIntegral_mono_on hconst_int (hg_int.mono_set hsub0) measurableSet_Icc hlb
    have hval : ∫ _ in Set.Icc (t - δ) t, (ε / 2) = ε * δ / 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        sub_sub_cancel, ENNReal.toReal_ofReal hδ_pos.le]
      ring
    linarith
  have hint_le : ∫ s in Set.Icc (t - δ) t, g s ≤ ∫ s in Set.Ici (N : ℝ), g s :=
    setIntegral_mono_set (hg_int.mono_set (Set.Ici_subset_Ici.mpr (Nat.cast_nonneg N)))
      (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦
        hg_nonneg s (le_trans (Nat.cast_nonneg N) hs))
      hsub.eventuallySubset
  linarith

/-- Full opinion ODE drift right-hand side for individual $i$ at time $t$. -/
@[expose] noncomputable def opinionRhs {N : ℕ} (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  (1 / degree (w t) i) * ∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i)

/-- Opinion ODE drift contribution restricted to individuals $j \in S$. -/
@[expose] noncomputable def subsetOpinionRhs {N : ℕ} (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N)) (i : Fin N) (t : ℝ) : ℝ :=
  (1 / degree (w t) i) * ∑ j ∈ S, w t i j * φ (x t j - x t i) * (x t j - x t i)

theorem opinionRhs_def {N : ℕ} (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (t : ℝ) :
    opinionRhs φ x w i t =
      (1 / degree (w t) i) * ∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i) :=
  rfl

theorem subsetOpinionRhs_def {N : ℕ} (φ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) (w : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N)) (i : Fin N) (t : ℝ) :
    subsetOpinionRhs φ x w S i t =
      (1 / degree (w t) i) * ∑ j ∈ S, w t i j * φ (x t j - x t i) * (x t j - x t i) :=
  rfl

theorem abs_opinionRhs_le_two {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w)
    (hφ_range : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |opinionRhs φ x w i t| ≤ 2 := by
  have hdeg_pos : 0 < degree (w t) i :=
    degree_pos (htraj.weight_mem_box t ht) (htraj.diag_eq_one t ht) i
  rw [opinionRhs_def, abs_mul, abs_of_pos (one_div_pos.mpr hdeg_pos)]
  calc (1 / degree (w t) i) * |∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i)|
      ≤ (1 / degree (w t) i) * ∑ j : Fin N, w t i j * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i)|
            ≤ ∑ j : Fin N, |w t i j * φ (x t j - x t i) * (x t j - x t i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin N, w t i j * 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hw := htraj.weight_mem_box t ht i j
              have hφ := hφ_range _ (htraj.opinion_diff_mem_Icc ht i j)
              have hd := htraj.opinion_diff_mem_Icc ht i j
              rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hφ.1]
              have hdiff : |x t j - x t i| ≤ 2 := abs_le.mpr ⟨hd.1, hd.2⟩
              calc w t i j * φ (x t j - x t i) * |x t j - x t i|
                  ≤ (w t i j * 1) * 2 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hφ.2 hw.1) hdiff (abs_nonneg _)
                      (mul_nonneg hw.1 zero_le_one)
                _ = w t i j * 2 := by ring
    _ = 2 := by
        rw [← Finset.sum_mul, ← degree_eq_sum]
        field_simp [ne_of_gt hdeg_pos]

private lemma lipschitzOnWith_mul_of_le {s : Set ℝ} {f g : ℝ → ℝ} {Kf Kg Cf Cg : ℝ≥0}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hCf : ∀ t ∈ s, |f t| ≤ Cf) (hCg : ∀ t ∈ s, |g t| ≤ Cg) :
    LipschitzOnWith (Kf * Cg + Cf * Kg) (fun t ↦ f t * g t) s := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hf hg ⊢
  intro a ha b hb
  rw [Real.dist_eq]
  have hsplit : f a * g a - f b * g b = (f a - f b) * g a + f b * (g a - g b) := by ring
  rw [hsplit]
  calc |(f a - f b) * g a + f b * (g a - g b)|
      ≤ |(f a - f b) * g a| + |f b * (g a - g b)| := abs_add_le _ _
    _ = |f a - f b| * |g a| + |f b| * |g a - g b| := by rw [abs_mul, abs_mul]
    _ ≤ ((Kf : ℝ) * dist a b) * (Cg : ℝ) + (Cf : ℝ) * ((Kg : ℝ) * dist a b) := by
        have h1 := hf a ha b hb
        have h2 := hg a ha b hb
        rw [Real.dist_eq] at h1 h2
        exact add_le_add
          (mul_le_mul h1 (hCg a ha) (abs_nonneg _) (mul_nonneg Kf.coe_nonneg dist_nonneg))
          (mul_le_mul (hCf b hb) h2 (abs_nonneg _) Cf.coe_nonneg)
    _ = (((Kf * Cg + Cf * Kg : ℝ≥0) : ℝ)) * dist a b := by push_cast; ring

theorem exists_lipschitzOnWith_opinion {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w) :
    ∀ i : Fin N, LipschitzOnWith 2 (fun t ↦ x t i) (Set.Ici 0) := by
  intro i
  refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun t ht ↦ (htraj.hasDerivAt_opinion_sum_univ ht i).hasDerivWithinAt) (fun t ht ↦ ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact abs_opinionRhs_le_two htraj hstd.phi_range ht i

theorem exists_lipschitzOnWith_weight {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (hwd : WeightDynamicsAssumptions N fPlus fMinus)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w) :
    ∃ Mw : ℝ≥0, ∀ i j : Fin N, LipschitzOnWith Mw (fun t ↦ w t i j) (Set.Ici 0) := by
  obtain ⟨LPlus, LMinus, hLP_nn, hLM_nn, hLP, hLM⟩ := hwd.lipschitz
  set Bw : ℝ := (∑ i : Fin N, ∑ j : Fin N, (|fPlus w₀ i j| + |fMinus w₀ i j|)) +
    (LPlus + LMinus) * (N : ℝ) ^ 2 + 1
  have hBw_pos : 0 < Bw := by
    have hsum_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (|fPlus w₀ i j| + |fMinus w₀ i j|) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  let Mw : ℝ≥0 := ⟨Bw, hBw_pos.le⟩
  refine ⟨Mw, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    rw [htraj.diag_eq_one s hs i, htraj.diag_eq_one t ht i, dist_self]
    positivity
  · refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (htraj.hasDerivAt_weight t ht i j hij).hasDerivWithinAt) (fun t ht ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    have hmd : matrixDist (w t) w₀ ≤ (N : ℝ) ^ 2 := by
      calc matrixDist (w t) w₀
          = ∑ a : Fin N, ∑ b : Fin N, |w t a b - w₀ a b| := rfl
        _ ≤ ∑ _a : Fin N, ∑ _b : Fin N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
            have h1 := htraj.weight_mem_box t ht a b
            have h2 := hstd.w₀_mem_box a b
            rw [abs_le]
            constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        _ = (N : ℝ) ^ 2 := by simp [sq]
    have hfp : |fPlus (w t) i j| ≤ |fPlus w₀ i j| + LPlus * (N : ℝ) ^ 2 := by
      have h1 := hLP (w t) (htraj.weight_mem_box t ht) w₀ hstd.w₀_mem_box i j
      have h2 := abs_sub_abs_le_abs_sub (fPlus (w t) i j) (fPlus w₀ i j)
      nlinarith
    have hfm : |fMinus (w t) i j| ≤ |fMinus w₀ i j| + LMinus * (N : ℝ) ^ 2 := by
      have h1 := hLM (w t) (htraj.weight_mem_box t ht) w₀ hstd.w₀_mem_box i j
      have h2 := abs_sub_abs_le_abs_sub (fMinus (w t) i j) (fMinus w₀ i j)
      nlinarith
    have h0 : |fPlus w₀ i j| + |fMinus w₀ i j| ≤
        ∑ a : Fin N, ∑ b : Fin N, (|fPlus w₀ a b| + |fMinus w₀ a b|) := by
      have h1 : |fPlus w₀ i j| + |fMinus w₀ i j| ≤
          ∑ b : Fin N, (|fPlus w₀ i b| + |fMinus w₀ i b|) :=
        Finset.single_le_sum (f := fun b ↦ |fPlus w₀ i b| + |fMinus w₀ i b|)
          (fun b _ ↦ by positivity) (Finset.mem_univ j)
      have h2 : ∑ b : Fin N, (|fPlus w₀ i b| + |fMinus w₀ i b|) ≤
          ∑ a : Fin N, ∑ b : Fin N, (|fPlus w₀ a b| + |fMinus w₀ a b|) :=
        Finset.single_le_sum (f := fun a ↦ ∑ b : Fin N, (|fPlus w₀ a b| + |fMinus w₀ a b|))
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by positivity) (Finset.mem_univ i)
      exact h1.trans h2
    have hφ := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht i j)
    have habs : |φ (x t j - x t i) * fPlus (w t) i j -
        (1 - φ (x t j - x t i)) * fMinus (w t) i j| ≤
        |fPlus (w t) i j| + |fMinus (w t) i j| := by
      calc |φ (x t j - x t i) * fPlus (w t) i j - (1 - φ (x t j - x t i)) * fMinus (w t) i j|
          ≤ |φ (x t j - x t i) * fPlus (w t) i j| +
              |(1 - φ (x t j - x t i)) * fMinus (w t) i j| := abs_sub _ _
        _ = |φ (x t j - x t i)| * |fPlus (w t) i j| +
              |1 - φ (x t j - x t i)| * |fMinus (w t) i j| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |fPlus (w t) i j| + 1 * |fMinus (w t) i j| := by
            have h1 : |φ (x t j - x t i)| ≤ 1 := by
              rw [abs_of_nonneg hφ.1]; exact hφ.2
            have h2 : |1 - φ (x t j - x t i)| ≤ 1 := by
              rw [abs_of_nonneg (sub_nonneg.mpr hφ.2)]; linarith [hφ.1]
            exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
        _ = |fPlus (w t) i j| + |fMinus (w t) i j| := by ring
    have hMw : (Mw : ℝ) = Bw := rfl
    change _ ≤ (Mw : ℝ)
    rw [hMw]
    dsimp [Bw]
    linarith

theorem exists_lipschitzOnWith_opinionRhs {N : ℕ} {φ : ℝ → ℝ} {x₀ : Fin N → ℝ}
    {w₀ : Matrix (Fin N) (Fin N) ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hstd : StandardAssumptions N φ x₀ w₀)
    (hwd : WeightDynamicsAssumptions N fPlus fMinus)
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w) :
    ∃ L : ℝ≥0, ∀ i : Fin N, LipschitzOnWith L (opinionRhs φ x w i) (Set.Ici 0) := by
  obtain ⟨Lφ, hLφ⟩ := hstd.phi_lipschitz
  have hx_lip := exists_lipschitzOnWith_opinion hstd htraj
  obtain ⟨Mw, hw_lip⟩ := exists_lipschitzOnWith_weight hstd hwd htraj
  let Kterm : ℝ≥0 := (Mw * 1 + 1 * (Lφ * 4)) * 2 + 1 * 4
  have hterm_lip : ∀ i j : Fin N,
      LipschitzOnWith Kterm (fun t ↦ w t i j * φ (x t j - x t i) * (x t j - x t i))
        (Set.Ici 0) := by
    intro i j
    have hdiff : LipschitzOnWith 4 (fun t ↦ x t j - x t i) (Set.Ici 0) := by
      have h4 : (2 : ℝ≥0) + 2 = 4 := by norm_num
      simpa [h4] using (hx_lip j).sub (hx_lip i)
    have hφcomp : LipschitzOnWith (Lφ * 4) (fun t ↦ φ (x t j - x t i)) (Set.Ici 0) :=
      hLφ.comp hdiff fun t ht ↦ htraj.opinion_diff_mem_Icc ht i j
    have hprod1 := lipschitzOnWith_mul_of_le (Cf := (1 : ℝ≥0)) (Cg := (1 : ℝ≥0))
      (hw_lip i j) hφcomp
      (fun t ht ↦ by
        rw [abs_of_nonneg (htraj.weight_mem_box t ht i j).1]
        exact mod_cast (htraj.weight_mem_box t ht i j).2)
      (fun t ht ↦ by
        have hφ := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht i j)
        rw [abs_of_nonneg hφ.1]; exact mod_cast hφ.2)
    exact lipschitzOnWith_mul_of_le (Cf := (1 : ℝ≥0)) (Cg := (2 : ℝ≥0)) hprod1 hdiff
      (fun t ht ↦ by
        have hw := htraj.weight_mem_box t ht i j
        have hφ := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht i j)
        rw [abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hφ.1]
        have h1 : w t i j * φ (x t j - x t i) ≤ 1 * 1 :=
          mul_le_mul hw.2 hφ.2 hφ.1 zero_le_one
        change w t i j * φ (x t j - x t i) ≤ 1
        linarith)
      (fun t ht ↦ by
        have hd := htraj.opinion_diff_mem_Icc ht i j
        change |x t j - x t i| ≤ 2
        rw [abs_le]; exact ⟨hd.1, hd.2⟩)
  let Kinv : ℝ≥0 := ⟨(N : ℝ) * Mw, by positivity⟩
  have hinv_lip : ∀ i : Fin N, LipschitzOnWith Kinv (fun t ↦ 1 / degree (w t) i) (Set.Ici 0) := by
    intro i
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    have hds : 1 ≤ degree (w s) i :=
      degree_ge_one (htraj.weight_mem_box s hs) (htraj.diag_eq_one s hs) i
    have hdt : 1 ≤ degree (w t) i :=
      degree_ge_one (htraj.weight_mem_box t ht) (htraj.diag_eq_one t ht) i
    have hdiff_deg : |degree (w t) i - degree (w s) i| ≤ (N : ℝ) * Mw * dist s t := by
      simp only [degree_eq_sum, ← Finset.sum_sub_distrib]
      calc |∑ j : Fin N, (w t i j - w s i j)|
          ≤ ∑ j : Fin N, |w t i j - w s i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (Mw : ℝ) * dist s t := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [dist_comm]
            simpa [Real.dist_eq] using lipschitzOnWith_iff_dist_le_mul.mp (hw_lip i j) t ht s hs
        _ = (N : ℝ) * Mw * dist s t := by simp [mul_assoc]
    rw [Real.dist_eq]
    have hrew : 1 / degree (w s) i - 1 / degree (w t) i =
        (degree (w t) i - degree (w s) i) / (degree (w s) i * degree (w t) i) := by
      field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one hds),
        ne_of_gt (lt_of_lt_of_le zero_lt_one hdt)]
    rw [hrew, abs_div, abs_of_pos (by positivity : 0 < degree (w s) i * degree (w t) i)]
    calc |degree (w t) i - degree (w s) i| / (degree (w s) i * degree (w t) i)
        ≤ |degree (w t) i - degree (w s) i| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by nlinarith)
      _ = |degree (w t) i - degree (w s) i| := div_one _
      _ ≤ (Kinv : ℝ) * dist s t := hdiff_deg
  refine ⟨Kinv * (2 * (N : ℝ≥0)) + 1 * ((N : ℝ≥0) * Kterm), fun i ↦ ?_⟩
  have hsum_lip : LipschitzOnWith ((N : ℝ≥0) * Kterm)
      (fun t ↦ ∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i)) (Set.Ici 0) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin N, (w s i j * φ (x s j - x s i) * (x s j - x s i) -
          w t i j * φ (x t j - x t i) * (x t j - x t i))|
        ≤ ∑ j : Fin N, |w s i j * φ (x s j - x s i) * (x s j - x s i) -
            w t i j * φ (x t j - x t i) * (x t j - x t i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, (Kterm : ℝ) * dist s t := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simpa [Real.dist_eq] using lipschitzOnWith_iff_dist_le_mul.mp (hterm_lip i j) s hs t ht
      _ = (((N : ℝ≥0) * Kterm : ℝ≥0) : ℝ) * dist s t := by simp [mul_assoc]
  have heq_rhs : opinionRhs φ x w i =
      fun t ↦ (1 / degree (w t) i) *
        ∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i) :=
    funext fun t ↦ opinionRhs_def φ x w i t
  rw [heq_rhs]
  exact lipschitzOnWith_mul_of_le (Cf := (1 : ℝ≥0)) (Cg := 2 * (N : ℝ≥0))
    (hinv_lip i) hsum_lip
    (fun t ht ↦ by
      have hdt := degree_ge_one (htraj.weight_mem_box t ht) (htraj.diag_eq_one t ht) i
      rw [abs_of_pos (by positivity : 0 < 1 / degree (w t) i)]
      exact mod_cast div_le_one_of_le₀ hdt (by positivity))
    (fun t ht ↦ by
      calc |∑ j : Fin N, w t i j * φ (x t j - x t i) * (x t j - x t i)|
          ≤ ∑ j : Fin N, |w t i j * φ (x t j - x t i) * (x t j - x t i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (2 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hw := htraj.weight_mem_box t ht i j
            have hφ := hstd.phi_range _ (htraj.opinion_diff_mem_Icc ht i j)
            have hd := htraj.opinion_diff_mem_Icc ht i j
            rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hφ.1]
            have hdiff : |x t j - x t i| ≤ 2 := abs_le.mpr ⟨hd.1, hd.2⟩
            have h1 : w t i j * φ (x t j - x t i) ≤ 1 * 1 :=
              mul_le_mul hw.2 hφ.2 hφ.1 zero_le_one
            have h2 : (w t i j * φ (x t j - x t i)) * |x t j - x t i| ≤ 1 * 2 :=
              mul_le_mul (by linarith) hdiff (abs_nonneg _) zero_le_one
            linarith
        _ = ((2 * (N : ℝ≥0) : ℝ≥0) : ℝ) := by simp [mul_comm])

theorem continuousOn_sum_Ici {α : Type*} (s : Finset α)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, ContinuousOn (f a) (Set.Ici 0)) :
    ContinuousOn (fun t ↦ ∑ a ∈ s, f a t) (Set.Ici 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have heq : (fun t ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

theorem tendsto_sum_atTop {α : Type*} (s : Finset α)
    (f : α → ℝ → ℝ) (L : α → ℝ) (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (L a))) :
    Tendsto (fun t ↦ ∑ a ∈ s, f a t) atTop (𝓝 (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun t ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t := by
      ext t; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

theorem integrableOn_sum_Ici {α : Type*} (s : Finset α)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, IntegrableOn (f a) (Set.Ici 0) volume) :
    IntegrableOn (fun t ↦ ∑ a ∈ s, f a t) (Set.Ici 0) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun t ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

end

end Papers.arxiv_2602_03738
