module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.OptimalControl
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bilecki Contraction Theory and Existence-Uniqueness for Linear AB Volterra Systems

Develops the weighted Bilecki supremum metric on $C([0, t_f], \mathbb{R}^8)$, Banach fixed-point
contraction on closed Bilecki balls, weighted Atangana–Baleanu integral estimates, continuous
existence and uniqueness for general time-varying linear AB Volterra equations, and existence and
uniqueness of the repaired backward right-sided AB Volterra co-state trajectory under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.13208».bileckiDist`,
  `Papers.«arxiv-2602.13208».evalIcc`,
  `Papers.«arxiv-2602.13208».mkContIcc`:
  weighted Bilecki distance on $C([0, t_f], \mathbb{R}^8)$ and compact-interval projection helpers.
- `Papers.«arxiv-2602.13208».existsUnique_fixedPoint_bileckiBall`,
  `Papers.«arxiv-2602.13208».abIntegral_bilecki_bound`,
  `Papers.«arxiv-2602.13208».choose_bilecki_params`:
  Banach fixed-point theorem on Bilecki balls and weighted fractional integral kernel bounds.
- `Papers.«arxiv-2602.13208».existsUnique_linear_abVolterra`,
  `Papers.«arxiv-2602.13208».continuousOn_fderiv_controlledDrift`,
  `Papers.«arxiv-2602.13208».continuousOn_controlledDrift_comp_Icc`,
  `Papers.«arxiv-2602.13208».exists_tube_pos_radius`,
  `Papers.«arxiv-2602.13208».existsUnique_abIntegralRight_costate`:
  solvability and uniqueness for linear forward AB Volterra systems and backward co-state Volterra
  equations along controlled monkeypox trajectories.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`, Section 6
  (`\label{sec:6}`, `\label{Theorem8}`, lines 1525–1702):
  adjoint Volterra co-state existence-uniqueness and linearized forward sensitivity solvability
  (see `OptimalControl.lean` for Section 6 display-formula discrepancies).
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology

/-- Weighted Bilecki supremum pseudodistance $\sup_{t \in [0, t_f]} e^{-K t} \|f(t) - g(t)\|$
on $C([0, t_f], \mathbb{R}^8)$. -/
noncomputable def bileckiDist (tf K : ℝ)
    (f g : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8))) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) tf, Real.exp (-K * (t : ℝ)) * ‖f t - g t‖

/-- Unapplied definitional equality for `bileckiDist`. -/
theorem bileckiDist_def (tf K : ℝ) :
    bileckiDist tf K = fun f g : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) ↦
      ⨆ t : Set.Icc (0 : ℝ) tf, Real.exp (-K * (t : ℝ)) * ‖f t - g t‖ := by rfl

/-- Pointwise evaluation bound by `bileckiDist`. -/
theorem term_le_bileckiDist {tf K : ℝ} (hK : 0 ≤ K)
    (f g : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8))) (t : Set.Icc (0 : ℝ) tf) :
    Real.exp (-K * (t : ℝ)) * ‖f t - g t‖ ≤ bileckiDist tf K f g := by
  have hbd : BddAbove (Set.range fun s : Set.Icc (0 : ℝ) tf ↦
      Real.exp (-K * (s : ℝ)) * ‖f s - g s‖) := by
    refine ⟨dist f g, ?_⟩; rintro _ ⟨s, rfl⟩
    have hexp : Real.exp (-K * (s : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [s.2.1])
    calc Real.exp (-K * (s : ℝ)) * ‖f s - g s‖ ≤ 1 * ‖f s - g s‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ ≤ dist f g := by rw [one_mul, ← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist s
  exact le_ciSup hbd t

/-- Characterization of upper bounds on `bileckiDist`. -/
theorem bileckiDist_le_iff {tf K M : ℝ} (htf : 0 ≤ tf) (hK : 0 ≤ K)
    {f g : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8))} :
    bileckiDist tf K f g ≤ M ↔
      ∀ t : Set.Icc (0 : ℝ) tf, Real.exp (-K * (t : ℝ)) * ‖f t - g t‖ ≤ M :=
  have : Nonempty (Set.Icc (0 : ℝ) tf) := ⟨⟨0, left_mem_Icc.mpr htf⟩⟩
  ⟨fun h t ↦ (term_le_bileckiDist hK f g t).trans h, ciSup_le⟩

/-- Nonnegativity of `bileckiDist`. -/
theorem bileckiDist_nonneg {tf K : ℝ} (htf : 0 ≤ tf) (hK : 0 ≤ K)
    (f g : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8))) : 0 ≤ bileckiDist tf K f g :=
  le_trans (by positivity) (term_le_bileckiDist hK f g ⟨0, left_mem_Icc.mpr htf⟩)

/-- Uniform-distance comparison $e^{-K t_f} d_\infty(f, g) \le d_{\mathrm{Bil}, K}(f, g)$. -/
theorem exp_mul_dist_le_bileckiDist {tf K : ℝ} (htf : 0 ≤ tf) (hK : 0 ≤ K)
    (f g : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8))) :
    Real.exp (-K * tf) * dist f g ≤ bileckiDist tf K f g := by
  have hbd : dist f g ≤ Real.exp (K * tf) * bileckiDist tf K f g := by
    rw [ContinuousMap.dist_le (mul_nonneg (Real.exp_nonneg _) (bileckiDist_nonneg htf hK f g))]
    intro t; rw [dist_eq_norm]
    have ht := term_le_bileckiDist hK f g t
    have hexp : Real.exp (K * (t : ℝ)) ≤ Real.exp (K * tf) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hK)
    calc ‖f t - g t‖ = Real.exp (K * (t : ℝ)) * (Real.exp (-K * (t : ℝ)) * ‖f t - g t‖) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (K * tf) * bileckiDist tf K f g :=
          mul_le_mul hexp ht (by positivity) (Real.exp_nonneg _)
  calc Real.exp (-K * tf) * dist f g
      ≤ Real.exp (-K * tf) * (Real.exp (K * tf) * bileckiDist tf K f g) :=
        mul_le_mul_of_nonneg_left hbd (Real.exp_nonneg _)
    _ = bileckiDist tf K f g := by rw [← mul_assoc, ← Real.exp_add]; simp

/-- Self-distance vanishes for `bileckiDist`. -/
@[simp] theorem bileckiDist_self {tf K : ℝ} (htf : 0 ≤ tf) (hK : 0 ≤ K)
    (f : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8))) : bileckiDist tf K f f = 0 :=
  le_antisymm ((bileckiDist_le_iff htf hK).mpr fun t ↦ by simp) (bileckiDist_nonneg htf hK f f)

/-- Triangle inequality for `bileckiDist`. -/
theorem bileckiDist_triangle {tf K : ℝ} (htf : 0 ≤ tf) (hK : 0 ≤ K)
    (f g h : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8))) :
    bileckiDist tf K f h ≤ bileckiDist tf K f g + bileckiDist tf K g h := by
  rw [bileckiDist_le_iff htf hK]; intro t
  have := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (f t) (g t) (h t))
    (Real.exp_nonneg (-K * (t : ℝ)))
  rw [mul_add] at this
  exact this.trans (add_le_add (term_le_bileckiDist hK f g t) (term_le_bileckiDist hK g h t))

/-- Banach contraction fixed-point theorem on a closed Bilecki ball of radius `r` around `f₀`. -/
theorem existsUnique_fixedPoint_bileckiBall {tf K q r : ℝ}
    (htf : 0 ≤ tf) (hK : 0 ≤ K) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 ≤ r)
    (f₀ : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)))
    (T : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) →
      C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)))
    (hcenter : bileckiDist tf K (T f₀) f₀ ≤ (1 - q) * r)
    (hcontract : ∀ f g, bileckiDist tf K f f₀ ≤ r → bileckiDist tf K g f₀ ≤ r →
      bileckiDist tf K (T f) (T g) ≤ q * bileckiDist tf K f g) :
    ∃ fStar : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)),
      bileckiDist tf K fStar f₀ ≤ r ∧ T fStar = fStar ∧
      (1 - q) * bileckiDist tf K fStar f₀ ≤ bileckiDist tf K (T f₀) f₀ ∧
      ∀ g, bileckiDist tf K g f₀ ≤ r → T g = g → g = fStar := by
  have hmaps : ∀ f, bileckiDist tf K f f₀ ≤ r → bileckiDist tf K (T f) f₀ ≤ r := fun f hf ↦ by
    nlinarith [bileckiDist_triangle htf hK (T f) (T f₀) f₀,
      hcontract f f₀ hf (by rw [bileckiDist_self htf hK]; exact hr)]
  let seq : ℕ → C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) := fun n ↦ T^[n] f₀
  have hnext : ∀ n, seq (n + 1) = T (seq n) := fun n ↦ Function.iterate_succ_apply' T n f₀
  have hseq_mem : ∀ n, bileckiDist tf K (seq n) f₀ ≤ r := fun n ↦ by
    induction n with
    | zero => simp [seq, bileckiDist_self htf hK, hr]
    | succ n ih => rw [hnext n]; exact hmaps (seq n) ih
  have hseq_step : ∀ n, bileckiDist tf K (seq n) (seq (n + 1)) ≤
      bileckiDist tf K f₀ (T f₀) * q ^ n := fun n ↦ by
    induction n with
    | zero => rw [hnext 0]; simp [seq]
    | succ n ih =>
      calc bileckiDist tf K (seq (n + 1)) (seq (n + 2))
          = bileckiDist tf K (T (seq n)) (T (seq (n + 1))) := by rw [hnext (n + 1), hnext n]
        _ ≤ q * bileckiDist tf K (seq n) (seq (n + 1)) :=
            hcontract (seq n) (seq (n + 1)) (hseq_mem n) (hseq_mem (n + 1))
        _ ≤ q * (bileckiDist tf K f₀ (T f₀) * q ^ n) := mul_le_mul_of_nonneg_left ih hq0
        _ = bileckiDist tf K f₀ (T f₀) * q ^ (n + 1) := by ring
  have hc_pos : 0 < Real.exp (-K * tf) := Real.exp_pos _
  obtain ⟨fStar, hfStar_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric q (bileckiDist tf K f₀ (T f₀) / Real.exp (-K * tf)) hq1 fun n ↦ by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos, mul_comm]
      exact (exp_mul_dist_le_bileckiDist htf hK (seq n) (seq (n + 1))).trans (hseq_step n))
  have hfStar_mem : bileckiDist tf K fStar f₀ ≤ r := by
    rw [bileckiDist_le_iff htf hK]; intro t; by_contra! hgt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfStar_lim
      ((Real.exp (-K * (t : ℝ)) * ‖fStar t - f₀ t‖ - r) / 2) (by linarith)
    have hdN : ‖fStar t - seq N t‖ < (Real.exp (-K * (t : ℝ)) * ‖fStar t - f₀ t‖ - r) / 2 := by
      rw [← dist_eq_norm, dist_comm]
      exact (ContinuousMap.dist_apply_le_dist t).trans_lt (hN N le_rfl)
    have hexp1 : Real.exp (-K * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
    have hbN := (term_le_bileckiDist hK (seq N) f₀ t).trans (hseq_mem N)
    have htri := mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub (fStar t) (seq N t) (f₀ t))
      (Real.exp_nonneg (-K * (t : ℝ)))
    nlinarith [norm_nonneg (fStar t - seq N t)]
  have hT_lim : Tendsto (fun n ↦ T (seq n)) atTop (𝓝 (T fStar)) := by
    rw [Metric.tendsto_atTop] at hfStar_lim ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hfStar_lim (ε * Real.exp (-K * tf) / (q + 1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h3 : bileckiDist tf K (seq n) fStar ≤ dist (seq n) fStar :=
      (bileckiDist_le_iff htf hK).mpr fun t ↦ by
        have hx : Real.exp (-K * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
        have hd : ‖seq n t - fStar t‖ ≤ dist (seq n) fStar := by
          rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist t
        nlinarith [norm_nonneg (seq n t - fStar t)]
    have hq_pos : 0 < q + 1 := by linarith
    have hbd : Real.exp (-K * tf) * dist (T (seq n)) (T fStar) < Real.exp (-K * tf) * ε := by
      calc Real.exp (-K * tf) * dist (T (seq n)) (T fStar)
          ≤ q * dist (seq n) fStar := (exp_mul_dist_le_bileckiDist htf hK _ _).trans
              ((hcontract (seq n) fStar (hseq_mem n) hfStar_mem).trans
                (mul_le_mul_of_nonneg_left h3 hq0))
        _ ≤ (q + 1) * dist (seq n) fStar := by nlinarith [(dist_nonneg : 0 ≤ dist (seq n) fStar)]
        _ < (q + 1) * (ε * Real.exp (-K * tf) / (q + 1)) :=
            mul_lt_mul_of_pos_left (hN n hn) hq_pos
        _ = Real.exp (-K * tf) * ε := by field_simp [hq_pos.ne']
    exact lt_of_mul_lt_mul_left hbd hc_pos.le
  have hfix : T fStar = fStar := tendsto_nhds_unique hT_lim
    (by simpa only [← hnext] using (tendsto_add_atTop_iff_nat 1).mpr hfStar_lim)
  refine ⟨fStar, hfStar_mem, hfix, ?_, fun g hg hTg ↦ ?_⟩
  · have htri := bileckiDist_triangle htf hK (T fStar) (T f₀) f₀
    have hcon := hcontract fStar f₀ hfStar_mem (by rw [bileckiDist_self htf hK]; exact hr)
    rw [hfix] at htri hcon; linarith
  · have hdg : bileckiDist tf K g fStar ≤ q * bileckiDist tf K g fStar :=
      (by rw [hTg, hfix] : bileckiDist tf K g fStar = bileckiDist tf K (T g) (T fStar)).symm ▸
        hcontract g fStar hg hfStar_mem
    have hd0 : bileckiDist tf K g fStar ≤ 0 := by nlinarith
    exact dist_le_zero.mp (by
      nlinarith [exp_mul_dist_le_bileckiDist htf hK g fStar, hc_pos,
        (dist_nonneg : 0 ≤ dist g fStar)])

private lemma norm_rlIntegral_bilecki_le {α tf δ K M : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 8)} (hα0 : 0 < α) (htf : 0 ≤ tf) (hδ : 0 < δ)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hf : ContinuousOn f (Set.Icc 0 tf))
    (hbound : ∀ s ∈ Set.Icc 0 tf, ‖f s‖ ≤ M * Real.exp (K * s)) :
    ∀ t ∈ Set.Icc 0 tf,
      Real.exp (-K * t) * ‖MeasureTheory.riemannLiouvilleIntegral α 0 f t‖ ≤
        M * (δ ^ α + Real.exp (-K * δ) * tf ^ α) / Real.Gamma (α + 1) := by
  intro t ht
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  by_cases htδ : t ≤ δ
  · have h1 := MeasureTheory.norm_riemannLiouvilleIntegral_le hα0 ht.1
      (M := M * Real.exp (K * t)) fun s hs ↦ (hbound s ⟨hs.1.le, hs.2.le.trans ht.2⟩).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hK)) hM)
    have hpow : (t - 0) ^ α ≤ δ ^ α + Real.exp (-K * δ) * tf ^ α := by
      have hp1 : (t - 0) ^ α ≤ δ ^ α := by rw [sub_zero]; exact Real.rpow_le_rpow ht.1 htδ hα0.le
      linarith [mul_nonneg (Real.exp_nonneg (-K * δ)) (Real.rpow_nonneg htf α)]
    calc Real.exp (-K * t) * ‖MeasureTheory.riemannLiouvilleIntegral α 0 f t‖
        ≤ Real.exp (-K * t) * ((M * Real.exp (K * t)) * (t - 0) ^ α / Real.Gamma (α + 1)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = M * (t - 0) ^ α / Real.Gamma (α + 1) := by
          rw [mul_div_assoc', ← mul_assoc, mul_comm M, ← mul_assoc, ← Real.exp_add]; simp
      _ ≤ M * (δ ^ α + Real.exp (-K * δ) * tf ^ α) / Real.Gamma (α + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM) hG1.le
  · push Not at htδ
    let f₁ := (Set.Iic (t - δ)).indicator f; let f₂ := (Set.Ioi (t - δ)).indicator f
    have hf_int := (hf.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hf_int
    have hind₁ : (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) • f₁ u) =
        (Set.Iic (t - δ)).indicator (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) • f u) := by
      ext u; by_cases hu : u ≤ t - δ <;> simp [f₁, hu]
    have hind₂ : (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) • f₂ u) =
        (Set.Ioi (t - δ)).indicator (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) • f u) := by
      ext u; by_cases hu : t - δ < u <;> simp [f₂, hu]
    have hrl_f₂ : MeasureTheory.riemannLiouvilleIntegral α 0 f₂ t =
        MeasureTheory.riemannLiouvilleIntegral α (t - δ) f t := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
        hind₂, MeasureTheory.setIntegral_indicator measurableSet_Ioi]
      have hset : Set.Ioo 0 t ∩ Set.Ioi (t - δ) = Set.Ioo (t - δ) t := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1⟩⟩
      rw [hset]
    have hb₁ : ‖MeasureTheory.riemannLiouvilleIntegral α 0 f₁ t‖ ≤
        (M * Real.exp (K * (t - δ))) * (t - 0) ^ α / Real.Gamma (α + 1) := by
      refine MeasureTheory.norm_riemannLiouvilleIntegral_le hα0 ht.1 fun s hs ↦ ?_
      by_cases hsδ : s ≤ t - δ
      · rw [show f₁ s = f s from Set.indicator_of_mem hsδ f]
        exact (hbound s ⟨hs.1.le, hs.2.le.trans ht.2⟩).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsδ hK)) hM)
      · rw [show f₁ s = 0 from Set.indicator_of_notMem hsδ f, norm_zero]; positivity
    have hb₂ : ‖MeasureTheory.riemannLiouvilleIntegral α (t - δ) f t‖ ≤
        (M * Real.exp (K * t)) * (t - (t - δ)) ^ α / Real.Gamma (α + 1) :=
      MeasureTheory.norm_riemannLiouvilleIntegral_le hα0 (by linarith) fun s hs ↦
        (hbound s ⟨by linarith [hs.1], hs.2.le.trans ht.2⟩).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hK)) hM)
    have hf_sum : f = f₁ + f₂ := by
      ext u; by_cases hu : u ≤ t - δ
      · simp [f₁, f₂, hu, not_lt.mpr hu]
      · simp [f₁, f₂, hu, lt_of_not_ge hu]
    have hsplit : MeasureTheory.riemannLiouvilleIntegral α 0 f t =
        MeasureTheory.riemannLiouvilleIntegral α 0 f₁ t +
          MeasureTheory.riemannLiouvilleIntegral α (t - δ) f t := by
      conv_lhs => rw [hf_sum]
      rw [MeasureTheory.riemannLiouvilleIntegral_add
        ((MeasureTheory.riemannLiouvilleIntegrable_iff ..).mpr
          (hind₁ ▸ hf_int.indicator measurableSet_Iic))
        ((MeasureTheory.riemannLiouvilleIntegrable_iff ..).mpr
          (hind₂ ▸ hf_int.indicator measurableSet_Ioi)), hrl_f₂]
    have hpow_tf : (t - 0) ^ α ≤ tf ^ α := by
      rw [sub_zero]; exact Real.rpow_le_rpow ht.1 ht.2 hα0.le
    rw [hsplit]
    calc Real.exp (-K * t) * ‖MeasureTheory.riemannLiouvilleIntegral α 0 f₁ t +
            MeasureTheory.riemannLiouvilleIntegral α (t - δ) f t‖
        ≤ Real.exp (-K * t) * ((M * Real.exp (K * (t - δ))) * (t - 0) ^ α / Real.Gamma (α + 1) +
            (M * Real.exp (K * t)) * (t - (t - δ)) ^ α / Real.Gamma (α + 1)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb₁ hb₂))
            (Real.exp_nonneg _)
      _ = M * (δ ^ α + Real.exp (-K * δ) * (t - 0) ^ α) / Real.Gamma (α + 1) := by
          have h1 : Real.exp (-K * t) * Real.exp (K * (t - δ)) = Real.exp (-K * δ) := by
            rw [← Real.exp_add]; congr 1; ring
          have h2 : Real.exp (-K * t) * Real.exp (K * t) = 1 := by
            rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
          rw [show t - (t - δ) = δ by ring, mul_add, mul_div_assoc', mul_div_assoc', ← add_div]
          congr 1; linear_combination M * (t - 0) ^ α * h1 + M * δ ^ α * h2
      _ ≤ M * (δ ^ α + Real.exp (-K * δ) * tf ^ α) / Real.Gamma (α + 1) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM) hG1.le
          linarith [mul_le_mul_of_nonneg_left hpow_tf (Real.exp_nonneg (-K * δ))]

/-- Weighted Bilecki bound for the left-sided Atangana–Baleanu fractional integral. -/
theorem abIntegral_bilecki_bound {α B tf K M : ℝ}
    (hα0 : 0 < α) (hB : 0 < B) (htf : 0 ≤ tf) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (δ : ℝ) (hδ : 0 < δ) {f : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hf : ContinuousOn f (Set.Icc 0 tf))
    (hbound : ∀ s ∈ Set.Icc 0 tf, ‖f s‖ ≤ M * Real.exp (K * s)) :
    ∀ t ∈ Set.Icc 0 tf,
      Real.exp (-K * t) * ‖MeasureTheory.abIntegral α B 0 f t‖ ≤
        M * (|1 - α| / B +
          (α / B) * (δ ^ α + Real.exp (-K * δ) * tf ^ α) / Real.Gamma (α + 1)) := by
  intro t ht; rw [MeasureTheory.abIntegral_def]
  have h1 : Real.exp (-K * t) * ‖((1 - α) / B) • f t‖ ≤ M * (|1 - α| / B) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hB]
    have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound t ht)
      (div_nonneg (abs_nonneg (1 - α)) hB.le)) (Real.exp_nonneg (-K * t))
    have hex : Real.exp (-K * t) * (|1 - α| / B * (M * Real.exp (K * t))) = M * (|1 - α| / B) := by
      calc _ = M * (|1 - α| / B) * (Real.exp (-K * t) * Real.exp (K * t)) := by ring
        _ = M * (|1 - α| / B) := by rw [← Real.exp_add]; simp
    exact hle.trans_eq hex
  have h2 := mul_le_mul_of_nonneg_left (norm_rlIntegral_bilecki_le hα0 htf hδ hK hM hf hbound t ht)
    (div_nonneg hα0.le hB.le)
  have h2' : Real.exp (-K * t) * ‖(α / B) • MeasureTheory.riemannLiouvilleIntegral α 0 f t‖ ≤
      M * ((α / B) * (δ ^ α + Real.exp (-K * δ) * tf ^ α) / Real.Gamma (α + 1)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hα0 hB)]
    linear_combination h2
  have htri := mul_le_mul_of_nonneg_left (norm_add_le (((1 - α) / B) • f t)
    ((α / B) • MeasureTheory.riemannLiouvilleIntegral α 0 f t)) (Real.exp_nonneg (-K * t))
  linarith

/-- Chooses Bilecki weight `K > 0` and cutoff `δ > 0` making the weighted operator contract whenever
`((1 - α) / B) * L₀ < 1`. -/
theorem choose_bilecki_params {α B tf L₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (htf : 0 ≤ tf)
    (hL0 : 0 ≤ L₀) (hq : ((1 - α) / B) * L₀ < 1) :
    ∃ K > 0, ∃ δ > 0, ∃ q < 1, 0 ≤ q ∧
      L₀ * ((1 - α) / B +
        (α / B) * (δ ^ α + Real.exp (-K * δ) * tf ^ α) / Real.Gamma (α + 1)) ≤ q := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let q₀ := ((1 - α) / B) * L₀; let q := (1 + q₀) / 2
  have hq0_lt : q₀ < q := by dsimp [q, q₀] at hq ⊢; linarith
  have hq_lt1 : q < 1 := by dsimp [q, q₀] at hq ⊢; linarith
  have hq_nn : 0 ≤ q := by dsimp [q, q₀]; positivity
  by_cases hL : L₀ = 0
  · refine ⟨1, one_pos, 1, one_pos, q, hq_lt1, hq_nn, ?_⟩; rw [hL, zero_mul]; exact hq_nn
  · have hL_pos : 0 < L₀ := lt_of_le_of_ne hL0 (Ne.symm hL)
    let η := (q - q₀) * B * Real.Gamma (α + 1) / (α * L₀)
    have hη_pos : 0 < η := by have : 0 < q - q₀ := sub_pos.mpr hq0_lt; positivity
    let δ := (η / 2) ^ α⁻¹
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by linarith) _
    have hδα : δ ^ α = η / 2 := Real.rpow_inv_rpow (by linarith) hα0.ne'
    let M := tf ^ α + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (Real.rpow_nonneg htf _) one_pos
    let K := max 1 ((Real.log (2 * M / η) + 1) / δ)
    have hexp_lt : Real.exp (-K * δ) < η / (2 * M) := by
      rw [neg_mul, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity), inv_div,
        ← Real.exp_log (show 0 < 2 * M / η by positivity), Real.exp_lt_exp]
      calc Real.log (2 * M / η) < Real.log (2 * M / η) + 1 := lt_add_one _
        _ = ((Real.log (2 * M / η) + 1) / δ) * δ := (div_mul_cancel₀ _ hδ_pos.ne').symm
        _ ≤ K * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ_pos.le
    have hterm2 : Real.exp (-K * δ) * tf ^ α ≤ η / 2 := by
      calc Real.exp (-K * δ) * tf ^ α ≤ Real.exp (-K * δ) * M :=
            mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (Real.exp_nonneg _)
        _ ≤ (η / (2 * M)) * M := mul_le_mul_of_nonneg_right hexp_lt.le hM_pos.le
        _ = η / 2 := by field_simp [hM_pos.ne']
    refine ⟨K, lt_of_lt_of_le one_pos (le_max_left _ _), δ, hδ_pos, q, hq_lt1, hq_nn, ?_⟩
    have hcoef : 0 ≤ L₀ * (α / B) / Real.Gamma (α + 1) := by positivity
    calc L₀ * ((1 - α) / B + (α / B) * (δ ^ α + Real.exp (-K * δ) * tf ^ α) / Real.Gamma (α + 1))
        = q₀ + (L₀ * (α / B) / Real.Gamma (α + 1)) * (δ ^ α + Real.exp (-K * δ) * tf ^ α) := by
          dsimp [q₀]; ring
      _ ≤ q₀ + (L₀ * (α / B) / Real.Gamma (α + 1)) * η :=
          add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) hcoef) q₀
      _ = q := by dsimp [η, q₀]; field_simp [hB.ne', hG.ne', hα0.ne', hL_pos.ne']; ring

/-- Canonical continuous extension of a map on `[0, tf]` to `ℝ → EuclideanSpace ℝ (Fin 8)`. -/
noncomputable def evalIcc (tf : ℝ) (htf : 0 ≤ tf)
    (f : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8))) (t : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  f (Set.projIcc 0 tf htf t)

/-- Unapplied definitional equality for `evalIcc`. -/
theorem evalIcc_def (tf : ℝ) (htf : 0 ≤ tf) :
    evalIcc tf htf = fun f t ↦ f (Set.projIcc 0 tf htf t) := by rfl

/-- Continuity of `evalIcc tf htf f` on `[0, tf]`. -/
theorem continuousOn_evalIcc {tf : ℝ} (htf : 0 ≤ tf)
    (f : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8))) :
    ContinuousOn (evalIcc tf htf f) (Set.Icc 0 tf) :=
  (f.continuous.comp (continuous_projIcc (a := 0) (b := tf) (h := htf))).continuousOn

/-- Pointwise evaluation of `evalIcc` on `[0, tf]`. -/
@[simp] theorem evalIcc_apply_mem {tf : ℝ} (htf : 0 ≤ tf)
    (f : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8))) {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    evalIcc tf htf f t = f ⟨t, ht⟩ := by simp [evalIcc, Set.projIcc_of_mem htf ht]

/-- Restriction of a continuous map on `[0, tf]` to `C(Set.Icc 0 tf, EuclideanSpace ℝ (Fin 8))`. -/
noncomputable def mkContIcc {tf : ℝ} (g : ℝ → EuclideanSpace ℝ (Fin 8))
    (hg : ContinuousOn g (Set.Icc 0 tf)) : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) :=
  ⟨(Set.Icc (0 : ℝ) tf).domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩

/-- Evaluation of `mkContIcc` at a subtype point in `[0, tf]`. -/
@[simp] theorem mkContIcc_apply {tf : ℝ} (g : ℝ → EuclideanSpace ℝ (Fin 8))
    (hg : ContinuousOn g (Set.Icc 0 tf)) (t : Set.Icc (0 : ℝ) tf) :
    mkContIcc g hg t = g t.1 := by rfl

/-- Existence and uniqueness of continuous solutions to general time-varying linear forward AB
Volterra integral equations $y(t) = b(t) + (\prescript{\mathrm{AB}}{}I_{0^+}^\alpha A(\cdot)y)(t)$
on $[0, t_f]$. -/
theorem existsUnique_linear_abVolterra {α B tf : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (htf : 0 ≤ tf)
    {A : ℝ → EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 8)}
    {b : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hA_cont : ContinuousOn A (Set.Icc 0 tf)) (hb_cont : ContinuousOn b (Set.Icc 0 tf))
    (hsmall : ∀ t ∈ Set.Icc 0 tf, ((1 - α) / B) * ‖A t‖ < 1) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 8),
      ContinuousOn y (Set.Icc 0 tf) ∧
      (∀ t ∈ Set.Icc 0 tf, y t = b t + MeasureTheory.abIntegral α B 0 (fun s ↦ A s (y s)) t) ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 8), ContinuousOn z (Set.Icc 0 tf) →
        (∀ t ∈ Set.Icc 0 tf, z t = b t + MeasureTheory.abIntegral α B 0 (fun s ↦ A s (z s)) t) →
        Set.EqOn z y (Set.Icc 0 tf) := by
  obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr htf⟩
    (continuous_norm.comp_continuousOn hA_cont)
  let L₀ : ℝ := ‖A t₀‖
  obtain ⟨K, hK_pos, δ, hδ_pos, q, hq_lt1, hq_nn, hq_bound⟩ :=
    choose_bilecki_params hα0 hα1 hB htf (norm_nonneg _) (hsmall t₀ ht₀)
  let op : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) →
      C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) := fun f ↦
    mkContIcc (fun t ↦ b t + MeasureTheory.abIntegral α B 0 (fun s ↦ A s (evalIcc tf htf f s)) t)
      (hb_cont.add (MeasureTheory.ContinuousOn.abIntegral hα0 htf
        (hA_cont.clm_apply (continuousOn_evalIcc htf f))))
  have hcontract :
      ∀ f g, bileckiDist tf K (op f) (op g) ≤ q * bileckiDist tf K f g := fun f g ↦ by
    rw [bileckiDist_le_iff htf hK_pos.le]; intro t
    have hAf := hA_cont.clm_apply (continuousOn_evalIcc htf f)
    have hAg := hA_cont.clm_apply (continuousOn_evalIcc htf g)
    have hsub_eq : op f t - op g t = MeasureTheory.abIntegral α B 0
        (fun s ↦ A s (evalIcc tf htf f s) - A s (evalIcc tf htf g s)) t.1 := by
      change (b t.1 + MeasureTheory.abIntegral α B 0 (fun s ↦ A s (evalIcc tf htf f s)) t.1) -
        (b t.1 + MeasureTheory.abIntegral α B 0 (fun s ↦ A s (evalIcc tf htf g s)) t.1) = _
      rw [add_sub_add_left_eq_sub, ← MeasureTheory.abIntegral_sub
        ((hAf.mono (Icc_subset_Icc_right t.2.2)).riemannLiouvilleIntegrable hα0)
        ((hAg.mono (Icc_subset_Icc_right t.2.2)).riemannLiouvilleIntegrable hα0)]
      exact MeasureTheory.abIntegral_congr rfl fun _ _ ↦ rfl
    have hbound : ∀ s ∈ Set.Icc 0 tf, ‖A s (evalIcc tf htf f s) - A s (evalIcc tf htf g s)‖ ≤
        (L₀ * bileckiDist tf K f g) * Real.exp (K * s) := fun s hs ↦ by
      rw [evalIcc_apply_mem htf f hs, evalIcc_apply_mem htf g hs, ← map_sub]
      have hexp : Real.exp (-K * s) * Real.exp (K * s) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      calc ‖A s (f ⟨s, hs⟩ - g ⟨s, hs⟩)‖ ≤ L₀ * ‖f ⟨s, hs⟩ - g ⟨s, hs⟩‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (isMaxOn_iff.mp ht₀_max s hs) (norm_nonneg _))
        _ = L₀ * (Real.exp (-K * s) * ‖f ⟨s, hs⟩ - g ⟨s, hs⟩‖) * Real.exp (K * s) := by
            linear_combination -L₀ * ‖f ⟨s, hs⟩ - g ⟨s, hs⟩‖ * hexp
        _ ≤ (L₀ * bileckiDist tf K f g) * Real.exp (K * s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (term_le_bileckiDist hK_pos.le f g ⟨s, hs⟩) (norm_nonneg _)) (Real.exp_nonneg _)
    have hbd := abIntegral_bilecki_bound hα0 hB htf hK_pos.le
      (mul_nonneg (norm_nonneg _) (bileckiDist_nonneg htf hK_pos.le f g)) δ hδ_pos
      (hAf.sub hAg) hbound t.1 t.2
    rw [abs_of_pos (sub_pos.mpr hα1)] at hbd; rw [hsub_eq]
    exact hbd.trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right hq_bound (bileckiDist_nonneg htf hK_pos.le f g)))
  let f₀ : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) := 0
  let r := bileckiDist tf K (op f₀) f₀ / (1 - q) + 1
  have hr : 0 ≤ r := by have := bileckiDist_nonneg htf hK_pos.le (op f₀) f₀; positivity
  have hcenter : bileckiDist tf K (op f₀) f₀ ≤ (1 - q) * r := by
    change bileckiDist tf K (op f₀) f₀ ≤ (1 - q) * (bileckiDist tf K (op f₀) f₀ / (1 - q) + 1)
    rw [mul_add, mul_div_cancel₀ _ (sub_pos.mpr hq_lt1).ne']; linarith
  obtain ⟨fStar, _, hfStar_fix, _, _⟩ := existsUnique_fixedPoint_bileckiBall htf hK_pos.le hq_nn
    hq_lt1 hr f₀ op hcenter (fun f g _ _ ↦ hcontract f g)
  refine ⟨evalIcc tf htf fStar, continuousOn_evalIcc htf fStar, fun t ht ↦ ?_,
    fun z hz_cont hz_eq ↦ ?_⟩
  · have hfix_t := congrArg (fun φ : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) ↦ φ ⟨t, ht⟩)
      hfStar_fix
    rw [evalIcc_apply_mem htf fStar ht]; exact hfix_t.symm
  · let g := mkContIcc z hz_cont
    have hg_op : op g = g := by
      ext ⟨t, ht⟩ i
      have hcongr :
          MeasureTheory.abIntegral α B 0 (fun s ↦ A s (evalIcc tf htf g s)) t =
            MeasureTheory.abIntegral α B 0 (fun s ↦ A s (z s)) t :=
        MeasureTheory.abIntegral_congr (by rw [evalIcc_apply_mem htf g ht]; rfl) fun s hs ↦ by
          rw [evalIcc_apply_mem htf g ⟨hs.1.le, hs.2.le.trans ht.2⟩]; rfl
      change (b t + MeasureTheory.abIntegral α B 0 (fun s ↦ A s (evalIcc tf htf g s)) t) i = z t i
      rw [hcongr]; exact congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v i) (hz_eq t ht).symm
    have hdg : bileckiDist tf K g fStar ≤ q * bileckiDist tf K g fStar :=
      (by rw [hg_op, hfStar_fix] :
          bileckiDist tf K g fStar = bileckiDist tf K (op g) (op fStar)) ▸
        hcontract g fStar
    have hgf : g = fStar := dist_le_zero.mp (by
      have hd0 : bileckiDist tf K g fStar ≤ 0 := by nlinarith
      nlinarith [exp_mul_dist_le_bileckiDist htf hK_pos.le g fStar, Real.exp_pos (-K * tf),
        (dist_nonneg : 0 ≤ dist g fStar)])
    intro t ht; rw [evalIcc_apply_mem htf fStar ht]
    exact congrArg (fun φ : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) ↦ φ ⟨t, ht⟩) hgf

/-- Continuity of the state Fréchet derivative of `controlledDrift` along continuous
positive-population trajectories on `[0, tf]`. -/
theorem continuousOn_fderiv_controlledDrift {p : MonkeypoxRates} {α tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} {u : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc 0 tf)) (hu_cont : ContinuousOn u (Set.Icc 0 tf))
    (hNh : ∀ t ∈ Set.Icc 0 tf, totalHuman (x t) ≠ 0)
    (hNr : ∀ t ∈ Set.Icc 0 tf, totalRodent (x t) ≠ 0) :
    ContinuousOn (fun t ↦ fderiv ℝ (controlledDrift p α (u t)) (x t)) (Set.Icc 0 tf) := by
  have h0_cont : ContinuousOn (fun t ↦ fderiv ℝ (controlledDrift p α 0) (x t)) (Set.Icc 0 tf) :=
    fun t ht ↦ (ContDiffAt.fderiv_right_succ (n := (1 : ℕ))
      (contDiffAt_controlledDrift_zero p α (hNh t ht)
        (hNr t ht))).continuousAt.comp_continuousWithinAt (hx_cont t ht)
  exact (h0_cont.add (driftControlBilin.continuous.comp_continuousOn hu_cont)).congr fun t ht ↦
    (differentiableAt_controlledDrift p α (u t) (hNh t ht) (hNr t ht)).2

/-- Continuity of `t ↦ controlledDrift p α (u t) (x t)` along continuous positive-population
trajectories on `[0, tf]`. -/
theorem continuousOn_controlledDrift_comp_Icc {p : MonkeypoxRates} {α tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} {u : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc 0 tf)) (hu_cont : ContinuousOn u (Set.Icc 0 tf))
    (hNh : ∀ t ∈ Set.Icc 0 tf, totalHuman (x t) ≠ 0)
    (hNr : ∀ t ∈ Set.Icc 0 tf, totalRodent (x t) ≠ 0) :
    ContinuousOn (fun t ↦ controlledDrift p α (u t) (x t)) (Set.Icc 0 tf) := by
  have h0 : ContinuousOn (fun t ↦ controlledDrift p α 0 (x t)) (Set.Icc 0 tf) := fun t ht ↦
    (contDiffAt_controlledDrift_zero p α (hNh t ht)
      (hNr t ht)).continuousAt.comp_continuousWithinAt (hx_cont t ht)
  have hb : ContinuousOn (fun t ↦ driftControlBilin (u t) (x t)) (Set.Icc 0 tf) :=
    (driftControlBilin.continuous.comp_continuousOn hu_cont).clm_apply hx_cont
  exact (h0.add hb).congr fun t _ ↦ controlledDrift_eq_zero_add_bilin p α (u t) (x t)

/-- Uniform tubular radius around a continuous trajectory `xStar` on `[0, tf]` staying away from
zero human and rodent total populations. -/
theorem exists_tube_pos_radius {tf : ℝ} (htf : 0 ≤ tf) {xStar : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hx_cont : ContinuousOn xStar (Set.Icc 0 tf))
    (hNh : ∀ t ∈ Set.Icc 0 tf, totalHuman (xStar t) ≠ 0)
    (hNr : ∀ t ∈ Set.Icc 0 tf, totalRodent (xStar t) ≠ 0) :
    ∃ r₀ > 0, ∀ t ∈ Set.Icc 0 tf, ∀ y : EuclideanSpace ℝ (Fin 8), ‖y - xStar t‖ ≤ r₀ →
      totalHuman y ≠ 0 ∧ totalRodent y ≠ 0 := by
  have hne : (Set.Icc (0 : ℝ) tf).Nonempty := ⟨0, left_mem_Icc.mpr htf⟩
  obtain ⟨t1, ht1, ht1_min⟩ := isCompact_Icc.exists_isMinOn hne
    ((continuous_abs.comp totalHumanCLM.continuous).comp_continuousOn hx_cont)
  obtain ⟨t2, ht2, ht2_min⟩ := isCompact_Icc.exists_isMinOn hne
    ((continuous_abs.comp totalRodentCLM.continuous).comp_continuousOn hx_cont)
  let ch := |totalHuman (xStar t1)|
  let cr := |totalRodent (xStar t2)|
  have hch : 0 < ch := abs_pos.mpr (hNh t1 ht1)
  have hcr : 0 < cr := abs_pos.mpr (hNr t2 ht2)
  refine ⟨min (ch / (2 * (‖totalHumanCLM‖ + 1))) (cr / (2 * (‖totalRodentCLM‖ + 1))),
    lt_min (by positivity) (by positivity), fun t ht y hy ↦ ?_⟩
  have h1 := le_trans (totalHumanCLM.le_opNorm (y - xStar t))
    (mul_le_mul_of_nonneg_left (hy.trans (min_le_left _ _)) (norm_nonneg _))
  have h2 := le_trans (totalRodentCLM.le_opNorm (y - xStar t))
    (mul_le_mul_of_nonneg_left (hy.trans (min_le_right _ _)) (norm_nonneg _))
  have hNh_lb : ch ≤ |totalHuman (xStar t)| := by
    simpa only [ch, Function.comp_apply, totalHumanCLM_apply] using isMinOn_iff.mp ht1_min t ht
  have hNr_lb : cr ≤ |totalRodent (xStar t)| := by
    simpa only [cr, Function.comp_apply, totalRodentCLM_apply] using isMinOn_iff.mp ht2_min t ht
  have hsh : |totalHuman y - totalHuman (xStar t)| < ch := by
    rw [← totalHumanCLM_apply, ← totalHumanCLM_apply, ← map_sub]
    calc ‖totalHumanCLM (y - xStar t)‖
        ≤ ‖totalHumanCLM‖ * (ch / (2 * (‖totalHumanCLM‖ + 1))) := h1
      _ < ch := by
          have : ‖totalHumanCLM‖ < 2 * (‖totalHumanCLM‖ + 1) := by
            linarith [norm_nonneg totalHumanCLM]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg totalHumanCLM]
  have hsr : |totalRodent y - totalRodent (xStar t)| < cr := by
    rw [← totalRodentCLM_apply, ← totalRodentCLM_apply, ← map_sub]
    calc ‖totalRodentCLM (y - xStar t)‖
        ≤ ‖totalRodentCLM‖ * (cr / (2 * (‖totalRodentCLM‖ + 1))) := h2
      _ < cr := by
          have : ‖totalRodentCLM‖ < 2 * (‖totalRodentCLM‖ + 1) := by
            linarith [norm_nonneg totalRodentCLM]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg totalRodentCLM]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [h0, zero_sub, abs_neg] at hsh; linarith
  · rw [h0, zero_sub, abs_neg] at hsr; linarith

/-- Existence and uniqueness of the continuous backward right-sided Atangana–Baleanu Volterra
co-state trajectory $\lambda$ solving $\lambda(t) = (\prescript{\mathrm{AB}}{}I_{t_f^-}^\alpha
\mathrm{costateRHS}(x^*, u^*, \lambda))(t)$ on $[0, t_f]$. -/
theorem existsUnique_abIntegralRight_costate {p : MonkeypoxRates} {α B tf : ℝ}
    {xStar : ℝ → EuclideanSpace ℝ (Fin 8)} {uStar : ℝ → Fin 3 → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (htf : 0 ≤ tf)
    (hx_cont : ContinuousOn xStar (Set.Icc 0 tf)) (hu_cont : ContinuousOn uStar (Set.Icc 0 tf))
    (hNh : ∀ t ∈ Set.Icc 0 tf, totalHuman (xStar t) ≠ 0)
    (hNr : ∀ t ∈ Set.Icc 0 tf, totalRodent (xStar t) ≠ 0)
    (hsmall : ∀ t ∈ Set.Icc 0 tf,
      ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α (uStar t)) (xStar t)‖ < 1) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 8),
      ContinuousOn lam (Set.Icc 0 tf) ∧
      (∀ t ∈ Set.Icc 0 tf, lam t = MeasureTheory.abIntegralRight α B tf
        (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s)) t) ∧
      ∀ lam' : ℝ → EuclideanSpace ℝ (Fin 8), ContinuousOn lam' (Set.Icc 0 tf) →
        (∀ t ∈ Set.Icc 0 tf, lam' t = MeasureTheory.abIntegralRight α B tf
          (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam' s)) t) →
        Set.EqOn lam' lam (Set.Icc 0 tf) := by
  let rev : ℝ → ℝ := fun s ↦ tf - s
  have hrev_maps : Set.MapsTo rev (Set.Icc 0 tf) (Set.Icc 0 tf) := fun s hs ↦
    ⟨sub_nonneg.mpr hs.2, sub_le_self tf hs.1⟩
  have hrev_cont : Continuous rev := continuous_const.sub continuous_id
  let c₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 0 1 1 0 0 0 0 0
  have hc₀ : ∀ x v lam, totalHuman x ≠ 0 → totalRodent x ≠ 0 →
      costateRHS p α x v lam =
        c₀ + ContinuousLinearMap.adjoint (fderiv ℝ (controlledDrift p α v) x) lam := by
    intro x v lam hNhx hNrx; apply ext_inner_right (𝕜 := ℝ); intro dx
    rw [inner_add_left, inner_costateRHS_eq p α v lam dx hNhx hNrx,
      ContinuousLinearMap.adjoint_inner_left]
    congr 1; rw [inner_euclidean8_eq]; simp [c₀]; ring
  let A : ℝ → EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 8) := fun s ↦
    ContinuousLinearMap.adjoint (fderiv ℝ (controlledDrift p α (uStar (rev s))) (xStar (rev s)))
  have hA_cont : ContinuousOn A (Set.Icc 0 tf) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      ((continuousOn_fderiv_controlledDrift hx_cont hu_cont hNh hNr).comp
        hrev_cont.continuousOn hrev_maps)
  let b : ℝ → EuclideanSpace ℝ (Fin 8) := fun s ↦ MeasureTheory.abIntegral α B 0 (fun _ ↦ c₀) s
  obtain ⟨y, hy_cont, hy_eq, hy_uniq⟩ := existsUnique_linear_abVolterra hα0 hα1 hB htf hA_cont
    (MeasureTheory.ContinuousOn.abIntegral (B := B) hα0 htf (f := fun _ ↦ c₀) continuousOn_const)
    fun s hs ↦ by rw [LinearIsometryEquiv.norm_map]; exact hsmall (rev s) (hrev_maps hs)
  have hrev_rev : ∀ u, rev (rev u) = u := fun u ↦ by dsimp [rev]; ring
  have hbridge : ∀ z : ℝ → EuclideanSpace ℝ (Fin 8), ContinuousOn z (Set.Icc 0 tf) →
      ((∀ t ∈ Set.Icc 0 tf, z t = MeasureTheory.abIntegralRight α B tf
        (fun s ↦ costateRHS p α (xStar s) (uStar s) (z s)) t) ↔
      (∀ s ∈ Set.Icc 0 tf, z (rev s) = b s +
        MeasureTheory.abIntegral α B 0 (fun u ↦ A u (z (rev u))) s)) := fun z hz_cont ↦ by
    have hz_rhs : ContinuousOn (fun u ↦ A u (z (rev u))) (Set.Icc 0 tf) :=
      hA_cont.clm_apply (hz_cont.comp hrev_cont.continuousOn hrev_maps)
    have hswap : ∀ s ∈ Set.Icc 0 tf, MeasureTheory.abIntegral α B 0
          (fun u ↦ costateRHS p α (xStar (rev u)) (uStar (rev u)) (z (rev u))) s =
        b s + MeasureTheory.abIntegral α B 0 (fun u ↦ A u (z (rev u))) s := fun s hs ↦ by
      have h1 : MeasureTheory.abIntegral α B 0 (fun u ↦ c₀ + A u (z (rev u))) s =
          MeasureTheory.abIntegral α B 0 (fun _ ↦ c₀) s +
            MeasureTheory.abIntegral α B 0 (fun u ↦ A u (z (rev u))) s :=
        MeasureTheory.abIntegral_add (α := α) (B := B)
          (continuousOn_const (c := c₀).riemannLiouvilleIntegrable hα0)
          ((hz_rhs.mono (Icc_subset_Icc_right hs.2)).riemannLiouvilleIntegrable hα0)
      change MeasureTheory.abIntegral α B 0
          (fun u ↦ costateRHS p α (xStar (rev u)) (uStar (rev u)) (z (rev u))) s =
        MeasureTheory.abIntegral α B 0 (fun _ ↦ c₀) s +
          MeasureTheory.abIntegral α B 0 (fun u ↦ A u (z (rev u))) s
      rw [← h1]
      exact MeasureTheory.abIntegral_congr
        (hc₀ _ _ _ (hNh _ (hrev_maps hs)) (hNr _ (hrev_maps hs))) fun u hu ↦
          hc₀ _ _ _ (hNh _ (hrev_maps ⟨hu.1.le, hu.2.le.trans hs.2⟩))
            (hNr _ (hrev_maps ⟨hu.1.le, hu.2.le.trans hs.2⟩))
    constructor
    · intro hz s hs; have h1 := hz (rev s) (hrev_maps hs)
      rw [MeasureTheory.abIntegralRight_eq_left_comp_sub α B 0 tf _ (rev s), zero_add] at h1
      change z (rev s) = MeasureTheory.abIntegral α B 0
        (fun u ↦ costateRHS p α (xStar (rev u)) (uStar (rev u)) (z (rev u))) (rev (rev s)) at h1
      rwa [hrev_rev s, hswap s hs] at h1
    · intro hz t ht; have h1 := hz (rev t) (hrev_maps ht)
      rw [hrev_rev t, ← hswap (rev t) (hrev_maps ht)] at h1
      rwa [MeasureTheory.abIntegralRight_eq_left_comp_sub α B 0 tf
        (fun s ↦ costateRHS p α (xStar s) (uStar s) (z s)) t, zero_add]
  let lam : ℝ → EuclideanSpace ℝ (Fin 8) := fun t ↦ y (rev t)
  have hlam_cont := hy_cont.comp hrev_cont.continuousOn hrev_maps
  refine ⟨lam, hlam_cont, (hbridge lam hlam_cont).mpr fun s hs ↦ ?_,
    fun z hz_cont hz_eq t ht ↦ ?_⟩
  · simp only [lam, hrev_rev]; exact hy_eq s hs
  · have heq := hy_uniq (fun s ↦ z (rev s)) (hz_cont.comp hrev_cont.continuousOn hrev_maps)
      ((hbridge z hz_cont).mp hz_eq) (hrev_maps ht)
    simpa only [lam, hrev_rev] using heq

end Papers.arxiv_2602_13208
