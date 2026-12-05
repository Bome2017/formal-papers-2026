module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Verma, Riley Chen, Matthias
   Chung, "Latent Twin Operator", arXiv:2609.35531 (v1), https://arxiv.org/abs/2609.35531.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35531.Defs
public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Encoder Input Stability and Resolution-Independent Lipschitz Bounds

This module establishes the Nadaraya–Watson bridge, Lemma A.2 (`lem:encoder-stability`), and
Corollary A.3 (`cor:Le`) from Verma, Chen, and Chung, *Latent Twin Operator*
(`arXiv:2609.35531v1`), using only standard Lean axioms.

## Main declarations

* `densityChannel_eq_nadarayaWatsonDenom`,
  `normalizedSignalChannel_zero_real_eq_nadarayaWatsonEstimator`: identification of the SetConv
  density channel and exact ($\varepsilon = 0$) real-valued normalized signal channel with the
  canonical Nadaraya–Watson denominator and estimator.
* `norm_rawSignalChannel_sub_le`, `sSup_norm_rawSignalChannel_sub_le`,
  `norm_normalizedSignalChannel_sub_le`, `norm_normalizedSignalChannel_sub_le_norm`,
  `sSup_norm_normalizedSignalChannel_sub_le`, `sSup_norm_normalizedSignalChannel_sub_le_norm`,
  `norm_setConvRecon_sub_le`: uniform $1$-Lipschitz stability of the normalized signal channel and
  density-scaled sensitivity bound for the raw signal channel (Lemma A.2).
* `densityChannel_const_self`, `densityChannel_cluster_ge`,
  `rawSignalChannel_not_uniformly_lipschitz`: clustering lower bounds on the density channel and
  absence of any context-count-independent Lipschitz constant for the raw channel.
* `encoder_lipschitz_of_network_lipschitz`, `encoder_lipschitz_of_lipschitzWith_grid`,
  `encoder_lipschitz_setConvRecon`, `raw_encoder_not_uniformly_lipschitz`: resolution-independent
  Lipschitz bound for the normalized SetConv encoder and failure of uniform Lipschitzness when
  using the raw channel (Corollary A.3).
-/

public section

namespace Papers.arxiv_2609_35531

open scoped BoundedContinuousFunction

/-! ### Nadaraya–Watson bridge -/

section NadarayaWatsonBridge

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- For nonzero bandwidth $\ell \neq 0$, the SetConv density channel coincides with the
Nadaraya–Watson kernel denominator with standard Gaussian profile
$K(r) = \exp(-r^2 / 2)$. -/
theorem densityChannel_eq_nadarayaWatsonDenom {N : ℕ} {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (c : Fin N → Ω) (x : Ω) :
    densityChannel ℓ c x =
      ProbabilityTheory.nadarayaWatsonDenom (fun r ↦ Real.exp (-r ^ 2 / 2)) ℓ c x := by
  rw [densityChannel_apply, ProbabilityTheory.nadarayaWatsonDenom_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gaussianKernel_apply]
  congr 1
  field_simp [hℓ]

/-- For $E = \mathbb{R}$, $N > 0$, and $\ell \neq 0$, the exact ($\varepsilon = 0$) normalized
SetConv signal channel coincides with the canonical Nadaraya–Watson kernel regression estimator. -/
theorem normalizedSignalChannel_zero_real_eq_nadarayaWatsonEstimator {N : ℕ} (hN : 0 < N)
    {ℓ : ℝ} (hℓ : ℓ ≠ 0) (c : Fin N → Ω) (u : Ω → ℝ) (x : Ω) :
    normalizedSignalChannel ℓ 0 c u x =
      ProbabilityTheory.nadarayaWatsonEstimator (fun r ↦ Real.exp (-r ^ 2 / 2)) ℓ c
        (fun j ↦ u (c j)) x := by
  have hden :
      ProbabilityTheory.nadarayaWatsonDenom (fun r ↦ Real.exp (-r ^ 2 / 2)) ℓ c x ≠ 0 := by
    rw [← densityChannel_eq_nadarayaWatsonDenom hℓ c x]
    exact (densityChannel_pos hN ℓ c x).ne'
  rw [ProbabilityTheory.nadarayaWatsonEstimator_of_denom_ne_zero _ hden,
    ← densityChannel_eq_nadarayaWatsonDenom hℓ c x,
    normalizedSignalChannel_apply, add_zero, smul_eq_mul, inv_mul_eq_div, rawSignalChannel_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, gaussianKernel_apply]
  congr 2
  field_simp [hℓ]

end NadarayaWatsonBridge

/-! ### Lemma A.2: Encoder input stability -/

section EncoderStability

variable {Ω : Type*} [PseudoMetricSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The density channel is uniformly bounded above by the context cardinality $N$. -/
theorem densityChannel_le_card {N : ℕ} (ℓ : ℝ) (c : Fin N → Ω) (x : Ω) :
    densityChannel ℓ c x ≤ (N : ℝ) := by
  rw [densityChannel_apply]
  calc
    ∑ j : Fin N, gaussianKernel ℓ x (c j)
        ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ gaussianKernel_le_one ℓ x (c j)
    _ = (N : ℝ) := by simp

/-- The range of the density channel is bounded above. -/
theorem bddAbove_range_densityChannel {N : ℕ} (ℓ : ℝ) (c : Fin N → Ω) :
    BddAbove (Set.range (densityChannel ℓ c)) := by
  refine ⟨(N : ℝ), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact densityChannel_le_card ℓ c x

/-- Pointwise sensitivity bound for the raw signal channel under a uniform context-point bound. -/
theorem norm_rawSignalChannel_sub_le_of_le {N : ℕ} (ℓ : ℝ) (c : Fin N → Ω) (u v : Ω → E)
    (x : Ω) {B : ℝ} (hB : ∀ j, ‖u (c j) - v (c j)‖ ≤ B) :
    ‖rawSignalChannel ℓ c u x - rawSignalChannel ℓ c v x‖ ≤ densityChannel ℓ c x * B := by
  have hsub :
      rawSignalChannel ℓ c u x - rawSignalChannel ℓ c v x =
        ∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - v (c j)) := by
    rw [rawSignalChannel_apply, rawSignalChannel_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_sub]
  rw [hsub]
  calc
    ‖∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - v (c j))‖
        ≤ ∑ j : Fin N, ‖gaussianKernel ℓ x (c j) • (u (c j) - v (c j))‖ := norm_sum_le _ _
    _ = ∑ j : Fin N, gaussianKernel ℓ x (c j) * ‖u (c j) - v (c j)‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg ℓ x (c j))]
    _ ≤ ∑ j : Fin N, gaussianKernel ℓ x (c j) * B :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hB j) (gaussianKernel_nonneg ℓ x (c j))
    _ = densityChannel ℓ c x * B := by
        rw [← Finset.sum_mul, densityChannel_apply]

/-- **Lemma A.2 (raw channel pointwise bound)**: for $N > 0$, the raw signal channel perturbation
at $x$ is bounded by $\rho_{c_{\mathrm{ctx}}}(x) \max_{j} \|u(c_j) - v(c_j)\|$. -/
theorem norm_rawSignalChannel_sub_le {N : ℕ} (hN : 0 < N) (ℓ : ℝ) (c : Fin N → Ω)
    (u v : Ω → E) (x : Ω) :
    ‖rawSignalChannel ℓ c u x - rawSignalChannel ℓ c v x‖ ≤
      densityChannel ℓ c x *
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ ‖u (c j) - v (c j)‖) :=
  norm_rawSignalChannel_sub_le_of_le ℓ c u v x fun j ↦
    Finset.le_sup' (f := fun k ↦ ‖u (c k) - v (c k)‖) (Finset.mem_univ j)

/-- **Lemma A.2 (raw channel supremum bound)**: taking the supremum over $x \in \Omega$,
$\sup_x \|\nu_{c_{\mathrm{ctx}}}(x; u) - \nu_{c_{\mathrm{ctx}}}(x; v)\| \le
(\sup_x \rho_{c_{\mathrm{ctx}}}(x)) \max_j \|u(c_j) - v(c_j)\|$. -/
theorem sSup_norm_rawSignalChannel_sub_le {N : ℕ} (hN : 0 < N) (ℓ : ℝ) (c : Fin N → Ω)
    (u v : Ω → E) :
    sSup (Set.range fun x ↦ ‖rawSignalChannel ℓ c u x - rawSignalChannel ℓ c v x‖) ≤
      sSup (Set.range (densityChannel ℓ c)) *
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ ‖u (c j) - v (c j)‖) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [Set.range_eq_empty]
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    have hM_nonneg :
        0 ≤ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ ‖u (c j) - v (c j)‖) :=
      le_trans (norm_nonneg _)
        (Finset.le_sup' (f := fun k ↦ ‖u (c k) - v (c k)‖) (Finset.mem_univ ⟨0, hN⟩))
    calc
      ‖rawSignalChannel ℓ c u x - rawSignalChannel ℓ c v x‖
          ≤ densityChannel ℓ c x *
              Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ ‖u (c j) - v (c j)‖) :=
        norm_rawSignalChannel_sub_le hN ℓ c u v x
      _ ≤ sSup (Set.range (densityChannel ℓ c)) *
            Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ ‖u (c j) - v (c j)‖) :=
        mul_le_mul_of_nonneg_right
          (le_csSup (bddAbove_range_densityChannel ℓ c) ⟨x, rfl⟩) hM_nonneg

/-- Supremum sensitivity bound for the raw signal channel in terms of $\|u - v\|_\infty$. -/
theorem sSup_norm_rawSignalChannel_sub_le_norm {N : ℕ} (ℓ : ℝ) (c : Fin N → Ω)
    (u v : Ω →ᵇ E) :
    sSup (Set.range fun x ↦ ‖rawSignalChannel ℓ c u x - rawSignalChannel ℓ c v x‖) ≤
      sSup (Set.range (densityChannel ℓ c)) * ‖u - v‖ := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [Set.range_eq_empty]
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    have hraw :
        ‖rawSignalChannel ℓ c u x - rawSignalChannel ℓ c v x‖ ≤
          densityChannel ℓ c x * ‖u - v‖ :=
      norm_rawSignalChannel_sub_le_of_le ℓ c u v x fun j ↦ by
        simpa using BoundedContinuousFunction.norm_coe_le_norm (u - v) (c j)
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (le_csSup (bddAbove_range_densityChannel ℓ c) ⟨x, rfl⟩) (norm_nonneg _))

private theorem norm_normalizedSignalChannel_sub_le_of_le {N : ℕ} (ℓ : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hNε : 0 < N ∨ 0 < ε) (c : Fin N → Ω) (u v : Ω → E) (x : Ω) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ j, ‖u (c j) - v (c j)‖ ≤ B) :
    ‖normalizedSignalChannel ℓ ε c u x - normalizedSignalChannel ℓ ε c v x‖ ≤ B := by
  have hden_pos : 0 < densityChannel ℓ c x + ε := by
    rcases hNε with hN | hε_pos
    · exact add_pos_of_pos_of_nonneg (densityChannel_pos hN ℓ c x) hε
    · exact add_pos_of_nonneg_of_pos (densityChannel_nonneg ℓ c x) hε_pos
  have hsub :
      normalizedSignalChannel ℓ ε c u x - normalizedSignalChannel ℓ ε c v x =
        (densityChannel ℓ c x + ε)⁻¹ •
          (rawSignalChannel ℓ c u x - rawSignalChannel ℓ c v x) := by
    rw [normalizedSignalChannel_apply, normalizedSignalChannel_apply, smul_sub]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
  have hratio : (densityChannel ℓ c x + ε)⁻¹ * densityChannel ℓ c x ≤ 1 := by
    rw [inv_mul_le_one₀ hden_pos]
    linarith
  calc
    (densityChannel ℓ c x + ε)⁻¹ * ‖rawSignalChannel ℓ c u x - rawSignalChannel ℓ c v x‖
        ≤ (densityChannel ℓ c x + ε)⁻¹ * (densityChannel ℓ c x * B) :=
      mul_le_mul_of_nonneg_left (norm_rawSignalChannel_sub_le_of_le ℓ c u v x hB)
        (inv_nonneg.mpr hden_pos.le)
    _ = ((densityChannel ℓ c x + ε)⁻¹ * densityChannel ℓ c x) * B := by ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hratio hB₀
    _ = B := one_mul B

/-- **Lemma A.2 (normalized channel pointwise bound)**: for $N > 0$ and $\varepsilon \ge 0$,
$\|\hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; u) -
  \hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; v)\| \le \max_j \|u(c_j) - v(c_j)\|$,
uniformly over $N$, $\ell$, $\varepsilon$, and $c_{\mathrm{ctx}}$. -/
theorem norm_normalizedSignalChannel_sub_le {N : ℕ} (hN : 0 < N) (ℓ : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (c : Fin N → Ω) (u v : Ω → E) (x : Ω) :
    ‖normalizedSignalChannel ℓ ε c u x - normalizedSignalChannel ℓ ε c v x‖ ≤
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ ‖u (c j) - v (c j)‖) := by
  have hM_nonneg :
      0 ≤ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ ‖u (c j) - v (c j)‖) :=
    le_trans (norm_nonneg _)
      (Finset.le_sup' (f := fun k ↦ ‖u (c k) - v (c k)‖) (Finset.mem_univ ⟨0, hN⟩))
  exact norm_normalizedSignalChannel_sub_le_of_le ℓ hε (Or.inl hN) c u v x hM_nonneg fun j ↦
    Finset.le_sup' (f := fun k ↦ ‖u (c k) - v (c k)‖) (Finset.mem_univ j)

/-- **Lemma A.2 (normalized channel uniform-norm pointwise bound)**: for $\varepsilon \ge 0$ with
$N > 0$ or $\varepsilon > 0$ and bounded continuous functions $u, v$, the normalized channel
perturbation at every $x \in \Omega$ is bounded by $\|u - v\|_\infty$. -/
theorem norm_normalizedSignalChannel_sub_le_norm {N : ℕ} (ℓ : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hNε : 0 < N ∨ 0 < ε) (c : Fin N → Ω) (u v : Ω →ᵇ E) (x : Ω) :
    ‖normalizedSignalChannel ℓ ε c u x - normalizedSignalChannel ℓ ε c v x‖ ≤ ‖u - v‖ :=
  norm_normalizedSignalChannel_sub_le_of_le ℓ hε hNε c u v x (norm_nonneg _) fun j ↦ by
    simpa using BoundedContinuousFunction.norm_coe_le_norm (u - v) (c j)

/-- **Lemma A.2 (normalized channel supremum bound by sampled max)**:
$\sup_{x \in \Omega} \|\hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; u) -
  \hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; v)\| \le \max_j \|u(c_j) - v(c_j)\|$. -/
theorem sSup_norm_normalizedSignalChannel_sub_le {N : ℕ} (hN : 0 < N) (ℓ : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (c : Fin N → Ω) (u v : Ω → E) :
    sSup (Set.range fun x ↦
      ‖normalizedSignalChannel ℓ ε c u x - normalizedSignalChannel ℓ ε c v x‖) ≤
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ ‖u (c j) - v (c j)‖) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp only [Set.range_eq_empty, Real.sSup_empty]
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (f := fun k ↦ ‖u (c k) - v (c k)‖) (Finset.mem_univ ⟨0, hN⟩))
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact norm_normalizedSignalChannel_sub_le hN ℓ hε c u v x

/-- **Lemma A.2 (normalized channel supremum bound by uniform norm)**:
$\sup_{x \in \Omega} \|\hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; u) -
  \hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; v)\| \le \|u - v\|_\infty$. -/
theorem sSup_norm_normalizedSignalChannel_sub_le_norm {N : ℕ} (ℓ : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hNε : 0 < N ∨ 0 < ε) (c : Fin N → Ω) (u v : Ω →ᵇ E) :
    sSup (Set.range fun x ↦
      ‖normalizedSignalChannel ℓ ε c u x - normalizedSignalChannel ℓ ε c v x‖) ≤ ‖u - v‖ := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [Set.range_eq_empty]
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact norm_normalizedSignalChannel_sub_le_norm ℓ hε hNε c u v x

/-- Specialization of Lemma A.2 to the SetConv reconstruction operator `setConvRecon`:
$\|R_N(P_N u) - R_N(P_N v)\|_\infty \le \|u - v\|_\infty$. -/
theorem norm_setConvRecon_sub_le {D p N : ℕ} {L : Fin D → ℝ} (hN : 0 < N) (ℓ : ℝ)
    (c : Fin N → PeriodicTorus D L)
    (u v : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)) :
    ‖setConvRecon hN ℓ c u - setConvRecon hN ℓ c v‖ ≤ ‖u - v‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ ?_
  change ‖setConvRecon hN ℓ c u x - setConvRecon hN ℓ c v x‖ ≤ ‖u - v‖
  rw [setConvRecon_apply, setConvRecon_apply]
  exact norm_normalizedSignalChannel_sub_le_norm ℓ le_rfl (Or.inl hN) c u v x

/-- The SetConv reconstruction operator `setConvRecon` is $1$-Lipschitz in the uniform norm. -/
theorem lipschitzWith_setConvRecon {D p N : ℕ} {L : Fin D → ℝ} (hN : 0 < N) (ℓ : ℝ)
    (c : Fin N → PeriodicTorus D L) :
    LipschitzWith 1 (setConvRecon (p := p) hN ℓ c) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  exact norm_setConvRecon_sub_le hN ℓ c u v

/-- Placing all $N$ context points at $x_0$ gives $\rho_{c_{\mathrm{ctx}}}(x_0) = N$. -/
theorem densityChannel_const_self {N : ℕ} (ℓ : ℝ) (x₀ : Ω) :
    densityChannel ℓ (fun _ : Fin N ↦ x₀) x₀ = (N : ℝ) := by
  simp [densityChannel_apply]

/-- Placing all $N$ context points within distance $r$ of $x_0$ yields the clustering lower bound
$\rho_{c_{\mathrm{ctx}}}(x_0) \ge N \exp(-r^2 / (2 \ell^2))$. -/
theorem densityChannel_cluster_ge {N : ℕ} (ℓ r : ℝ) (x₀ : Ω) (c : Fin N → Ω)
    (hc : ∀ j, dist x₀ (c j) ≤ r) :
    (N : ℝ) * Real.exp (-r ^ 2 / (2 * ℓ ^ 2)) ≤ densityChannel ℓ c x₀ := by
  rw [densityChannel_apply]
  calc
    (N : ℝ) * Real.exp (-r ^ 2 / (2 * ℓ ^ 2))
        = ∑ _j : Fin N, Real.exp (-r ^ 2 / (2 * ℓ ^ 2)) := by simp
    _ ≤ ∑ j : Fin N, gaussianKernel ℓ x₀ (c j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [gaussianKernel_apply]
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hsq : (dist x₀ (c j)) ^ 2 ≤ r ^ 2 :=
          sq_le_sq' (by linarith [dist_nonneg (x := x₀) (y := c j), hc j]) (hc j)
        linarith

/-- **Lemma A.2 (unboundedness of the raw signal channel)**: on any nonempty space $\Omega$ and
nontrivial normed space $E$, no context-count-independent Lipschitz constant exists for the raw
signal channel. -/
theorem rawSignalChannel_not_uniformly_lipschitz [Nonempty Ω] [Nontrivial E] (ℓ L : ℝ) :
    ∃ (N : ℕ) (c : Fin N → Ω) (u v : Ω →ᵇ E) (x₀ : Ω),
      L * ‖u - v‖ < ‖rawSignalChannel ℓ c u x₀ - rawSignalChannel ℓ c v x₀‖ := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨N, hN⟩ := exists_nat_gt L
  refine ⟨N, fun _ ↦ x₀, BoundedContinuousFunction.const Ω e, 0, x₀, ?_⟩
  have hnorm_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hraw :
      rawSignalChannel ℓ (fun _ : Fin N ↦ x₀) (BoundedContinuousFunction.const Ω e) x₀ -
        rawSignalChannel ℓ (fun _ : Fin N ↦ x₀) (0 : Ω →ᵇ E) x₀ = (N : ℝ) • e := by
    simp [rawSignalChannel_apply, Nat.cast_smul_eq_nsmul]
  rw [sub_zero, BoundedContinuousFunction.norm_const_eq, hraw, norm_smul,
    Real.norm_natCast]
  exact mul_lt_mul_of_pos_right hN hnorm_pos

end EncoderStability

/-! ### Corollary A.3: Resolution-independent encoder Lipschitz constant -/

section EncoderLipschitz

variable {Ω : Type*} [PseudoMetricSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Corollary A.3 (`cor:Le`)**: if a fixed network $g$ is $L_g$-Lipschitz in its second
argument with respect to the uniform norm on a sampled grid `grid : ι → Ω`, then the SetConv
encoder $u \mapsto g(\rho_{c_{\mathrm{ctx}}} \circ \mathrm{grid},
\hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(\cdot; u) \circ \mathrm{grid})$ is $L_g$-Lipschitz
uniformly over $N$, $c_{\mathrm{ctx}}$, $\ell$, and $\varepsilon \ge 0$ (with $N > 0$ or
$\varepsilon > 0$). -/
theorem encoder_lipschitz_of_network_lipschitz {ι Z : Type*} [PseudoMetricSpace Z]
    (grid : ι → Ω) (g : (ι → ℝ) → (ι → E) → Z) {Lg : ℝ}
    (hg : ∀ (ρ : ι → ℝ) (f₁ f₂ : ι → E) (B : ℝ), 0 ≤ B →
      (∀ i, ‖f₁ i - f₂ i‖ ≤ B) → dist (g ρ f₁) (g ρ f₂) ≤ Lg * B)
    {N : ℕ} (ℓ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hNε : 0 < N ∨ 0 < ε)
    (c : Fin N → Ω) (u v : Ω →ᵇ E) :
    dist (g (fun i ↦ densityChannel ℓ c (grid i))
            (fun i ↦ normalizedSignalChannel ℓ ε c u (grid i)))
         (g (fun i ↦ densityChannel ℓ c (grid i))
            (fun i ↦ normalizedSignalChannel ℓ ε c v (grid i))) ≤ Lg * ‖u - v‖ :=
  hg _ _ _ ‖u - v‖ (norm_nonneg _) fun i ↦
    norm_normalizedSignalChannel_sub_le_norm ℓ hε hNε c u v (grid i)

/-- **Corollary A.3 (finite-grid `LipschitzWith` version)**: on any finite grid `ι`, if
$g(\rho_{c_{\mathrm{ctx}}} \circ \mathrm{grid}, \cdot)$ is $L_g$-Lipschitz with respect to the
product $\ell^\infty$ metric on `ι → E`, then the composed SetConv encoder is $L_g$-Lipschitz
uniformly over $N$, $c_{\mathrm{ctx}}$, $\ell$, and $\varepsilon$. -/
theorem encoder_lipschitz_of_lipschitzWith_grid {ι Z : Type*} [Fintype ι] [PseudoMetricSpace Z]
    (grid : ι → Ω) (g : (ι → ℝ) → (ι → E) → Z) {Lg : NNReal}
    {N : ℕ} (ℓ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hNε : 0 < N ∨ 0 < ε) (c : Fin N → Ω)
    (hg : LipschitzWith Lg (g (fun i ↦ densityChannel ℓ c (grid i)))) (u v : Ω →ᵇ E) :
    dist (g (fun i ↦ densityChannel ℓ c (grid i))
            (fun i ↦ normalizedSignalChannel ℓ ε c u (grid i)))
         (g (fun i ↦ densityChannel ℓ c (grid i))
            (fun i ↦ normalizedSignalChannel ℓ ε c v (grid i))) ≤ (Lg : ℝ) * ‖u - v‖ := by
  have hgrid :
      dist (fun i ↦ normalizedSignalChannel ℓ ε c u (grid i))
           (fun i ↦ normalizedSignalChannel ℓ ε c v (grid i)) ≤ ‖u - v‖ :=
    (dist_pi_le_iff (norm_nonneg _)).mpr fun i ↦ by
      rw [dist_eq_norm]
      exact norm_normalizedSignalChannel_sub_le_norm ℓ hε hNε c u v (grid i)
  exact (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hgrid Lg.coe_nonneg)

/-- **Corollary A.3 (function-space `BoundedContinuousFunction` version)**: if
$g(\rho_{c_{\mathrm{ctx}}}, \cdot) : C_b(\Omega, \mathbb{R}^p) \to Z$ is $L_g$-Lipschitz, then
$u \mapsto g(\rho_{c_{\mathrm{ctx}}}, R_N(P_N u))$ is $L_g$-Lipschitz uniformly over $N$,
$c_{\mathrm{ctx}}$, and $\ell$. -/
theorem encoder_lipschitz_setConvRecon {D p N : ℕ} {L : Fin D → ℝ} {Z : Type*}
    [PseudoMetricSpace Z] (hN : 0 < N) (ℓ : ℝ) (c : Fin N → PeriodicTorus D L)
    (g : (PeriodicTorus D L → ℝ) → (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)) → Z)
    {Lg : NNReal} (hg : LipschitzWith Lg (g (densityChannel ℓ c)))
    (u v : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)) :
    dist (g (densityChannel ℓ c) (setConvRecon hN ℓ c u))
         (g (densityChannel ℓ c) (setConvRecon hN ℓ c v)) ≤ (Lg : ℝ) * ‖u - v‖ := by
  have hstep :
      dist (setConvRecon hN ℓ c u) (setConvRecon hN ℓ c v) ≤ ‖u - v‖ := by
    rw [dist_eq_norm]
    exact norm_setConvRecon_sub_le hN ℓ c u v
  exact (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hstep Lg.coe_nonneg)

/-- **Corollary A.3 (failure of uniform Lipschitzness for the raw channel)**: feeding the raw
signal channel into the $1$-Lipschitz grid-evaluation readout $g(\rho, f) = f(i_0)$ admits no
context-count-independent Lipschitz constant. -/
theorem raw_encoder_not_uniformly_lipschitz {ι : Type*} [Nontrivial E]
    (grid : ι → Ω) (i₀ : ι) (ℓ : ℝ) :
    ∃ (g : (ι → ℝ) → (ι → E) → E),
      (∀ (ρ : ι → ℝ) (f₁ f₂ : ι → E) (B : ℝ), 0 ≤ B →
        (∀ i, ‖f₁ i - f₂ i‖ ≤ B) → dist (g ρ f₁) (g ρ f₂) ≤ 1 * B) ∧
      ∀ L : ℝ, ∃ (N : ℕ) (c : Fin N → Ω) (u v : Ω →ᵇ E),
        L * ‖u - v‖ <
          dist (g (fun i ↦ densityChannel ℓ c (grid i))
                  (fun i ↦ rawSignalChannel ℓ c u (grid i)))
               (g (fun i ↦ densityChannel ℓ c (grid i))
                  (fun i ↦ rawSignalChannel ℓ c v (grid i))) := by
  refine ⟨fun _ f ↦ f i₀, ?_, ?_⟩
  · intro _ f₁ f₂ B _ hB
    rw [one_mul, dist_eq_norm]
    exact hB i₀
  · intro L
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    obtain ⟨N, hN⟩ := exists_nat_gt L
    have : Nonempty Ω := ⟨grid i₀⟩
    refine ⟨N, fun _ ↦ grid i₀, BoundedContinuousFunction.const Ω e, 0, ?_⟩
    have hnorm_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
    have hraw :
        rawSignalChannel ℓ (fun _ : Fin N ↦ grid i₀) (BoundedContinuousFunction.const Ω e)
          (grid i₀) -
        rawSignalChannel ℓ (fun _ : Fin N ↦ grid i₀) (0 : Ω →ᵇ E) (grid i₀) = (N : ℝ) • e := by
      simp [rawSignalChannel_apply, Nat.cast_smul_eq_nsmul]
    rw [sub_zero, BoundedContinuousFunction.norm_const_eq, dist_eq_norm, hraw, norm_smul,
      Real.norm_natCast]
    exact mul_lt_mul_of_pos_right hN hnorm_pos

end EncoderLipschitz

end Papers.arxiv_2609_35531
