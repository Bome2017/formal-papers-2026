module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Krylov, Maksim Penkin, "Universal
   Approximation of Continuous Functionals on Compact Subsets via Linear Measurements and Scalar
   Nonlinearities", arXiv:2602.03290 (v1), https://arxiv.org/abs/2602.03290. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.OpenCovering
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2602_03290.ScalarApproximation

/-!
# Quantitative Metric-Entropy Corollaries and Applications to $L^2(0, 1)$ and KANs

This module formalizes Section 3 (`Quantitative corollaries (metric entropy view)`) and
Section 4 (`Applications`) of `arXiv:2602.03290v1`:

1. **Section 3 (Corollary: Finite-dimensional proxy via a net)**:
   - Existence of a subspace $V \subset H^n$ with $\dim V \le \mathcal{N}(K, \delta/3)$ and
     orthogonal projector $P : H^n \to V$ such that $\sup_{x \in K} \|x - P x\| < \delta/3$.
   - Approximation bound $\sup_{x \in K} |f(x) - F(P x)| < \varepsilon/3$ for the Step 3
     continuous proxy $F$ on $P(K)$ under Step 1 uniform continuity on $K$.
   - Direct composition bound $\sup_{x \in K} |f(x) - f(P x)| < \varepsilon/3$ when $\delta/3$ is a
     uniform continuity modulus between $K$ and $P(K)$ (or when $P(K) \subseteq K$).
   - **Counterexample to direct composition**: when $\delta > 0$ is only required to satisfy Step 1
     on $K \times K$, the orthogonal projection $P x$ can exit $K$, so the literal
     direct-composition
     inequality $\sup_{x \in K} |f(x) - f(P x)| < \varepsilon/3$ can fail for every subspace
     $V \subset H^n$ of dimension $\le \mathcal{N}(K, \delta/3)$.
2. **Section 4.1 (Integral-type functionals on $L^2(0, 1)$)**:
   - Riesz representation form of Theorem 1 with inner-product measurements
     $\langle x_i, h_{ji}\rangle_H$.
   - Application to integral-type functionals $f(u, v) = \int_0^1 \Phi(u(x), v(x))\,dx$ on compact
     subsets $K \subset L^2(0, 1)^2$.
3. **Section 4.3 (Relation to Kolmogorov--Arnold Networks)**:
   - Density of the two-layer KAN model class `kanModelSet K` in $C(K, \mathbb{R})$.

## Main declarations

* `Papers.arxiv_2602_03290.corollary_finite_dimensional_proxy_via_net`: Section 3 Corollary with
  the Step 3 continuous proxy $F$ on $P(K)$.
* `Papers.arxiv_2602_03290.corollary_finite_dimensional_proxy_direct_composition`: Section 3
  Corollary with direct composition $f(P x)$ under ambient uniform continuity.
* `Papers.arxiv_2602_03290.corollary_direct_composition_counterexample`: counterexample showing
  $f(P x)$ can fail $\sup_{x \in K} |f(x) - f(P x)| < \varepsilon/3$ under Step 1 alone.
* `Papers.arxiv_2602_03290.riesz_inner_product_approximation`: Theorem 1 in Riesz inner-product
  form on a complete real Hilbert space.
* `Papers.arxiv_2602_03290.L2UnitInterval` and `Papers.arxiv_2602_03290.l2IntegralFunctional`:
  $L^2(0, 1)$ carrier and integral functional $f(u, v) = \int_0^1 \Phi(u(x), v(x))\,dx$.
* `Papers.arxiv_2602_03290.application_l2_integral_functional`: Section 4.1 approximation of
  integral-type functionals on compact subsets of $L^2(0, 1)^2$.
* `Papers.arxiv_2602_03290.kan_model_class_dense`: Section 4.3 density of two-layer KAN models
  in $C(K, \mathbb{R})$.

## Source correspondence

* Section 3, Corollary (finite-dimensional proxy via a net) (`colt2026-sample.tex:217-234`)
* Section 4.1, Integral-type functionals on $L^2$ (`colt2026-sample.tex:238-250`)
* Section 4.3, Relation to Kolmogorov--Arnold Networks (KAN) (`colt2026-sample.tex:254-262`)

## Formalization notes

In Section 3 (`colt2026-sample.tex:220-231`), the final displayed line of the Corollary writes
$\sup_{x \in K} |f(x) - f(P x)| < \varepsilon/3$ under the Step 1 choice of $\delta > 0$ on $K$,
whereas Step 3 of Theorem 1 (`colt2026-sample.tex:126-147`) proves
$\sup_{x \in K} |f(x) - F(P x)| < \varepsilon/3$ for the partition-of-unity proxy $F \in C(P(K))$
because $P x$ need not lie in $K$. Both repaired statements and a counterexample to the literal
unrepaired direct composition $f(P x)$ are formalized below; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_03290

open Set Filter Topology Metric ContinuousMap Submodule MeasureTheory
open scoped RealInnerProductSpace

/-! ### Section 3: Quantitative corollaries (metric entropy view) -/

section MetricEntropyCorollary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

/-- **Corollary (Finite-dimensional proxy via a net, Step 3 proxy form)**
(`colt2026-sample.tex:220-231` and `L126-147`):
Fix $\varepsilon > 0$ and let $\delta > 0$ be chosen as in Step 1 for $f : H^n \to \mathbb{R}$
on compact $K \subset H^n$. Then there exist a finite-dimensional subspace $V \subset H^n$ with
$\dim V \le \mathcal{N}(K, \delta/3)$ and `[V.HasOrthogonalProjection]`, together with a continuous
proxy function $F : H^n \to \mathbb{R}$ on $P(K)$ (where $P = V.\mathrm{starProjection}$), such
that $\sup_{x \in K} \|x - P x\| < \delta / 3$ and
$\sup_{x \in K} |f(x) - F(P x)| < \varepsilon / 3$. -/
theorem corollary_finite_dimensional_proxy_via_net {K : Set (HilbertProd H n)} (hK : IsCompact K)
    {f : HilbertProd H n → ℝ} (hf : ContinuousOn f K) {ε δ : ℝ} (hε : 0 < ε) (hδpos : 0 < δ)
    (hδ : ∀ x ∈ K, ∀ x' ∈ K, dist x x' < δ → |f x - f x'| < ε / 3) :
    ∃ (V : Submodule ℝ (HilbertProd H n)) (_ : FiniteDimensional ℝ V)
      (_ : V.HasOrthogonalProjection) (F : HilbertProd H n → ℝ),
      Continuous F ∧
      (Module.finrank ℝ V : ℕ∞) ≤ Metric.internalOpenCoveringNumber K (δ / 3) ∧
      (∀ x ∈ K, ‖x - V.starProjection x‖ < δ / 3) ∧
      sSup ((fun x ↦ ‖x - V.starProjection x‖) '' K) < δ / 3 ∧
      (∀ x ∈ K, |f x - F (V.starProjection x)| < ε / 3) ∧
      sSup ((fun x ↦ |f x - F (V.starProjection x)|) '' K) < ε / 3 := by
  have hδ3 : 0 < δ / 3 := by linarith
  have hfin : Metric.internalOpenCoveringNumber K (δ / 3) < ⊤ :=
    Metric.totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top.mp
      hK.totallyBounded (δ / 3) hδ3
  obtain ⟨N, hNK, hNcard, hcov⟩ :=
    Metric.exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_lt_top hfin
  let m := N.card
  let e : Fin m ≃ N := N.equivFin.symm
  let pts : Fin m → HilbertProd H n := fun k ↦ (e k).1
  have hptsK : ∀ k, pts k ∈ K := fun k ↦ hNK (e k).2
  have hptsCov : ∀ x ∈ K, ∃ k : Fin m, ‖x - pts k‖ < δ / 3 := by
    intro x hx
    have hxU := hcov hx
    rw [Set.mem_iUnion₂] at hxU
    obtain ⟨z, hzN, hxz⟩ := hxU
    refine ⟨e.symm ⟨z, hzN⟩, ?_⟩
    have he : pts (e.symm ⟨z, hzN⟩) = z := by simp [pts]
    rw [he, ← dist_eq_norm]
    exact Metric.mem_ball.mp hxz
  let V := netSpanSubspace pts
  have hdim : (Module.finrank ℝ V : ℕ∞) ≤ Metric.internalOpenCoveringNumber K (δ / 3) := by
    rw [← hNcard]
    exact Nat.cast_le.mpr (finrank_netSpanSubspace_le pts)
  have hproj : ∀ x ∈ K, ‖x - V.starProjection x‖ < δ / 3 :=
    fun x hx ↦ norm_sub_starProjection_netSpanSubspace_lt hptsCov hx
  have hcontProj : ContinuousOn (fun x ↦ ‖x - V.starProjection x‖) K := by
    fun_prop
  have hprojSup : sSup ((fun x ↦ ‖x - V.starProjection x‖) '' K) < δ / 3 :=
    sSup_image_lt_of_forall_lt hK hcontProj hδ3 hproj
  obtain ⟨ψ, -, -, -, hFpt, hFsup⟩ :=
    step3_partition_of_unity_proxy hK hf hε hδ pts hptsK hptsCov
  let F : HilbertProd H n → ℝ := fun y ↦ ∑ k : Fin m, f (pts k) * ψ k y
  have hFcont : Continuous F := by
    dsimp [F]
    fun_prop
  exact ⟨V, inferInstance, inferInstance, F, hFcont, hdim, hproj, hprojSup, hFpt, hFsup⟩

/-- **Corollary (Finite-dimensional proxy via a net, direct composition $f(P x)$ under ambient
uniform continuity)** (`colt2026-sample.tex:220-231`):
If $K \subset H^n$ is compact, $f : H^n \to \mathbb{R}$ is continuous, $\varepsilon > 0$, and
$\delta > 0$ satisfies $|f(x) - f(y)| < \varepsilon / 3$ whenever $x \in K$, $y \in H^n$, and
$\|x - y\| < \delta / 3$, then there exists a subspace $V \subset H^n$ with
$\dim V \le \mathcal{N}(K, \delta/3)$ and orthogonal projector $P = V.\mathrm{starProjection}$
such that $\sup_{x \in K} \|x - P x\| < \delta / 3$ and
$\sup_{x \in K} |f(x) - f(P x)| < \varepsilon / 3$. -/
theorem corollary_finite_dimensional_proxy_direct_composition {K : Set (HilbertProd H n)}
    (hK : IsCompact K) {f : HilbertProd H n → ℝ} (hf : Continuous f) {ε δ : ℝ}
    (hε : 0 < ε) (hδpos : 0 < δ)
    (hδ : ∀ x ∈ K, ∀ y : HilbertProd H n, ‖x - y‖ < δ / 3 → |f x - f y| < ε / 3) :
    ∃ (V : Submodule ℝ (HilbertProd H n)) (_ : FiniteDimensional ℝ V)
      (_ : V.HasOrthogonalProjection),
      (Module.finrank ℝ V : ℕ∞) ≤ Metric.internalOpenCoveringNumber K (δ / 3) ∧
      (∀ x ∈ K, ‖x - V.starProjection x‖ < δ / 3) ∧
      sSup ((fun x ↦ ‖x - V.starProjection x‖) '' K) < δ / 3 ∧
      (∀ x ∈ K, |f x - f (V.starProjection x)| < ε / 3) ∧
      sSup ((fun x ↦ |f x - f (V.starProjection x)|) '' K) < ε / 3 := by
  have hδ3 : 0 < δ / 3 := by linarith
  have hfin : Metric.internalOpenCoveringNumber K (δ / 3) < ⊤ :=
    Metric.totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top.mp
      hK.totallyBounded (δ / 3) hδ3
  obtain ⟨N, -, hNcard, hcov⟩ :=
    Metric.exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_lt_top hfin
  let m := N.card
  let e : Fin m ≃ N := N.equivFin.symm
  let pts : Fin m → HilbertProd H n := fun k ↦ (e k).1
  have hptsCov : ∀ x ∈ K, ∃ k : Fin m, ‖x - pts k‖ < δ / 3 := by
    intro x hx
    have hxU := hcov hx
    rw [Set.mem_iUnion₂] at hxU
    obtain ⟨z, hzN, hxz⟩ := hxU
    refine ⟨e.symm ⟨z, hzN⟩, ?_⟩
    have he : pts (e.symm ⟨z, hzN⟩) = z := by simp [pts]
    rw [he, ← dist_eq_norm]
    exact Metric.mem_ball.mp hxz
  let V := netSpanSubspace pts
  have hdim : (Module.finrank ℝ V : ℕ∞) ≤ Metric.internalOpenCoveringNumber K (δ / 3) := by
    rw [← hNcard]
    exact Nat.cast_le.mpr (finrank_netSpanSubspace_le pts)
  have hproj : ∀ x ∈ K, ‖x - V.starProjection x‖ < δ / 3 :=
    fun x hx ↦ norm_sub_starProjection_netSpanSubspace_lt hptsCov hx
  have hcontProj : ContinuousOn (fun x ↦ ‖x - V.starProjection x‖) K := by
    fun_prop
  have hprojSup : sSup ((fun x ↦ ‖x - V.starProjection x‖) '' K) < δ / 3 :=
    sSup_image_lt_of_forall_lt hK hcontProj hδ3 hproj
  have hfpt : ∀ x ∈ K, |f x - f (V.starProjection x)| < ε / 3 :=
    fun x hx ↦ hδ x hx (V.starProjection x) (hproj x hx)
  have hcontF : ContinuousOn (fun x ↦ |f x - f (V.starProjection x)|) K := by
    refine Continuous.continuousOn ?_
    fun_prop
  have hfsup : sSup ((fun x ↦ |f x - f (V.starProjection x)|) '' K) < ε / 3 :=
    sSup_image_lt_of_forall_lt hK hcontF (by linarith) hfpt
  exact ⟨V, inferInstance, inferInstance, hdim, hproj, hprojSup, hfpt, hfsup⟩

/-- **Corollary (Direct composition $f(P x)$ when $P(K) \subseteq K$)**
(`colt2026-sample.tex:220-231`):
If $\delta > 0$ is chosen as in Step 1 on $K$ and a subspace $V \subset H^n$ has orthogonal
projector $P = V.\mathrm{starProjection}$ satisfying $P(K) \subseteq K$ and
$\forall x \in K, \|x - P x\| < \delta / 3$, then
$\sup_{x \in K} |f(x) - f(P x)| < \varepsilon / 3$. -/
theorem corollary_finite_dimensional_proxy_of_mapsTo {K : Set (HilbertProd H n)}
    (hK : IsCompact K) {f : HilbertProd H n → ℝ} (hf : ContinuousOn f K) {ε δ : ℝ}
    (hε : 0 < ε) (hδpos : 0 < δ)
    (hδ : ∀ x ∈ K, ∀ x' ∈ K, dist x x' < δ → |f x - f x'| < ε / 3)
    (V : Submodule ℝ (HilbertProd H n)) [V.HasOrthogonalProjection]
    (hPK : Set.MapsTo V.starProjection K K)
    (hproj : ∀ x ∈ K, ‖x - V.starProjection x‖ < δ / 3) :
    (∀ x ∈ K, |f x - f (V.starProjection x)| < ε / 3) ∧
      sSup ((fun x ↦ |f x - f (V.starProjection x)|) '' K) < ε / 3 := by
  have hpt : ∀ x ∈ K, |f x - f (V.starProjection x)| < ε / 3 := by
    intro x hx
    refine hδ x hx (V.starProjection x) (hPK hx) ?_
    rw [dist_eq_norm]
    exact (hproj x hx).trans (by linarith)
  have hcont : ContinuousOn (fun x ↦ |f x - f (V.starProjection x)|) K :=
    ContinuousOn.abs (hf.sub (hf.comp V.starProjection.continuous.continuousOn hPK))
  exact ⟨hpt, sSup_image_lt_of_forall_lt hK hcont (by linarith) hpt⟩

end MetricEntropyCorollary

/-! ### Counterexample for Direct Composition $f(P x)$ -/

section CorollaryCounterexample

/-- First counterexample point $a = (1/2, 0) \in \mathbb{R}^2$. -/
def counterexamplePtA : HilbertProd ℝ 2 :=
  singleCLM 0 (1 / 2 : ℝ)

/-- Second counterexample point $b = (0, 1/2) \in \mathbb{R}^2$. -/
def counterexamplePtB : HilbertProd ℝ 2 :=
  singleCLM 1 (1 / 2 : ℝ)

/-- The two-point compact subset $K = \{a, b\} \subset \mathbb{R}^2$. -/
def counterexampleCompactSet : Set (HilbertProd ℝ 2) :=
  {counterexamplePtA, counterexamplePtB}

/-- The continuous function $f(z) = 8(\|z\|^2 - 1/4)$ on $\mathbb{R}^2$, which vanishes identically
on $K = \{a, b\}$. -/
def counterexampleFunction (z : HilbertProd ℝ 2) : ℝ :=
  8 * (‖z‖ ^ 2 - 1 / 4)

private lemma norm_sq_counterexamplePtA : ‖counterexamplePtA‖ ^ 2 = 1 / 4 := by
  rw [hilbertProd_norm_sq, Fin.sum_univ_two]
  simp [counterexamplePtA]
  norm_num

private lemma norm_sq_counterexamplePtB : ‖counterexamplePtB‖ ^ 2 = 1 / 4 := by
  rw [hilbertProd_norm_sq, Fin.sum_univ_two]
  simp [counterexamplePtB]
  norm_num

private lemma dist_counterexamplePtA_PtB_lt_one :
    dist counterexamplePtA counterexamplePtB < 1 := by
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, hilbertProd_norm_sq,
    Fin.sum_univ_two]
  simp [counterexamplePtA, counterexamplePtB]
  norm_num

private lemma counterexampleFunction_eq_zero_of_mem {x : HilbertProd ℝ 2}
    (hx : x ∈ counterexampleCompactSet) :
    counterexampleFunction x = 0 := by
  rcases hx with rfl | rfl
  · simp [counterexampleFunction, norm_sq_counterexamplePtA]
  · simp [counterexampleFunction, norm_sq_counterexamplePtB]

private lemma internalOpenCoveringNumber_counterexampleCompactSet :
    Metric.internalOpenCoveringNumber counterexampleCompactSet 1 = 1 := by
  classical
  have hsub : (({counterexamplePtA} : Finset (HilbertProd ℝ 2)) : Set (HilbertProd ℝ 2)) ⊆
      counterexampleCompactSet := by
    intro x hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact Or.inl rfl
  have hcov : counterexampleCompactSet ⊆
      ⋃ z ∈ ({counterexamplePtA} : Finset (HilbertProd ℝ 2)), Metric.ball z 1 := by
    intro x hx
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Metric.mem_ball]
    rcases hx with rfl | rfl
    · simp
    · rw [dist_comm]
      exact dist_counterexamplePtA_PtB_lt_one
  have hle : Metric.internalOpenCoveringNumber counterexampleCompactSet 1 ≤ 1 := by
    simpa using Metric.internalOpenCoveringNumber_le_card_of_cover hsub hcov
  have hpos : 0 < Metric.internalOpenCoveringNumber counterexampleCompactSet 1 :=
    Metric.internalOpenCoveringNumber_pos_iff.mpr ⟨counterexamplePtA, Or.inl rfl⟩
  have hge : 1 ≤ Metric.internalOpenCoveringNumber counterexampleCompactSet 1 :=
    Order.one_le_iff_pos.mpr hpos
  exact le_antisymm hle hge

private lemma starProjection_congr_eq {V₁ V₂ : Submodule ℝ (HilbertProd ℝ 2)}
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection] (hV : V₁ = V₂)
    (x : HilbertProd ℝ 2) :
    V₁.starProjection x = V₂.starProjection x := by
  subst hV
  rfl

private lemma sum_norm_sq_starProjection_le_quarter
    (V : Submodule ℝ (HilbertProd ℝ 2)) [V.HasOrthogonalProjection]
    (hdim : Module.finrank ℝ V ≤ 1) :
    ‖V.starProjection counterexamplePtA‖ ^ 2 +
      ‖V.starProjection counterexamplePtB‖ ^ 2 ≤ 1 / 4 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim with h0 | h1
  · have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [starProjection_congr_eq hVbot, starProjection_congr_eq hVbot]
    simp [Submodule.starProjection_bot]
  · let b := stdOrthonormalBasis ℝ V
    let idx : Fin (Module.finrank ℝ V) := ⟨0, by omega⟩
    let v : HilbertProd ℝ 2 := (b idx : HilbertProd ℝ 2)
    have hv_norm : ‖v‖ = 1 := by
      change ‖(b idx : V)‖ = 1
      exact b.norm_eq_one idx
    have hv_mem : v ∈ V := (b idx).2
    have hspan_le : (ℝ ∙ v) ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv_norm
      norm_num at hv_norm
    have hspan_eq : (ℝ ∙ v) = V := by
      refine Submodule.eq_of_le_of_finrank_eq hspan_le ?_
      rw [finrank_span_singleton hv_ne, h1]
    have hPa : V.starProjection counterexamplePtA = ⟪v, counterexamplePtA⟫ • v := by
      rw [starProjection_congr_eq hspan_eq.symm]
      exact Submodule.starProjection_unit_singleton ℝ hv_norm counterexamplePtA
    have hPb : V.starProjection counterexamplePtB = ⟪v, counterexamplePtB⟫ • v := by
      rw [starProjection_congr_eq hspan_eq.symm]
      exact Submodule.starProjection_unit_singleton ℝ hv_norm counterexamplePtB
    have hinnerA : ⟪v, counterexamplePtA⟫ = v 0 / 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [counterexamplePtA]
      ring
    have hinnerB : ⟪v, counterexamplePtB⟫ = v 1 / 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [counterexamplePtB]
      ring
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [hilbertProd_norm_sq, Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    rw [hPa, hPb, norm_smul, norm_smul, hv_norm, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, hinnerA, hinnerB]
    linarith

/-- **Counterexample to literal direct composition $f(P x)$ in the Section 3 Corollary**
(`colt2026-sample.tex:220-231`):
With $H = \mathbb{R}$, $n = 2$, $K = \{(1/2, 0), (0, 1/2)\} \subset H^2$,
$f(z) = 8(\|z\|^2 - 1/4)$, $\varepsilon = 3$, and $\delta = 3$:
1. $K$ is compact and nonempty, $f$ is continuous on $H^2$, and $\delta = 3$ satisfies Step 1
   on $K$ ($\forall x, x' \in K, \mathrm{dist}\,x\,x' < \delta \implies
   |f(x) - f(x')| = 0 < \varepsilon/3 = 1$).
2. The covering number is $\mathcal{N}(K, \delta/3) = 1$.
3. Yet for **every** subspace $V \subset H^2$ with $\dim V \le \mathcal{N}(K, \delta/3)$ and
   orthogonal projector $P = V.\mathrm{starProjection}$, there exists $x \in K$ with
   $|f(x) - f(P x)| \ge \varepsilon / 3$, so $\sup_{x \in K} |f(x) - f(P x)| < \varepsilon / 3$
   does not hold. -/
theorem corollary_direct_composition_counterexample :
    let K := counterexampleCompactSet
    let f := counterexampleFunction
    let ε : ℝ := 3
    let δ : ℝ := 3
    IsCompact K ∧
      K.Nonempty ∧
      Continuous f ∧
      (∀ x ∈ K, ∀ x' ∈ K, dist x x' < δ → |f x - f x'| < ε / 3) ∧
      Metric.internalOpenCoveringNumber K (δ / 3) = 1 ∧
      ∀ (V : Submodule ℝ (HilbertProd ℝ 2)) [V.HasOrthogonalProjection],
        (Module.finrank ℝ V : ℕ∞) ≤ Metric.internalOpenCoveringNumber K (δ / 3) →
        (∃ x ∈ K, ε / 3 ≤ |f x - f (V.starProjection x)|) ∧
        ¬ (sSup ((fun x ↦ |f x - f (V.starProjection x)|) '' K) < ε / 3) := by
  intro K f ε δ
  have hK : IsCompact K := ((Set.finite_singleton _).insert _).isCompact
  have hKne : K.Nonempty := ⟨counterexamplePtA, Or.inl rfl⟩
  have hfcont : Continuous f := by
    unfold f counterexampleFunction
    fun_prop
  have hstep1 : ∀ x ∈ K, ∀ x' ∈ K, dist x x' < δ → |f x - f x'| < ε / 3 := by
    intro x hx x' hx' _
    dsimp only [f]
    rw [counterexampleFunction_eq_zero_of_mem hx, counterexampleFunction_eq_zero_of_mem hx']
    norm_num [ε]
  have hcovNum : Metric.internalOpenCoveringNumber K (δ / 3) = 1 := by
    simpa [K, δ] using internalOpenCoveringNumber_counterexampleCompactSet
  refine ⟨hK, hKne, hfcont, hstep1, hcovNum, ?_⟩
  intro V _ hdim
  rw [hcovNum] at hdim
  have hdimNat : Module.finrank ℝ V ≤ 1 := by exact_mod_cast hdim
  have hsum_le := sum_norm_sq_starProjection_le_quarter V hdimNat
  have hPa_le : ‖V.starProjection counterexamplePtA‖ ^ 2 ≤ 1 / 4 := by
    have hle := Submodule.norm_starProjection_apply_le V counterexamplePtA
    have hsq := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle
    rwa [norm_sq_counterexamplePtA] at hsq
  have hPb_le : ‖V.starProjection counterexamplePtB‖ ^ 2 ≤ 1 / 4 := by
    have hle := Submodule.norm_starProjection_apply_le V counterexamplePtB
    have hsq := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle
    rwa [norm_sq_counterexamplePtB] at hsq
  have hex : ∃ x ∈ K, ε / 3 ≤ |f x - f (V.starProjection x)| := by
    by_cases hA : ‖V.starProjection counterexamplePtA‖ ^ 2 ≤ 1 / 8
    · refine ⟨counterexamplePtA, Or.inl rfl, ?_⟩
      have hfA : f counterexamplePtA = 0 := counterexampleFunction_eq_zero_of_mem (Or.inl rfl)
      rw [hfA, zero_sub, abs_neg]
      unfold f counterexampleFunction
      rw [abs_of_nonpos (by linarith)]
      linarith
    · refine ⟨counterexamplePtB, Or.inr rfl, ?_⟩
      have hB : ‖V.starProjection counterexamplePtB‖ ^ 2 ≤ 1 / 8 := by linarith
      have hfB : f counterexamplePtB = 0 := counterexampleFunction_eq_zero_of_mem (Or.inr rfl)
      rw [hfB, zero_sub, abs_neg]
      unfold f counterexampleFunction
      rw [abs_of_nonpos (by linarith)]
      linarith
  refine ⟨hex, ?_⟩
  intro hsup_lt
  obtain ⟨x, hxK, hxge⟩ := hex
  have hbdd : BddAbove ((fun x ↦ |f x - f (V.starProjection x)|) '' K) :=
    (hK.image (Continuous.abs (hfcont.sub (hfcont.comp V.starProjection.continuous)))).bddAbove
  have hle_sup : |f x - f (V.starProjection x)| ≤
      sSup ((fun x ↦ |f x - f (V.starProjection x)|) '' K) :=
    le_csSup hbdd ⟨x, hxK, rfl⟩
  linarith

end CorollaryCounterexample

/-! ### Section 4.1: Riesz inner-product measurements and integral functionals on $L^2(0, 1)$ -/

section ApplicationsL2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ}

/-- **Riesz inner-product representation of Theorem 1** (`colt2026-sample.tex:245-249`):
On a complete real Hilbert space $H$, for any compact set $K \subset H^n$, any function
$f : H^n \to \mathbb{R}$ continuous on $K$, and any $\varepsilon > 0$, there exist
$r \in \mathbb{N}$, measurement vectors $h_{ji} \in H$, and continuous scalar nonlinearities
$\zeta_j : \mathbb{R} \to \mathbb{R}$ such that
$\sup_{x \in K} |f(x) - \sum_{j=1}^r \zeta_j(\sum_{i=1}^n \langle x_i, h_{ji}\rangle_H)| <
\varepsilon$. -/
theorem riesz_inner_product_approximation {K : Set (HilbertProd H n)} (hK : IsCompact K)
    {f : HilbertProd H n → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (h : Fin r → Fin n → H) (ζ : Fin r → ℝ → ℝ),
      (∀ j, Continuous (ζ j)) ∧
      (∀ x ∈ K, |f x - innerMeasurementModel h ζ x| < ε) ∧
      sSup ((fun x ↦ |f x - innerMeasurementModel h ζ x|) '' K) < ε := by
  obtain ⟨r, φ, ζ, hζcont, hpt, hsup⟩ :=
    theorem1_approximation_on_compact_set hK hf hε
  let h : Fin r → Fin n → H := fun j i ↦ (InnerProductSpace.toDual ℝ H).symm (φ j i)
  have heq : scalarMeasurementModel φ ζ = innerMeasurementModel h ζ :=
    scalarMeasurementModel_eq_innerMeasurementModel φ ζ
  rw [heq] at hpt hsup
  exact ⟨r, h, ζ, hζcont, hpt, hsup⟩

/-- The canonical real Hilbert space $L^2(0, 1)$ of square-integrable functions on $(0, 1)$
(`colt2026-sample.tex:239`). -/
abbrev L2UnitInterval : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- The integral-type functional $f(u, v) = \int_0^1 \Phi(u(x), v(x))\,dx$ on $L^2(0, 1)^2$
(`colt2026-sample.tex:241`). -/
def l2IntegralFunctional (Φ : ℝ × ℝ → ℝ) (uv : HilbertProd L2UnitInterval 2) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, Φ (uv 0 x, uv 1 x)

theorem l2IntegralFunctional_def (Φ : ℝ × ℝ → ℝ) (uv : HilbertProd L2UnitInterval 2) :
    l2IntegralFunctional Φ uv = ∫ x in Set.Ioo (0 : ℝ) 1, Φ (uv 0 x, uv 1 x) := by
  rfl

/-- The inner product on $L^2(0, 1)$ is given by $\langle u, h\rangle = \int_0^1 u(x)\,h(x)\,dx$
(`colt2026-sample.tex:249`). -/
theorem l2UnitInterval_inner_eq_integral (u h : L2UnitInterval) :
    ⟪u, h⟫ = ∫ x in Set.Ioo (0 : ℝ) 1, u x * h x := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- **Section 4.1 Application (Integral-type functionals on $L^2(0, 1)$)**
(`colt2026-sample.tex:238-250`):
Let $H = L^2(0, 1)$ and $n = 2$. For any compact set $K \subset H^2$, any function
$\Phi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ (in particular any continuous $\Phi$) such
that the integral functional $f(u, v) = \int_0^1 \Phi(u(x), v(x))\,dx$ is continuous on $K$, and
any $\varepsilon > 0$, there exist $r \in \mathbb{N}$, elements $h_{j1}, h_{j2} \in L^2(0, 1)$,
and continuous scalar nonlinearities $\zeta_j : \mathbb{R} \to \mathbb{R}$ such that
$\sup_{(u, v) \in K} |f(u, v) - \sum_{j=1}^r \zeta_j(\langle u, h_{j1}\rangle +
\langle v, h_{j2}\rangle)| < \varepsilon$. -/
theorem application_l2_integral_functional {K : Set (HilbertProd L2UnitInterval 2)}
    (hK : IsCompact K) {Φ : ℝ × ℝ → ℝ}
    (hf : ContinuousOn (l2IntegralFunctional Φ) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (h₁ h₂ : Fin r → L2UnitInterval) (ζ : Fin r → ℝ → ℝ),
      (∀ j, Continuous (ζ j)) ∧
      (∀ uv ∈ K,
        |l2IntegralFunctional Φ uv -
          ∑ j : Fin r, ζ j (⟪uv 0, h₁ j⟫ + ⟪uv 1, h₂ j⟫)| < ε) ∧
      sSup ((fun uv ↦
        |l2IntegralFunctional Φ uv -
          ∑ j : Fin r, ζ j (⟪uv 0, h₁ j⟫ + ⟪uv 1, h₂ j⟫)|) '' K) < ε := by
  obtain ⟨r, h, ζ, hζcont, hpt, hsup⟩ :=
    riesz_inner_product_approximation hK hf hε
  refine ⟨r, fun j ↦ h j 0, fun j ↦ h j 1, ζ, hζcont, ?_, ?_⟩
  · intro uv huv
    simpa [innerMeasurementModel_apply, Fin.sum_univ_two] using hpt uv huv
  · have heq :
        (fun uv : HilbertProd L2UnitInterval 2 ↦
          |l2IntegralFunctional Φ uv -
            ∑ j : Fin r, ζ j (⟪uv 0, h j 0⟫ + ⟪uv 1, h j 1⟫)|) =
        (fun uv ↦ |l2IntegralFunctional Φ uv - innerMeasurementModel h ζ uv|) := by
      ext uv
      simp [innerMeasurementModel_apply, Fin.sum_univ_two]
    rw [heq]
    exact hsup

end ApplicationsL2

/-! ### Section 4.3: Density of the Kolmogorov--Arnold Network (KAN) model class -/

section KANDensity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

/-- **Section 4.3 (Density of the two-layer KAN model class in $C(K)$)**
(`colt2026-sample.tex:254-262`):
For any compact set $K \subset H^n$, the class `kanModelSet K` of two-layer networks with
continuous linear input edge measurements $\varphi_{ji} \in H^*$ and continuous hidden scalar
nonlinearities $\zeta_j \in C(\mathbb{R}, \mathbb{R})$ is dense in $C(K, \mathbb{R})$. -/
theorem kan_model_class_dense {K : Set (HilbertProd H n)} [CompactSpace K] :
    Dense (kanModelSet K) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨r, φ, ζ, -, hnorm⟩ := theorem1_approximation_continuousMap f hε
  refine ⟨scalarMeasurementContinuousMap K φ ζ, ?_, mem_kanModelSet_iff.mpr ⟨r, φ, ζ, rfl⟩⟩
  rwa [Metric.mem_ball, dist_comm, dist_eq_norm]

end KANDensity

end Papers.arxiv_2602_03290

end
