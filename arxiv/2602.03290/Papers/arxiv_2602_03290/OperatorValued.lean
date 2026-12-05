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

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.PartitionOfUnity
public import Papers.arxiv_2602_03290.MetricEntropyAndApplications

/-!
# Operator-Valued Finite-Rank Extension and Applications to Computer Vision and AI

This module formalizes Appendices A, B, and C of `arXiv:2602.03290v1`:

1. **Appendix A (Operator-valued extension, Theorem 2)**:
   - **Step 1 (Finite-dimensional approximation of the range)**: finite $\varepsilon/3$-covering
     $\{y^{(1)}, \dots, y^{(m)}\} \subset f(K)$ of the compact image $f(K) \subset Y$, spanning a
     finite-dimensional subspace $W = \mathrm{span}\{y^{(1)}, \dots, y^{(m)}\} \subseteq Y$ with
     $\dim W \le m$.
   - **Step 2 (Reduce to a $\mathbb{R}^d$-valued map)**: continuous partition of unity
     $\{\psi_k\}_{k=1}^m$ on $f(K)$ subordinate to $\{B_Y(y^{(k)}, \varepsilon/3)\}_{k=1}^m$,
     yielding $\widetilde{P}(z) = \sum_{k=1}^m \psi_k(z)\,y^{(k)} \in W$ with
     $\|z - \widetilde{P}(z)\|_Y < \varepsilon/3$ for all $z \in f(K)$.
   - **Steps 3--4 (Coordinate approximation via Theorem 1 and lift back to $Y$)**: applying
     Theorem 1 to each coordinate of $F = q \circ \widetilde{P} \circ f : K \to \mathbb{R}^d$ and
     lifting via $i \circ q^{-1}$ to obtain a finite-rank two-stage approximant
     $g(x) = \sum_{j=1}^r \zeta_j\bigl(\sum_{i=1}^n \varphi_{ji}(x_i)\bigr)\,y_j$ with
     $\sup_{x \in K} \|f(x) - g(x)\|_Y < \varepsilon$ and $g(K) \subseteq W$.
2. **Appendix B (Application of Theorem 2 to computer vision and imaging)**:
   - Specialization to $H = Y = L^2(\Omega)$ for $\Omega \subseteq \mathbb{R}^2$ and $n = 1$.
3. **Appendix C (Application of Theorem 2 to artificial intelligence)**:
   - Specialization to operator-learning maps $f : K \to Y$ on compact subsets
     $K \subset L^2(\Omega)$ with $n = 1$ and general Banach (or normed) codomain $Y$.
4. **Intended-domain non-vacuity witnesses**:
   - Concrete infinite-dimensional Hilbert-space ($L^2(0, 1)^2$ and $L^2((0, 1)^2)$) witnesses
     verifying joint satisfiability of the main theorem and application hypotheses.

## Main declarations

* `Papers.arxiv_2602_03290.operator_step1_range_cover`: Step 1 finite $\varepsilon/3$-cover of
  $f(K)$ and finite-dimensional span $W \subseteq Y$.
* `Papers.arxiv_2602_03290.operator_step2_partition_of_unity`: Step 2 continuous
  partition-of-unity map $\widetilde{P} : Y \to W$ approximating the identity on $f(K)$ within
  $\varepsilon/3$.
* `Papers.arxiv_2602_03290.theorem2_finite_rank_approximation`: Theorem 2 (Finite-rank
  approximation of $Y$-valued maps) for $f : H^n \to Y$ continuous on compact $K \subset H^n$.
* `Papers.arxiv_2602_03290.theorem2_finite_rank_approximation_continuousMap`: Theorem 2 in
  bundled $C(K, Y)$ norm form.
* `Papers.arxiv_2602_03290.theorem2_single_input`: Single-input ($n = 1$) specialization of
  Theorem 2 for $K \subset H$.
* `Papers.arxiv_2602_03290.L2ImageSpace` and
  `Papers.arxiv_2602_03290.application_computer_vision_l2`: Appendix B application to
  image-to-image maps on $L^2(\Omega)$ ($\Omega \subseteq \mathbb{R}^2$).
* `Papers.arxiv_2602_03290.L2MeasureSpace` and
  `Papers.arxiv_2602_03290.application_ai_operator_learning`: Appendix C application to operator
  learning from $L^2(\Omega, \mu)$ to a Banach space $Y$.
* `Papers.arxiv_2602_03290.nonvacuity_l2_integral_functional` and
  `Papers.arxiv_2602_03290.nonvacuity_operator_valued_l2`: infinite-dimensional non-vacuity
  witnesses on $L^2(0, 1)^2$ and $L^2((0, 1)^2)$.

## Source correspondence

* Appendix A, Theorem 2 (Finite-rank approximation of $Y$-valued maps)
  (`colt2026-sample.tex:303-374`)
* Appendix B, Application of Theorem 2 to computer vision and imaging
  (`colt2026-sample.tex:376-386`)
* Appendix C, Application of Theorem 2 to artificial intelligence
  (`colt2026-sample.tex:388-400`)

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_03290

open Set Filter Topology Metric ContinuousMap Submodule MeasureTheory
open scoped RealInnerProductSpace

/-! ### Appendix A: Operator-valued extension (Theorem 2) -/

section OperatorValuedSteps

variable {H Y : Type*} [NormedAddCommGroup H] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

/-- **Appendix A, Step 1 (Finite-dimensional approximation of the range)**
(`colt2026-sample.tex:325-331`):
Given a compact set $K \subset H^n$, a map $f : H^n \to Y$ continuous on $K$, and
$\varepsilon > 0$, there exist $m \in \mathbb{N}$ and points $y^{(1)}, \dots, y^{(m)} \in f(K)$
covering $f(K)$ by open balls $B_Y(y^{(k)}, \varepsilon/3)$ such that
$W = \mathrm{span}_{\mathbb{R}}\{y^{(1)}, \dots, y^{(m)}\} \subseteq Y$ is finite-dimensional
with $\dim W \le m$. -/
theorem operator_step1_range_cover {K : Set (HilbertProd H n)} (hK : IsCompact K)
    {f : HilbertProd H n → Y} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (pts : Fin m → Y),
      (∀ k, pts k ∈ f '' K) ∧
      (∀ z ∈ f '' K, ∃ k : Fin m, ‖z - pts k‖ < ε / 3) ∧
      FiniteDimensional ℝ (Submodule.span ℝ (Set.range pts)) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range pts)) ≤ m := by
  classical
  have hfK : IsCompact (f '' K) := hK.image_of_continuousOn hf
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨N, hNK, hcov⟩ := hfK.elim_nhds_subcover (fun z ↦ Metric.ball z (ε / 3))
    (fun z _ ↦ Metric.ball_mem_nhds z hε3)
  let m := N.card
  let e : Fin m ≃ N := N.equivFin.symm
  let pts : Fin m → Y := fun k ↦ (e k).1
  have hptsMem : ∀ k, pts k ∈ f '' K := fun k ↦ hNK _ (e k).2
  have hptsCov : ∀ z ∈ f '' K, ∃ k : Fin m, ‖z - pts k‖ < ε / 3 := by
    intro z hz
    have hzU := hcov hz
    rw [Set.mem_iUnion₂] at hzU
    obtain ⟨w, hwN, hzw⟩ := hzU
    refine ⟨e.symm ⟨w, hwN⟩, ?_⟩
    have he : pts (e.symm ⟨w, hwN⟩) = w := by simp [pts]
    rw [he, ← dist_eq_norm]
    exact Metric.mem_ball.mp hzw
  have hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range pts)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range pts)
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range pts)) ≤ m := by
    refine (finrank_span_le_card (Set.range pts)).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  exact ⟨m, pts, hptsMem, hptsCov, hfd, hdim⟩

/-- **Appendix A, Step 2 (Reduce to a finite-dimensional map via partition of unity)**
(`colt2026-sample.tex:333-349`):
Given a compact set $K \subset H^n$, $f : H^n \to Y$ continuous on $K$, $\varepsilon > 0$, and
an $\varepsilon/3$-cover $y^{(1)}, \dots, y^{(m)} \in f(K)$, there exists a continuous partition
of unity $\{\psi_k\}_{k=1}^m$ on $f(K)$ subordinate to $\{B_Y(y^{(k)}, \varepsilon/3)\}_{k=1}^m$
such that $\widetilde{P}(z) = \sum_{k=1}^m \psi_k(z)\,y^{(k)}$ lies in
$W = \mathrm{span}_{\mathbb{R}}\{y^{(1)}, \dots, y^{(m)}\}$ and satisfies
$\|z - \widetilde{P}(z)\|_Y < \varepsilon/3$ for all $z \in f(K)$ and
$\sup_{x \in K} \|f(x) - \widetilde{P}(f(x))\|_Y < \varepsilon/3$. -/
theorem operator_step2_partition_of_unity {K : Set (HilbertProd H n)} (hK : IsCompact K)
    {f : HilbertProd H n → Y} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (pts : Fin m → Y) (hcov : ∀ z ∈ f '' K, ∃ k : Fin m, ‖z - pts k‖ < ε / 3) :
    ∃ ψ : Fin m → C(Y, ℝ),
      (∀ k z, 0 ≤ ψ k z) ∧
      (∀ z ∈ f '' K, ∑ k : Fin m, ψ k z = 1) ∧
      (∀ k, tsupport (ψ k) ⊆ Metric.ball (pts k) (ε / 3)) ∧
      (∀ z, ∑ k : Fin m, ψ k z • pts k ∈ Submodule.span ℝ (Set.range pts)) ∧
      (∀ z ∈ f '' K, ‖z - ∑ k : Fin m, ψ k z • pts k‖ < ε / 3) ∧
      sSup ((fun x ↦ ‖f x - ∑ k : Fin m, ψ k (f x) • pts k‖) '' K) < ε / 3 := by
  have hfK : IsCompact (f '' K) := hK.image_of_continuousOn hf
  let U : Fin m → Set Y := fun k ↦ Metric.ball (pts k) (ε / 3)
  have hUopen : ∀ k, IsOpen (U k) := fun k ↦ Metric.isOpen_ball
  have hfKcov : f '' K ⊆ ⋃ k : Fin m, U k := by
    intro z hz
    obtain ⟨k, hzk⟩ := hcov z hz
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rwa [Metric.mem_ball, dist_eq_norm]
  obtain ⟨ρ, hρsub⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    hfK.isClosed U hUopen (locallyFinite_of_finite _) hfKcov
  have hρsum : ∀ z ∈ f '' K, ∑ k : Fin m, ρ k z = 1 := by
    intro z hz
    simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hz
  have hmemW : ∀ z, ∑ k : Fin m, ρ k z • pts k ∈ Submodule.span ℝ (Set.range pts) := by
    intro z
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨k, rfl⟩
  have happrox : ∀ z ∈ f '' K, ‖z - ∑ k : Fin m, ρ k z • pts k‖ < ε / 3 := by
    intro z hz
    have hsum1 : ∑ k : Fin m, ρ k z = 1 := hρsum z hz
    have hrewrite :
        z - ∑ k : Fin m, ρ k z • pts k = ∑ k : Fin m, ρ k z • (z - pts k) := by
      calc
        z - ∑ k : Fin m, ρ k z • pts k
          = (∑ k : Fin m, ρ k z) • z - ∑ k : Fin m, ρ k z • pts k := by
              rw [hsum1, one_smul]
        _ = ∑ k : Fin m, (ρ k z • z - ρ k z • pts k) := by
              rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        _ = ∑ k : Fin m, ρ k z • (z - pts k) := by
              refine Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
    rw [hrewrite]
    calc
      ‖∑ k : Fin m, ρ k z • (z - pts k)‖
        ≤ ∑ k : Fin m, ‖ρ k z • (z - pts k)‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, ρ k z * ‖z - pts k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg k z)]
      _ < ∑ k : Fin m, ρ k z * (ε / 3) := by
          obtain ⟨k₀, hk₀pos⟩ := ρ.exists_pos hz
          refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
          · by_cases hk0 : ρ k z = 0
            · simp [hk0]
            · have hkpos : 0 < ρ k z :=
                lt_of_le_of_ne (ρ.nonneg k z) (Ne.symm hk0)
              have hball : z ∈ Metric.ball (pts k) (ε / 3) :=
                hρsub k (subset_tsupport _ (Function.mem_support.mpr hk0))
              rw [Metric.mem_ball, dist_eq_norm] at hball
              exact mul_le_mul_of_nonneg_left (le_of_lt hball) (le_of_lt hkpos)
          · have hk₀ne : ρ k₀ z ≠ 0 := ne_of_gt hk₀pos
            have hball : z ∈ Metric.ball (pts k₀) (ε / 3) :=
              hρsub k₀ (subset_tsupport _ (Function.mem_support.mpr hk₀ne))
            rw [Metric.mem_ball, dist_eq_norm] at hball
            exact mul_lt_mul_of_pos_left hball hk₀pos
      _ = ε / 3 := by
          rw [← Finset.sum_mul, hsum1, one_mul]
  have hPcont : Continuous (fun z : Y ↦ ∑ k : Fin m, ρ k z • pts k) := by
    fun_prop
  have hcontErr : ContinuousOn (fun x ↦ ‖f x - ∑ k : Fin m, ρ k (f x) • pts k‖) K :=
    ContinuousOn.norm (hf.sub (hPcont.comp_continuousOn hf))
  have hpointK : ∀ x ∈ K, ‖f x - ∑ k : Fin m, ρ k (f x) • pts k‖ < ε / 3 :=
    fun x hx ↦ happrox (f x) ⟨x, hx, rfl⟩
  exact ⟨fun k ↦ ρ k, fun k z ↦ ρ.nonneg k z, hρsum, fun k ↦ hρsub k, hmemW, happrox,
    sSup_image_lt_of_forall_lt hK hcontErr (by linarith) hpointK⟩

end OperatorValuedSteps

section OperatorValuedExtension

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

/-- **Theorem 2 (Finite-rank approximation of $Y$-valued maps)**
(`colt2026-sample.tex:308-319`, proof `L321-374`):
Let $K \subset H^n$ be compact, let $Y$ be a real normed space (in particular any Banach space),
and let $f : H^n \to Y$ be continuous on $K$. Then for every $\varepsilon > 0$ there exist
$r \in \mathbb{N}$, vectors $y_1, \dots, y_r \in Y$, continuous linear functionals
$\varphi_{ji} \in H^*$, and continuous scalar functions $\zeta_j : \mathbb{R} \to \mathbb{R}$
such that the finite-rank map
$g(x_1, \dots, x_n) = \sum_{j=1}^r \zeta_j\bigl(\sum_{i=1}^n \varphi_{ji}(x_i)\bigr)\,y_j$
satisfies $\|f(x) - g(x)\|_Y < \varepsilon$ for all $x \in K$,
$\sup_{x \in K} \|f(x) - g(x)\|_Y < \varepsilon$, and $g(K)$ is contained in a finite-dimensional
subspace of $Y$. -/
theorem theorem2_finite_rank_approximation {K : Set (HilbertProd H n)} (hK : IsCompact K)
    {f : HilbertProd H n → Y} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (y : Fin r → Y) (φ : Fin r → Fin n → (H →L[ℝ] ℝ)) (ζ : Fin r → ℝ → ℝ),
      (∀ j, Continuous (ζ j)) ∧
      (∀ x ∈ K, ‖f x - banachMeasurementModel y φ ζ x‖ < ε) ∧
      sSup ((fun x ↦ ‖f x - banachMeasurementModel y φ ζ x‖) '' K) < ε ∧
      ∃ W : Submodule ℝ Y,
        FiniteDimensional ℝ W ∧
        banachMeasurementModel y φ ζ '' K ⊆ (W : Set Y) := by
  classical
  -- Step 1: Finite ε/3-cover of f(K) and finite-dimensional span W ⊆ Y
  obtain ⟨m, pts, -, hcov, hfdW, -⟩ := operator_step1_range_cover hK hf hε
  let W : Submodule ℝ Y := Submodule.span ℝ (Set.range pts)
  have : FiniteDimensional ℝ W := hfdW
  -- Step 2: Partition of unity on f(K) yielding P̃ : Y → W
  obtain ⟨ψ, -, -, -, hmemW, hPapprox, -⟩ :=
    operator_step2_partition_of_unity hK hf hε pts hcov
  let Ptilde : Y → W := fun z ↦ ⟨∑ k : Fin m, ψ k z • pts k, hmemW z⟩
  have hPtilde_cont : Continuous Ptilde := by
    refine Continuous.subtype_mk ?_ hmemW
    fun_prop
  -- Linear isomorphism q : W ≃L[ℝ] (Fin d → ℝ) and inclusion i : W →L[ℝ] Y
  let d : ℕ := Module.finrank ℝ W
  let b : Module.Basis (Fin d) ℝ W := Module.finBasis ℝ W
  let q : W ≃L[ℝ] (Fin d → ℝ) := b.equivFun.toContinuousLinearEquiv
  let incl : W →L[ℝ] Y := W.subtypeL
  by_cases hd0 : d = 0
  · -- Degenerate case W = ⊥: P̃(f(x)) = 0, so r = 0 (g = 0) already gives error < ε/3 < ε
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hd0
    have hzero : ∀ x ∈ K, ‖f x - banachMeasurementModel Fin.elim0 Fin.elim0 Fin.elim0 x‖ < ε := by
      intro x hx
      have hP0 : (Ptilde (f x) : Y) = 0 := by
        have hmem : (Ptilde (f x) : Y) ∈ (⊥ : Submodule ℝ Y) := hWbot ▸ (Ptilde (f x)).2
        simpa using hmem
      have hlt : ‖f x - (Ptilde (f x) : Y)‖ < ε / 3 := hPapprox (f x) ⟨x, hx, rfl⟩
      rw [hP0] at hlt
      have hmod0 : banachMeasurementModel (H := H) (Y := Y) (n := n)
          Fin.elim0 Fin.elim0 Fin.elim0 x = 0 := by
        simp [banachMeasurementModel_apply]
      rw [hmod0]
      linarith
    have hcontErr :
        ContinuousOn (fun x ↦ ‖f x - banachMeasurementModel Fin.elim0 Fin.elim0 Fin.elim0 x‖) K :=
      ContinuousOn.norm
        (hf.sub (continuous_banachMeasurementModel _ _ _ (fun j ↦ j.elim0)).continuousOn)
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, hzero,
      sSup_image_lt_of_forall_lt hK hcontErr hε hzero,
      Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → Y)),
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _),
      banachMeasurementModel_image_subset_span _ _ _ K⟩
  · -- Non-degenerate case d > 0: apply Theorem 1 to each coordinate F_ℓ and lift via incl ∘ q⁻¹
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    let eBasis : Fin d → Y := fun ℓ ↦ incl (q.symm (Pi.single ℓ (1 : ℝ)))
    have hlift_eq : ∀ u : Fin d → ℝ, incl (q.symm u) = ∑ ℓ : Fin d, u ℓ • eBasis ℓ := by
      intro u
      have hu : u = ∑ ℓ : Fin d, u ℓ • Pi.single (M := fun _ : Fin d ↦ ℝ) ℓ (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      simp [eBasis, map_sum, map_smul]
    -- Show ‖incl‖ > 0 and ‖q.symm‖ > 0 (so the exact accuracy ε / (3 * ‖q⁻¹‖ * ‖i‖ * d) > 0)
    let l0 : Fin d := ⟨0, hd_pos⟩
    have hq_symm_pos : 0 < ‖q.symm.toContinuousLinearMap‖ := by
      have hv_ne : q.symm (Pi.single l0 (1 : ℝ)) ≠ 0 := by
        intro h0
        have h1 : (Pi.single l0 (1 : ℝ) : Fin d → ℝ) = 0 := by
          simpa using congrArg q h0
        have h2 : (1 : ℝ) = 0 := by
          simpa [Pi.single_eq_same] using congrFun h1 l0
        norm_num at h2
      have hle := q.symm.toContinuousLinearMap.le_opNorm (Pi.single l0 (1 : ℝ))
      have hv_pos : 0 < ‖q.symm (Pi.single l0 (1 : ℝ))‖ := norm_pos_iff.mpr hv_ne
      have hsingle_norm : ‖(Pi.single l0 (1 : ℝ) : Fin d → ℝ)‖ = 1 := by
        simp [Pi.norm_single]
      rw [hsingle_norm, mul_one] at hle
      exact lt_of_lt_of_le hv_pos hle
    have hincl_pos : 0 < ‖incl‖ := by
      let w0 : W := q.symm (Pi.single l0 (1 : ℝ))
      have hw0_ne : w0 ≠ 0 := by
        intro h0
        have h1 : (Pi.single l0 (1 : ℝ) : Fin d → ℝ) = 0 := by
          simpa [w0] using congrArg q h0
        have h2 : (1 : ℝ) = 0 := by
          simpa [Pi.single_eq_same] using congrFun h1 l0
        norm_num at h2
      have hle := incl.le_opNorm w0
      have hw0_pos : 0 < ‖w0‖ := norm_pos_iff.mpr hw0_ne
      have hincl_norm : ‖incl w0‖ = ‖w0‖ := rfl
      rw [hincl_norm] at hle
      nlinarith
    -- Step 3: Approximate each coordinate F_ℓ(x) = q(P̃(f(x)))_ℓ via Theorem 1
    let F : HilbertProd H n → Fin d → ℝ := fun x ↦ q (Ptilde (f x))
    let tol : ℝ := ε / (3 * ‖q.symm.toContinuousLinearMap‖ * ‖incl‖ * (d : ℝ))
    have htol_pos : 0 < tol := by
      dsimp [tol]
      positivity
    have hF_cont : ∀ ℓ : Fin d, ContinuousOn (fun x ↦ F x ℓ) K := by
      intro ℓ
      have h1 : ContinuousOn (fun x ↦ Ptilde (f x)) K :=
        hPtilde_cont.continuousOn.comp hf (mapsTo_univ _ _)
      have h2 : ContinuousOn F K := q.continuous.continuousOn.comp h1 (mapsTo_univ _ _)
      exact (continuous_apply ℓ).continuousOn.comp h2 (mapsTo_univ _ _)
    have hcoord : ∀ ℓ : Fin d,
        ∃ (rℓ : ℕ) (φℓ : Fin rℓ → Fin n → (H →L[ℝ] ℝ)) (ζℓ : Fin rℓ → ℝ → ℝ),
          (∀ j, Continuous (ζℓ j)) ∧
          (∀ x ∈ K, |F x ℓ - scalarMeasurementModel φℓ ζℓ x| < tol) := by
      intro ℓ
      obtain ⟨rℓ, φℓ, ζℓ, hζℓ, hptℓ, -⟩ :=
        theorem1_approximation_on_compact_set hK (hF_cont ℓ) htol_pos
      exact ⟨rℓ, φℓ, ζℓ, hζℓ, hptℓ⟩
    choose rCoord φCoord ζCoord hζCoord hptCoord using hcoord
    -- Step 4: Reindex the finite sigma type Σ ℓ, Fin (rCoord ℓ) into Fin r and lift back to Y
    let eIdx : (Σ ℓ : Fin d, Fin (rCoord ℓ)) ≃
        Fin (Fintype.card (Σ ℓ : Fin d, Fin (rCoord ℓ))) :=
      Fintype.equivFin _
    let r : ℕ := Fintype.card (Σ ℓ : Fin d, Fin (rCoord ℓ))
    let yVec : Fin r → Y := fun idx ↦ eBasis (eIdx.symm idx).1
    let φVec : Fin r → Fin n → (H →L[ℝ] ℝ) :=
      fun idx i ↦ φCoord (eIdx.symm idx).1 (eIdx.symm idx).2 i
    let ζVec : Fin r → ℝ → ℝ :=
      fun idx s ↦ ζCoord (eIdx.symm idx).1 (eIdx.symm idx).2 s
    have hζVec_cont : ∀ j : Fin r, Continuous (ζVec j) :=
      fun j ↦ hζCoord (eIdx.symm j).1 (eIdx.symm j).2
    let G : HilbertProd H n → Fin d → ℝ :=
      fun x ℓ ↦ scalarMeasurementModel (φCoord ℓ) (ζCoord ℓ) x
    have hg_eq_lift : ∀ x : HilbertProd H n,
        banachMeasurementModel yVec φVec ζVec x = incl (q.symm (G x)) := by
      intro x
      rw [hlift_eq (G x), banachMeasurementModel_apply]
      calc
        ∑ idx : Fin r, ζVec idx (∑ i : Fin n, φVec idx i (x i)) • yVec idx
          = ∑ p : Σ ℓ : Fin d, Fin (rCoord ℓ),
              ζCoord p.1 p.2 (∑ i : Fin n, φCoord p.1 p.2 i (x i)) • eBasis p.1 := by
              refine Fintype.sum_equiv eIdx.symm _ _ fun idx ↦ rfl
        _ = ∑ ℓ : Fin d,
              ∑ j : Fin (rCoord ℓ),
                ζCoord ℓ j (∑ i : Fin n, φCoord ℓ j i (x i)) • eBasis ℓ := by
              rw [Fintype.sum_sigma]
        _ = ∑ ℓ : Fin d, G x ℓ • eBasis ℓ := by
              refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
              rw [← Finset.sum_smul]
              simp [G, scalarMeasurementModel_apply]
    have heBasis_le : ∀ ℓ : Fin d, ‖eBasis ℓ‖ ≤ ‖incl‖ * ‖q.symm.toContinuousLinearMap‖ := by
      intro ℓ
      have h1 : ‖incl (q.symm (Pi.single ℓ (1 : ℝ)))‖ ≤
          ‖incl‖ * ‖q.symm (Pi.single ℓ (1 : ℝ))‖ := incl.le_opNorm _
      have h2 : ‖q.symm (Pi.single ℓ (1 : ℝ))‖ ≤
          ‖q.symm.toContinuousLinearMap‖ * ‖(Pi.single ℓ (1 : ℝ) : Fin d → ℝ)‖ :=
        q.symm.toContinuousLinearMap.le_opNorm _
      have h3 : ‖(Pi.single ℓ (1 : ℝ) : Fin d → ℝ)‖ = 1 := by simp [Pi.norm_single]
      rw [h3, mul_one] at h2
      calc
        ‖eBasis ℓ‖ ≤ ‖incl‖ * ‖q.symm (Pi.single ℓ (1 : ℝ))‖ := h1
        _ ≤ ‖incl‖ * ‖q.symm.toContinuousLinearMap‖ :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg incl)
    have hpoint : ∀ x ∈ K, ‖f x - banachMeasurementModel yVec φVec ζVec x‖ < ε := by
      intro x hx
      rw [hg_eq_lift x]
      have hstep2 : ‖f x - incl (Ptilde (f x))‖ < ε / 3 := hPapprox (f x) ⟨x, hx, rfl⟩
      have hP_eq : incl (Ptilde (f x)) = incl (q.symm (F x)) := by
        simp [F]
      have hstep4 : ‖incl (Ptilde (f x)) - incl (q.symm (G x))‖ < ε / 3 := by
        rw [hP_eq, ← map_sub, ← map_sub, hlift_eq (F x - G x)]
        calc
          ‖∑ ℓ : Fin d, (F x - G x) ℓ • eBasis ℓ‖
            ≤ ∑ ℓ : Fin d, ‖(F x - G x) ℓ • eBasis ℓ‖ := norm_sum_le _ _
          _ = ∑ ℓ : Fin d, |F x ℓ - G x ℓ| * ‖eBasis ℓ‖ := by
              refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, Pi.sub_apply]
          _ ≤ ∑ ℓ : Fin d, |F x ℓ - G x ℓ| * (‖incl‖ * ‖q.symm.toContinuousLinearMap‖) := by
              refine Finset.sum_le_sum fun ℓ _ ↦
                mul_le_mul_of_nonneg_left (heBasis_le ℓ) (abs_nonneg _)
          _ = ‖incl‖ * ‖q.symm.toContinuousLinearMap‖ * ∑ ℓ : Fin d, |F x ℓ - G x ℓ| := by
              rw [← Finset.sum_mul, mul_comm]
          _ < ‖incl‖ * ‖q.symm.toContinuousLinearMap‖ * ∑ _ℓ : Fin d, tol := by
              refine mul_lt_mul_of_pos_left ?_ (mul_pos hincl_pos hq_symm_pos)
              refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨l0⟩) fun ℓ _ ↦ ?_
              exact hptCoord ℓ x hx
          _ = ε / 3 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, tol]
              field_simp [ne_of_gt hincl_pos, ne_of_gt hq_symm_pos, ne_of_gt hd_real_pos]
      calc
        ‖f x - incl (q.symm (G x))‖
          = ‖(f x - incl (Ptilde (f x))) + (incl (Ptilde (f x)) - incl (q.symm (G x)))‖ := by
              abel_nf
        _ ≤ ‖f x - incl (Ptilde (f x))‖ + ‖incl (Ptilde (f x)) - incl (q.symm (G x))‖ :=
            norm_add_le _ _
        _ < ε / 3 + ε / 3 := add_lt_add hstep2 hstep4
        _ < ε := by linarith
    have hcontErr : ContinuousOn (fun x ↦ ‖f x - banachMeasurementModel yVec φVec ζVec x‖) K :=
      ContinuousOn.norm
        (hf.sub (continuous_banachMeasurementModel yVec φVec ζVec hζVec_cont).continuousOn)
    refine ⟨r, yVec, φVec, ζVec, hζVec_cont, hpoint,
      sSup_image_lt_of_forall_lt hK hcontErr hε hpoint,
      Submodule.span ℝ (Set.range yVec),
      FiniteDimensional.span_of_finite ℝ (Set.finite_range yVec),
      banachMeasurementModel_image_subset_span yVec φVec ζVec K⟩

/-- **Theorem 2 (Bundled $C(K, Y)$ formulation)** (`colt2026-sample.tex:308-319`):
For any compact subset $K \subset H^n$, real normed (in particular Banach) space $Y$, continuous
map $f \in C(K, Y)$, and $\varepsilon > 0$, there exists a finite-rank two-stage continuous map
$g \in C(K, Y)$ of the form
$g(x) = \sum_{j=1}^r \zeta_j\bigl(\sum_{i=1}^n \varphi_{ji}(x_i)\bigr)\,y_j$ with
$\|f - g\|_{C(K, Y)} < \varepsilon$ whose range $g(K)$ lies in a finite-dimensional subspace of
$Y$. -/
theorem theorem2_finite_rank_approximation_continuousMap {K : Set (HilbertProd H n)}
    [CompactSpace K] (f : C(K, Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (y : Fin r → Y) (φ : Fin r → Fin n → (H →L[ℝ] ℝ)) (ζ : Fin r → C(ℝ, ℝ)),
      let g : C(K, Y) :=
        ⟨fun x ↦ banachMeasurementModel y φ (fun j s ↦ ζ j s) x.1,
          (continuous_banachMeasurementModel y φ (fun j s ↦ ζ j s)
            (fun j ↦ (ζ j).continuous)).comp continuous_subtype_val⟩
      (∀ x : K, ‖f x - g x‖ < ε) ∧
      ‖f - g‖ < ε ∧
      ∃ W : Submodule ℝ Y, FiniteDimensional ℝ W ∧ Set.range g ⊆ (W : Set Y) := by
  classical
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let fExt : HilbertProd H n → Y := fun x ↦ if hx : x ∈ K then f ⟨x, hx⟩ else 0
  have hfExt_eq : ∀ x : K, fExt x.1 = f x := by
    intro x
    simp [fExt, x.2]
  have hfExt_cont : ContinuousOn fExt K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestrict : K.domRestrict fExt = f := by
      ext x
      exact hfExt_eq x
    rw [hrestrict]
    exact f.continuous
  obtain ⟨r, y, φ, ζ, hζcont, hpoint, -, W, hfdW, hsubW⟩ :=
    theorem2_finite_rank_approximation hK hfExt_cont hε
  let ζC : Fin r → C(ℝ, ℝ) := fun j ↦ ⟨ζ j, hζcont j⟩
  refine ⟨r, y, φ, ζC, ?_, ?_, W, hfdW, ?_⟩
  · intro x
    simpa [ζC, hfExt_eq x] using hpoint x.1 x.2
  · rw [ContinuousMap.norm_lt_iff _ hε]
    intro x
    simpa [ζC, hfExt_eq x] using hpoint x.1 x.2
  · rintro _ ⟨x, rfl⟩
    exact hsubW ⟨x.1, x.2, rfl⟩

/-- **Single-input ($n = 1$) specialization of Theorem 2** (`colt2026-sample.tex:382-385, 395-398`):
For a compact set $K \subset H$, a real normed (in particular Banach) space $Y$, a map
$f : H \to Y$ continuous on $K$, and $\varepsilon > 0$, there exist $r \in \mathbb{N}$,
output atoms $y_1, \dots, y_r \in Y$, continuous linear measurements $\varphi_1, \dots, \varphi_r
\in H^*$, and continuous scalar nonlinearities $\zeta_1, \dots, \zeta_r : \mathbb{R} \to \mathbb{R}$
such that $\sup_{x \in K} \|f(x) - \sum_{j=1}^r \zeta_j(\varphi_j(x))\,y_j\|_Y < \varepsilon$ and
the image of $K$ lies in a finite-dimensional subspace of $Y$. -/
theorem theorem2_single_input {K : Set H} (hK : IsCompact K)
    {f : H → Y} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (y : Fin r → Y) (φ : Fin r → (H →L[ℝ] ℝ)) (ζ : Fin r → ℝ → ℝ),
      (∀ j, Continuous (ζ j)) ∧
      (∀ x ∈ K, ‖f x - ∑ j : Fin r, ζ j (φ j x) • y j‖ < ε) ∧
      sSup ((fun x ↦ ‖f x - ∑ j : Fin r, ζ j (φ j x) • y j‖) '' K) < ε ∧
      ∃ W : Submodule ℝ Y,
        FiniteDimensional ℝ W ∧
        (fun x ↦ ∑ j : Fin r, ζ j (φ j x) • y j) '' K ⊆ (W : Set Y) := by
  let emb : H →L[ℝ] HilbertProd H 1 := singleCLM 0
  let proj : HilbertProd H 1 →L[ℝ] H := coordCLM 0
  have hK1 : IsCompact (emb '' K) := hK.image emb.continuous
  have hf1 : ContinuousOn (fun z : HilbertProd H 1 ↦ f (proj z)) (emb '' K) := by
    refine hf.comp proj.continuous.continuousOn ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [emb, proj, singleCLM_apply_same] using hx
  obtain ⟨r, y, φ1, ζ, hζcont, hpt1, -, W, hfdW, hsubW⟩ :=
    theorem2_finite_rank_approximation hK1 hf1 hε
  let φ : Fin r → (H →L[ℝ] ℝ) := fun j ↦ φ1 j 0
  have hmodel : ∀ x : H,
      banachMeasurementModel y φ1 ζ (emb x) = ∑ j : Fin r, ζ j (φ j x) • y j := by
    intro x
    simp [banachMeasurementModel_apply, emb, φ]
  have hpt : ∀ x ∈ K, ‖f x - ∑ j : Fin r, ζ j (φ j x) • y j‖ < ε := by
    intro x hx
    have h1 := hpt1 (emb x) ⟨x, hx, rfl⟩
    simpa [hmodel x, emb, proj, singleCLM_apply_same] using h1
  have hcontErr : ContinuousOn (fun x ↦ ‖f x - ∑ j : Fin r, ζ j (φ j x) • y j‖) K := by
    refine ContinuousOn.norm (hf.sub ?_)
    refine Continuous.continuousOn ?_
    fun_prop
  have himg : (fun x ↦ ∑ j : Fin r, ζ j (φ j x) • y j) '' K ⊆ (W : Set Y) := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [← hmodel x]
    exact hsubW ⟨emb x, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨r, y, φ, ζ, hζcont, hpt, sSup_image_lt_of_forall_lt hK hcontErr hε hpt, W, hfdW, himg⟩

end OperatorValuedExtension

/-! ### Appendices B and C: Applications to Computer Vision and Artificial Intelligence -/

section ApplicationsCVAndAI

/-- The canonical real Hilbert space $L^2(\Omega)$ for a planar image domain
$\Omega \subseteq \mathbb{R}^2$ (`colt2026-sample.tex:379`). -/
abbrev L2ImageSpace (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Ω)

/-- **Appendix B (Application of Theorem 2 to computer vision and imaging)**
(`colt2026-sample.tex:376-386`):
For an image domain $\Omega \subseteq \mathbb{R}^2$, a compact set $K \subset L^2(\Omega)$ of
admissible images, a continuous image-to-image map $f : L^2(\Omega) \to L^2(\Omega)$ on $K$, and
$\varepsilon > 0$, there exist $r \in \mathbb{N}$, output templates $y_1, \dots, y_r \in
L^2(\Omega)$, continuous linear measurements $\varphi_1, \dots, \varphi_r \in L^2(\Omega)^*$, and
continuous scalar nonlinearities $\zeta_1, \dots, \zeta_r : \mathbb{R} \to \mathbb{R}$ such that
$\sup_{x \in K} \|f(x) - \sum_{j=1}^r \zeta_j(\varphi_j(x))\,y_j\|_{L^2(\Omega)} < \varepsilon$
and the image of $K$ lies in a finite-dimensional subspace of $L^2(\Omega)$. -/
theorem application_computer_vision_l2 (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    {K : Set (L2ImageSpace Ω)} (hK : IsCompact K)
    {f : L2ImageSpace Ω → L2ImageSpace Ω} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (y : Fin r → L2ImageSpace Ω) (φ : Fin r → (L2ImageSpace Ω →L[ℝ] ℝ))
      (ζ : Fin r → ℝ → ℝ),
      (∀ j, Continuous (ζ j)) ∧
      (∀ x ∈ K, ‖f x - ∑ j : Fin r, ζ j (φ j x) • y j‖ < ε) ∧
      sSup ((fun x ↦ ‖f x - ∑ j : Fin r, ζ j (φ j x) • y j‖) '' K) < ε ∧
      ∃ W : Submodule ℝ (L2ImageSpace Ω),
        FiniteDimensional ℝ W ∧
        (fun x ↦ ∑ j : Fin r, ζ j (φ j x) • y j) '' K ⊆ (W : Set (L2ImageSpace Ω)) :=
  theorem2_single_input hK hf hε

/-- The canonical real Hilbert space $L^2(\Omega, \mu)$ on a measure space $(\Omega, \mu)$
(`colt2026-sample.tex:395`). -/
abbrev L2MeasureSpace {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) : Type _ :=
  MeasureTheory.Lp ℝ 2 μ

/-- **Appendix C (Application of Theorem 2 to artificial intelligence / operator learning)**
(`colt2026-sample.tex:388-400`):
For a measure space $(\Omega, \mu)$, a real normed (in particular Banach) space $Y$, a compact set
$K \subset L^2(\Omega, \mu)$, a map $f : L^2(\Omega, \mu) \to Y$ continuous on $K$, and
$\varepsilon > 0$, there exist $r \in \mathbb{N}$, output atoms $y_1, \dots, y_r \in Y$, continuous
linear encoders $\varphi_1, \dots, \varphi_r \in L^2(\Omega, \mu)^*$, and continuous scalar
nonlinearities $\zeta_1, \dots, \zeta_r : \mathbb{R} \to \mathbb{R}$ such that
$\sup_{x \in K} \|f(x) - \sum_{j=1}^r \zeta_j(\varphi_j(x))\,y_j\|_Y < \varepsilon$ and the
approximant takes values in a finite-dimensional subspace of $Y$. -/
theorem application_ai_operator_learning {Ω Y : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set (L2MeasureSpace μ)} (hK : IsCompact K)
    {f : L2MeasureSpace μ → Y} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (y : Fin r → Y) (φ : Fin r → (L2MeasureSpace μ →L[ℝ] ℝ))
      (ζ : Fin r → ℝ → ℝ),
      (∀ j, Continuous (ζ j)) ∧
      (∀ x ∈ K, ‖f x - ∑ j : Fin r, ζ j (φ j x) • y j‖ < ε) ∧
      sSup ((fun x ↦ ‖f x - ∑ j : Fin r, ζ j (φ j x) • y j‖) '' K) < ε ∧
      ∃ W : Submodule ℝ Y,
        FiniteDimensional ℝ W ∧
        (fun x ↦ ∑ j : Fin r, ζ j (φ j x) • y j) '' K ⊆ (W : Set Y) :=
  theorem2_single_input hK hf hε

end ApplicationsCVAndAI

/-! ### Intended-domain non-vacuity witnesses on infinite-dimensional $L^2$ spaces -/

section NonVacuity

/-- The constant-one function in $L^2(0, 1)$, verifying that the space is nontrivial. -/
def unitIndicatorL2 : L2UnitInterval :=
  MeasureTheory.indicatorConstLp 2 (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
    (by rw [MeasureTheory.Measure.restrict_apply_self]; simp) (1 : ℝ)

private lemma unitIndicatorL2_ne_zero : unitIndicatorL2 ≠ 0 := by
  intro h0
  have hnorm : ‖unitIndicatorL2‖ = 1 := by
    rw [unitIndicatorL2,
      MeasureTheory.norm_indicatorConstLp (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ⊤)]
    simp [MeasureTheory.Measure.real_def]
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-- The product kernel $\Phi(a, b) = a \cdot b$ defines a continuous nonlinear integral functional
$f(u, v) = \int_0^1 u(x)\,v(x)\,dx = \langle u, v\rangle_{L^2(0, 1)}$ on $L^2(0, 1)^2$. -/
theorem continuous_l2IntegralFunctional_mul :
    Continuous (l2IntegralFunctional (fun p : ℝ × ℝ ↦ p.1 * p.2)) := by
  have heq : l2IntegralFunctional (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      fun uv : HilbertProd L2UnitInterval 2 ↦
        ⟪coordCLM (H := L2UnitInterval) (n := 2) 0 uv,
          coordCLM (H := L2UnitInterval) (n := 2) 1 uv⟫ := by
    ext uv
    rw [l2IntegralFunctional_def, coordCLM_apply, coordCLM_apply,
      l2UnitInterval_inner_eq_integral]
  rw [heq]
  exact Continuous.inner
    (coordCLM (H := L2UnitInterval) (n := 2) 0).continuous
    (coordCLM (H := L2UnitInterval) (n := 2) 1).continuous

/-- **Intended-domain non-vacuity witness for Theorem 1 and Section 4.1**:
On the infinite-dimensional Hilbert space $H = L^2(0, 1)$ ($n = 2$), there exists a compact set
$K \subset L^2(0, 1)^2$ with at least two distinct points and a continuous nonlinear integral
functional $f(u, v) = \int_0^1 u(x)\,v(x)\,dx$ satisfying all hypotheses of
`application_l2_integral_functional` and `theorem1_approximation_on_compact_set` for
$\varepsilon = 1/2$. -/
theorem nonvacuity_l2_integral_functional :
    ∃ (K : Set (HilbertProd L2UnitInterval 2)) (Φ : ℝ × ℝ → ℝ),
      IsCompact K ∧
      (∃ u v, u ∈ K ∧ v ∈ K ∧ u ≠ v) ∧
      Continuous Φ ∧
      ContinuousOn (l2IntegralFunctional Φ) K ∧
      (0 : ℝ) < 1 / 2 := by
  let a : HilbertProd L2UnitInterval 2 := 0
  let b : HilbertProd L2UnitInterval 2 :=
    singleCLM 0 unitIndicatorL2 + singleCLM 1 unitIndicatorL2
  let K : Set (HilbertProd L2UnitInterval 2) :=
    (fun t : ℝ ↦ t • b) '' Set.Icc (0 : ℝ) 1
  have hK : IsCompact K :=
    isCompact_Icc.image (continuous_id.smul continuous_const)
  have haK : a ∈ K := ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp [a]⟩
  have hbK : b ∈ K := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
  have hab : a ≠ b := by
    intro h
    have h0 : a 0 = b 0 := congrArg (fun x : HilbertProd L2UnitInterval 2 ↦ x 0) h
    have hb0 : b 0 = unitIndicatorL2 := by
      simp [b, singleCLM_apply_ne (show (0 : Fin 2) ≠ 1 by decide)]
    have ha0 : a 0 = 0 := rfl
    rw [ha0, hb0] at h0
    exact unitIndicatorL2_ne_zero h0.symm
  refine ⟨K, fun p ↦ p.1 * p.2, hK, ⟨a, b, haK, hbK, hab⟩, by fun_prop,
    continuous_l2IntegralFunctional_mul.continuousOn, by norm_num⟩

/-- The planar unit square $\Omega_0 = (0, 1) \times (0, 1) \subset \mathbb{R}^2$. -/
def unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}

/-- **Intended-domain non-vacuity witness for Theorem 2 and Appendices B--C**:
On the infinite-dimensional Hilbert space $H = Y = L^2(\Omega_0)$ over the planar square
$\Omega_0 = (0, 1)^2 \subset \mathbb{R}^2$, there exists a compact set $K \subset L^2(\Omega_0)$
with two distinct points and a continuous nonlinear image-to-image operator
$f(u) = \|u\|_{L^2(\Omega_0)} \cdot u$ satisfying all hypotheses of
`application_computer_vision_l2` and `theorem2_single_input` for $\varepsilon = 1/2$. -/
theorem nonvacuity_operator_valued_l2 :
    ∃ (K : Set (L2ImageSpace unitSquareDomain))
      (f : L2ImageSpace unitSquareDomain → L2ImageSpace unitSquareDomain),
      IsCompact K ∧
      (∃ u v, u ∈ K ∧ v ∈ K ∧ u ≠ v) ∧
      ContinuousOn f K ∧
      (0 : ℝ) < 1 / 2 := by
  have hmeas : MeasurableSet unitSquareDomain := by
    have heq : unitSquareDomain =
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Set.Ioo (0 : ℝ) 1) ∩
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Set.Ioo (0 : ℝ) 1) := rfl
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
    · exact measurableSet_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have hsub : unitSquareDomain ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : |x 0| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [hx.1.1], le_of_lt hx.1.2⟩
      have h1 : |x 1| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [hx.2.1], le_of_lt hx.2.2⟩
      have hs0 : (x 0) ^ 2 ≤ 1 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
      have hs1 : (x 1) ^ 2 ≤ 1 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg x]
  have hvol_lt_top : MeasureTheory.volume unitSquareDomain < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono hsub) MeasureTheory.measure_closedBall_lt_top
  have hvol_pos : 0 < MeasureTheory.volume unitSquareDomain := by
    let c : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun _ ↦ (1 / 2 : ℝ))
    have hball_sub : Metric.ball c (1 / 4 : ℝ) ⊆ unitSquareDomain := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hcoord : ∀ i : Fin 2, |x i - 1 / 2| < 1 / 4 := by
        intro i
        have hi : ‖x i - c i‖ ≤ ‖x - c‖ := PiLp.norm_apply_le (x - c) i
        have hci : c i = 1 / 2 := rfl
        rw [hci, Real.norm_eq_abs] at hi
        exact lt_of_le_of_lt hi hx
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · linarith [(abs_lt.mp (hcoord 0)).1]
      · linarith [(abs_lt.mp (hcoord 0)).2]
      · linarith [(abs_lt.mp (hcoord 1)).1]
      · linarith [(abs_lt.mp (hcoord 1)).2]
    exact lt_of_lt_of_le (Metric.measure_ball_pos MeasureTheory.volume c (by norm_num))
      (MeasureTheory.measure_mono hball_sub)
  have hvol_res_lt_top :
      (MeasureTheory.volume.restrict unitSquareDomain) unitSquareDomain ≠ ⊤ := by
    rw [MeasureTheory.Measure.restrict_apply_self]
    exact ne_of_lt hvol_lt_top
  let u1 : L2ImageSpace unitSquareDomain :=
    MeasureTheory.indicatorConstLp 2 hmeas hvol_res_lt_top (1 : ℝ)
  have hu1_ne : u1 ≠ 0 := by
    intro h0
    have hnorm : ‖u1‖ = (MeasureTheory.volume unitSquareDomain).toReal ^ ((1 : ℝ) / 2) := by
      dsimp only [u1]
      rw [MeasureTheory.norm_indicatorConstLp (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ⊤)]
      simp [MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_self]
    rw [h0, norm_zero] at hnorm
    have htoReal_pos : 0 < (MeasureTheory.volume unitSquareDomain).toReal :=
      ENNReal.toReal_pos (ne_of_gt hvol_pos) (ne_of_lt hvol_lt_top)
    have hrpow_pos : 0 < (MeasureTheory.volume unitSquareDomain).toReal ^ ((1 : ℝ) / 2) :=
      Real.rpow_pos_of_pos htoReal_pos _
    linarith
  let K : Set (L2ImageSpace unitSquareDomain) :=
    (fun t : ℝ ↦ t • u1) '' Set.Icc (0 : ℝ) 1
  let f : L2ImageSpace unitSquareDomain → L2ImageSpace unitSquareDomain :=
    fun u ↦ ‖u‖ • u
  have hK : IsCompact K := isCompact_Icc.image (continuous_id.smul continuous_const)
  have h0K : (0 : L2ImageSpace unitSquareDomain) ∈ K :=
    ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
  have hu1K : u1 ∈ K := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩
  have hf_cont : Continuous f := continuous_norm.smul continuous_id
  exact ⟨K, f, hK, ⟨0, u1, h0K, hu1K, hu1_ne.symm⟩, hf_cont.continuousOn, by norm_num⟩

end NonVacuity

end Papers.arxiv_2602_03290

end
