module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "Formalization of the Galerkin
   Construction for the Two-Dimensional Navier--Stokes Equations in Lean", arXiv:2609.33033,
   https://arxiv.org/abs/2609.33033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Singular-Value Spectral Bases and Space--Time Compactness

This module develops the spectral Galerkin projectors, paired singular-value Hilbert bases for
injective compact contractions with dense range, finite-mode $1/2$-Hölder regularity from dual
$L^2$ time derivatives, space--time $L^2(I; H)$ compactness, and weak-limit extraction tools used
in the Galerkin construction for the two-dimensional Navier--Stokes equations, proved in Lean with
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_33033.hilbertBasisSubspace` and
  `Papers.arxiv_2609_33033.hilbertBasisProj`: finite-dimensional Galerkin subspaces spanned by
  nested finite subsets of a Hilbert basis and their orthogonal projections (`starProjection`),
  together with coordinate expansion, idempotence, symmetry, contractivity, strong convergence to
  the identity, and operator-norm tail decay after a compact operator.
* `Papers.arxiv_2609_33033.exists_singularValue_hilbertBases`: existence of paired orthonormal
  Hilbert bases $(e_i)_{i \in K}$ of $V$ and $(f_i)_{i \in K}$ of $H$, singular values
  $\sigma_i \in (0, 1]$, and exhausting nested finite index sets $(K_m)_{m \in \mathbb{N}}$ for a
  compact injective contraction $J : V \to H$ with dense range between separable real Hilbert
  spaces.
* `Papers.arxiv_2609_33033.hasDerivWithinAt_hilbertBasisProj_comp`,
  `Papers.arxiv_2609_33033.integral_norm_derivWithin_hilbertBasisProj_sq_le`,
  `Papers.arxiv_2609_33033.norm_hilbertBasisProj_sub_le_of_dual_l2`, and
  `Papers.arxiv_2609_33033.equicontinuous_hilbertBasisProj_of_dual_l2`: finite-mode time
  differentiation, $L^2$ derivative bound, $1/2$-Hölder estimate, and equicontinuity from a dual
  $L^2$ derivative bound.
* `Papers.arxiv_2609_33033.exists_subseq_tendsto_Lp_and_uniform_proj` and
  `Papers.arxiv_2609_33033.spectral_l2_compactness`: strong $L^2(I; H)$ precompactness and
  simultaneous uniform convergence of all finite-mode projections under uniform $L^2(I; V)$,
  $L^\infty(I; H)$, and modewise $\alpha$-Hölder bounds.
* `Papers.arxiv_2609_33033.exists_subseq_weak_inner_tendsto_of_bounded`,
  `Papers.arxiv_2609_33033.exists_weaklyContinuous_representative_of_uniform_proj`, and
  `Papers.arxiv_2609_33033.norm_sq_add_two_integral_le_of_weak_tendsto`: Hilbert-ball sequential
  weak compactness, construction of the weakly continuous velocity representative matching the
  $L^2(I; H)$ limit almost everywhere, and direct-sum weak lower semicontinuity of the energy
  functional.

## Source correspondence

* Proposition 7.1 (`prop:hilbert-projectors`, `main.tex` lines 1703--1712) and spectral tail decay
  (`eq:compact-embedding-spectral-tail`, `main.tex` lines 1752--1758):
  `hilbertBasisSubspace`, `hilbertBasisProj`, `hilbertBasisProj_apply_eq_sum`,
  `hilbertBasisProj_comp_self`, `hilbertBasisProj_isSymmetric`, `norm_hilbertBasisProj_le`,
  `tendsto_hilbertBasisProj`, `tendsto_opNorm_sub_hilbertBasisProj_comp_of_isCompactOperator`.
* Proposition 5.10 (`prop:compact-embedding-singular-bases`, `main.tex` lines 1245--1288):
  `exists_singularValue_hilbertBases`.
* Proposition 6.4 (`prop:dual-l2-holder`, `main.tex` lines 1620--1696):
  `spectralTestNormSum`, `hasDerivWithinAt_hilbertBasisProj_comp`,
  `integral_norm_sum_dual_smul_sq_le`, `integral_norm_derivWithin_hilbertBasisProj_sq_le`,
  `norm_hilbertBasisProj_sub_le_of_dual_l2`, `equicontinuous_hilbertBasisProj_of_dual_l2`.
* Theorem 7.2 (`thm:spectral-l2-compactness`, `main.tex` lines 1727--1772):
  `exists_subseq_tendsto_Lp_and_uniform_proj`, `spectral_l2_compactness`,
  `spectral_l2_compactness_of_eLpNorm_top_le`.
* Section 7.2 & Section 8 weak-solution limit steps (`main.tex` lines 1795--1860, 2065--2090):
  `exists_subseq_weak_inner_tendsto_of_bounded`, `weak_inner_tendsto_comp`,
  `eq_of_weak_inner_tendsto_and_tendsto`,
  `exists_weaklyContinuous_representative_of_uniform_proj`,
  `norm_sq_add_two_integral_le_of_weak_tendsto`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace

namespace Papers.arxiv_2609_33033

universe u v

/-! ### Hilbert-basis Galerkin projectors and compact spectral tails -/

section HilbertProjectors

variable {K : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The finite-dimensional Galerkin subspace of $H$ spanned by $\{b_i : i \in K_n\}$. -/
noncomputable def hilbertBasisSubspace (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K)
    (n : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (b '' (K_seq n : Set K))

/-- Unfolding lemma for `hilbertBasisSubspace`. -/
theorem hilbertBasisSubspace_def (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (n : ℕ) :
    hilbertBasisSubspace b K_seq n = Submodule.span ℝ (b '' (K_seq n : Set K)) := by
  rfl

/-- Every finite-index Galerkin subspace is finite-dimensional, hence complete and equipped with
an orthogonal projection. -/
instance instFiniteDimensionalHilbertBasisSubspace (b : HilbertBasis K ℝ H)
    (K_seq : ℕ → Finset K) (n : ℕ) :
    FiniteDimensional ℝ (hilbertBasisSubspace b K_seq n) :=
  FiniteDimensional.span_of_finite ℝ ((K_seq n).finite_toSet.image b)

/-- Basis vectors with indices in `K_seq n` lie in `hilbertBasisSubspace b K_seq n`. -/
theorem mem_hilbertBasisSubspace_of_mem (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K)
    {n : ℕ} {i : K} (hi : i ∈ K_seq n) :
    b i ∈ hilbertBasisSubspace b K_seq n :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- Monotonicity of `K_seq` implies monotonicity of the associated Galerkin subspaces. -/
theorem hilbertBasisSubspace_mono (b : HilbertBasis K ℝ H) {K_seq : ℕ → Finset K}
    (hK : Monotone K_seq) :
    Monotone (hilbertBasisSubspace b K_seq) := fun _ _ hmn ↦
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (hK hmn)))

/-- Orthogonal projection from $H$ onto the Galerkin subspace `hilbertBasisSubspace b K_seq n`,
viewed as a continuous linear endomorphism of $H$ via `Submodule.starProjection`. -/
noncomputable def hilbertBasisProj (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (n : ℕ) :
    H →L[ℝ] H :=
  (hilbertBasisSubspace b K_seq n).starProjection

/-- Unfolding lemma for `hilbertBasisProj`. -/
theorem hilbertBasisProj_def (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (n : ℕ) :
    hilbertBasisProj b K_seq n = (hilbertBasisSubspace b K_seq n).starProjection := by
  rfl

/-- Orthogonal projection from $H$ onto `hilbertBasisSubspace b K_seq n` as a map into the
submodule subtype. -/
noncomputable def hilbertBasisProjOnto (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K)
    (n : ℕ) : H →L[ℝ] hilbertBasisSubspace b K_seq n :=
  (hilbertBasisSubspace b K_seq n).orthogonalProjectionOnto

/-- Composing `hilbertBasisProjOnto` with the submodule inclusion recovers `hilbertBasisProj`. -/
@[simp, grind =]
theorem subtypeL_comp_hilbertBasisProjOnto (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K)
    (n : ℕ) :
    (hilbertBasisSubspace b K_seq n).subtypeL.comp (hilbertBasisProjOnto b K_seq n) =
      hilbertBasisProj b K_seq n := by
  rfl

/-- Coercing `hilbertBasisProjOnto` at a vector agrees with `hilbertBasisProj`. -/
@[simp, grind =]
theorem coe_hilbertBasisProjOnto_apply (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K)
    (n : ℕ) (x : H) :
    (hilbertBasisProjOnto b K_seq n x : H) = hilbertBasisProj b K_seq n x := by
  rfl

/-- Every value of `hilbertBasisProj b K_seq n` belongs to `hilbertBasisSubspace b K_seq n`. -/
@[simp]
theorem hilbertBasisProj_mem (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (n : ℕ) (x : H) :
    hilbertBasisProj b K_seq n x ∈ hilbertBasisSubspace b K_seq n :=
  (hilbertBasisSubspace b K_seq n).starProjection_apply_mem x

/-- Coordinate expansion of the Galerkin orthogonal projector in the Hilbert basis:
$P_n x = \sum_{i \in K_n} \langle b_i, x \rangle b_i$. -/
theorem hilbertBasisProj_apply_eq_sum (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K)
    (n : ℕ) (x : H) :
    hilbertBasisProj b K_seq n x = ∑ i ∈ K_seq n, ⟪b i, x⟫_ℝ • b i := by
  classical
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (mem_hilbertBasisSubspace_of_mem b K_seq hi)
  · intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, hj, rfl⟩
      have horth := orthonormal_iff_ite.mp b.orthonormal
      rw [inner_sub_left, sum_inner]
      have hsum : (∑ i ∈ K_seq n, ⟪⟪b i, x⟫_ℝ • b i, b j⟫_ℝ) = ⟪x, b j⟫_ℝ := by
        calc
          (∑ i ∈ K_seq n, ⟪⟪b i, x⟫_ℝ • b i, b j⟫_ℝ) =
              ∑ i ∈ K_seq n, ⟪b i, x⟫_ℝ * (if i = j then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_smul_left, RCLike.conj_to_real, horth i j]
          _ = ⟪b j, x⟫_ℝ := by simp [Finset.mem_coe.mp hj]
          _ = ⟪x, b j⟫_ℝ := real_inner_comm x (b j)
      rw [hsum, sub_self]
    · exact inner_zero_right _
    · intro y z _ _ hy hz
      rw [inner_add_right, hy, hz, add_zero]
    · intro c y _ hy
      rw [inner_smul_right, hy, mul_zero]

/-- Symmetric coordinate expansion $P_n x = \sum_{i \in K_n} \langle x, b_i \rangle b_i$. -/
theorem hilbertBasisProj_apply_eq_sum' (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K)
    (n : ℕ) (x : H) :
    hilbertBasisProj b K_seq n x = ∑ i ∈ K_seq n, ⟪x, b i⟫_ℝ • b i := by
  rw [hilbertBasisProj_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm]

/-- A selected basis vector is fixed by `hilbertBasisProj`. -/
theorem hilbertBasisProj_basis_of_mem (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K)
    {n : ℕ} {i : K} (hi : i ∈ K_seq n) :
    hilbertBasisProj b K_seq n (b i) = b i :=
  (hilbertBasisSubspace b K_seq n).starProjection_eq_self_iff.mpr
    (mem_hilbertBasisSubspace_of_mem b K_seq hi)

/-- An unselected basis vector is annihilated by `hilbertBasisProj`. -/
theorem hilbertBasisProj_basis_of_notMem (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K)
    {n : ℕ} {i : K} (hi : i ∉ K_seq n) :
    hilbertBasisProj b K_seq n (b i) = 0 := by
  rw [hilbertBasisProj_apply_eq_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : j ≠ i := fun hji ↦ hi (hji ▸ hj)
  rw [b.orthonormal.2 hne, zero_smul]

/-- The Galerkin projector is idempotent ($P_n \circ P_n = P_n$). -/
@[simp, grind =]
theorem hilbertBasisProj_comp_self (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (n : ℕ) :
    (hilbertBasisProj b K_seq n).comp (hilbertBasisProj b K_seq n) =
      hilbertBasisProj b K_seq n :=
  (hilbertBasisSubspace b K_seq n).isIdempotentElem_starProjection

/-- Pointwise idempotence of `hilbertBasisProj`. -/
@[simp, grind =]
theorem hilbertBasisProj_idem (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (n : ℕ) (x : H) :
    hilbertBasisProj b K_seq n (hilbertBasisProj b K_seq n x) =
      hilbertBasisProj b K_seq n x :=
  DFunLike.congr_fun (hilbertBasisProj_comp_self b K_seq n) x

/-- The Galerkin projector is symmetric with respect to the inner product on $H$. -/
theorem hilbertBasisProj_isSymmetric (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (n : ℕ) :
    (hilbertBasisProj b K_seq n : H →ₗ[ℝ] H).IsSymmetric :=
  (hilbertBasisSubspace b K_seq n).starProjection_isSymmetric

/-- Self-adjointness identity $\langle P_n x, y \rangle = \langle x, P_n y \rangle$. -/
theorem inner_hilbertBasisProj_left_eq_right (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K)
    (n : ℕ) (x y : H) :
    ⟪hilbertBasisProj b K_seq n x, y⟫_ℝ = ⟪x, hilbertBasisProj b K_seq n y⟫_ℝ :=
  (hilbertBasisSubspace b K_seq n).inner_starProjection_left_eq_right x y

/-- Operator-norm contractivity $\|P_n\| \le 1$. -/
theorem norm_hilbertBasisProj_le (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (n : ℕ) :
    ‖hilbertBasisProj b K_seq n‖ ≤ 1 :=
  (hilbertBasisSubspace b K_seq n).starProjection_norm_le

/-- Pointwise contractivity $\|P_n x\| \le \|x\|$. -/
theorem norm_hilbertBasisProj_apply_le (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K)
    (n : ℕ) (x : H) :
    ‖hilbertBasisProj b K_seq n x‖ ≤ ‖x‖ :=
  (hilbertBasisSubspace b K_seq n).norm_starProjection_apply_le x

/-- Pointwise contractivity of the complementary projection $\|x - P_n x\| \le \|x\|$. -/
theorem norm_sub_hilbertBasisProj_le (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K)
    (n : ℕ) (x : H) :
    ‖x - hilbertBasisProj b K_seq n x‖ ≤ ‖x‖ := by
  rw [hilbertBasisProj_def, ← (hilbertBasisSubspace b K_seq n).starProjection_orthogonal_val x]
  exact (hilbertBasisSubspace b K_seq n)ᗮ.norm_starProjection_apply_le x

/-- Strong convergence $P_n x \to x$ of the Galerkin projectors when $(K_n)_{n \in \mathbb{N}}$
is monotone and exhausts the index set $K$. -/
theorem tendsto_hilbertBasisProj (b : HilbertBasis K ℝ H) {K_seq : ℕ → Finset K}
    (hK_mono : Monotone K_seq) (hK_union : (⋃ n, (K_seq n : Set K)) = Set.univ) (x : H) :
    Tendsto (fun n ↦ hilbertBasisProj b K_seq n x) atTop (𝓝 x) := by
  have hsup : (⨆ n, hilbertBasisSubspace b K_seq n) = Submodule.span ℝ (Set.range b) := by
    simp only [hilbertBasisSubspace, ← Submodule.span_iUnion, ← Set.image_iUnion, hK_union,
      Set.image_univ]
  apply Submodule.starProjection_tendsto_self (hilbertBasisSubspace b K_seq)
    (hilbertBasisSubspace_mono b hK_mono) x
  rw [hsup, b.dense_span]

/-- Operator-norm decay $\|J - P_m J\|_{V \to H} \to 0$ when $J : V \to H$ is compact and the
nested finite index sets $(K_m)_{m \in \mathbb{N}}$ exhaust $K$. -/
theorem tendsto_opNorm_sub_hilbertBasisProj_comp_of_isCompactOperator
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (b : HilbertBasis K ℝ H) {K_seq : ℕ → Finset K}
    (hK_mono : Monotone K_seq) (hK_union : (⋃ m, (K_seq m : Set K)) = Set.univ)
    {J : V →L[ℝ] H} (hJ : IsCompactOperator J) :
    Tendsto (fun m ↦ ‖J - (hilbertBasisProj b K_seq m).comp J‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K_cpt, hK_cpt, hsub_ball⟩ := hJ.image_closedBall_subset_compact (1 : ℝ)
  have htb : TotallyBounded (J '' Metric.closedBall (0 : V) 1) :=
    hK_cpt.totallyBounded.subset hsub_ball
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (ε / 3) (by positivity)
  have h_pt : ∀ c ∈ t, ∀ᶠ m in atTop, ‖c - hilbertBasisProj b K_seq m c‖ < ε / 3 := by
    intro c _
    have hlim := tendsto_hilbertBasisProj b hK_mono hK_union c
    exact (Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity)).mono fun m hm ↦ by
      rwa [dist_comm, dist_eq_norm] at hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((ht_fin.eventually_all).mpr h_pt)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hop : ‖J - (hilbertBasisProj b K_seq m).comp J‖ ≤ 2 * ε / 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    by_cases hv0 : ‖v‖ = 0
    · have hJv : J v = 0 := norm_eq_zero.mp <| le_antisymm
        (by simpa [hv0] using J.le_opNorm v) (norm_nonneg _)
      simp [hv0, hJv]
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      set u : V := ‖v‖⁻¹ • v
      have hu_mem : J u ∈ J '' Metric.closedBall (0 : V) 1 := by
        refine ⟨u, ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv0]
      obtain ⟨c, hct, hJu_c⟩ := Set.mem_iUnion₂.mp (ht_cov hu_mem)
      rw [Metric.mem_ball, dist_eq_norm] at hJu_c
      have hu_est : ‖(J - (hilbertBasisProj b K_seq m).comp J) u‖ ≤ 2 * ε / 3 := by
        set Q : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - hilbertBasisProj b K_seq m
        have hQ_eq : (J - (hilbertBasisProj b K_seq m).comp J) u =
            Q (J u - c) + Q c := by
          rw [← map_add, sub_add_cancel]
          rfl
        have hQ_jc : ‖Q (J u - c)‖ ≤ ‖J u - c‖ :=
          norm_sub_hilbertBasisProj_le b K_seq m (J u - c)
        have hQ_c : ‖Q c‖ < ε / 3 := hN m hm c hct
        calc
          ‖(J - (hilbertBasisProj b K_seq m).comp J) u‖ = ‖Q (J u - c) + Q c‖ :=
            congr_arg norm hQ_eq
          _ ≤ ‖Q (J u - c)‖ + ‖Q c‖ := norm_add_le _ _
          _ ≤ ‖J u - c‖ + ‖Q c‖ := by linarith
          _ ≤ 2 * ε / 3 := by linarith
      have hv_eq : v = ‖v‖ • u := by
        rw [smul_smul, mul_inv_cancel₀ hv0, one_smul]
      calc
        ‖(J - (hilbertBasisProj b K_seq m).comp J) v‖ =
            ‖v‖ * ‖(J - (hilbertBasisProj b K_seq m).comp J) u‖ := by
          conv_lhs => rw [hv_eq]
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos]
        _ ≤ ‖v‖ * (2 * ε / 3) := mul_le_mul_of_nonneg_left hu_est hv_pos.le
        _ = 2 * ε / 3 * ‖v‖ := mul_comm _ _
  linarith

end HilbertProjectors

/-! ### Paired singular-value Hilbert bases for a compact embedding -/

section SingularValueBases

/-- Paired singular-value Hilbert bases for an injective compact contraction $J : V \to H$ with
dense range on a separable complete real Hilbert space $V$ into a complete real Hilbert space
$H$: there exist an at most countable index type $K$, Hilbert bases $(e_i)_{i \in K}$ of $V$ and
$(f_i)_{i \in K}$ of $H$, singular values $\sigma_i \in (0, 1]$, and exhausting nested finite sets
$(K_m)_{m \in \mathbb{N}}$ satisfying $J e_i = \sigma_i f_i$,
$\langle J v, f_i \rangle_H = \sigma_i \langle v, e_i \rangle_V$, strong convergence of both
Galerkin projector families, and $\|J - P_m^H J\|_{V \to H} \to 0$. -/
theorem exists_singularValue_hilbertBases
    {V : Type u} {H : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : V →L[ℝ] H) (hJ_cpt : IsCompactOperator J) (hJ_inj : Function.Injective J)
    (hJ_norm : ‖J‖ ≤ 1) (hJ_dense : DenseRange J) :
    ∃ (K : Type u) (_ : Countable K) (e : HilbertBasis K ℝ V) (f : HilbertBasis K ℝ H)
      (σ : K → ℝ) (K_seq : ℕ → Finset K),
      (∀ i : K, 0 < σ i ∧ σ i ≤ 1) ∧
      Monotone K_seq ∧
      (⋃ m, (K_seq m : Set K)) = Set.univ ∧
      (∀ i : K, J (e i) = σ i • f i) ∧
      (∀ (v : V) (i : K), ⟪J v, f i⟫_ℝ = σ i * ⟪v, e i⟫_ℝ) ∧
      (∀ v : V, Tendsto (fun m ↦ hilbertBasisProj e K_seq m v) atTop (𝓝 v)) ∧
      (∀ h : H, Tendsto (fun m ↦ hilbertBasisProj f K_seq m h) atTop (𝓝 h)) ∧
      Tendsto (fun m ↦ ‖J - (hilbertBasisProj f K_seq m).comp J‖) atTop (𝓝 0) := by
  classical
  set T : V →L[ℝ] V := (ContinuousLinearMap.adjoint J).comp J
  have hT_cpt : IsCompactOperator T := hJ_cpt.clm_comp (ContinuousLinearMap.adjoint J)
  have hT_symm : (T : V →ₗ[ℝ] V).IsSymmetric := fun u w ↦ by
    change ⟪(ContinuousLinearMap.adjoint J) (J u), w⟫_ℝ =
      ⟪u, (ContinuousLinearMap.adjoint J) (J w)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hT_ker : LinearMap.ker (T : V →ₗ[ℝ] V) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hTv : T v = 0 := hv
    have hJv : ⟪J v, J v⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      change ⟪T v, v⟫_ℝ = 0
      rw [hTv, inner_zero_left]
    exact hJ_inj (by rw [inner_self_eq_zero.mp hJv, map_zero])
  obtain ⟨s, e, lam, he_coe, hlam_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero hT_cpt hT_symm hT_ker
  have hTe : ∀ i : s, T (e i) = lam i • e i := fun i ↦ by
    have hi := (hev i).apply_eq_smul
    have hcoe : e i = (i : V) := congr_fun he_coe i
    simpa [hcoe] using hi
  have hK_cnt : Countable s := by
    refine Pairwise.countable_of_isOpen_disjoint
      (s := fun i : s ↦ Metric.ball (e i) (1 / 2)) ?_
      (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by positivity))
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    rw [Metric.mem_ball, dist_comm] at hzi
    rw [Metric.mem_ball] at hzj
    have hlt : dist (e i) (e j) < 1 := by linarith [dist_triangle (e i) z (e j)]
    rw [dist_eq_norm] at hlt
    have hsq_lt : ‖e i - e j‖ ^ 2 < 1 := by nlinarith [norm_nonneg (e i - e j)]
    have hsq_eq : ‖e i - e j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, e.orthonormal.1 i, e.orthonormal.1 j, e.orthonormal.2 hij]
      ring
    linarith
  obtain ⟨enc, henc⟩ := exists_injective_nat s
  let hfin : ∀ m : ℕ, (enc ⁻¹' (Finset.range m : Set ℕ)).Finite := fun m ↦
    (Finset.finite_toSet (Finset.range m)).preimage henc.injOn
  let K_seq : ℕ → Finset s := fun m ↦ (hfin m).toFinset
  have hK_mem : ∀ (m : ℕ) (i : s), i ∈ K_seq m ↔ enc i < m := fun m i ↦ by
    simp [K_seq]
  have hK_mono : Monotone K_seq := fun m n hmn i hi ↦
    (hK_mem n i).mpr (lt_of_lt_of_le ((hK_mem m i).mp hi) hmn)
  have hK_union : (⋃ m, (K_seq m : Set s)) = Set.univ := by
    ext i
    simp only [Set.mem_iUnion, Finset.mem_coe, hK_mem, Set.mem_univ, iff_true]
    exact ⟨enc i + 1, Nat.lt_succ_self (enc i)⟩
  have hlam_eq : ∀ i : s, ‖J (e i)‖ ^ 2 = lam i := fun i ↦ by
    calc
      ‖J (e i)‖ ^ 2 = ⟪J (e i), J (e i)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪T (e i), e i⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        rfl
      _ = lam i := by
        rw [hTe i, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          e.orthonormal.1 i, one_pow, mul_one]
  have hlam_pos : ∀ i : s, 0 < lam i := fun i ↦
    lt_of_le_of_ne (by rw [← hlam_eq i]; positivity) (hlam_ne i).symm
  have hlam_le : ∀ i : s, lam i ≤ 1 := fun i ↦ by
    have hJe_le : ‖J (e i)‖ ≤ 1 := by
      calc
        ‖J (e i)‖ ≤ ‖J‖ * ‖e i‖ := J.le_opNorm (e i)
        _ ≤ 1 * 1 := by
          rw [e.orthonormal.1 i]
          linarith
        _ = 1 := one_mul 1
    rw [← hlam_eq i]
    nlinarith [norm_nonneg (J (e i))]
  set σ : s → ℝ := fun i ↦ √(lam i)
  have hσ_bounds : ∀ i : s, 0 < σ i ∧ σ i ≤ 1 := fun i ↦
    ⟨Real.sqrt_pos.mpr (hlam_pos i), Real.sqrt_le_one.mpr (hlam_le i)⟩
  have hσ_sq : ∀ i : s, σ i ^ 2 = lam i := fun i ↦ Real.sq_sqrt (hlam_pos i).le
  set f_vec : s → H := fun i ↦ (σ i)⁻¹ • J (e i)
  have hf_ortho : Orthonormal ℝ f_vec := by
    rw [orthonormal_iff_ite]
    intro i j
    have hinner_J : ⟪J (e i), J (e j)⟫_ℝ = lam i * ⟪e i, e j⟫_ℝ := by
      calc
        ⟪J (e i), J (e j)⟫_ℝ = ⟪T (e i), e j⟫_ℝ := by
          rw [← ContinuousLinearMap.adjoint_inner_left]
          rfl
        _ = lam i * ⟪e i, e j⟫_ℝ := by
          rw [hTe i, inner_smul_left, RCLike.conj_to_real]
    simp only [f_vec, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hinner_J]
    split_ifs with hij
    · subst hij
      have hσ_ne : σ i ≠ 0 := (hσ_bounds i).1.ne'
      rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one, ← hσ_sq i]
      field_simp [hσ_ne]
    · rw [e.orthonormal.2 hij, mul_zero, mul_zero, mul_zero]
  have hf_perp : (Submodule.span ℝ (Set.range f_vec))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hadj_zero : (ContinuousLinearMap.adjoint J) y = 0 := by
      apply e.repr.injective
      rw [map_zero]
      ext i
      rw [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
      have hyf : ⟪f_vec i, y⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal (Submodule.span ℝ (Set.range f_vec)) y).mp hy _
          (Submodule.subset_span ⟨i, rfl⟩)
      simp only [f_vec, inner_smul_left, RCLike.conj_to_real] at hyf
      have hJey : ⟪J (e i), y⟫_ℝ = 0 :=
        (mul_eq_zero.mp hyf).resolve_left (inv_ne_zero (hσ_bounds i).1.ne')
      rwa [← ContinuousLinearMap.adjoint_inner_right] at hJey
    have hrange : Set.range J ⊆ {z : H | ⟪z, y⟫_ℝ = 0} := by
      rintro _ ⟨v, rfl⟩
      rw [Set.mem_ofPred_eq, ← ContinuousLinearMap.adjoint_inner_right, hadj_zero,
        inner_zero_right]
    have hclosed : IsClosed {z : H | ⟪z, y⟫_ℝ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hy_mem : y ∈ {z : H | ⟪z, y⟫_ℝ = 0} := by
      have hcl := closure_minimal hrange hclosed
      rw [hJ_dense.closure_eq] at hcl
      exact hcl (Set.mem_univ y)
    exact inner_self_eq_zero.mp hy_mem
  let f : HilbertBasis s ℝ H := HilbertBasis.mkOfOrthogonalEqBot hf_ortho hf_perp
  have hf_coe : ⇑f = f_vec := HilbertBasis.coe_mkOfOrthogonalEqBot hf_ortho hf_perp
  have hJe : ∀ i : s, J (e i) = σ i • f i := fun i ↦ by
    rw [congr_fun hf_coe i, smul_smul, mul_inv_cancel₀ (hσ_bounds i).1.ne', one_smul]
  have hJv_fi : ∀ (v : V) (i : s), ⟪J v, f i⟫_ℝ = σ i * ⟪v, e i⟫_ℝ := fun v i ↦ by
    have hσ_ne : σ i ≠ 0 := (hσ_bounds i).1.ne'
    calc
      ⟪J v, f i⟫_ℝ = ⟪J v, (σ i)⁻¹ • J (e i)⟫_ℝ := by rw [congr_fun hf_coe i]
      _ = (σ i)⁻¹ * ⟪v, T (e i)⟫_ℝ := by
        rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right]
        rfl
      _ = (σ i)⁻¹ * (σ i ^ 2 * ⟪v, e i⟫_ℝ) := by
        rw [hTe i, inner_smul_right, ← hσ_sq i]
      _ = σ i * ⟪v, e i⟫_ℝ := by field_simp [hσ_ne]
  exact ⟨s, hK_cnt, e, f, σ, K_seq, hσ_bounds, hK_mono, hK_union, hJe, hJv_fi,
    tendsto_hilbertBasisProj e hK_mono hK_union,
    tendsto_hilbertBasisProj f hK_mono hK_union,
    tendsto_opNorm_sub_hilbertBasisProj_comp_of_isCompactOperator f hK_mono hK_union hJ_cpt⟩

end SingularValueBases

/-! ### Finite-mode Hölder regularity from dual $L^2$ time derivatives -/

section DualL2Holder

/-- Sum of test-vector norms $\Gamma_m = \sum_{i \in K_m} \|\psi_i\|_X$ controlling the $m$-th
Galerkin projection under a dual $L^2$ derivative bound. -/
def spectralTestNormSum {K X : Type*} [SeminormedAddCommGroup X]
    (K_seq : ℕ → Finset K) (ψ : K → X) (m : ℕ) : ℝ :=
  ∑ i ∈ K_seq m, ‖ψ i‖

/-- Unfolding lemma for `spectralTestNormSum`. -/
theorem spectralTestNormSum_def {K X : Type*} [SeminormedAddCommGroup X]
    (K_seq : ℕ → Finset K) (ψ : K → X) (m : ℕ) :
    spectralTestNormSum K_seq ψ m = ∑ i ∈ K_seq m, ‖ψ i‖ := by
  rfl

/-- `spectralTestNormSum` is always nonnegative. -/
theorem spectralTestNormSum_nonneg {K X : Type*} [SeminormedAddCommGroup X]
    (K_seq : ℕ → Finset K) (ψ : K → X) (m : ℕ) :
    0 ≤ spectralTestNormSum K_seq ψ m :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Uniform $\alpha$-Hölder continuity with exponent $\alpha > 0$ implies equicontinuity on any
pseudo-metric domain. -/
private theorem equicontinuous_of_uniform_holder {ι α_dom E_cod : Type*}
    [PseudoMetricSpace α_dom] [PseudoMetricSpace E_cod]
    {F : ι → α_dom → E_cod} {C α : ℝ} (hα : 0 < α)
    (hH : ∀ i x y, dist (F i x) (F i y) ≤ C * dist x y ^ α) :
    Equicontinuous F := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  set C' : ℝ := max C 0 + 1
  have hC'_pos : 0 < C' := by positivity
  have hC_le : C ≤ C' := le_trans (le_max_left C 0) (by linarith)
  set δ : ℝ := (ε / C') ^ (1 / α)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hC'_pos) (1 / α)
  refine ⟨δ, hδ_pos, fun y hy i ↦ ?_⟩
  rw [dist_comm]
  by_cases hd0 : dist y x₀ = 0
  · calc
      dist (F i y) (F i x₀) ≤ C * dist y x₀ ^ α := hH i y x₀
      _ = 0 := by rw [hd0, Real.zero_rpow hα.ne', mul_zero]
      _ < ε := hε
  · have hd_pos : 0 < dist y x₀ := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    have hrpow_lt : dist y x₀ ^ α < ε / C' := by
      calc
        dist y x₀ ^ α < δ ^ α := Real.rpow_lt_rpow dist_nonneg hy hα
        _ = (ε / C') ^ (1 / α * α) := (Real.rpow_mul (div_pos hε hC'_pos).le _ _).symm
        _ = ε / C' := by rw [one_div_mul_cancel hα.ne', Real.rpow_one]
    calc
      dist (F i y) (F i x₀) ≤ C * dist y x₀ ^ α := hH i y x₀
      _ ≤ C' * dist y x₀ ^ α :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg dist_nonneg α)
      _ < C' * (ε / C') := mul_lt_mul_of_pos_left hrpow_lt hC'_pos
      _ = ε := mul_div_cancel₀ ε hC'_pos.ne'

/-- Explicit time-derivative formula on $I = [a, b]$ for a finite-mode Galerkin projection
$t \mapsto P_m(J(v(t)))$ under coordinate compatibility and coordinate differentiability. -/
theorem hasDerivWithinAt_hilbertBasisProj_comp
    {K H W V X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (m : ℕ)
    (J : V →L[ℝ] H) (ψ : K → X) {a b_time : ℝ}
    {u : ℝ → W} {v : ℝ → V} {Q : X →L[ℝ] W} {𝒟 : ℝ → StrongDual ℝ X}
    (h_compat : ∀ s ∈ Set.Icc a b_time, ∀ i : K, ⟪u s, Q (ψ i)⟫_ℝ = ⟪J (v s), b i⟫_ℝ)
    (h_deriv : ∀ t ∈ Set.Icc a b_time, ∀ i : K,
      HasDerivWithinAt (fun s ↦ ⟪u s, Q (ψ i)⟫_ℝ) (𝒟 t (ψ i)) (Set.Icc a b_time) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b_time) :
    HasDerivWithinAt (fun s ↦ hilbertBasisProj b K_seq m (J (v s)))
      (∑ i ∈ K_seq m, (𝒟 t (ψ i)) • b i) (Set.Icc a b_time) t := by
  have hsum : HasDerivWithinAt (fun s ↦ ∑ i ∈ K_seq m, ⟪u s, Q (ψ i)⟫_ℝ • b i)
      (∑ i ∈ K_seq m, (𝒟 t (ψ i)) • b i) (Set.Icc a b_time) t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (h_deriv t ht i).smul_const (b i)
  refine hsum.congr (fun s hs ↦ ?_) ?_
  · rw [hilbertBasisProj_apply_eq_sum']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_compat s hs i]
  · rw [hilbertBasisProj_apply_eq_sum']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_compat t ht i]

/-- Pointwise norm estimate and Bochner $L^2$ membership for the finite-mode derivative sum
$t \mapsto \sum_{i \in K_m} \mathcal{D}(t)(\psi_i) b_i$. -/
private theorem memLp_and_norm_sum_dual_smul
    {K H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (m : ℕ) (ψ : K → X)
    {a b_time : ℝ} {𝒟 : ℝ → StrongDual ℝ X}
    (h𝒟_memLp : MemLp 𝒟 2 (volume.restrict (Set.Icc a b_time))) :
    MemLp (fun t ↦ ∑ i ∈ K_seq m, (𝒟 t (ψ i)) • b i) 2
        (volume.restrict (Set.Icc a b_time)) ∧
      ∀ t : ℝ, ‖∑ i ∈ K_seq m, (𝒟 t (ψ i)) • b i‖ ≤
        spectralTestNormSum K_seq ψ m * ‖𝒟 t‖ := by
  refine ⟨?_, fun t ↦ ?_⟩
  · refine memLp_finsetSum (K_seq m) fun i _ ↦ ?_
    let L_i : StrongDual ℝ X →L[ℝ] H :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (b i)).comp
        (ContinuousLinearMap.apply ℝ ℝ (ψ i))
    exact L_i.comp_memLp' h𝒟_memLp
  · calc
      ‖∑ i ∈ K_seq m, (𝒟 t (ψ i)) • b i‖ ≤
          ∑ i ∈ K_seq m, ‖(𝒟 t (ψ i)) • b i‖ := norm_sum_le _ _
      _ = ∑ i ∈ K_seq m, ‖𝒟 t (ψ i)‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, b.orthonormal.1 i, mul_one]
      _ ≤ ∑ i ∈ K_seq m, ‖𝒟 t‖ * ‖ψ i‖ :=
        Finset.sum_le_sum fun i _ ↦ (𝒟 t).le_opNorm (ψ i)
      _ = spectralTestNormSum K_seq ψ m * ‖𝒟 t‖ := by
        rw [← Finset.mul_sum, mul_comm, spectralTestNormSum]

/-- $L^2(I; H)$ bound on the explicit finite-mode derivative expression
$\sum_{i \in K_m} \mathcal{D}(t)(\psi_i) b_i$ from a dual $L^2(I; X')$ bound. -/
theorem integral_norm_sum_dual_smul_sq_le
    {K H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (m : ℕ) (ψ : K → X)
    {a b_time M : ℝ} {𝒟 : ℝ → StrongDual ℝ X}
    (h𝒟_memLp : MemLp 𝒟 2 (volume.restrict (Set.Icc a b_time)))
    (h𝒟_l2 : ∫ t in Set.Icc a b_time, ‖𝒟 t‖ ^ 2 ≤ M ^ 2) :
    ∫ t in Set.Icc a b_time, ‖∑ i ∈ K_seq m, (𝒟 t (ψ i)) • b i‖ ^ 2 ≤
      (spectralTestNormSum K_seq ψ m * M) ^ 2 := by
  obtain ⟨hgm_memLp, hgm_le⟩ := memLp_and_norm_sum_dual_smul b K_seq m ψ h𝒟_memLp
  have hgm_int : Integrable (fun t ↦ ‖∑ i ∈ K_seq m, (𝒟 t (ψ i)) • b i‖ ^ 2)
      (volume.restrict (Set.Icc a b_time)) :=
    hgm_memLp.integrable_norm_pow two_ne_zero
  have h𝒟_int : Integrable (fun t ↦ ‖𝒟 t‖ ^ 2) (volume.restrict (Set.Icc a b_time)) :=
    h𝒟_memLp.integrable_norm_pow two_ne_zero
  have hΓ_nn : 0 ≤ spectralTestNormSum K_seq ψ m := spectralTestNormSum_nonneg K_seq ψ m
  calc
    (∫ t in Set.Icc a b_time, ‖∑ i ∈ K_seq m, (𝒟 t (ψ i)) • b i‖ ^ 2) ≤
        ∫ t in Set.Icc a b_time, (spectralTestNormSum K_seq ψ m) ^ 2 * ‖𝒟 t‖ ^ 2 := by
      refine integral_mono hgm_int (h𝒟_int.const_mul _) fun t ↦ ?_
      have h1 := hgm_le t
      nlinarith [norm_nonneg (∑ i ∈ K_seq m, (𝒟 t (ψ i)) • b i), norm_nonneg (𝒟 t)]
    _ = (spectralTestNormSum K_seq ψ m) ^ 2 * ∫ t in Set.Icc a b_time, ‖𝒟 t‖ ^ 2 :=
      integral_const_mul _ _
    _ ≤ (spectralTestNormSum K_seq ψ m) ^ 2 * M ^ 2 :=
      mul_le_mul_of_nonneg_left h𝒟_l2 (sq_nonneg _)
    _ = (spectralTestNormSum K_seq ψ m * M) ^ 2 := (mul_pow _ _ 2).symm

/-- $L^2(I; H)$ bound on `derivWithin` of $t \mapsto P_m(J(v(t)))$ over $I = [a, b]$:
$\int_I \|\partial_t (P_m J v)(t)\|_H^2 \, dt \le (\Gamma_m M)^2$. -/
theorem integral_norm_derivWithin_hilbertBasisProj_sq_le
    {K H W V X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (m : ℕ)
    (J : V →L[ℝ] H) (ψ : K → X) {a b_time M : ℝ}
    {u : ℝ → W} {v : ℝ → V} {Q : X →L[ℝ] W} {𝒟 : ℝ → StrongDual ℝ X}
    (h_compat : ∀ s ∈ Set.Icc a b_time, ∀ i : K, ⟪u s, Q (ψ i)⟫_ℝ = ⟪J (v s), b i⟫_ℝ)
    (h_deriv : ∀ t ∈ Set.Icc a b_time, ∀ i : K,
      HasDerivWithinAt (fun s ↦ ⟪u s, Q (ψ i)⟫_ℝ) (𝒟 t (ψ i)) (Set.Icc a b_time) t)
    (h𝒟_memLp : MemLp 𝒟 2 (volume.restrict (Set.Icc a b_time)))
    (h𝒟_l2 : ∫ t in Set.Icc a b_time, ‖𝒟 t‖ ^ 2 ≤ M ^ 2) :
    ∫ t in Set.Icc a b_time,
      ‖derivWithin (fun s ↦ hilbertBasisProj b K_seq m (J (v s)))
        (Set.Icc a b_time) t‖ ^ 2 ≤
      (spectralTestNormSum K_seq ψ m * M) ^ 2 := by
  by_cases hab : a < b_time
  · have hud : UniqueDiffOn ℝ (Set.Icc a b_time) := uniqueDiffOn_Icc hab
    have hcongr : EqOn
        (fun t ↦ ‖derivWithin (fun s ↦ hilbertBasisProj b K_seq m (J (v s)))
          (Set.Icc a b_time) t‖ ^ 2)
        (fun t ↦ ‖∑ i ∈ K_seq m, (𝒟 t (ψ i)) • b i‖ ^ 2) (Set.Icc a b_time) := by
      intro t ht
      dsimp only
      have hd := hasDerivWithinAt_hilbertBasisProj_comp b K_seq m J ψ h_compat h_deriv ht
      rw [hd.derivWithin (hud t ht)]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr]
    exact integral_norm_sum_dual_smul_sq_le b K_seq m ψ h𝒟_memLp h𝒟_l2
  · push Not at hab
    have hvol : volume (Set.Icc a b_time) = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
      linarith
    rw [Measure.restrict_eq_zero.mpr hvol, integral_zero_measure]
    exact sq_nonneg _

/-- Finite-mode $1/2$-Hölder estimate on $I = [a, b]$ from a dual $L^2$ derivative bound:
$\|P_m J v(t) - P_m J v(s)\|_H \le \Gamma_m M |t - s|^{1/2}$ for all $s, t \in I$. -/
theorem norm_hilbertBasisProj_sub_le_of_dual_l2
    {K H W V X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (m : ℕ)
    (J : V →L[ℝ] H) (ψ : K → X) {a b_time M : ℝ} (hM : 0 ≤ M)
    {u : ℝ → W} {v : ℝ → V} {Q : X →L[ℝ] W} {𝒟 : ℝ → StrongDual ℝ X}
    (h_compat : ∀ s ∈ Set.Icc a b_time, ∀ i : K, ⟪u s, Q (ψ i)⟫_ℝ = ⟪J (v s), b i⟫_ℝ)
    (h_deriv : ∀ t ∈ Set.Icc a b_time, ∀ i : K,
      HasDerivWithinAt (fun s ↦ ⟪u s, Q (ψ i)⟫_ℝ) (𝒟 t (ψ i)) (Set.Icc a b_time) t)
    (h𝒟_memLp : MemLp 𝒟 2 (volume.restrict (Set.Icc a b_time)))
    (h𝒟_l2 : ∫ t in Set.Icc a b_time, ‖𝒟 t‖ ^ 2 ≤ M ^ 2) :
    ∀ s ∈ Set.Icc a b_time, ∀ t ∈ Set.Icc a b_time,
      ‖hilbertBasisProj b K_seq m (J (v t)) - hilbertBasisProj b K_seq m (J (v s))‖ ≤
        spectralTestNormSum K_seq ψ m * M * |t - s| ^ ((1 : ℝ) / 2) := by
  set F : ℝ → H := fun r ↦ hilbertBasisProj b K_seq m (J (v r))
  set g_m : ℝ → H := fun r ↦ ∑ i ∈ K_seq m, (𝒟 r (ψ i)) • b i
  obtain ⟨hgm_memLp, _⟩ := memLp_and_norm_sum_dual_smul b K_seq m ψ h𝒟_memLp
  have hgm_int_I : IntegrableOn g_m (Set.Icc a b_time) volume :=
    hgm_memLp.integrable one_le_two
  have hgm_sq_int_I : IntegrableOn (fun r ↦ ‖g_m r‖ ^ 2) (Set.Icc a b_time) volume :=
    hgm_memLp.integrable_norm_pow two_ne_zero
  have hF_deriv : ∀ r ∈ Set.Icc a b_time, HasDerivWithinAt F (g_m r) (Set.Icc a b_time) r :=
    fun r hr ↦ hasDerivWithinAt_hilbertBasisProj_comp b K_seq m J ψ h_compat h_deriv hr
  have hF_cont : ContinuousOn F (Set.Icc a b_time) :=
    fun r hr ↦ (hF_deriv r hr).continuousWithinAt
  have h_ordered : ∀ {s t : ℝ}, s ∈ Set.Icc a b_time → t ∈ Set.Icc a b_time → s ≤ t →
      ‖F t - F s‖ ≤ spectralTestNormSum K_seq ψ m * M * |t - s| ^ ((1 : ℝ) / 2) := by
    intro s t hs ht hst
    rcases eq_or_lt_of_le hst with rfl | hst_lt
    · simp
    have hsub_Icc : Set.Icc s t ⊆ Set.Icc a b_time := Set.Icc_subset_Icc hs.1 ht.2
    have hftc : ∫ r in s..t, g_m r = F t - F s := by
      refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le F g_m hst
        countable_empty (hF_cont.mono hsub_Icc) (fun r hr ↦ ?_) ?_
      · exact (hF_deriv r (hsub_Icc (Set.Ioo_subset_Icc_self hr.1))).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt hs.1 hr.1.1) (lt_of_lt_of_le hr.1.2 ht.2))
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
        exact hgm_int_I.mono_set (Set.Ioc_subset_Icc_self.trans hsub_Icc)
    have hdiff_eq : F t - F s = ∫ r in Set.Icc s t, g_m r := by
      rw [← hftc, intervalIntegral.integral_of_le hst, setIntegral_congr_set Ioc_ae_eq_Icc]
    have hnorm_le_I1 : ‖F t - F s‖ ≤ ∫ r in Set.Icc s t, ‖g_m r‖ := by
      rw [hdiff_eq]
      exact norm_integral_le_integral_norm g_m
    set I1 : ℝ := ∫ r in Set.Icc s t, ‖g_m r‖
    set I2 : ℝ := ∫ r in Set.Icc s t, ‖g_m r‖ ^ 2
    have hφ_int : IntegrableOn (fun r ↦ ‖g_m r‖) (Set.Icc s t) volume :=
      (hgm_int_I.mono_set hsub_Icc).norm
    have hφ2_int : IntegrableOn (fun r ↦ ‖g_m r‖ ^ 2) (Set.Icc s t) volume :=
      hgm_sq_int_I.mono_set hsub_Icc
    have hc_int : IntegrableOn (fun _ : ℝ ↦ I1 ^ 2) (Set.Icc s t) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hlen_pos : 0 < t - s := sub_pos.mpr hst_lt
    have hI1_sq_le_I2 : I1 ^ 2 ≤ (t - s) * I2 := by
      have hnonneg : 0 ≤ ∫ r in Set.Icc s t, ((t - s) * ‖g_m r‖ - I1) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hi1 : Integrable (fun r ↦ (t - s) ^ 2 * ‖g_m r‖ ^ 2)
          (volume.restrict (Set.Icc s t)) := hφ2_int.const_mul ((t - s) ^ 2)
      have hi2 : Integrable (fun r ↦ (2 * (t - s) * I1) * ‖g_m r‖)
          (volume.restrict (Set.Icc s t)) := hφ_int.const_mul (2 * (t - s) * I1)
      have h_add := integral_add' (μ := volume.restrict (Set.Icc s t)) (hi1.sub hi2) hc_int
      have h_sub := integral_sub' (μ := volume.restrict (Set.Icc s t)) hi1 hi2
      have h_cm1 : (∫ r in Set.Icc s t, (t - s) ^ 2 * ‖g_m r‖ ^ 2) = (t - s) ^ 2 * I2 :=
        integral_const_mul ((t - s) ^ 2) _
      have h_cm2 : (∫ r in Set.Icc s t, (2 * (t - s) * I1) * ‖g_m r‖) =
          (2 * (t - s) * I1) * I1 := integral_const_mul (2 * (t - s) * I1) _
      have h_cst : (∫ _ in Set.Icc s t, I1 ^ 2) = (t - s) * I1 ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hst, smul_eq_mul]
      have h_eq_fn : (fun r ↦ ((t - s) * ‖g_m r‖ - I1) ^ 2) =
          (((fun r ↦ (t - s) ^ 2 * ‖g_m r‖ ^ 2) -
            (fun r ↦ (2 * (t - s) * I1) * ‖g_m r‖)) + fun _ ↦ I1 ^ 2) := by
        ext r; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [h_eq_fn, h_add, h_sub, h_cm1, h_cm2, h_cst] at hnonneg
      have hquad : 0 ≤ (t - s) * ((t - s) * I2 - I1 ^ 2) := by linarith
      have hfac := nonneg_of_mul_nonneg_right hquad hlen_pos
      linarith
    have hI2_le : I2 ≤ (spectralTestNormSum K_seq ψ m * M) ^ 2 := by
      calc
        I2 ≤ ∫ r in Set.Icc a b_time, ‖g_m r‖ ^ 2 :=
          setIntegral_mono_set hgm_sq_int_I (Eventually.of_forall fun _ ↦ sq_nonneg _)
            hsub_Icc.eventuallySubset
        _ ≤ (spectralTestNormSum K_seq ψ m * M) ^ 2 :=
          integral_norm_sum_dual_smul_sq_le b K_seq m ψ h𝒟_memLp h𝒟_l2
    have hΓ_nn : 0 ≤ spectralTestNormSum K_seq ψ m := spectralTestNormSum_nonneg K_seq ψ m
    set B : ℝ := spectralTestNormSum K_seq ψ m * M * √(t - s)
    have hB_nn : 0 ≤ B := by positivity
    have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ ↦ norm_nonneg _
    have hI1_sq_le_B : I1 ^ 2 ≤ B ^ 2 := by
      calc
        I1 ^ 2 ≤ (t - s) * I2 := hI1_sq_le_I2
        _ ≤ (t - s) * (spectralTestNormSum K_seq ψ m * M) ^ 2 :=
          mul_le_mul_of_nonneg_left hI2_le hlen_pos.le
        _ = B ^ 2 := by
          have hsq : √(t - s) ^ 2 = t - s := Real.sq_sqrt hlen_pos.le
          calc
            (t - s) * (spectralTestNormSum K_seq ψ m * M) ^ 2 =
                (spectralTestNormSum K_seq ψ m * M) ^ 2 * √(t - s) ^ 2 := by
              rw [hsq, mul_comm]
            _ = B ^ 2 := (mul_pow _ _ 2).symm
    have hI1_le_B : I1 ≤ B := by nlinarith
    have hB_eq : B = spectralTestNormSum K_seq ψ m * M * |t - s| ^ ((1 : ℝ) / 2) := by
      dsimp [B]
      rw [abs_of_pos hlen_pos, Real.sqrt_eq_rpow]
    linarith
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact h_ordered hs ht hst
  · rw [norm_sub_rev, abs_sub_comm]
    exact h_ordered ht hs hts

/-- Equicontinuity on $I = [a, b]$ of the finite-mode projections
$t \mapsto P_m(J(v_n(t)))$ for a sequence of variational approximations with uniformly bounded
dual $L^2(I; X')$ derivatives. -/
theorem equicontinuous_hilbertBasisProj_of_dual_l2
    {K H V X : Type*} {W : ℕ → Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [∀ n, NormedAddCommGroup (W n)] [∀ n, InnerProductSpace ℝ (W n)]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : HilbertBasis K ℝ H) (K_seq : ℕ → Finset K) (m : ℕ)
    (J : V →L[ℝ] H) (ψ : K → X) {a b_time M : ℝ} (hM : 0 ≤ M)
    {u_n : ∀ n, ℝ → W n} {v_n : ℕ → ℝ → V} {Q_n : ∀ n, X →L[ℝ] W n}
    {𝒟_n : ℕ → ℝ → StrongDual ℝ X}
    (h_compat : ∀ n, ∀ s ∈ Set.Icc a b_time, ∀ i : K,
      ⟪u_n n s, Q_n n (ψ i)⟫_ℝ = ⟪J (v_n n s), b i⟫_ℝ)
    (h_deriv : ∀ n, ∀ t ∈ Set.Icc a b_time, ∀ i : K,
      HasDerivWithinAt (fun s ↦ ⟪u_n n s, Q_n n (ψ i)⟫_ℝ) (𝒟_n n t (ψ i))
        (Set.Icc a b_time) t)
    (h𝒟_memLp : ∀ n, MemLp (𝒟_n n) 2 (volume.restrict (Set.Icc a b_time)))
    (h𝒟_l2 : ∀ n, ∫ t in Set.Icc a b_time, ‖𝒟_n n t‖ ^ 2 ≤ M ^ 2) :
    Equicontinuous (fun n (t : Set.Icc a b_time) ↦
      hilbertBasisProj b K_seq m (J (v_n n t))) := by
  refine equicontinuous_of_uniform_holder (C := spectralTestNormSum K_seq ψ m * M)
    (α := (1 : ℝ) / 2) (by positivity) fun n s t ↦ ?_
  rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
  exact norm_hilbertBasisProj_sub_le_of_dual_l2 b K_seq m J ψ hM (h_compat n) (h_deriv n)
    (h𝒟_memLp n) (h𝒟_l2 n) t.1 t.2 s.1 s.2

end DualL2Holder

/-! ### Space--time spectral compactness in $L^2(I; H)$ -/

section SpectralCompactness

/-- Any continuous function on a compact interval $[a, b]$ belongs to $L^p([a, b]; E)$ for every
exponent $p \in [0, \infty]$. -/
theorem memLp_Icc_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b_time : ℝ} (hf : ContinuousOn f (Set.Icc a b_time)) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (Set.Icc a b_time)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_mem measurableSet_Icc).mono hC)

/-- Simultaneous strong $L^2(I; H)$ subsequence extraction and uniform convergence on $I = [a, b]$
of every finite-mode Galerkin projection $t \mapsto P_m(J(v_n(t)))$ under uniform $L^2(I; V)$,
uniform pointwise $H$, and modewise $\alpha$-Hölder bounds. -/
theorem exists_subseq_tendsto_Lp_and_uniform_proj
    {K V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis K ℝ H) {K_seq : ℕ → Finset K}
    (hK_mono : Monotone K_seq) (hK_union : (⋃ m, (K_seq m : Set K)) = Set.univ)
    {J : V →L[ℝ] H} (hJ_cpt : IsCompactOperator J)
    {a b_time R_V R_H α : ℝ} (hα : 0 < α)
    {v_n : ℕ → ℝ → V} (hv_cont : ∀ n, ContinuousOn (v_n n) (Set.Icc a b_time))
    (hv_memLp : ∀ n, MemLp (v_n n) 2 (volume.restrict (Set.Icc a b_time)))
    (hu_memLp : ∀ n, MemLp (fun t ↦ J (v_n n t)) 2 (volume.restrict (Set.Icc a b_time)))
    (hv_bdd : ∀ n, ‖(hv_memLp n).toLp (v_n n)‖ ≤ R_V)
    (hu_bdd : ∀ n, ∀ t ∈ Set.Icc a b_time, ‖J (v_n n t)‖ ≤ R_H)
    (h_holder : ∀ m : ℕ, ∃ C_m : ℝ, ∀ n : ℕ, ∀ s ∈ Set.Icc a b_time,
      ∀ t ∈ Set.Icc a b_time,
      ‖hilbertBasisProj b K_seq m (J (v_n n t)) -
        hilbertBasisProj b K_seq m (J (v_n n s))‖ ≤ C_m * |t - s| ^ α) :
    ∃ (φ : ℕ → ℕ) (u : Lp H 2 (volume.restrict (Set.Icc a b_time))),
      StrictMono φ ∧
      Tendsto (fun j ↦ (hu_memLp (φ j)).toLp (fun t ↦ J (v_n (φ j) t))) atTop (𝓝 u) ∧
      ∀ m : ℕ, ∃ w_m : ℝ → H,
        TendstoUniformlyOn
          (fun j t ↦ hilbertBasisProj b K_seq m (J (v_n (φ j) t)))
          w_m atTop (Set.Icc a b_time) := by
  classical
  let I : Set ℝ := Set.Icc a b_time
  let μ : Measure ℝ := volume.restrict I
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let H_m : ℕ → Submodule ℝ H := hilbertBasisSubspace b K_seq
  have hProper : ∀ m, ProperSpace (H_m m) := fun m ↦ FiniteDimensional.proper ℝ (H_m m)
  let F_m : ∀ m : ℕ, ℕ → (I →ᵇ H_m m) := fun m n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : I ↦ hilbertBasisProjOnto b K_seq m (J (v_n n t)),
        (hilbertBasisProjOnto b K_seq m).continuous.comp
          ((J.continuous.comp_continuousOn (hv_cont n)).domRestrict)⟩
  have hK_cpt : ∀ m : ℕ, IsCompact (closure (Set.range (F_m m))) := by
    intro m
    let _ : ProperSpace (H_m m) := hProper m
    obtain ⟨C_m, hCm⟩ := h_holder m
    have hequi_seq : Equicontinuous (fun n (t : I) ↦ (F_m m n) t) := by
      refine equicontinuous_of_uniform_holder (C := C_m) hα fun n x y ↦ ?_
      rw [BoundedContinuousFunction.mkOfCompact_apply,
        BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        Subtype.dist_eq, coe_hilbertBasisProjOnto_apply, coe_hilbertBasisProjOnto_apply,
        dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
      exact hCm n y.1 y.2 x.1 x.2
    have hequi_range : Equicontinuous ((↑) : Set.range (F_m m) → I → H_m m) := by
      intro x₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := Metric.equicontinuousAt_iff.mp (hequi_seq x₀) ε hε
      exact ⟨δ, hδ, fun y hy ⟨_, n, rfl⟩ ↦ h y hy n⟩
    exact BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : H_m m) (max R_H 0))
      (isCompact_closedBall (0 : H_m m) (max R_H 0))
      (Set.range (F_m m))
      (by
        rintro _ x ⟨n, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖(hilbertBasisProjOnto b K_seq m (J (v_n n x.1)) : H)‖ ≤ max R_H 0
        rw [coe_hilbertBasisProjOnto_apply]
        exact le_trans (norm_hilbertBasisProj_apply_le b K_seq m _)
          (le_trans (hu_bdd n x.1 x.2) (le_max_left R_H 0)))
      hequi_range
  have : ∀ m, CompactSpace ↥(closure (Set.range (F_m m))) :=
    fun m ↦ isCompact_iff_compactSpace.mp (hK_cpt m)
  obtain ⟨g_lim, φ, hφ, hφ_lim⟩ := SeqCompactSpace.tendsto_subseq
    (fun n : ℕ ↦ (fun m : ℕ ↦
      (⟨F_m m n, subset_closure ⟨n, rfl⟩⟩ : ↥(closure (Set.range (F_m m))))))
  have hF_tendsto : ∀ m : ℕ, Tendsto (fun j ↦ F_m m (φ j)) atTop (𝓝 (g_lim m).1) := fun m ↦
    (continuous_subtype_val.tendsto (g_lim m)).comp (tendsto_pi_nhds.mp hφ_lim m)
  let w_m : ℕ → ℝ → H := fun m t ↦ if ht : t ∈ I then ((g_lim m).1 ⟨t, ht⟩ : H) else 0
  have hw_unif : ∀ m : ℕ, TendstoUniformlyOn
      (fun j t ↦ hilbertBasisProj b K_seq m (J (v_n (φ j) t))) (w_m m) atTop I := by
    intro m
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine (Metric.tendsto_nhds.mp (hF_tendsto m) ε hε).mono fun j hj t ht ↦ ?_
    let pt : I := ⟨t, ht⟩
    have hpt : dist ((g_lim m).1 pt) (F_m m (φ j) pt) ≤ dist (g_lim m).1 (F_m m (φ j)) :=
      BoundedContinuousFunction.dist_coe_le_dist pt
    have hd_eq : dist (w_m m t) (hilbertBasisProj b K_seq m (J (v_n (φ j) t))) =
        dist ((g_lim m).1 pt) (F_m m (φ j) pt) := by
      simp [w_m, pt, ht, F_m, Subtype.dist_eq]
    rw [hd_eq]
    exact lt_of_le_of_lt hpt (by rwa [dist_comm])
  let U_seq : ℕ → Lp H 2 μ := fun n ↦ (hu_memLp n).toLp (fun t ↦ J (v_n n t))
  let V_seq : ℕ → Lp V 2 μ := fun n ↦ (hv_memLp n).toLp (v_n n)
  let U_proj : ℕ → ℕ → Lp H 2 μ := fun m n ↦
    ((hilbertBasisProj b K_seq m).comp J).compLp (V_seq n)
  have htail_bound : ∀ (m n : ℕ),
      ‖U_seq n - U_proj m n‖ ≤
        ‖J - (hilbertBasisProj b K_seq m).comp J‖ * max R_V 0 := by
    intro m n
    have heq : U_seq n - U_proj m n =
        (J - (hilbertBasisProj b K_seq m).comp J).compLp (V_seq n) := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_sub (U_seq n) (U_proj m n),
        (hu_memLp n).coeFn_toLp,
        ((hilbertBasisProj b K_seq m).comp J).coeFn_compLp' (V_seq n),
        (J - (hilbertBasisProj b K_seq m).comp J).coeFn_compLp' (V_seq n),
        (hv_memLp n).coeFn_toLp] with t hsub hu hup hdiff hv
      dsimp only [U_seq, U_proj, V_seq] at hsub hup hdiff ⊢
      rw [hsub, Pi.sub_apply, hu, hup, hdiff, hv]
      rfl
    rw [heq]
    calc
      ‖(J - (hilbertBasisProj b K_seq m).comp J).compLp (V_seq n)‖ ≤
          ‖J - (hilbertBasisProj b K_seq m).comp J‖ * ‖V_seq n‖ :=
        ContinuousLinearMap.norm_compLp_le _ _
      _ ≤ ‖J - (hilbertBasisProj b K_seq m).comp J‖ * max R_V 0 :=
        mul_le_mul_of_nonneg_left (le_trans (hv_bdd n) (le_max_left R_V 0)) (norm_nonneg _)
  have hcauchy : CauchySeq (fun j ↦ U_seq (φ j)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htail_lim :=
      tendsto_opNorm_sub_hilbertBasisProj_comp_of_isCompactOperator b hK_mono hK_union hJ_cpt
    have hR_pos : 0 < max R_V 0 + 1 := by positivity
    obtain ⟨m, hm⟩ := eventually_atTop.mp <|
      Metric.tendsto_nhds.mp htail_lim ((ε / 3) / (max R_V 0 + 1)) (by positivity)
    have hm0 : ‖J - (hilbertBasisProj b K_seq m).comp J‖ < (ε / 3) / (max R_V 0 + 1) := by
      have h := hm m le_rfl
      rwa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    have hm_tail : ∀ n : ℕ, ‖U_seq n - U_proj m n‖ < ε / 3 := fun n ↦ by
      calc
        ‖U_seq n - U_proj m n‖ ≤
            ‖J - (hilbertBasisProj b K_seq m).comp J‖ * max R_V 0 := htail_bound m n
        _ ≤ ‖J - (hilbertBasisProj b K_seq m).comp J‖ * (max R_V 0 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < ((ε / 3) / (max R_V 0 + 1)) * (max R_V 0 + 1) :=
          mul_lt_mul_of_pos_right hm0 hR_pos
        _ = ε / 3 := div_mul_cancel₀ (ε / 3) hR_pos.ne'
    have : IsFiniteMeasure μ := ⟨by
      dsimp only [μ]
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_Icc_lt_top⟩
    set L_vol : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ + 1
    have hL_pos : 0 < L_vol := by positivity
    set δ : ℝ := (ε / 3) / L_vol
    have hδ_pos : 0 < δ := div_pos (by positivity) hL_pos
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      Metric.tendstoUniformlyOn_iff.mp (hw_unif m) (δ / 2) (half_pos hδ_pos)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hproj_jk : ‖U_proj m (φ j) - U_proj m (φ k)‖ < ε / 3 := by
      have hae : ∀ᵐ t ∂μ, ‖(U_proj m (φ j) - U_proj m (φ k)) t‖ ≤ δ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          Lp.coeFn_sub (U_proj m (φ j)) (U_proj m (φ k)),
          ((hilbertBasisProj b K_seq m).comp J).coeFn_compLp' (V_seq (φ j)),
          ((hilbertBasisProj b K_seq m).comp J).coeFn_compLp' (V_seq (φ k)),
          (hv_memLp (φ j)).coeFn_toLp,
          (hv_memLp (φ k)).coeFn_toLp] with t ht hsub h1 h2 hv1 hv2
        dsimp only [U_proj, V_seq] at hsub h1 h2 ⊢
        rw [hsub, Pi.sub_apply, h1, h2, hv1, hv2, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ← dist_eq_norm]
        have hdj := hN j hj t ht
        have hdk := hN k hk t ht
        linarith [dist_triangle_left
          (hilbertBasisProj b K_seq m (J (v_n (φ j) t)))
          (hilbertBasisProj b K_seq m (J (v_n (φ k) t))) (w_m m t)]
      calc
        ‖U_proj m (φ j) - U_proj m (φ k)‖ ≤
            (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * δ :=
          Lp.norm_le_of_ae_bound hδ_pos.le hae
        _ < L_vol * δ := mul_lt_mul_of_pos_right (by dsimp [L_vol]; linarith) hδ_pos
        _ = ε / 3 := mul_div_cancel₀ (ε / 3) hL_pos.ne'
    rw [dist_eq_norm]
    have htri : U_seq (φ j) - U_seq (φ k) =
        (U_seq (φ j) - U_proj m (φ j)) +
          (U_proj m (φ j) - U_proj m (φ k)) -
          (U_seq (φ k) - U_proj m (φ k)) := by abel
    have htri_norm : ‖U_seq (φ j) - U_seq (φ k)‖ ≤
        ‖U_seq (φ j) - U_proj m (φ j)‖ +
          ‖U_proj m (φ j) - U_proj m (φ k)‖ +
          ‖U_seq (φ k) - U_proj m (φ k)‖ := by
      rw [htri]
      have h1 := norm_sub_le
        ((U_seq (φ j) - U_proj m (φ j)) + (U_proj m (φ j) - U_proj m (φ k)))
        (U_seq (φ k) - U_proj m (φ k))
      have h2 := norm_add_le
        (U_seq (φ j) - U_proj m (φ j))
        (U_proj m (φ j) - U_proj m (φ k))
      linarith
    linarith [hm_tail (φ j), hproj_jk, hm_tail (φ k)]
  obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨φ, u, hφ, hu_lim, fun m ↦ ⟨w_m m, hw_unif m⟩⟩

/-- Space--time spectral compactness in $L^2(I; H)$ under uniform $L^2(I; V)$, uniform pointwise
$H$, and modewise $\alpha$-Hölder bounds. -/
theorem spectral_l2_compactness
    {K V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis K ℝ H) {K_seq : ℕ → Finset K}
    (hK_mono : Monotone K_seq) (hK_union : (⋃ m, (K_seq m : Set K)) = Set.univ)
    {J : V →L[ℝ] H} (hJ_cpt : IsCompactOperator J)
    {a b_time R_V R_H α : ℝ} (hα : 0 < α)
    {v_n : ℕ → ℝ → V} (hv_cont : ∀ n, ContinuousOn (v_n n) (Set.Icc a b_time))
    (hv_memLp : ∀ n, MemLp (v_n n) 2 (volume.restrict (Set.Icc a b_time)))
    (hu_memLp : ∀ n, MemLp (fun t ↦ J (v_n n t)) 2 (volume.restrict (Set.Icc a b_time)))
    (hv_bdd : ∀ n, ‖(hv_memLp n).toLp (v_n n)‖ ≤ R_V)
    (hu_bdd : ∀ n, ∀ t ∈ Set.Icc a b_time, ‖J (v_n n t)‖ ≤ R_H)
    (h_holder : ∀ m : ℕ, ∃ C_m : ℝ, ∀ n : ℕ, ∀ s ∈ Set.Icc a b_time,
      ∀ t ∈ Set.Icc a b_time,
      ‖hilbertBasisProj b K_seq m (J (v_n n t)) -
        hilbertBasisProj b K_seq m (J (v_n n s))‖ ≤ C_m * |t - s| ^ α) :
    ∃ (φ : ℕ → ℕ) (u : Lp H 2 (volume.restrict (Set.Icc a b_time))),
      StrictMono φ ∧
      Tendsto (fun j ↦ (hu_memLp (φ j)).toLp (fun t ↦ J (v_n (φ j) t))) atTop (𝓝 u) := by
  obtain ⟨φ, u, hφ, hu_lim, _⟩ := exists_subseq_tendsto_Lp_and_uniform_proj b hK_mono hK_union
    hJ_cpt hα hv_cont hv_memLp hu_memLp hv_bdd hu_bdd h_holder
  exact ⟨φ, u, hφ, hu_lim⟩

/-- Space--time spectral compactness in $L^2(I; H)$ stated directly with the measure-theoretic
$L^\infty(I; H)$ essential-supremum bound `eLpNorm _ ⊤ ≤ ENNReal.ofReal R_H`. -/
theorem spectral_l2_compactness_of_eLpNorm_top_le
    {K V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis K ℝ H) {K_seq : ℕ → Finset K}
    (hK_mono : Monotone K_seq) (hK_union : (⋃ m, (K_seq m : Set K)) = Set.univ)
    {J : V →L[ℝ] H} (hJ_cpt : IsCompactOperator J)
    {a b_time R_V R_H α : ℝ} (hα : 0 < α)
    {v_n : ℕ → ℝ → V} (hv_cont : ∀ n, ContinuousOn (v_n n) (Set.Icc a b_time))
    (hv_memLp : ∀ n, MemLp (v_n n) 2 (volume.restrict (Set.Icc a b_time)))
    (hu_memLp : ∀ n, MemLp (fun t ↦ J (v_n n t)) 2 (volume.restrict (Set.Icc a b_time)))
    (hv_bdd : ∀ n, ‖(hv_memLp n).toLp (v_n n)‖ ≤ R_V)
    (hu_bdd : ∀ n, eLpNorm (fun t ↦ J (v_n n t)) ⊤
      (volume.restrict (Set.Icc a b_time)) ≤ ENNReal.ofReal R_H)
    (h_holder : ∀ m : ℕ, ∃ C_m : ℝ, ∀ n : ℕ, ∀ s ∈ Set.Icc a b_time,
      ∀ t ∈ Set.Icc a b_time,
      ‖hilbertBasisProj b K_seq m (J (v_n n t)) -
        hilbertBasisProj b K_seq m (J (v_n n s))‖ ≤ C_m * |t - s| ^ α) :
    ∃ (φ : ℕ → ℕ) (u : Lp H 2 (volume.restrict (Set.Icc a b_time))),
      StrictMono φ ∧
      Tendsto (fun j ↦ (hu_memLp (φ j)).toLp (fun t ↦ J (v_n (φ j) t))) atTop (𝓝 u) := by
  by_cases hab : a < b_time
  · have hu_pt : ∀ n, ∀ t ∈ Set.Icc a b_time, ‖J (v_n n t)‖ ≤ max R_H 0 := by
      intro n t ht
      by_contra hgt
      push Not at hgt
      set R' : ℝ := max R_H 0
      have hcont_norm : ContinuousOn (fun s ↦ ‖J (v_n n s)‖) (Set.Icc a b_time) :=
        continuous_norm.comp_continuousOn (J.continuous.comp_continuousOn (hv_cont n))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont_norm t ht)
        ((‖J (v_n n t)‖ - R') / 2) (by linarith)
      set l : ℝ := max a (t - δ / 2)
      set r : ℝ := min b_time (t + δ / 2)
      have hlr : l < r := by
        simp only [l, r, lt_min_iff, max_lt_iff]
        exact ⟨⟨hab, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
      have hsub : Set.Icc l r ⊆ Set.Icc a b_time :=
        Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
      have hae : ∀ᵐ s ∂volume.restrict (Set.Icc a b_time), ‖J (v_n n s)‖ ≤ R' := by
        have htop : essSup (fun s ↦ ‖J (v_n n s)‖ₑ)
            (volume.restrict (Set.Icc a b_time)) ≤ ENNReal.ofReal R' := by
          rw [← eLpNormEssSup_eq_essSup_eNorm,
            ← eLpNorm_exponent_top (hu_memLp n).aestronglyMeasurable]
          exact le_trans (hu_bdd n) (ENNReal.ofReal_le_ofReal (le_max_left R_H 0))
        exact (ENNReal.ae_le_essSup (fun s ↦ ‖J (v_n n s)‖ₑ)).mono fun s hs ↦ by
          have hs' : ENNReal.ofReal ‖J (v_n n s)‖ ≤ ENNReal.ofReal R' := by
            rw [ofReal_norm]
            exact le_trans hs htop
          exact (ENNReal.ofReal_le_ofReal_iff (le_max_right R_H 0)).mp hs'
      have hnull : volume (Set.Icc l r) = 0 := by
        have hae_sub : ∀ᵐ s ∂volume.restrict (Set.Icc l r), False := by
          have hae' : ∀ᵐ s ∂volume.restrict (Set.Icc l r), ‖J (v_n n s)‖ ≤ R' :=
            ae_restrict_of_ae_restrict_of_subset hsub hae
          filter_upwards [hae', ae_restrict_mem measurableSet_Icc] with s hs_le hs_mem
          have hs_dist : dist s t < δ := by
            rw [Real.dist_eq, abs_lt]
            have hl1 : t - δ / 2 ≤ s := le_trans (le_max_right _ _) hs_mem.1
            have hr1 : s ≤ t + δ / 2 := le_trans hs_mem.2 (min_le_right _ _)
            exact ⟨by linarith, by linarith⟩
          have hs_gt := hδ (hsub hs_mem) hs_dist
          rw [Real.dist_eq] at hs_gt
          linarith [(abs_lt.mp hs_gt).1]
        rwa [ae_iff, not_false_eq_true, Set.ofPred_true,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hae_sub
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hnull
      linarith
    exact spectral_l2_compactness b hK_mono hK_union hJ_cpt hα hv_cont hv_memLp hu_memLp
      hv_bdd hu_pt h_holder
  · push Not at hab
    have hvol : volume (Set.Icc a b_time) = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
      linarith
    have hμ0 : volume.restrict (Set.Icc a b_time) = 0 := Measure.restrict_eq_zero.mpr hvol
    refine ⟨id, 0, strictMono_id, ?_⟩
    have hzero : ∀ j : ℕ,
        (hu_memLp j).toLp (fun t ↦ J (v_n j t)) = 0 := fun j ↦ by
      rw [← norm_eq_zero, Lp.norm_def]
      have he : eLpNorm ((hu_memLp j).toLp (fun t ↦ J (v_n j t))) 2
          (volume.restrict (Set.Icc a b_time)) = 0 := by
        let g : ℝ → H := (hu_memLp j).toLp (fun t ↦ J (v_n j t))
        change eLpNorm g 2 (volume.restrict (Set.Icc a b_time)) = 0
        rw [hμ0, eLpNorm_measure_zero]
      rw [he, ENNReal.toReal_zero]
    simp [hzero]

end SpectralCompactness

/-! ### Hilbert weak compactness, weakly continuous representatives, and energy WLSC -/

section WeakCompactnessAndLimits

/-- Every complete real Hilbert space is reflexive: the canonical isometric embedding into its
strong bidual is surjective. -/
private theorem surjective_inclusionInDoubleDual_of_hilbert
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro Φ
  set e : E ≃ₗᵢ[ℝ] StrongDual ℝ E := InnerProductSpace.toDual ℝ E
  let ψ : StrongDual ℝ E := Φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨e.symm ψ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf_eq : e (e.symm f) = f := e.apply_symm_apply f
  calc
    NormedSpace.inclusionInDoubleDual ℝ E (e.symm ψ) f = f (e.symm ψ) := rfl
    _ = ⟪e.symm f, e.symm ψ⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
    _ = ⟪e.symm ψ, e.symm f⟫_ℝ := real_inner_comm _ _
    _ = ψ (e.symm f) := InnerProductSpace.toDual_symm_apply
    _ = Φ (e (e.symm f)) := rfl
    _ = Φ f := congr_arg Φ hf_eq

/-- Bounded sequences in a complete real Hilbert space admit a weakly convergent subsequence
whose weak limit satisfies the same norm bound. -/
theorem exists_subseq_weak_inner_tendsto_of_bounded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {x : ℕ → E} {C : ℝ} (hx : ∀ n : ℕ, ‖x n‖ ≤ C) :
    ∃ x₀ : E, ‖x₀‖ ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ y : E, Tendsto (fun k ↦ ⟪x (φ k), y⟫_ℝ) atTop (𝓝 ⟪x₀, y⟫_ℝ) := by
  have hK : IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) C) :=
    TauCeti.isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_of_hilbert 0 C
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
  obtain ⟨_, ⟨x₀, hx₀_mem, rfl⟩, φ, hφ, hlim⟩ := hseq (x := fun n ↦ toWeakSpace ℝ E (x n))
    fun n ↦ Set.mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hx n))
  refine ⟨x₀, mem_closedBall_zero_iff.mp hx₀_mem, φ, hφ, fun y ↦ ?_⟩
  have heval := (WeakBilin.eval_continuous (topDualPairing ℝ E).flip
    (InnerProductSpace.toDual ℝ E y)).tendsto (toWeakSpace ℝ E x₀)
  have hcomp := heval.comp hlim
  have hval : (topDualPairing ℝ E).flip (toWeakSpace ℝ E x₀)
      (InnerProductSpace.toDual ℝ E y) = ⟪x₀, y⟫_ℝ :=
    real_inner_comm x₀ y
  rw [hval] at hcomp
  exact hcomp.congr fun k ↦ real_inner_comm (x (φ k)) y

/-- Continuous linear maps between complete real Hilbert spaces preserve weak inner-product
convergence. -/
theorem weak_inner_tendsto_comp
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {x_k : ℕ → E} {x : E}
    (hx : ∀ y : E, Tendsto (fun k ↦ ⟪x_k k, y⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ)) (z : F) :
    Tendsto (fun k ↦ ⟪L (x_k k), z⟫_ℝ) atTop (𝓝 ⟪L x, z⟫_ℝ) := by
  simpa only [ContinuousLinearMap.adjoint_inner_right] using
    hx ((ContinuousLinearMap.adjoint L) z)

/-- If $x_k \rightharpoonup x$ weakly and $x_k \to y$ strongly in a real inner product space,
then $x = y$. -/
theorem eq_of_weak_inner_tendsto_and_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x_k : ℕ → E} {x y : E}
    (hw : ∀ z : E, Tendsto (fun k ↦ ⟪x_k k, z⟫_ℝ) atTop (𝓝 ⟪x, z⟫_ℝ))
    (hs : Tendsto x_k atTop (𝓝 y)) :
    x = y := by
  refine ext_inner_right (𝕜 := ℝ) fun z ↦ ?_
  exact tendsto_nhds_unique (hw z) (hs.inner tendsto_const_nhds)

/-- Construction of the weakly continuous velocity representative $u_c : \mathbb{R} \to H$ on
$I = [a, b]$ from uniformly bounded continuous paths $(u_k)_{k \in \mathbb{N}}$ converging
strongly in $L^2(I; H)$ to $u_H$ and whose finite-mode projections converge uniformly on $I$. -/
theorem exists_weaklyContinuous_representative_of_uniform_proj
    {K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b_time R : ℝ} (hab : a ≤ b_time) (hR : 0 ≤ R)
    (b : HilbertBasis K ℝ H) {K_seq : ℕ → Finset K}
    (hK_mono : Monotone K_seq) (hK_union : (⋃ m, (K_seq m : Set K)) = Set.univ)
    {u_k : ℕ → ℝ → H} (hu_cont : ∀ k, ContinuousOn (u_k k) (Set.Icc a b_time))
    (hu_bdd : ∀ k, ∀ t ∈ Set.Icc a b_time, ‖u_k k t‖ ≤ R)
    (hu_memLp : ∀ k, MemLp (u_k k) 2 (volume.restrict (Set.Icc a b_time)))
    {u_H : Lp H 2 (volume.restrict (Set.Icc a b_time))}
    (hu_Lp : Tendsto (fun k ↦ (hu_memLp k).toLp (u_k k)) atTop (𝓝 u_H))
    (hu_proj : ∀ m : ℕ, ∃ w_m : ℝ → H,
      TendstoUniformlyOn (fun k t ↦ hilbertBasisProj b K_seq m (u_k k t))
        w_m atTop (Set.Icc a b_time)) :
    ∃ u_c : ℝ → H,
      (∀ t ∈ Set.Icc a b_time, ∀ y : H,
        Tendsto (fun k ↦ ⟪u_k k t, y⟫_ℝ) atTop (𝓝 ⟪u_c t, y⟫_ℝ)) ∧
      (∀ m : ℕ, TendstoUniformlyOn
        (fun k t ↦ hilbertBasisProj b K_seq m (u_k k t))
        (fun t ↦ hilbertBasisProj b K_seq m (u_c t)) atTop (Set.Icc a b_time)) ∧
      (∀ y : H, ContinuousOn (fun t ↦ ⟪u_c t, y⟫_ℝ) (Set.Icc a b_time)) ∧
      (∀ t ∈ Set.Icc a b_time, ‖u_c t‖ ≤ R) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc a b_time), u_c t = u_H t) ∧
      (∀ u₀ : H, Tendsto (fun k ↦ u_k k a) atTop (𝓝 u₀) → u_c a = u₀) ∧
      (eLpNorm u_H ⊤ (volume.restrict (Set.Icc a b_time)) ≤ ENNReal.ofReal R ∧
        MemLp u_H ⊤ (volume.restrict (Set.Icc a b_time))) := by
  classical
  let I : Set ℝ := Set.Icc a b_time
  let μ : Measure ℝ := volume.restrict I
  choose w hw using hu_proj
  have hcauchy_inner : ∀ t ∈ I, ∀ y : H, CauchySeq (fun k ↦ ⟪u_k k t, y⟫_ℝ) := by
    intro t ht y
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hR1 : 0 < R + 1 := by positivity
    have hpy := tendsto_hilbertBasisProj b hK_mono hK_union y
    obtain ⟨m, hm⟩ := eventually_atTop.mp <|
      Metric.tendsto_nhds.mp hpy ((ε / 3) / (R + 1)) (by positivity)
    have hm0 : ‖y - hilbertBasisProj b K_seq m y‖ < (ε / 3) / (R + 1) := by
      have h := hm m le_rfl
      rwa [dist_comm, dist_eq_norm] at h
    have hrem : ∀ k : ℕ,
        |⟪u_k k t, y⟫_ℝ - ⟪u_k k t, hilbertBasisProj b K_seq m y⟫_ℝ| < ε / 3 := fun k ↦ by
      rw [← inner_sub_right]
      calc
        |⟪u_k k t, y - hilbertBasisProj b K_seq m y⟫_ℝ| ≤
            ‖u_k k t‖ * ‖y - hilbertBasisProj b K_seq m y‖ := abs_real_inner_le_norm _ _
        _ ≤ (R + 1) * ‖y - hilbertBasisProj b K_seq m y‖ :=
          mul_le_mul_of_nonneg_right (le_trans (hu_bdd k t ht) (by linarith)) (norm_nonneg _)
        _ < (R + 1) * ((ε / 3) / (R + 1)) := mul_lt_mul_of_pos_left hm0 hR1
        _ = ε / 3 := mul_div_cancel₀ (ε / 3) hR1.ne'
    have hproj_conv : Tendsto (fun k ↦ ⟪u_k k t, hilbertBasisProj b K_seq m y⟫_ℝ)
        atTop (𝓝 ⟪w m t, y⟫_ℝ) := by
      have hpt : Tendsto (fun k ↦ hilbertBasisProj b K_seq m (u_k k t)) atTop (𝓝 (w m t)) :=
        (hw m).tendsto_at ht
      simpa only [inner_hilbertBasisProj_left_eq_right] using
        hpt.inner (𝕜 := ℝ) tendsto_const_nhds
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hproj_conv.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hjk := hN j hj k hk
    rw [Real.dist_eq] at hjk
    exact ⟨by linarith [(abs_lt.mp (hrem j)).1, (abs_lt.mp (hrem k)).2, (abs_lt.mp hjk).1],
      by linarith [(abs_lt.mp (hrem j)).2, (abs_lt.mp (hrem k)).1, (abs_lt.mp hjk).2]⟩
  choose L hL using fun (t : I) (y : H) ↦ cauchySeq_tendsto_of_complete (hcauchy_inner t.1 t.2 y)
  let L_lin : I → H →ₗ[ℝ] ℝ := fun t ↦
    { toFun := L t
      map_add' := fun y₁ y₂ ↦ tendsto_nhds_unique (hL t (y₁ + y₂)) <| by
        simpa only [inner_add_right] using (hL t y₁).add (hL t y₂)
      map_smul' := fun c y ↦ tendsto_nhds_unique (hL t (c • y)) <| by
        simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using
          (hL t y).const_mul c }
  let L_clm : I → StrongDual ℝ H := fun t ↦
    (L_lin t).mkContinuous R fun y ↦ by
      rw [Real.norm_eq_abs]
      refine le_of_tendsto (hL t y).abs (Eventually.of_forall fun k ↦ ?_)
      exact le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_right (hu_bdd k t.1 t.2) (norm_nonneg y))
  let u_c : ℝ → H := fun t ↦
    if ht : t ∈ I then (InnerProductSpace.toDual ℝ H).symm (L_clm ⟨t, ht⟩) else 0
  have huc_at : ∀ (t : ℝ) (ht : t ∈ I),
      u_c t = (InnerProductSpace.toDual ℝ H).symm (L_clm ⟨t, ht⟩) := fun t ht ↦ by
    dsimp only [u_c]; split_ifs; rfl
  have ha_part : ∀ t ∈ I, ∀ y : H,
      Tendsto (fun k ↦ ⟪u_k k t, y⟫_ℝ) atTop (𝓝 ⟪u_c t, y⟫_ℝ) := fun t ht y ↦ by
    rw [huc_at t ht, InnerProductSpace.toDual_symm_apply]
    exact hL ⟨t, ht⟩ y
  have hd_part : ∀ t ∈ I, ‖u_c t‖ ≤ R := fun t ht ↦ by
    rw [huc_at t ht, LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le (L_lin ⟨t, ht⟩) hR _
  have hb_part : ∀ m : ℕ, TendstoUniformlyOn
      (fun k t ↦ hilbertBasisProj b K_seq m (u_k k t))
      (fun t ↦ hilbertBasisProj b K_seq m (u_c t)) atTop I := fun m ↦
    (hw m).congr_right fun t ht ↦ ext_inner_right (𝕜 := ℝ) fun y ↦ tendsto_nhds_unique
      (((hw m).tendsto_at ht).inner tendsto_const_nhds)
      (by simpa only [inner_hilbertBasisProj_left_eq_right] using
        ha_part t ht (hilbertBasisProj b K_seq m y))
  have hc_part : ∀ y : H, ContinuousOn (fun t ↦ ⟪u_c t, y⟫_ℝ) I := fun y ↦ by
    have hPm_cont : ∀ m : ℕ,
        ContinuousOn (fun t ↦ ⟪u_c t, hilbertBasisProj b K_seq m y⟫_ℝ) I := fun m ↦ by
      have hvec_cont : ContinuousOn (fun t ↦ hilbertBasisProj b K_seq m (u_c t)) I :=
        (hb_part m).continuousOn <|
          (Eventually.of_forall fun k ↦
            (hilbertBasisProj b K_seq m).continuous.comp_continuousOn (hu_cont k)).frequently
      exact (hvec_cont.inner continuousOn_const).congr
        fun t _ ↦ (inner_hilbertBasisProj_left_eq_right b K_seq m (u_c t) y).symm
    have hPm_unif : TendstoUniformlyOn
        (fun m t ↦ ⟪u_c t, hilbertBasisProj b K_seq m y⟫_ℝ)
        (fun t ↦ ⟪u_c t, y⟫_ℝ) atTop I := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hR1 : 0 < R + 1 := by positivity
      refine (Metric.tendsto_nhds.mp (tendsto_hilbertBasisProj b hK_mono hK_union y)
        (ε / (R + 1)) (div_pos hε hR1)).mono fun m hm t ht ↦ ?_
      rw [dist_comm, dist_eq_norm] at hm
      rw [Real.dist_eq, ← inner_sub_right]
      calc
        |⟪u_c t, y - hilbertBasisProj b K_seq m y⟫_ℝ| ≤
            ‖u_c t‖ * ‖y - hilbertBasisProj b K_seq m y‖ := abs_real_inner_le_norm _ _
        _ ≤ (R + 1) * ‖y - hilbertBasisProj b K_seq m y‖ :=
          mul_le_mul_of_nonneg_right (le_trans (hd_part t ht) (by linarith)) (norm_nonneg _)
        _ < (R + 1) * (ε / (R + 1)) := mul_lt_mul_of_pos_left hm hR1
        _ = ε := mul_div_cancel₀ ε hR1.ne'
    exact hPm_unif.continuousOn (Eventually.of_forall hPm_cont).frequently
  have he_part : ∀ᵐ t ∂μ, u_c t = u_H t := by
    obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hu_Lp).exists_seq_tendsto_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc, hψ_ae,
      ae_all_iff.mpr fun j ↦ (hu_memLp (ψ j)).coeFn_toLp] with t ht hlim hcoe
    exact eq_of_weak_inner_tendsto_and_tendsto
      (fun y ↦ (ha_part t ht y).comp hψ_mono.tendsto_atTop)
      (by simpa only [hcoe] using hlim)
  have hf_part : ∀ u₀ : H, Tendsto (fun k ↦ u_k k a) atTop (𝓝 u₀) → u_c a = u₀ :=
    fun _ hu₀ ↦ eq_of_weak_inner_tendsto_and_tendsto (ha_part a (Set.left_mem_Icc.mpr hab)) hu₀
  have hg_ae_norm : ∀ᵐ t ∂μ, ‖u_H t‖ ≤ R := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, he_part] with t ht h_eq
    exact h_eq ▸ hd_part t ht
  exact ⟨u_c, ha_part, hb_part, hc_part, hd_part, he_part, hf_part,
    by rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u_H)]
       exact eLpNormEssSup_le_of_ae_bound hg_ae_norm,
    MemLp.of_bound (Lp.aestronglyMeasurable u_H) R hg_ae_norm⟩

/-- Weak lower semicontinuity of the coupled space--time energy functional
$\|x\|^2 + 2 \int_a^t \|g(s)\|^2 \, ds$ under weak inner-product convergence in $H$ and in
$L^2([a, b]; \mathcal{G})$ for every $t \le b$. -/
theorem norm_sq_add_two_integral_le_of_weak_tendsto
    {H 𝒢 : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup 𝒢] [InnerProductSpace ℝ 𝒢]
    {a t b_time B_lim : ℝ} (htb : t ≤ b_time)
    {x_k : ℕ → H} {x : H}
    (hx : ∀ y : H, Tendsto (fun k ↦ ⟪x_k k, y⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ))
    {g_k : ℕ → Lp 𝒢 2 (volume.restrict (Set.Icc a b_time))}
    {g : Lp 𝒢 2 (volume.restrict (Set.Icc a b_time))}
    (hg : ∀ ψ : Lp 𝒢 2 (volume.restrict (Set.Icc a b_time)),
      Tendsto (fun k ↦ ⟪g_k k, ψ⟫_ℝ) atTop (𝓝 ⟪g, ψ⟫_ℝ))
    {B : ℕ → ℝ}
    (hB_le : ∀ k : ℕ, ‖x_k k‖ ^ 2 + 2 * ∫ s in Set.Icc a t, ‖g_k k s‖ ^ 2 ≤ B k)
    (hB_lim : Tendsto B atTop (𝓝 B_lim)) :
    ‖x‖ ^ 2 + 2 * ∫ s in Set.Icc a t, ‖g s‖ ^ 2 ≤ B_lim := by
  let I : Set ℝ := Set.Icc a b_time
  let I_t : Set ℝ := Set.Icc a t
  let μ : Measure ℝ := volume.restrict I
  have hsub : I_t ⊆ I := Set.Icc_subset_Icc_right htb
  have h_ind_mem : MemLp (I_t.indicator (g : ℝ → 𝒢)) 2 μ :=
    (Lp.memLp g).indicator measurableSet_Icc.nullMeasurableSet
  let ψ_t : Lp 𝒢 2 μ := h_ind_mem.toLp (I_t.indicator (g : ℝ → 𝒢))
  have hμ_sub : volume.restrict I_t = μ.restrict I_t := by
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hsub]
  have hinner_ψ : ∀ f : Lp 𝒢 2 μ, ⟪f, ψ_t⟫_ℝ = ∫ s in I_t, ⟪f s, g s⟫_ℝ := by
    intro f
    rw [L2.inner_def]
    have hae : (fun s ↦ ⟪f s, ψ_t s⟫_ℝ) =ᵐ[μ] I_t.indicator (fun s ↦ ⟪f s, g s⟫_ℝ) := by
      filter_upwards [h_ind_mem.coeFn_toLp] with s hs
      dsimp only [ψ_t]
      rw [hs]
      by_cases hst : s ∈ I_t <;> simp [hst]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, ← hμ_sub]
  have hψ_self : ⟪g, ψ_t⟫_ℝ = ∫ s in I_t, ‖g s‖ ^ 2 := by
    rw [hinner_ψ g]
    exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ real_inner_self_eq_norm_sq (g s)
  have hlow_x : ∀ k : ℕ, 2 * ⟪x_k k, x⟫_ℝ - ‖x‖ ^ 2 ≤ ‖x_k k‖ ^ 2 := fun k ↦ by
    have h0 : 0 ≤ ‖x_k k - x‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h0
    linarith
  have hlow_g : ∀ k : ℕ,
      2 * ⟪g_k k, ψ_t⟫_ℝ - ∫ s in I_t, ‖g s‖ ^ 2 ≤ ∫ s in I_t, ‖g_k k s‖ ^ 2 := by
    intro k
    rw [hinner_ψ (g_k k)]
    have hf1 : IntegrableOn (fun s ↦ ⟪g_k k s, g s⟫_ℝ) I_t volume := by
      rw [IntegrableOn, hμ_sub]; exact (L2.integrable_inner (g_k k) g).restrict
    have hf2 : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) I_t volume := by
      rw [IntegrableOn, hμ_sub]; exact ((Lp.memLp g).integrable_norm_pow two_ne_zero).restrict
    have hf3 : IntegrableOn (fun s ↦ ‖g_k k s‖ ^ 2) I_t volume := by
      rw [IntegrableOn, hμ_sub]; exact ((Lp.memLp (g_k k)).integrable_norm_pow two_ne_zero).restrict
    rw [← integral_const_mul, ← integral_sub (hf1.const_mul 2) hf2]
    refine integral_mono (Integrable.sub (hf1.const_mul 2) hf2) hf3 fun s ↦ ?_
    have h0 : 0 ≤ ‖g_k k s - g s‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h0
    linarith
  have hlow_tot : ∀ k : ℕ,
      (2 * ⟪x_k k, x⟫_ℝ - ‖x‖ ^ 2) +
        2 * (2 * ⟪g_k k, ψ_t⟫_ℝ - ∫ s in I_t, ‖g s‖ ^ 2) ≤ B k := fun k ↦
    le_trans (add_le_add (hlow_x k) (mul_le_mul_of_nonneg_left (hlow_g k) zero_le_two)) (hB_le k)
  have hlim_lhs : Tendsto
      (fun k ↦ (2 * ⟪x_k k, x⟫_ℝ - ‖x‖ ^ 2) +
        2 * (2 * ⟪g_k k, ψ_t⟫_ℝ - ∫ s in I_t, ‖g s‖ ^ 2))
      atTop (𝓝 (‖x‖ ^ 2 + 2 * ∫ s in I_t, ‖g s‖ ^ 2)) := by
    have hx_lim : Tendsto (fun k ↦ 2 * ⟪x_k k, x⟫_ℝ - ‖x‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
      have h1 := ((hx x).const_mul 2).sub_const (‖x‖ ^ 2)
      rwa [real_inner_self_eq_norm_sq, two_mul, add_sub_cancel_right] at h1
    have hg_lim : Tendsto (fun k ↦ 2 * ⟪g_k k, ψ_t⟫_ℝ - ∫ s in I_t, ‖g s‖ ^ 2)
        atTop (𝓝 (∫ s in I_t, ‖g s‖ ^ 2)) := by
      have h2 := ((hg ψ_t).const_mul 2).sub_const (∫ s in I_t, ‖g s‖ ^ 2)
      rwa [hψ_self, two_mul, add_sub_cancel_right] at h2
    exact hx_lim.add (hg_lim.const_mul 2)
  exact le_of_tendsto_of_tendsto hlim_lhs hB_lim (Eventually.of_forall hlow_tot)

end WeakCompactnessAndLimits

end Papers.arxiv_2609_33033
