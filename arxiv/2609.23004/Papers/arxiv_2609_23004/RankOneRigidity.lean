module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Zhang, Jingming Zhu, "Quantitative
   decomposition and approximation for quasi-local operators", arXiv:2609.23004,
   https://arxiv.org/abs/2609.23004. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23004/README.md.
-/

public import Papers.arxiv_2609_23004.Basic
public import Papers.arxiv_2609_23004.BlockDiag
public import Papers.arxiv_2609_23004.MarkovApprox
public import Papers.arxiv_2609_23004.Operators
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Papers.arxiv_2609_23004.Decomposition

/-!
# Rank-One Approximation, Theorem C, and Theorem A

This module completes Section 3 (Corollary 3.2, Theorem 3.3, Theorem C) and the quantitative proof
of Theorem A (`thm:Thm A in LZZ26`), together with the Lemma 2.5 zero-operator boundary
counterexample and non-vacuity witnesses, for Jiawen Zhang and Jingming Zhu, *Quantitative
decomposition and approximation for quasi-local operators* (`arXiv:2609.23004`), under standard
Lean axioms.

## Main definitions and results

* `Papers.arxiv_2609_23004.uniformiseVec`, `Papers.arxiv_2609_23004.uniformiseEmbed`,
  `Papers.arxiv_2609_23004.exists_finiteProp_approx_rankOneProj_vec`,
  `Papers.arxiv_2609_23004.exists_finiteProp_approx_rankOneProj`:
  uniformisation and Corollary 3.2 (`cor:quantitative version of rank one`).
* `Papers.arxiv_2609_23004.exists_finiteProp_approx_rankOne_le`,
  `Papers.arxiv_2609_23004.exists_finiteProp_approx_rankOne`,
  `Papers.arxiv_2609_23004.exists_L_h_rankOne_approx`:
  Theorem 3.3 (`thm:quantitative version of rank one general case`) and bundled uniformity of
  `(L, h)` across Theorem 3.1, Corollary 3.2, and Theorem 3.3.
* `Papers.arxiv_2609_23004.exists_finiteProp_approx_blockRankOne_atMost`,
  `Papers.arxiv_2609_23004.exists_finiteProp_approx_blockRankOne`:
  Theorem C (`thm:quantitative version of rank one intro`).
* `Papers.arxiv_2609_23004.mem_roeAlgebra_iff_mem_quasiLocalAlgebra_of_hasBlockRankAtMost`:
  Theorem A (`thm:Thm A in LZZ26`).
* `Papers.arxiv_2609_23004.lemma25_zero_operators_counterexample`,
  `Papers.arxiv_2609_23004.nonvacuity_boundedGeometry_rankOneProj`,
  `Papers.arxiv_2609_23004.nonvacuity_coarseDisjointUnion_blockRankOne`:
  Lemma 2.5 zero-operator boundary counterexample and explicit non-vacuity witnesses.
-/

public section

open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2609_23004

universe u v

/-! ## Section 1: Uniformisation and Corollary 3.2 -/

section Corollary32

variable {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]

omit [InnerProductSpace ℂ H₀] in
private theorem memℓp_uniformiseVec (u : Ell2 X H₀) :
    Memℓp (fun x : X ↦ (‖u x‖ : ℂ)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  exact ((lp.memℓp u).summable (by norm_num)).congr fun _ ↦ by simp

/-- The uniformisation vector $\tilde{u} \in \ell^2(X; \mathbb{C})$ of
$u \in \ell^2(X; \mathcal{H}_0)$, defined coordinatewise by $\tilde{u}(x) = \|u(x)\|$
(`Quantitative_decomposition.tex`, line 511). -/
noncomputable def uniformiseVec (u : Ell2 X H₀) : Ell2 X ℂ :=
  ⟨fun x : X ↦ (‖u x‖ : ℂ), memℓp_uniformiseVec u⟩

omit [InnerProductSpace ℂ H₀] in
@[simp]
theorem uniformiseVec_apply (u : Ell2 X H₀) (x : X) :
    uniformiseVec u x = (‖u x‖ : ℂ) := by rfl

theorem norm_indicatorProj_uniformiseVec (A : Set X) (u : Ell2 X H₀) :
    ‖indicatorProj A (uniformiseVec u)‖ = ‖indicatorProj A u‖ := by
  classical
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_indicatorProj_sq_eq_tsum,
    norm_indicatorProj_sq_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx]

theorem norm_uniformiseVec (u : Ell2 X H₀) :
    ‖uniformiseVec u‖ = ‖u‖ := by
  simpa using norm_indicatorProj_uniformiseVec Set.univ u

private noncomputable def uniformiseDir (u : Ell2 X H₀) (x : X) : H₀ :=
  by classical exact if u x = 0 then 0 else ((‖u x‖ : ℂ)⁻¹ • u x)

private theorem norm_uniformiseDir_le (u : Ell2 X H₀) (x : X) :
    ‖uniformiseDir u x‖ ≤ 1 := by
  classical
  dsimp [uniformiseDir]
  split_ifs with h
  · simp
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- The partial-isometry embedding $W : \ell^2(X; \mathbb{C}) \to \ell^2(X; \mathcal{H}_0)$
associated with a vector $u \in \ell^2(X; \mathcal{H}_0)$, sending $\delta_x$ to
$u(x) / \|u(x)\|$ on the support of $u$ and $0$ outside it
(`Quantitative_decomposition.tex`, line 513). -/
noncomputable def uniformiseEmbed (u : Ell2 X H₀) : Ell2 X ℂ →L[ℂ] Ell2 X H₀ :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  lp.mapCLM 2
    (fun x : X ↦ ContinuousLinearMap.toSpanSingleton ℂ (uniformiseDir u x))
    zero_le_one
    (fun x ↦ by rw [ContinuousLinearMap.norm_toSpanSingleton]; exact norm_uniformiseDir_le u x)

theorem uniformiseEmbed_apply (u : Ell2 X H₀) (f : Ell2 X ℂ) (x : X) :
    uniformiseEmbed u f x =
      f x • (by classical exact if u x = 0 then 0 else ((‖u x‖ : ℂ)⁻¹ • u x)) := by
  rfl

private theorem uniformiseEmbed_apply_dir (u : Ell2 X H₀) (f : Ell2 X ℂ) (x : X) :
    uniformiseEmbed u f x = f x • uniformiseDir u x := by
  rfl

theorem norm_uniformiseEmbed_le (u : Ell2 X H₀) :
    ‖uniformiseEmbed u‖ ≤ 1 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [uniformiseEmbed, lp.norm_mapCLM]
  refine Real.iSup_le (fun x ↦ ?_) zero_le_one
  rw [ContinuousLinearMap.norm_toSpanSingleton]
  exact norm_uniformiseDir_le u x

theorem uniformiseEmbed_uniformiseVec (u : Ell2 X H₀) :
    uniformiseEmbed u (uniformiseVec u) = u := by
  classical
  ext x
  rw [uniformiseEmbed_apply, uniformiseVec_apply]
  split_ifs with h
  · simp [h]
  · rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)), one_smul]

private theorem uniformiseEmbed_deltaTensor (u : Ell2 X H₀) (x : X) (c : ℂ) :
    uniformiseEmbed u (deltaTensor x c) = deltaTensor x (c • uniformiseDir u x) := by
  ext y
  change deltaTensor x c y • uniformiseDir u y = deltaTensor x (c • uniformiseDir u x) y
  by_cases hxy : y = x
  · subst hxy; simp
  · simp [deltaTensor_apply_ne hxy]

private theorem uniformiseEmbed_adjoint_apply [CompleteSpace H₀] (u : Ell2 X H₀)
    (g : Ell2 X H₀) (x : X) :
    (uniformiseEmbed u).adjoint g x = ⟪uniformiseDir u x, g x⟫_ℂ := by
  have h1 : (uniformiseEmbed u).adjoint g x =
      ⟪deltaTensor x (1 : ℂ), (uniformiseEmbed u).adjoint g⟫_ℂ := by
    rw [inner_deltaTensor_left]; simp
  rw [h1, ContinuousLinearMap.adjoint_inner_right, uniformiseEmbed_deltaTensor, one_smul,
    inner_deltaTensor_left]

private theorem uniformiseEmbed_adjoint_deltaTensor [CompleteSpace H₀] (u : Ell2 X H₀)
    (y : X) (ξ : H₀) :
    (uniformiseEmbed u).adjoint (deltaTensor y ξ) =
      deltaTensor y (⟪uniformiseDir u y, ξ⟫_ℂ) := by
  ext z
  rw [uniformiseEmbed_adjoint_apply]
  by_cases hzy : z = y
  · subst hzy; simp
  · simp [deltaTensor_apply_ne hzy]

private theorem norm_conj_le_of_le_one {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {W : E →L[ℂ] F} (hW : ‖W‖ ≤ 1) (A : E →L[ℂ] E) :
    ‖W.comp (A.comp W.adjoint)‖ ≤ ‖A‖ := by
  have hWadj : ‖W.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact hW
  calc ‖W.comp (A.comp W.adjoint)‖
      ≤ ‖W‖ * (‖A‖ * ‖W.adjoint‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖A‖ * 1) :=
        mul_le_mul hW (mul_le_mul_of_nonneg_left hWadj (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = ‖A‖ := by ring

/-- **Corollary 3.2** (`cor:quantitative version of rank one`, explicit vector form,
`Quantitative_decomposition.tex`, lines 502–530): for any bounded-geometry metric space $(X, d)$,
Hilbert space $\mathcal{H}_0$, unit vector $u \in \ell^2(X; \mathcal{H}_0)$,
$\varepsilon \in (0, 1/10)$, and $R > 0$ such that $P_u$ is $(\varepsilon, R)$-quasi-local, there
exists $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ with local rank at most one, propagation at
most $h(\varepsilon, R, 4 N_X(L(\varepsilon) R))$, and $\|T - P_u\| \le 4 \varepsilon$. -/
theorem exists_finiteProp_approx_rankOneProj_vec [PseudoMetricSpace X] [CompleteSpace H₀]
    (hX : HasBoundedGeometry X) {u : Ell2 X H₀} (hu : ‖u‖ = 1)
    {ε R : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10)) (hR : 0 < R)
    (hql : IsQuasiLocalAt ε R (rankOneProj u)) :
    ∃ T : Ell2 X H₀ →L[ℂ] Ell2 X H₀,
      HasLocalRankAtMostOne T ∧
      HasPropagationLE (rankOneH ε R (4 * (ballGrowth X (rankOneL ε * R) : ℝ))) T ∧
      ‖T - rankOneProj u‖ ≤ 4 * ε := by
  let uTilde : Ell2 X ℂ := uniformiseVec u
  have huTilde_norm : ‖uTilde‖ = 1 := by rw [norm_uniformiseVec, hu]
  have huTilde_ql : IsQuasiLocalAt ε R (rankOneProj uTilde) := by
    rw [isQuasiLocalAt_iff]
    intro A B hAB
    rw [norm_indicatorProj_comp_rankOneProj_comp_indicatorProj huTilde_norm,
      norm_indicatorProj_uniformiseVec, norm_indicatorProj_uniformiseVec,
      ← norm_indicatorProj_comp_rankOneProj_comp_indicatorProj hu]
    exact (isQuasiLocalAt_iff ε R (rankOneProj u)).mp hql A B hAB
  obtain ⟨TTilde, hTTilde_prop, hTTilde_dist⟩ :=
    exists_finiteProp_approx_rankOneProj_complex hX huTilde_norm hε hR huTilde_ql
  let W : Ell2 X ℂ →L[ℂ] Ell2 X H₀ := uniformiseEmbed u
  let T : Ell2 X H₀ →L[ℂ] Ell2 X H₀ := W.comp (TTilde.comp W.adjoint)
  have hme : ∀ (x y : X) (ξ : H₀),
      matrixEntry T x y ξ =
        (matrixEntry TTilde x y (⟪uniformiseDir u y, ξ⟫_ℂ)) • uniformiseDir u x := fun x y ξ ↦ by
    rw [matrixEntry_apply]
    change W (TTilde (W.adjoint (deltaTensor y ξ))) x = _
    rw [uniformiseEmbed_adjoint_deltaTensor]
    dsimp only [W]
    rw [uniformiseEmbed_apply_dir, matrixEntry_apply]
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [hasLocalRankAtMostOne_iff]
    intro x y
    have hle : LinearMap.range (matrixEntry T x y : H₀ →ₗ[ℂ] H₀) ≤ ℂ ∙ uniformiseDir u x := by
      rintro _ ⟨ξ, rfl⟩
      change matrixEntry T x y ξ ∈ ℂ ∙ uniformiseDir u x
      rw [hme x y ξ]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    have : FiniteDimensional ℂ (ℂ ∙ uniformiseDir u x) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)
    have : FiniteDimensional ℂ (LinearMap.range (matrixEntry T x y : H₀ →ₗ[ℂ] H₀)) :=
      Submodule.finiteDimensional_of_le hle
    refine ⟨inferInstance, (Submodule.finrank_mono hle).trans ?_⟩
    by_cases hdir : uniformiseDir u x = 0
    · rw [hdir, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
    · rw [finrank_span_singleton hdir]
  · rw [hasPropagationLE_iff] at hTTilde_prop ⊢
    refine ⟨hTTilde_prop.1, fun x y hxy ↦ ContinuousLinearMap.ext fun ξ ↦ ?_⟩
    rw [hme x y ξ, hTTilde_prop.2 x y hxy, zero_apply, zero_smul]; rfl
  · have hPu : W.comp ((rankOneProj uTilde).comp W.adjoint) = rankOneProj u := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, rankOneProj_apply_of_norm_eq_one huTilde_norm,
        rankOneProj_apply_of_norm_eq_one hu, map_smul, ContinuousLinearMap.adjoint_inner_right,
        W, uTilde, uniformiseEmbed_uniformiseVec]
    have hdiff : T - rankOneProj u = W.comp ((TTilde - rankOneProj uTilde).comp W.adjoint) := by
      rw [← hPu]; ext f; simp [T]
    rw [hdiff]
    exact (norm_conj_le_of_le_one (norm_uniformiseEmbed_le u) _).trans hTTilde_dist

/-- **Corollary 3.2** (`cor:quantitative version of rank one`, `Quantitative_decomposition.tex`,
lines 502–530): for any bounded-geometry metric space $(X, d)$, Hilbert space $\mathcal{H}_0$, and
$(\varepsilon, R)$-quasi-local rank-one orthogonal projection $P$ with
$\varepsilon \in (0, 1/10)$ and $R > 0$, there exists $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$
with local rank at most one, propagation at most $h(\varepsilon, R, 4 N_X(L(\varepsilon) R))$, and
$\|T - P\| \le 4 \varepsilon$. -/
theorem exists_finiteProp_approx_rankOneProj [PseudoMetricSpace X] [CompleteSpace H₀]
    (hX : HasBoundedGeometry X) {P : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hsa : P.adjoint = P) (hidem : P.comp P = P) (hrank : HasRank 1 P)
    {ε R : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10)) (hR : 0 < R)
    (hql : IsQuasiLocalAt ε R P) :
    ∃ T : Ell2 X H₀ →L[ℂ] Ell2 X H₀,
      HasLocalRankAtMostOne T ∧
      HasPropagationLE (rankOneH ε R (4 * (ballGrowth X (rankOneL ε * R) : ℝ))) T ∧
      ‖T - P‖ ≤ 4 * ε := by
  obtain ⟨u, hu, rfl⟩ := eq_rankOneProj_of_rank_one_proj hsa hidem hrank
  exact exists_finiteProp_approx_rankOneProj_vec hX hu hε hR hql

end Corollary32

/-! ## Section 2: Rank-One Contractions and Theorem 3.3 -/

section Theorem33

private noncomputable def inlH (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] :
    H₀ →L[ℂ] WithLp 2 (H₀ × H₀) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₀ H₀).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ H₀ H₀)

private noncomputable def inrH (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] :
    H₀ →L[ℂ] WithLp 2 (H₀ × H₀) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₀ H₀).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ H₀ H₀)

private theorem norm_inlH_le {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] :
    ‖inlH H₀‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp [inlH]

private theorem norm_inrH_le {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] :
    ‖inrH H₀‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp [inrH]

private theorem norm_fstL_le {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] :
    ‖WithLp.fstL 2 ℂ H₀ H₀‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    rw [one_mul]; exact WithLp.norm_fst_le H₀ p

private theorem norm_sndL_le {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] :
    ‖WithLp.sndL 2 ℂ H₀ H₀‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    rw [one_mul]; exact WithLp.norm_snd_le H₀ p

private noncomputable def inlOp (X : Type u) (H₀ : Type v) [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] : Ell2 X H₀ →L[ℂ] Ell2 X (WithLp 2 (H₀ × H₀)) :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  lp.mapCLM 2 (fun _ : X ↦ inlH H₀) zero_le_one (fun _ ↦ norm_inlH_le)

private noncomputable def inrOp (X : Type u) (H₀ : Type v) [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] : Ell2 X H₀ →L[ℂ] Ell2 X (WithLp 2 (H₀ × H₀)) :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  lp.mapCLM 2 (fun _ : X ↦ inrH H₀) zero_le_one (fun _ ↦ norm_inrH_le)

private noncomputable def fstOp (X : Type u) (H₀ : Type v) [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] : Ell2 X (WithLp 2 (H₀ × H₀)) →L[ℂ] Ell2 X H₀ :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  lp.mapCLM 2 (fun _ : X ↦ WithLp.fstL 2 ℂ H₀ H₀) zero_le_one (fun _ ↦ norm_fstL_le)

private noncomputable def sndOp (X : Type u) (H₀ : Type v) [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] : Ell2 X (WithLp 2 (H₀ × H₀)) →L[ℂ] Ell2 X H₀ :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  lp.mapCLM 2 (fun _ : X ↦ WithLp.sndL 2 ℂ H₀ H₀) zero_le_one (fun _ ↦ norm_sndL_le)

private theorem norm_inlOp_le {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] : ‖inlOp X H₀‖ ≤ 1 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [inlOp, lp.norm_mapCLM]; exact Real.iSup_le (fun _ ↦ norm_inlH_le) zero_le_one

private theorem norm_inrOp_le {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] : ‖inrOp X H₀‖ ≤ 1 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [inrOp, lp.norm_mapCLM]; exact Real.iSup_le (fun _ ↦ norm_inrH_le) zero_le_one

private theorem norm_fstOp_le {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] : ‖fstOp X H₀‖ ≤ 1 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [fstOp, lp.norm_mapCLM]; exact Real.iSup_le (fun _ ↦ norm_fstL_le) zero_le_one

private theorem norm_sndOp_le {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] : ‖sndOp X H₀‖ ≤ 1 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [sndOp, lp.norm_mapCLM]; exact Real.iSup_le (fun _ ↦ norm_sndL_le) zero_le_one

private theorem inner_inlOp_left {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] (f : Ell2 X H₀) (g : Ell2 X (WithLp 2 (H₀ × H₀))) :
    ⟪inlOp X H₀ f, g⟫_ℂ = ⟪f, fstOp X H₀ g⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  change ⟪WithLp.toLp 2 (f x, (0 : H₀)), g x⟫_ℂ = ⟪f x, (WithLp.ofLp (g x)).1⟫_ℂ
  rw [WithLp.prod_inner_apply]; simp

private theorem inner_inrOp_left {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] (f : Ell2 X H₀) (g : Ell2 X (WithLp 2 (H₀ × H₀))) :
    ⟪inrOp X H₀ f, g⟫_ℂ = ⟪f, sndOp X H₀ g⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  change ⟪WithLp.toLp 2 ((0 : H₀), f x), g x⟫_ℂ = ⟪f x, (WithLp.ofLp (g x)).2⟫_ℂ
  rw [WithLp.prod_inner_apply]; simp

variable {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]

private theorem rankOne_factorization [CompleteSpace H₀] {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hrank : HasRank 1 T) :
    ∃ (v w : Ell2 X H₀), ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ 0 < ‖T‖ ∧
      ∀ f : Ell2 X H₀, T f = (‖T‖ : ℂ) • (⟪v, f⟫_ℂ • w) := by
  rcases (hasRank_iff 1 T).mp hrank with ⟨hfin, hdim⟩
  let R := LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)
  change Module.finrank ℂ R = 1 at hdim
  obtain ⟨w₀, hw₀R, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show R ≠ ⊥ from fun hbot ↦ by rw [hbot, finrank_bot] at hdim; norm_num at hdim)
  let w : Ell2 X H₀ := ((‖w₀‖⁻¹ : ℝ) : ℂ) • w₀
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀ne)]
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
  have hwR : w ∈ R := Submodule.smul_mem R _ hw₀R
  have hspan_eq : ℂ ∙ w = R := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem w R).mpr hwR)
    (by rw [hdim, finrank_span_singleton hw_ne])
  let v₀ : Ell2 X H₀ := T.adjoint w
  have hT_eq : ∀ f : Ell2 X H₀, T f = ⟪v₀, f⟫_ℂ • w := fun f ↦ by
    have hTfR : T f ∈ ℂ ∙ w := hspan_eq.symm ▸ ⟨f, rfl⟩
    rcases Submodule.mem_span_singleton.mp hTfR with ⟨c, hc⟩
    have hc_eq : ⟪v₀, f⟫_ℂ = c := by
      dsimp only [v₀]
      rw [ContinuousLinearMap.adjoint_inner_left, ← hc, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hw_norm]; simp
    rw [hc_eq, hc]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have hT0 : T = 0 := ContinuousLinearMap.ext fun f ↦ by simp [hT_eq f, h0]
    rcases hwR with ⟨f, hf⟩
    exact hw_ne (by change T f = w at hf; rw [hT0, zero_apply] at hf; exact hf.symm)
  have hnorm_eq : ‖T‖ = ‖v₀‖ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg v₀) fun f ↦ ?_
      rw [hT_eq f, norm_smul, hw_norm, mul_one]; exact norm_inner_le_norm v₀ f
    · have hle := T.le_opNorm v₀
      rw [hT_eq v₀, inner_self_eq_norm_sq_to_K, norm_smul, hw_norm, mul_one] at hle
      have hsq : ‖((‖v₀‖ : ℂ) ^ 2)‖ = ‖v₀‖ ^ 2 := by simp [sq]
      change ‖((‖v₀‖ : ℂ) ^ 2)‖ ≤ ‖T‖ * ‖v₀‖ at hle
      rw [hsq] at hle; nlinarith [norm_pos_iff.mpr hv₀_ne]
  have hT_pos : 0 < ‖T‖ := hnorm_eq ▸ norm_pos_iff.mpr hv₀_ne
  let v : Ell2 X H₀ := ((‖T‖⁻¹ : ℝ) : ℂ) • v₀
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg T)),
      hnorm_eq, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  refine ⟨v, w, hv_norm, hw_norm, hT_pos, fun f ↦ ?_⟩
  rw [hT_eq f]
  dsimp only [v]
  rw [inner_smul_left, Complex.conj_ofReal, smul_smul (‖T‖ : ℂ), ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hT_pos.ne', Complex.ofReal_one, one_mul]

private theorem exists_finiteProp_approx_rankOne_partialIsometry [PseudoMetricSpace X]
    [CompleteSpace H₀] (hX : HasBoundedGeometry X) {v w : Ell2 X H₀} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {V : Ell2 X H₀ →L[ℂ] Ell2 X H₀} (hV : ∀ f : Ell2 X H₀, V f = ⟪v, f⟫_ℂ • w)
    {ε R : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 30)) (hR : 0 < R)
    (hql : IsQuasiLocalAt ε R V) :
    ∃ S : Ell2 X H₀ →L[ℂ] Ell2 X H₀,
      HasLocalRankAtMostOne S ∧
      HasPropagationLE
        (rankOneH (3 * ε) (2 * R) (4 * (ballGrowth X (rankOneL (3 * ε) * (2 * R)) : ℝ))) S ∧
      ‖S - V‖ ≤ 24 * ε := by
  have hV_norm : ‖V‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound V zero_le_one fun f ↦ by
    rw [hV f, norm_smul, hw, mul_one, one_mul]
    exact (norm_inner_le_norm v f).trans_eq (by rw [hv, one_mul])
  have hV_adj : ∀ f : Ell2 X H₀, V.adjoint f = ⟪w, f⟫_ℂ • v := fun f ↦
    ext_inner_left ℂ fun g ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, hV g, inner_smul_left, inner_smul_right,
        ← inner_conj_symm v g, starRingEnd_self_apply, mul_comm]
  have hP_eq : V.adjoint.comp V = rankOneProj v := ContinuousLinearMap.ext fun f ↦ by
    rw [ContinuousLinearMap.comp_apply, hV f, hV_adj, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hw, rankOneProj_apply_of_norm_eq_one hv]; simp
  have hQ_eq : V.comp V.adjoint = rankOneProj w := ContinuousLinearMap.ext fun f ↦ by
    rw [ContinuousLinearMap.comp_apply, hV_adj f, hV, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv, rankOneProj_apply_of_norm_eq_one hw]; simp
  have hVadj_norm : ‖V.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact hV_norm
  have hVadj_ql : IsQuasiLocalAt ε R V.adjoint := hql.star_op
  have hP_ql : IsQuasiLocalAt (2 * ε) (2 * R) (rankOneProj v) := by
    rw [← hP_eq]
    convert isQuasiLocalAt_comp_contraction hVadj_ql hql hVadj_norm hV_norm using 1 <;> ring
  have hQ_ql : IsQuasiLocalAt (2 * ε) (2 * R) (rankOneProj w) := by
    rw [← hQ_eq]
    convert isQuasiLocalAt_comp_contraction hql hVadj_ql hV_norm hVadj_norm using 1 <;> ring
  let z : Ell2 X (WithLp 2 (H₀ × H₀)) :=
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • (inlOp X H₀ v + inrOp X H₀ w)
  have hfst_inl : ∀ f : Ell2 X H₀, fstOp X H₀ (inlOp X H₀ f) = f := fun _ ↦ by ext x; rfl
  have hfst_inr : ∀ f : Ell2 X H₀, fstOp X H₀ (inrOp X H₀ f) = 0 := fun _ ↦ by ext x; rfl
  have hsnd_inl : ∀ f : Ell2 X H₀, sndOp X H₀ (inlOp X H₀ f) = 0 := fun _ ↦ by ext x; rfl
  have hsnd_inr : ∀ f : Ell2 X H₀, sndOp X H₀ (inrOp X H₀ f) = f := fun _ ↦ by ext x; rfl
  have hz_norm : ‖z‖ = 1 := by
    have horth : ⟪inlOp X H₀ v, inrOp X H₀ w⟫_ℂ = 0 := by
      rw [inner_inlOp_left, hfst_inr, inner_zero_right]
    have hsum_sq : ‖inlOp X H₀ v + inrOp X H₀ w‖ ^ 2 = 2 := by
      rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
      have h1 : ‖inlOp X H₀ v‖ ^ 2 = 1 := by
        have h := inner_inlOp_left v (inlOp X H₀ v)
        rw [hfst_inl, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
        have h' : ‖inlOp X H₀ v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
        rw [h', hv, one_pow]
      have h2 : ‖inrOp X H₀ w‖ ^ 2 = 1 := by
        have h := inner_inrOp_left w (inrOp X H₀ w)
        rw [hsnd_inr, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
        have h' : ‖inrOp X H₀ w‖ ^ 2 = ‖w‖ ^ 2 := by exact_mod_cast h
        rw [h', hw, one_pow]
      linarith
    have hsum_norm : ‖inlOp X H₀ v + inrOp X H₀ w‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsum_sq]
    dsimp only [z]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hsum_norm,
      one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))]
  let G : Ell2 X (WithLp 2 (H₀ × H₀)) →L[ℂ] Ell2 X (WithLp 2 (H₀ × H₀)) := rankOneProj z
  have hG_decomp : G = ((1 / 2 : ℝ) : ℂ) •
      ((inlOp X H₀).comp ((rankOneProj v).comp (fstOp X H₀)) +
        (inlOp X H₀).comp (V.adjoint.comp (sndOp X H₀)) +
        (inrOp X H₀).comp (V.comp (fstOp X H₀)) +
        (inrOp X H₀).comp ((rankOneProj w).comp (sndOp X H₀))) := by
    refine ContinuousLinearMap.ext fun g ↦ ?_
    change rankOneProj z g = _
    rw [rankOneProj_apply_of_norm_eq_one hz_norm]
    have hinner : ⟪z, g⟫_ℂ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (⟪v, fstOp X H₀ g⟫_ℂ + ⟪w, sndOp X H₀ g⟫_ℂ) := by
      dsimp only [z]
      rw [inner_smul_left, Complex.conj_ofReal, inner_add_left, inner_inlOp_left, inner_inrOp_left]
    have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [hinner, smul_apply]
    dsimp only [z]
    rw [smul_smul, mul_assoc, mul_comm (⟪v, fstOp X H₀ g⟫_ℂ + ⟪w, sndOp X H₀ g⟫_ℂ), ← mul_assoc,
      hsq2, ← smul_smul]
    congr 1
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      rankOneProj_apply_of_norm_eq_one hv, rankOneProj_apply_of_norm_eq_one hw, hV, hV_adj,
      map_smul, smul_add, add_smul]
    abel
  have hG_ql : IsQuasiLocalAt (3 * ε) (2 * R) G := by
    rw [isQuasiLocalAt_iff]
    intro A B hAB
    have hind_inl : ∀ S : Set X,
        (indicatorProj S).comp (inlOp X H₀) = (inlOp X H₀).comp (indicatorProj S) := fun S ↦ by
      classical
      ext f x; by_cases hx : x ∈ S
      · simp [hx, inlOp, inlH]
      · simp [hx, inlOp, inlH]; rfl
    have hind_inr : ∀ S : Set X,
        (indicatorProj S).comp (inrOp X H₀) = (inrOp X H₀).comp (indicatorProj S) := fun S ↦ by
      classical
      ext f x; by_cases hx : x ∈ S
      · simp [hx, inrOp, inrH]
      · simp [hx, inrOp, inrH]; rfl
    have hind_fst : ∀ S : Set X,
        (fstOp X H₀).comp (indicatorProj S) = (indicatorProj S).comp (fstOp X H₀) := fun S ↦ by
      classical
      ext f x; by_cases hx : x ∈ S
      · simp [hx, fstOp]
      · simp [hx, fstOp]
    have hind_snd : ∀ S : Set X,
        (sndOp X H₀).comp (indicatorProj S) = (indicatorProj S).comp (sndOp X H₀) := fun S ↦ by
      classical
      ext f x; by_cases hx : x ∈ S
      · simp [hx, sndOp]
      · simp [hx, sndOp]
    have hconj : ∀ {L : Ell2 X H₀ →L[ℂ] Ell2 X (WithLp 2 (H₀ × H₀))}
        {R_op : Ell2 X (WithLp 2 (H₀ × H₀)) →L[ℂ] Ell2 X H₀}
        (M : Ell2 X H₀ →L[ℂ] Ell2 X H₀),
        ‖L‖ ≤ 1 → ‖R_op‖ ≤ 1 →
        (indicatorProj A).comp L = L.comp (indicatorProj A) →
        R_op.comp (indicatorProj B) = (indicatorProj B).comp R_op →
        ‖(indicatorProj A).comp ((L.comp (M.comp R_op)).comp (indicatorProj B))‖ ≤
          ‖(indicatorProj A).comp (M.comp (indicatorProj B))‖ := by
      intro L R_op M hL hRop hLA hRB
      have heq : (indicatorProj A).comp ((L.comp (M.comp R_op)).comp (indicatorProj B)) =
          L.comp (((indicatorProj A).comp (M.comp (indicatorProj B))).comp R_op) := by
        refine ContinuousLinearMap.ext fun f ↦ ?_
        have h1 := DFunLike.congr_fun hLA (M (R_op (indicatorProj B f)))
        have h2 := DFunLike.congr_fun hRB f
        simp only [ContinuousLinearMap.comp_apply] at h1 h2 ⊢
        rw [h1, h2]
      rw [heq]
      calc ‖L.comp (((indicatorProj A).comp (M.comp (indicatorProj B))).comp R_op)‖
          ≤ ‖L‖ * (‖(indicatorProj A).comp (M.comp (indicatorProj B))‖ * ‖R_op‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * (‖(indicatorProj A).comp (M.comp (indicatorProj B))‖ * 1) :=
            mul_le_mul hL (mul_le_mul_of_nonneg_left hRop (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        _ = ‖(indicatorProj A).comp (M.comp (indicatorProj B))‖ := by ring
    let T1 := (indicatorProj A).comp (((inlOp X H₀).comp ((rankOneProj v).comp
      (fstOp X H₀))).comp (indicatorProj B))
    let T2 := (indicatorProj A).comp (((inlOp X H₀).comp (V.adjoint.comp
      (sndOp X H₀))).comp (indicatorProj B))
    let T3 := (indicatorProj A).comp (((inrOp X H₀).comp (V.comp
      (fstOp X H₀))).comp (indicatorProj B))
    let T4 := (indicatorProj A).comp (((inrOp X H₀).comp ((rankOneProj w).comp
      (sndOp X H₀))).comp (indicatorProj B))
    have h1 : ‖T1‖ < 2 * ε := (hconj (rankOneProj v) norm_inlOp_le norm_fstOp_le (hind_inl A)
      (hind_fst B)).trans_lt ((isQuasiLocalAt_iff _ _ _).mp hP_ql A B hAB)
    have h2 : ‖T2‖ < ε := (hconj V.adjoint norm_inlOp_le norm_sndOp_le (hind_inl A)
      (hind_snd B)).trans_lt ((isQuasiLocalAt_iff _ _ _).mp (hVadj_ql.mono le_rfl (by linarith))
        A B hAB)
    have h3 : ‖T3‖ < ε := (hconj V norm_inrOp_le norm_fstOp_le (hind_inr A)
      (hind_fst B)).trans_lt ((isQuasiLocalAt_iff _ _ _).mp (hql.mono le_rfl (by linarith))
        A B hAB)
    have h4 : ‖T4‖ < 2 * ε := (hconj (rankOneProj w) norm_inrOp_le norm_sndOp_le (hind_inr A)
      (hind_snd B)).trans_lt ((isQuasiLocalAt_iff _ _ _).mp hQ_ql A B hAB)
    rw [hG_decomp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    change (1 / 2 : ℝ) * ‖T1 + T2 + T3 + T4‖ < 3 * ε
    linarith [norm_add_le (T1 + T2 + T3) T4, norm_add_le (T1 + T2) T3, norm_add_le T1 T2]
  have h3ε : 3 * ε ∈ Set.Ioo (0 : ℝ) (1 / 10) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have h2R : 0 < 2 * R := by linarith
  obtain ⟨F, hF_rank, hF_prop, hF_dist⟩ :=
    exists_finiteProp_approx_rankOneProj_vec hX hz_norm h3ε h2R hG_ql
  let S : Ell2 X H₀ →L[ℂ] Ell2 X H₀ := (2 : ℂ) • ((sndOp X H₀).comp (F.comp (inlOp X H₀)))
  have hme_S : ∀ x y : X,
      matrixEntry S x y =
        (2 : ℂ) • ((WithLp.sndL 2 ℂ H₀ H₀).comp ((matrixEntry F x y).comp (inlH H₀))) := by
    intro x y
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    have hinl_dt : inlOp X H₀ (deltaTensor y ξ) = deltaTensor y (inlH H₀ ξ) := by
      ext z
      change inlH H₀ (deltaTensor y ξ z) = deltaTensor y (inlH H₀ ξ) z
      by_cases hzy : z = y
      · subst hzy; simp
      · simp [deltaTensor_apply_ne hzy]
    simp only [matrixEntry_apply, smul_apply, ContinuousLinearMap.comp_apply]
    change (2 : ℂ) • WithLp.sndL 2 ℂ H₀ H₀ (F (inlOp X H₀ (deltaTensor y ξ)) x) = _
    rw [hinl_dt]
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [hasLocalRankAtMostOne_iff]
    intro x y
    have hle : LinearMap.range (matrixEntry S x y : H₀ →ₗ[ℂ] H₀) ≤
        Submodule.map (WithLp.sndL 2 ℂ H₀ H₀ : WithLp 2 (H₀ × H₀) →ₗ[ℂ] H₀)
          (LinearMap.range (matrixEntry F x y : WithLp 2 (H₀ × H₀) →ₗ[ℂ] WithLp 2 (H₀ × H₀))) := by
      rw [hme_S x y]
      rintro _ ⟨ξ, rfl⟩
      exact Submodule.smul_mem _ (2 : ℂ) ⟨matrixEntry F x y (inlH H₀ ξ), ⟨inlH H₀ ξ, rfl⟩, rfl⟩
    have : FiniteDimensional ℂ
        (LinearMap.range (matrixEntry F x y : WithLp 2 (H₀ × H₀) →ₗ[ℂ] WithLp 2 (H₀ × H₀))) :=
      ((hasLocalRankAtMostOne_iff F).mp hF_rank x y).1
    have : FiniteDimensional ℂ (LinearMap.range (matrixEntry S x y : H₀ →ₗ[ℂ] H₀)) :=
      Submodule.finiteDimensional_of_le hle
    exact ⟨inferInstance, (Submodule.finrank_mono hle).trans
      ((Submodule.finrank_map_le _ _).trans ((hasLocalRankAtMostOne_iff F).mp hF_rank x y).2)⟩
  · rw [hasPropagationLE_iff] at hF_prop ⊢
    refine ⟨hF_prop.1, fun x y hxy ↦ ?_⟩
    rw [hme_S x y, hF_prop.2 x y hxy, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, smul_zero]
  · have hV_corner : (2 : ℂ) • ((sndOp X H₀).comp (G.comp (inlOp X H₀))) = V := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      rw [hG_decomp]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, add_apply, map_smul, map_add,
        hsnd_inl, hsnd_inr, hfst_inl, map_zero, zero_add, add_zero, smul_smul]
      norm_num
    have hdiff : S - V = (2 : ℂ) • ((sndOp X H₀).comp ((F - G).comp (inlOp X H₀))) := by
      rw [← hV_corner]; ext f; simp [S, smul_sub]
    rw [hdiff, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * ‖(sndOp X H₀).comp ((F - G).comp (inlOp X H₀))‖
        ≤ 2 * (‖sndOp X H₀‖ * (‖F - G‖ * ‖inlOp X H₀‖)) :=
          mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)))
            zero_le_two
      _ ≤ 2 * (1 * (‖F - G‖ * 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul norm_sndOp_le
              (mul_le_mul_of_nonneg_left norm_inlOp_le (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one)
            zero_le_two
      _ = 2 * ‖F - G‖ := by ring
      _ ≤ 2 * (4 * (3 * ε)) := mul_le_mul_of_nonneg_left hF_dist zero_le_two
      _ = 24 * ε := by ring

private theorem rankOneH_nonneg {ε R N : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10)) (hR : 0 < R) :
    0 ≤ rankOneH ε R N := by
  rw [rankOneH_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rankOneL_pos hε).le) hR.le

/-- **Theorem 3.3** (`thm:quantitative version of rank one general case`, rank at most one form,
`Quantitative_decomposition.tex`, lines 535–566): for any bounded-geometry metric space $(X, d)$,
Hilbert space $\mathcal{H}_0$, and $(\varepsilon, R)$-quasi-local contraction $T$ of rank at most
one with $\varepsilon \in (0, 1/30)$ and $R > 0$, there exists $S$ with local rank at most one,
propagation at most $h(\varepsilon, 2 R, 4 N_X(2 L(3 \varepsilon) R))$, and
$\|S - T\| \le 30 \varepsilon$. -/
theorem exists_finiteProp_approx_rankOne_le [PseudoMetricSpace X] [CompleteSpace H₀]
    (hX : HasBoundedGeometry X) {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT_norm : ‖T‖ ≤ 1) (hT_rank : HasRankLE 1 T)
    {ε R : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 30)) (hR : 0 < R)
    (hql : IsQuasiLocalAt ε R T) :
    ∃ S : Ell2 X H₀ →L[ℂ] Ell2 X H₀,
      HasLocalRankAtMostOne S ∧
      HasPropagationLE (rankOneH ε (2 * R) (4 * (ballGrowth X (2 * rankOneL (3 * ε) * R) : ℝ))) S ∧
      ‖S - T‖ ≤ 30 * ε := by
  have hε10 : ε ∈ Set.Ioo (0 : ℝ) (1 / 10) := ⟨hε.1, by linarith [hε.2]⟩
  have h3ε10 : 3 * ε ∈ Set.Ioo (0 : ℝ) (1 / 10) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have h2R : 0 < 2 * R := by linarith
  by_cases hsmall : ‖T‖ ≤ 30 * ε
  · refine ⟨0, hasLocalRankAtMostOne_zero, hasPropagationLE_zero _ (rankOneH_nonneg hε10 h2R), ?_⟩
    simpa [norm_neg] using hsmall
  · push Not at hsmall
    have hT_pos : 0 < ‖T‖ := lt_trans (by linarith [hε.1]) hsmall
    have hT_ne : T ≠ 0 := norm_pos_iff.mp hT_pos
    have hrank1 : HasRank 1 T := by
      rcases (hasRankLE_iff 1 T).mp hT_rank with ⟨hfin, hle⟩
      refine (hasRank_iff 1 T).mpr ⟨hfin, ?_⟩
      have hne0 : ∃ f : Ell2 X H₀, T f ≠ 0 := by
        by_contra hall; push Not at hall
        exact hT_ne (ContinuousLinearMap.ext hall)
      rcases hne0 with ⟨f₀, hf₀⟩
      have hpos : 0 < Module.finrank ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨T f₀, ⟨f₀, rfl⟩⟩, fun h ↦ hf₀ (congrArg Subtype.val h)⟩
      omega
    have hneX : Nonempty X := by
      by_contra h; exact hT_ne (by ext f x; exact (h ⟨x⟩).elim)
    obtain ⟨v, w, hv, hw, -, hT_fact⟩ := rankOne_factorization hrank1
    let lam : ℝ := ‖T‖
    let V : Ell2 X H₀ →L[ℂ] Ell2 X H₀ := ((lam⁻¹ : ℝ) : ℂ) • T
    have hV_eq : ∀ f : Ell2 X H₀, V f = ⟪v, f⟫_ℂ • w := fun f ↦ by
      change ((lam⁻¹ : ℝ) : ℂ) • T f = _
      rw [hT_fact f, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hT_pos.ne',
        Complex.ofReal_one, one_smul]
    have hT_eq : (lam : ℂ) • V = T := by
      dsimp only [V]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hT_pos.ne', Complex.ofReal_one, one_smul]
    let ε' : ℝ := ε / lam
    have hε'_mem : ε' ∈ Set.Ioo (0 : ℝ) (1 / 30) :=
      ⟨div_pos hε.1 hT_pos, (div_lt_iff₀ hT_pos).mpr (by linarith)⟩
    have h3ε'_mem : 3 * ε' ∈ Set.Ioo (0 : ℝ) (1 / 10) :=
      ⟨by linarith [hε'_mem.1], by linarith [hε'_mem.2]⟩
    have hV_ql : IsQuasiLocalAt ε' R V := by
      rw [isQuasiLocalAt_iff]
      intro A B hAB
      dsimp only [V, ε']
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le), inv_mul_eq_div]
      exact div_lt_div_of_pos_right ((isQuasiLocalAt_iff _ _ _).mp hql A B hAB) hT_pos
    obtain ⟨F, hF_rank, hF_prop, hF_dist⟩ :=
      exists_finiteProp_approx_rankOne_partialIsometry hX hv hw hV_eq hε'_mem hR hV_ql
    let S : Ell2 X H₀ →L[ℂ] Ell2 X H₀ := (lam : ℂ) • F
    refine ⟨S, hF_rank.smul _, ?_, ?_⟩
    · have hε_le_ε' : ε ≤ ε' := (le_div_iff₀ hT_pos).mpr (by nlinarith [hε.1, hT_norm])
      have hL_le : rankOneL (3 * ε') ≤ rankOneL (3 * ε) :=
        rankOneL_antitoneOn h3ε10 h3ε'_mem (by linarith)
      have hr1_nn : 0 ≤ rankOneL (3 * ε') * (2 * R) :=
        mul_nonneg (rankOneL_pos h3ε'_mem).le h2R.le
      have hbg_le : (ballGrowth X (rankOneL (3 * ε') * (2 * R)) : ℝ) ≤
          (ballGrowth X (2 * rankOneL (3 * ε) * R) : ℝ) := by
        exact_mod_cast hX.ballGrowth_mono hr1_nn (by nlinarith [hR])
      have hbg1_ge : (1 : ℝ) ≤ (ballGrowth X (rankOneL (3 * ε') * (2 * R)) : ℝ) := by
        exact_mod_cast hX.pos_ballGrowth hr1_nn
      exact (hF_prop.smul (lam : ℂ)).mono <|
        (rankOneH_monotoneOn_growth h3ε'_mem h2R
          (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)).trans
          (rankOneH_antitoneOn_eps h2R (by linarith) hε10 h3ε'_mem (by linarith [hε'_mem.1]))
    · have hdiff : S - T = (lam : ℂ) • (F - V) := by rw [smul_sub, hT_eq]
      rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hT_pos.le]
      calc lam * ‖F - V‖ ≤ lam * (24 * ε') := mul_le_mul_of_nonneg_left hF_dist hT_pos.le
        _ = 24 * (lam * (ε / lam)) := by dsimp only [ε']; ring
        _ = 24 * ε := by rw [mul_div_cancel₀ ε hT_pos.ne']
        _ ≤ 30 * ε := by linarith [hε.1]

/-- **Theorem 3.3** (`thm:quantitative version of rank one general case`, exact rank-one form,
`Quantitative_decomposition.tex`, lines 535–566): for any bounded-geometry metric space $(X, d)$,
Hilbert space $\mathcal{H}_0$, and $(\varepsilon, R)$-quasi-local rank-one contraction $T$ with
$\varepsilon \in (0, 1/30)$ and $R > 0$, there exists $S$ with local rank at most one, propagation
at most $h(\varepsilon, 2 R, 4 N_X(2 L(3 \varepsilon) R))$, and $\|S - T\| \le 30 \varepsilon$. -/
theorem exists_finiteProp_approx_rankOne [PseudoMetricSpace X] [CompleteSpace H₀]
    (hX : HasBoundedGeometry X) {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT_norm : ‖T‖ ≤ 1) (hT_rank : HasRank 1 T)
    {ε R : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 30)) (hR : 0 < R)
    (hql : IsQuasiLocalAt ε R T) :
    ∃ S : Ell2 X H₀ →L[ℂ] Ell2 X H₀,
      HasLocalRankAtMostOne S ∧
      HasPropagationLE (rankOneH ε (2 * R) (4 * (ballGrowth X (2 * rankOneL (3 * ε) * R) : ℝ))) S ∧
      ‖S - T‖ ≤ 30 * ε :=
  exists_finiteProp_approx_rankOne_le hX hT_norm hT_rank.hasRankLE hε hR hql

/-- Bundled witness that the same parameter pair $(L, h) = (\mathrm{rankOneL}, \mathrm{rankOneH})$
simultaneously satisfies Theorem 3.1, Corollary 3.2, and Theorem 3.3 together with all positivity
and monotonicity properties (`Quantitative_decomposition.tex`, lines 491–566). -/
theorem exists_L_h_rankOne_approx :
    ∃ (L : ℝ → ℝ) (h : ℝ → ℝ → ℝ → ℝ),
      (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 10), 0 < L ε) ∧
      AntitoneOn L (Set.Ioo (0 : ℝ) (1 / 10)) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 10), ∀ R > (0 : ℝ), ∀ N ≥ (1 : ℝ), 0 < h ε R N) ∧
      (∀ R > (0 : ℝ), ∀ N ≥ (1 : ℝ),
        AntitoneOn (fun ε ↦ h ε R N) (Set.Ioo (0 : ℝ) (1 / 10))) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 10), ∀ R > (0 : ℝ),
        MonotoneOn (fun N ↦ h ε R N) (Set.Ici (1 : ℝ))) ∧
      (∀ (X : Type u) [PseudoMetricSpace X], HasBoundedGeometry X →
        ∀ (P : Ell2 X ℂ →L[ℂ] Ell2 X ℂ),
          P.adjoint = P → P.comp P = P → HasRank 1 P →
          ∀ {ε R : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 10) → 0 < R → IsQuasiLocalAt ε R P →
            ∃ T : Ell2 X ℂ →L[ℂ] Ell2 X ℂ,
              HasPropagationLE (h ε R (4 * (ballGrowth X (L ε * R) : ℝ))) T ∧
              ‖T - P‖ ≤ 4 * ε) ∧
      (∀ (X : Type u) [PseudoMetricSpace X], HasBoundedGeometry X →
        ∀ (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
          (P : Ell2 X H₀ →L[ℂ] Ell2 X H₀),
          P.adjoint = P → P.comp P = P → HasRank 1 P →
          ∀ {ε R : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 10) → 0 < R → IsQuasiLocalAt ε R P →
            ∃ T : Ell2 X H₀ →L[ℂ] Ell2 X H₀,
              HasLocalRankAtMostOne T ∧
              HasPropagationLE (h ε R (4 * (ballGrowth X (L ε * R) : ℝ))) T ∧
              ‖T - P‖ ≤ 4 * ε) ∧
      (∀ (X : Type u) [PseudoMetricSpace X], HasBoundedGeometry X →
        ∀ (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
          (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀),
          ‖T‖ ≤ 1 → HasRank 1 T →
          ∀ {ε R : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 30) → 0 < R → IsQuasiLocalAt ε R T →
            ∃ S : Ell2 X H₀ →L[ℂ] Ell2 X H₀,
              HasLocalRankAtMostOne S ∧
              HasPropagationLE (h ε (2 * R) (4 * (ballGrowth X (2 * L (3 * ε) * R) : ℝ))) S ∧
              ‖S - T‖ ≤ 30 * ε) := by
  refine ⟨rankOneL, rankOneH,
    fun _ hε ↦ rankOneL_pos hε,
    rankOneL_antitoneOn,
    fun _ hε _ hR _ hN ↦ rankOneH_pos hε hR hN,
    fun _ hR _ hN ↦ rankOneH_antitoneOn_eps hR hN,
    fun _ hε _ hR ↦ rankOneH_monotoneOn_growth hε hR,
    fun X _ hX P hsa hidem hrank ε R hε hR hql ↦ ?_,
    fun X _ hX H₀ _ _ _ P hsa hidem hrank ε R hε hR hql ↦
      exists_finiteProp_approx_rankOneProj hX hsa hidem hrank hε hR hql,
    fun X _ hX H₀ _ _ _ T hT_norm hT_rank ε R hε hR hql ↦
      exists_finiteProp_approx_rankOne hX hT_norm hT_rank hε hR hql⟩
  obtain ⟨u, hu, rfl⟩ := eq_rankOneProj_of_rank_one_proj hsa hidem hrank
  exact exists_finiteProp_approx_rankOneProj_complex hX hu hε hR hql

end Theorem33

/-! ## Section 3: Block-Rank-One Operators and Theorem C -/

section TheoremC

/-- **Theorem C** (`thm:quantitative version of rank one intro`, block-rank at most one form,
`Quantitative_decomposition.tex`, lines 199–201 and 571–583): every $(\varepsilon, R)$-quasi-local
block-diagonal contraction $T$ of block-rank at most one on a uniformly bounded-geometry coarse
disjoint union is approximated within $30 \varepsilon$ by a locally compact operator $S$ of
explicit propagation $h(\varepsilon, 2 R, 4 \max(1, M_0))$. -/
theorem exists_finiteProp_approx_blockRankOne_atMost
    (X : ℕ → Type u) [∀ n, PseudoMetricSpace (X n)] [PseudoMetricSpace (Sigma X)]
    (hX_cdu : IsCoarseDisjointUnion X) (hX_ubg : HasUniformlyBoundedGeometry X)
    {ε R : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 30)) (hR : 0 < R)
    {M₀ : ℕ} (hM₀ : ∀ n, ballGrowth (X n) (2 * rankOneL (3 * ε) * R) ≤ M₀)
    {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {T : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀}
    (hT_norm : ‖T‖ ≤ 1) (hT_rank : HasBlockRankAtMost 1 T) (hT_ql : IsQuasiLocalAt ε R T) :
    ∃ S : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀,
      IsLocallyCompact S ∧
      HasPropagationLE (rankOneH ε (2 * R) (4 * (max 1 M₀ : ℝ))) S ∧
      ‖T - S‖ ≤ 30 * ε := by
  have hε10 : ε ∈ Set.Ioo (0 : ℝ) (1 / 10) := ⟨hε.1, by linarith [hε.2]⟩
  have h2R : 0 < 2 * R := by linarith
  let R' : ℝ := rankOneH ε (2 * R) (4 * (max 1 M₀ : ℝ))
  have hR'_nn : 0 ≤ R' := rankOneH_nonneg hε10 h2R
  obtain ⟨Tn, C, hC, hTC, rfl, hrank⟩ := (hasBlockRankAtMost_iff 1 T).mp hT_rank
  have hSn_ex : ∀ n : ℕ, ∃ Sn : Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀,
      HasLocalRankAtMostOne Sn ∧ HasPropagationLE R' Sn ∧ ‖Sn - Tn n‖ ≤ 30 * ε := fun n ↦ by
    have hTn_norm : ‖Tn n‖ ≤ 1 := (norm_le_norm_blockDiagOp Tn hC hTC n).trans hT_norm
    have hTn_ql : IsQuasiLocalAt ε R (Tn n) :=
      isQuasiLocalAt_block_of_blockDiagOp X hX_cdu Tn hC hTC hT_ql n
    obtain ⟨Sn, hSn_rank, hSn_prop, hSn_dist⟩ :=
      exists_finiteProp_approx_rankOne_le
        (HasUniformlyBoundedGeometry.hasBoundedGeometry X hX_ubg n)
        hTn_norm (hrank n) hε hR hTn_ql
    refine ⟨Sn, hSn_rank, hSn_prop.mono ?_, hSn_dist⟩
    by_cases hbg0 : ballGrowth (X n) (2 * rankOneL (3 * ε) * R) = 0
    · rw [hbg0, Nat.cast_zero, mul_zero, rankOneH_def, approxStepK_def]
      have h0 : ((64 * (0 : ℝ) ^ 4 / ε ^ 4) * Real.log ((0 : ℝ) ^ (3 / 2 : ℝ) / ε ^ 2)) = 0 := by
        simp
      rw [h0, Nat.ceil_zero, Nat.cast_zero, zero_mul, zero_mul]
      exact hR'_nn
    · have hbg_ge1 : (1 : ℝ) ≤ (ballGrowth (X n) (2 * rankOneL (3 * ε) * R) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hbg0
      have hbg_le : (ballGrowth (X n) (2 * rankOneL (3 * ε) * R) : ℝ) ≤ (max 1 M₀ : ℝ) :=
        le_trans (by exact_mod_cast hM₀ n) (le_max_right (1 : ℝ) (M₀ : ℝ))
      exact rankOneH_monotoneOn_growth hε10 h2R
        (Set.mem_Ici.mpr (by linarith))
        (Set.mem_Ici.mpr (by linarith [le_max_left (1 : ℝ) (M₀ : ℝ)]))
        (by linarith)
  choose Sn hSn_rank hSn_prop hSn_dist using hSn_ex
  have hSn_norm : ∀ n : ℕ, ‖Sn n‖ ≤ 30 * ε + 1 := fun n ↦ by
    have hTn_norm : ‖Tn n‖ ≤ 1 := (norm_le_norm_blockDiagOp Tn hC hTC n).trans hT_norm
    calc ‖Sn n‖ = ‖(Sn n - Tn n) + Tn n‖ := by congr 1; abel
      _ ≤ ‖Sn n - Tn n‖ + ‖Tn n‖ := norm_add_le _ _
      _ ≤ 30 * ε + 1 := add_le_add (hSn_dist n) hTn_norm
  let S : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀ :=
    blockDiagOp Sn (by linarith [hε.1]) hSn_norm
  refine ⟨S,
    isLocallyCompact_blockDiagOp Sn _ _ (fun n ↦ (hSn_rank n).isLocallyCompact),
    hasPropagationLE_blockDiagOp X hX_cdu Sn _ _ hR'_nn hSn_prop, ?_⟩
  have hdiff_bound : ∀ n : ℕ, ‖Tn n - Sn n‖ ≤ 30 * ε := fun n ↦ by
    rw [norm_sub_rev]; exact hSn_dist n
  have hdiff : blockDiagOp Tn hC hTC - S =
      blockDiagOp (fun n ↦ Tn n - Sn n) (by linarith [hε.1]) hdiff_bound := by
    ext f ⟨n, x⟩; simp [S]
  rw [hdiff]
  exact norm_blockDiagOp_le _ (by linarith [hε.1]) hdiff_bound

/-- **Theorem C** (`thm:quantitative version of rank one intro`, `Quantitative_decomposition.tex`,
lines 199–201 and 571–583): given a uniformly bounded-geometry coarse disjoint union
$X = \bigsqcup_n X_n$, $\varepsilon \in (0, 1/30)$, and $R > 0$, there exists a propagation bound
$R' \ge 0$ depending only on $X, \varepsilon, R$ (independent of $\mathcal{H}_0$ and $T$) such
that every $(\varepsilon, R)$-quasi-local block-rank-one contraction $T$ is approximated within
$30 \varepsilon$ by a locally compact operator $S$ with propagation at most $R'$. -/
theorem exists_finiteProp_approx_blockRankOne
    (X : ℕ → Type u) [∀ n, PseudoMetricSpace (X n)] [PseudoMetricSpace (Sigma X)]
    (hX_cdu : IsCoarseDisjointUnion X) (hX_ubg : HasUniformlyBoundedGeometry X)
    {ε R : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 30)) (hR : 0 < R) :
    ∃ R' : ℝ, 0 ≤ R' ∧
      ∀ {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
        {T : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀},
        ‖T‖ ≤ 1 → HasBlockRank 1 T → IsQuasiLocalAt ε R T →
        ∃ S : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀,
          IsLocallyCompact S ∧ HasPropagationLE R' S ∧ ‖T - S‖ ≤ 30 * ε := by
  have hε10 : ε ∈ Set.Ioo (0 : ℝ) (1 / 10) := ⟨hε.1, by linarith [hε.2]⟩
  have h3ε10 : 3 * ε ∈ Set.Ioo (0 : ℝ) (1 / 10) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have h2LR_nn : 0 ≤ 2 * rankOneL (3 * ε) * R := by
    have := rankOneL_pos h3ε10; positivity
  obtain ⟨M₀, hM₀⟩ := HasUniformlyBoundedGeometry.exists_ballGrowth_le X hX_ubg h2LR_nn
  refine ⟨rankOneH ε (2 * R) (4 * (max 1 M₀ : ℝ)), rankOneH_nonneg hε10 (by linarith), ?_⟩
  intro H₀ _ _ _ T hT_norm hT_rank hT_ql
  exact exists_finiteProp_approx_blockRankOne_atMost X hX_cdu hX_ubg hε hR hM₀ hT_norm
    hT_rank.hasBlockRankAtMost hT_ql

end TheoremC

/-! ## Section 4: Quantitative Proof of Theorem A -/

section TheoremA

private theorem HasBlockRankAtMost.smul {X : ℕ → Type u} {H₀ : Type v}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] {M : ℕ} (c : ℂ)
    {T : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀} (hT : HasBlockRankAtMost M T) :
    HasBlockRankAtMost M (c • T) := by
  obtain ⟨Tn, C, hC, hTC, rfl, hrank⟩ := (hasBlockRankAtMost_iff M T).mp hT
  have hsc : ∀ n : ℕ, ‖c • Tn n‖ ≤ ‖c‖ * C := fun n ↦ by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hTC n) (norm_nonneg c)
  refine (hasBlockRankAtMost_iff M _).mpr ⟨fun n ↦ c • Tn n, ‖c‖ * C,
    mul_nonneg (norm_nonneg c) hC, hsc, ?_, fun n ↦ ?_⟩
  · ext f ⟨n, x⟩; simp
  · rcases (hasRankLE_iff M (Tn n)).mp (hrank n) with ⟨hfin, hle⟩
    have hsub : LinearMap.range ((c • Tn n : Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀) :
        Ell2 (X n) H₀ →ₗ[ℂ] Ell2 (X n) H₀) ≤
        LinearMap.range (Tn n : Ell2 (X n) H₀ →ₗ[ℂ] Ell2 (X n) H₀) := by
      rintro _ ⟨v, rfl⟩; exact Submodule.smul_mem _ c ⟨v, rfl⟩
    have : FiniteDimensional ℂ (LinearMap.range ((c • Tn n : Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀) :
        Ell2 (X n) H₀ →ₗ[ℂ] Ell2 (X n) H₀)) := Submodule.finiteDimensional_of_le hsub
    exact (hasRankLE_iff M _).mpr ⟨inferInstance, (Submodule.finrank_mono hsub).trans hle⟩

/-- **Theorem A** (`thm:Thm A in LZZ26`, `Quantitative_decomposition.tex`, lines 180–182 and
588–604): on a uniformly bounded-geometry coarse disjoint union $X = \bigsqcup_n X_n$, a
block-diagonal operator $T$ with block-rank at most $M$ belongs to the Roe algebra
$C^*(X; \mathcal{H}_0)$ if and only if it belongs to the quasi-local algebra
$C^*_q(X; \mathcal{H}_0)$. -/
theorem mem_roeAlgebra_iff_mem_quasiLocalAlgebra_of_hasBlockRankAtMost
    (X : ℕ → Type u) [∀ n, PseudoMetricSpace (X n)] [PseudoMetricSpace (Sigma X)]
    (hX_cdu : IsCoarseDisjointUnion X) (hX_ubg : HasUniformlyBoundedGeometry X)
    {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {M : ℕ} {T : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀} (hT : HasBlockRankAtMost M T) :
    T ∈ roeAlgebra (Sigma X) H₀ ↔ T ∈ quasiLocalAlgebra (Sigma X) H₀ := by
  refine ⟨fun h ↦ roeAlgebra_subset_quasiLocalAlgebra h, fun hT_mem ↦ ?_⟩
  by_cases hT0 : T = 0
  · subst hT0; rw [mem_roeAlgebra_iff]
    exact subset_closure ⟨hasFinitePropagation_zero, isLocallyCompact_zero⟩
  · have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
    have hT_ql : IsQuasiLocal T := ((mem_quasiLocalAlgebra_iff T).mp hT_mem).1
    let T₀ : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀ := ((‖T‖⁻¹ : ℝ) : ℂ) • T
    have hT₀_norm : ‖T₀‖ ≤ 1 := by
      dsimp only [T₀]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le),
        inv_mul_cancel₀ hT_pos.ne']
    have hT₀_rank : HasBlockRankAtMost M T₀ := hT.smul _
    have hT₀_ql : IsQuasiLocal T₀ := hT_ql.smul _
    have hT_eq : (‖T‖ : ℂ) • T₀ = T := by
      dsimp only [T₀]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hT_pos.ne', Complex.ofReal_one, one_smul]
    rw [mem_roeAlgebra_iff, Metric.mem_closure_iff]
    intro δ hδ
    let δ₀ : ℝ := δ / ‖T‖
    have hδ₀ : 0 < δ₀ := div_pos hδ hT_pos
    obtain ⟨s, α, A, B, hs, hα, hA, hB, hdecomp⟩ :=
      exists_quantitative_decomposition_blockDiag.{u, v} M
    have hA_pos : 0 < A := by linarith
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    let η : ℝ := min (1 / (60 * A)) (δ₀ / (60 * ((M : ℝ) + 1) * A))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    let ε : ℝ := min (s / 2) (η ^ (1 / α))
    have hε_pos : 0 < ε := lt_min (half_pos hs.1) (Real.rpow_pos_of_pos hη_pos _)
    have hε_mem : ε ∈ Set.Ioo (0 : ℝ) s :=
      ⟨hε_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs.1)⟩
    have hεα_le : ε ^ α ≤ η := by
      calc ε ^ α ≤ (η ^ (1 / α)) ^ α := Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hα.1.le
        _ = η ^ ((1 / α) * α) := by rw [← Real.rpow_mul hη_pos.le]
        _ = η := by rw [one_div_mul_cancel hα.1.ne', Real.rpow_one]
    have hε'_pos : 0 < A * ε ^ α := mul_pos hA_pos (Real.rpow_pos_of_pos hε_pos α)
    have hε'_lt : A * ε ^ α < 1 / 30 := by
      have h1 : A * ε ^ α ≤ A * (1 / (60 * A)) :=
        mul_le_mul_of_nonneg_left (hεα_le.trans (min_le_left _ _)) hA_pos.le
      have h2 : A * (1 / (60 * A)) = 1 / 60 := by field_simp [hA_pos.ne']
      linarith
    have hε'_mem : A * ε ^ α ∈ Set.Ioo (0 : ℝ) (1 / 30) := ⟨hε'_pos, hε'_lt⟩
    have hMε'_lt : 30 * (M : ℝ) * (A * ε ^ α) < δ₀ := by
      have h1 : A * ε ^ α ≤ A * (δ₀ / (60 * ((M : ℝ) + 1) * A)) :=
        mul_le_mul_of_nonneg_left (hεα_le.trans (min_le_right _ _)) hA_pos.le
      have h2 : 30 * ((M : ℝ) + 1) * (A * (δ₀ / (60 * ((M : ℝ) + 1) * A))) = δ₀ / 2 := by
        field_simp [hA_pos.ne', hM1_pos.ne']; ring
      have h3 : 30 * (M : ℝ) * (A * ε ^ α) ≤ 30 * ((M : ℝ) + 1) * (A * ε ^ α) :=
        mul_le_mul_of_nonneg_right (by linarith) hε'_pos.le
      have h4 : 30 * ((M : ℝ) + 1) * (A * ε ^ α) ≤ δ₀ / 2 := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    obtain ⟨R, hR, hT₀_qlAt⟩ := (isQuasiLocal_iff T₀).mp hT₀_ql ε hε_pos
    obtain ⟨pieces, hpieces_sum, hpieces⟩ :=
      hdecomp hX_cdu hT₀_norm hT₀_rank hε_mem hR hT₀_qlAt
    have hBR_pos : 0 < B * R := mul_pos (by linarith) hR
    have h2LR_nn : 0 ≤ 2 * rankOneL (3 * (A * ε ^ α)) * (B * R) := by
      have := rankOneL_pos (show 3 * (A * ε ^ α) ∈ Set.Ioo (0 : ℝ) (1 / 10) from
        ⟨by linarith, by linarith⟩)
      positivity
    obtain ⟨M₀, hM₀⟩ := HasUniformlyBoundedGeometry.exists_ballGrowth_le X hX_ubg h2LR_nn
    have hSj_ex : ∀ j : Fin M, ∃ Sj : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀,
        IsLocallyCompact Sj ∧ HasFinitePropagation Sj ∧
        ‖pieces j - Sj‖ ≤ 30 * (A * ε ^ α) := fun j ↦ by
      obtain ⟨Sj, hSj_lc, hSj_prop, hSj_dist⟩ :=
        exists_finiteProp_approx_blockRankOne_atMost X hX_cdu hX_ubg hε'_mem hBR_pos hM₀
          (hpieces j).1 (hpieces j).2.1 (hpieces j).2.2
      exact ⟨Sj, hSj_lc, hSj_prop.hasFinitePropagation, hSj_dist⟩
    choose Sj hSj_lc hSj_fp hSj_dist using hSj_ex
    let S₀ : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀ := ∑ j : Fin M, Sj j
    let S : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀ := (‖T‖ : ℂ) • S₀
    have hS_fp : HasFinitePropagation S := by
      obtain ⟨r, hr⟩ := (hasFinitePropagation_iff _).mp
        (HasFinitePropagation.sum Finset.univ Sj (fun j _ ↦ hSj_fp j))
      exact (hr.smul (‖T‖ : ℂ)).hasFinitePropagation
    have hS_lc : IsLocallyCompact S :=
      (IsLocallyCompact.sum Finset.univ Sj (fun j _ ↦ hSj_lc j)).smul (‖T‖ : ℂ)
    refine ⟨S, ⟨hS_fp, hS_lc⟩, ?_⟩
    rw [dist_eq_norm, ← hT_eq, show (‖T‖ : ℂ) • T₀ - (‖T‖ : ℂ) • S₀ = (‖T‖ : ℂ) • (T₀ - S₀) by
      rw [smul_sub], norm_smul, Complex.norm_real, Real.norm_of_nonneg hT_pos.le]
    have hT₀_dist : ‖T₀ - S₀‖ < δ₀ := by
      rw [show T₀ - S₀ = ∑ j : Fin M, (pieces j - Sj j) by rw [hpieces_sum, Finset.sum_sub_distrib]]
      calc ‖∑ j : Fin M, (pieces j - Sj j)‖
          ≤ ∑ j : Fin M, ‖pieces j - Sj j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin M, (30 * (A * ε ^ α)) := Finset.sum_le_sum fun j _ ↦ hSj_dist j
        _ = 30 * (M : ℝ) * (A * ε ^ α) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ < δ₀ := hMε'_lt
    calc ‖T‖ * ‖T₀ - S₀‖ < ‖T‖ * δ₀ := mul_lt_mul_of_pos_left hT₀_dist hT_pos
      _ = δ := mul_div_cancel₀ δ hT_pos.ne'

end TheoremA

/-! ## Section 5: Lemma 2.5 Boundary Counterexample and Non-Vacuity Witnesses -/

section CounterexampleAndWitnesses

/-- Boundary counterexample for **Lemma 2.5** (`lem:composition of quasi-lcoal`,
`Quantitative_decomposition.tex`, lines 372–374): when $T = S = 0$, the strict-inequality
quasi-locality predicate fails at tolerance $\|T\| \varepsilon_2 + \|S\| \varepsilon_1 = 0$. -/
theorem lemma25_zero_operators_counterexample :
    let T : Ell2 ℤ ℂ →L[ℂ] Ell2 ℤ ℂ := 0
    let S : Ell2 ℤ ℂ →L[ℂ] Ell2 ℤ ℂ := 0
    IsQuasiLocalAt 1 1 T ∧ IsQuasiLocalAt 1 1 S ∧
      ¬ IsQuasiLocalAt (‖T‖ * 1 + ‖S‖ * 1) (1 + 1) (T.comp S) := by
  refine ⟨isQuasiLocalAt_zero zero_lt_one 1, isQuasiLocalAt_zero zero_lt_one 1, fun h ↦ ?_⟩
  have hsep : SetSeparatedGt (1 + 1 : ℝ) (∅ : Set ℤ) (∅ : Set ℤ) :=
    (setSeparatedGt_iff _ _ _).mpr fun _ ha ↦ ha.elim
  have hlt := (isQuasiLocalAt_iff _ _ _).mp h ∅ ∅ hsep
  simp only [norm_zero, zero_mul, add_zero] at hlt
  exact not_lt_of_ge (norm_nonneg _) hlt

@[instance_reducible]
private noncomputable def fin2DiscreteMetric : PseudoMetricSpace (Fin 2) where
  dist a b := if a = b then 0 else 1
  dist_self a := by simp
  dist_comm a b := by by_cases h : a = b <;> simp [h, eq_comm]
  dist_triangle a b c := by
    by_cases hac : a = c
    · subst hac; simp only [↓reduceIte]; positivity
    · by_cases hab : a = b
      · subst hab; simp [hac]
      · by_cases hbc : b = c <;> simp [hab, hac, hbc]

@[instance_reducible]
private noncomputable def sigmaFin2CDUMetric :
    PseudoMetricSpace (Sigma fun _ : ℕ ↦ Fin 2) where
  dist p q :=
    if p.1 = q.1 then (if p.2 = q.2 then 0 else 1) else ((p.1 + q.1 + 2 : ℕ) : ℝ)
  dist_self p := by simp
  dist_comm p q := by
    by_cases h1 : p.1 = q.1
    · rcases p with ⟨n, a⟩; rcases q with ⟨m, b⟩
      dsimp only at h1 ⊢; subst h1
      by_cases h2 : a = b <;> simp [h2, eq_comm]
    · have h1' : q.1 ≠ p.1 := fun h ↦ h1 h.symm
      simp only [h1, h1', ↓reduceIte]; push_cast; ring
  dist_triangle p q r := by
    rcases p with ⟨n, a⟩; rcases q with ⟨k, c⟩; rcases r with ⟨m, b⟩
    dsimp only
    by_cases hnm : n = m
    · subst hnm
      by_cases hnk : n = k
      · subst hnk
        by_cases hab : a = b
        · subst hab; simp; split_ifs <;> linarith
        · by_cases hac : a = c
          · subst hac; simp [hab]
          · by_cases hcb : c = b <;> simp [hab, hac, hcb]
      · have hkn : k ≠ n := fun h ↦ hnk h.symm
        simp only [↓reduceIte, hnk, hkn]; split_ifs <;> push_cast <;> linarith
    · by_cases hnk : n = k
      · subst hnk; simp only [hnm, ↓reduceIte]; split_ifs <;> linarith
      · by_cases hkm : k = m
        · subst hkm; simp only [hnm, ↓reduceIte]; split_ifs <;> linarith
        · simp only [hnm, hnk, hkm, ↓reduceIte]; push_cast; linarith

private theorem rankOneProj_delta0_props :
    let u₀ : Ell2 (Fin 2) ℂ := deltaTensor (0 : Fin 2) (1 : ℂ)
    let P₀ : Ell2 (Fin 2) ℂ →L[ℂ] Ell2 (Fin 2) ℂ := rankOneProj u₀
    let _ := fin2DiscreteMetric
    P₀.adjoint = P₀ ∧ P₀.comp P₀ = P₀ ∧ HasRank 1 P₀ ∧ ‖P₀‖ = 1 ∧
      HasPropagationLE 0 P₀ ∧ IsQuasiLocalAt (1 / 100) 1 P₀ := by
  let _ := fin2DiscreteMetric
  let u₀ : Ell2 (Fin 2) ℂ := deltaTensor (0 : Fin 2) (1 : ℂ)
  let P₀ : Ell2 (Fin 2) ℂ →L[ℂ] Ell2 (Fin 2) ℂ := rankOneProj u₀
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀]
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hP₀_idem : P₀.comp P₀ = P₀ := ContinuousLinearMap.ext fun f ↦ by
    dsimp only [P₀]
    rw [ContinuousLinearMap.comp_apply, rankOneProj_apply_of_norm_eq_one hu₀_norm f,
      map_smul, rankOneProj_self]
  have hP₀_rank : HasRank 1 P₀ := by
    have hrng : LinearMap.range (P₀ : Ell2 (Fin 2) ℂ →ₗ[ℂ] Ell2 (Fin 2) ℂ) = ℂ ∙ u₀ := by
      apply le_antisymm
      · rintro _ ⟨f, rfl⟩
        change rankOneProj u₀ f ∈ ℂ ∙ u₀
        rw [rankOneProj_apply_of_norm_eq_one hu₀_norm]
        exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨u₀, rankOneProj_self u₀⟩
    have : FiniteDimensional ℂ (ℂ ∙ u₀) := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)
    refine (hasRank_iff 1 P₀).mpr ⟨hrng ▸ inferInstance, ?_⟩
    rw [hrng, finrank_span_singleton hu₀_ne]
  have hP₀_norm : ‖P₀‖ = 1 := by
    apply le_antisymm (norm_rankOneProj_le u₀)
    have hle := P₀.le_opNorm u₀
    rw [show P₀ u₀ = u₀ from rankOneProj_self u₀, hu₀_norm, mul_one] at hle
    exact hle
  have hP₀_prop0 : HasPropagationLE 0 P₀ := by
    refine (hasPropagationLE_iff 0 P₀).mpr
      ⟨le_rfl, fun x y hxy ↦ ContinuousLinearMap.ext fun ξ ↦ ?_⟩
    have hne : x ≠ y := fun h ↦ by subst h; rw [dist_self] at hxy; exact lt_irrefl 0 hxy
    rw [matrixEntry_apply]
    change (rankOneProj u₀ (deltaTensor y ξ)) x = 0
    rw [rankOneProj_apply_of_norm_eq_one hu₀_norm, lp.coeFn_smul, Pi.smul_apply,
      inner_deltaTensor_right]
    by_cases hx : x = 0
    · subst hx; simp [u₀, deltaTensor_apply_ne hne.symm]
    · simp [u₀, deltaTensor_apply_ne hx]
  exact ⟨adjoint_rankOneProj u₀, hP₀_idem, hP₀_rank, hP₀_norm, hP₀_prop0,
    (hP₀_prop0.mono zero_le_one).isQuasiLocalAt (by norm_num)⟩

/-- Non-vacuity witness for single-space bounded geometry and rank-one projection hypotheses
(Theorems 2.4, 2.6, 3.1, Corollary 3.2, Theorem 3.3). -/
theorem nonvacuity_boundedGeometry_rankOneProj :
    ∃ (inst : PseudoMetricSpace (Fin 2)) (P : Ell2 (Fin 2) ℂ →L[ℂ] Ell2 (Fin 2) ℂ),
      let _ := inst
      HasBoundedGeometry (Fin 2) ∧ P.adjoint = P ∧ P.comp P = P ∧ HasRank 1 P ∧ ‖P‖ = 1 ∧
        IsQuasiLocalAt (1 / 100) 1 P ∧
        (∀ {ε : ℝ}, 0 < ε → IsQuasiLocalAt ε 1 P) := by
  let _ := fin2DiscreteMetric
  rcases rankOneProj_delta0_props with ⟨hsa, hidem, hrank, hnorm, hprop0, hql⟩
  exact ⟨fin2DiscreteMetric, rankOneProj (deltaTensor (0 : Fin 2) (1 : ℂ)),
    hasBoundedGeometry_of_finite, hsa, hidem, hrank, hnorm, hql,
    fun hε ↦ (hprop0.mono zero_le_one).isQuasiLocalAt hε⟩

/-- Non-vacuity witness for coarse disjoint unions of finite spaces with uniformly bounded geometry
and non-zero block-rank-one contractions (Theorems A, B, and C). -/
theorem nonvacuity_coarseDisjointUnion_blockRankOne :
    ∃ (instFin : PseudoMetricSpace (Fin 2))
      (instSigma : PseudoMetricSpace (Sigma fun _ : ℕ ↦ Fin 2))
      (T : Ell2 (Sigma fun _ : ℕ ↦ Fin 2) ℂ →L[ℂ] Ell2 (Sigma fun _ : ℕ ↦ Fin 2) ℂ),
      let _ := instFin
      let _ := instSigma
      IsCoarseDisjointUnion (fun _ : ℕ ↦ Fin 2) ∧
      HasUniformlyBoundedGeometry (fun _ : ℕ ↦ Fin 2) ∧
      HasBlockRank 1 T ∧
      ‖T‖ = 1 ∧ ‖T‖ ≤ 1 ∧
      IsQuasiLocalAt (1 / 100) 1 T ∧
      (∀ {ε : ℝ}, 0 < ε → IsQuasiLocalAt ε 1 T) ∧
      T ∈ quasiLocalAlgebra (Sigma fun _ : ℕ ↦ Fin 2) ℂ ∧
      T ∈ roeAlgebra (Sigma fun _ : ℕ ↦ Fin 2) ℂ := by
  let _ : PseudoMetricSpace (Fin 2) := fin2DiscreteMetric
  let _ : PseudoMetricSpace (Sigma fun _ : ℕ ↦ Fin 2) := sigmaFin2CDUMetric
  have hCDU : IsCoarseDisjointUnion (fun _ : ℕ ↦ Fin 2) := by
    refine (isCoarseDisjointUnion_iff (fun _ : ℕ ↦ Fin 2)).mpr ⟨fun n x y ↦ ?_, fun R ↦ ?_⟩
    · change (if n = n then if x = y then (0 : ℝ) else 1 else ((n + n + 2 : ℕ) : ℝ)) =
        if x = y then 0 else 1
      simp
    · refine ⟨Nat.ceil (max R 0), fun n m hnm hge x y ↦ ?_⟩
      change R < if n = m then (if x = y then 0 else 1) else ((n + m + 2 : ℕ) : ℝ)
      simp only [hnm, ↓reduceIte]
      have h1 : R ≤ (Nat.ceil (max R 0) : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
      have h2 : (Nat.ceil (max R 0) : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast hge
      push_cast at h2 ⊢; linarith
  have hUBG : HasUniformlyBoundedGeometry (fun _ : ℕ ↦ Fin 2) := by
    refine (hasUniformlyBoundedGeometry_iff _).mpr fun _ _ ↦ ⟨2, fun _ _ ↦ ⟨Set.toFinite _, ?_⟩⟩
    exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
      (by simp [Set.ncard_univ])
  rcases rankOneProj_delta0_props with ⟨-, -, hP₀_rank, hP₀_norm, hP₀_prop0, -⟩
  let Tn : ∀ _ : ℕ, Ell2 (Fin 2) ℂ →L[ℂ] Ell2 (Fin 2) ℂ :=
    fun _ ↦ rankOneProj (deltaTensor (0 : Fin 2) (1 : ℂ))
  have hTn_norm : ∀ n : ℕ, ‖Tn n‖ ≤ 1 := fun _ ↦ hP₀_norm.le
  let T : Ell2 (Sigma fun _ : ℕ ↦ Fin 2) ℂ →L[ℂ] Ell2 (Sigma fun _ : ℕ ↦ Fin 2) ℂ :=
    blockDiagOp Tn zero_le_one hTn_norm
  have hT_norm : ‖T‖ = 1 :=
    le_antisymm (norm_blockDiagOp_le Tn zero_le_one hTn_norm)
      (hP₀_norm ▸ norm_le_norm_blockDiagOp Tn zero_le_one hTn_norm 0)
  have hT_rank : HasBlockRank 1 T :=
    (hasBlockRank_iff 1 T).mpr ⟨Tn, 1, zero_le_one, hTn_norm, rfl, fun _ ↦ hP₀_rank⟩
  have hT_prop0 : HasPropagationLE 0 T :=
    hasPropagationLE_blockDiagOp _ hCDU Tn zero_le_one hTn_norm le_rfl (fun _ ↦ hP₀_prop0)
  have hT_ql : IsQuasiLocalAt (1 / 100) 1 T :=
    (hT_prop0.mono zero_le_one).isQuasiLocalAt (by norm_num)
  have hT_ql_all : ∀ {ε : ℝ}, 0 < ε → IsQuasiLocalAt ε 1 T := fun hε ↦
    (hT_prop0.mono zero_le_one).isQuasiLocalAt hε
  have hT_lc : IsLocallyCompact T :=
    isLocallyCompact_blockDiagOp Tn zero_le_one hTn_norm
      (fun n ↦ (hasLocalRankAtMostOne_complex (Tn n)).isLocallyCompact)
  have hT_roe : T ∈ roeAlgebra (Sigma fun _ : ℕ ↦ Fin 2) ℂ := by
    rw [mem_roeAlgebra_iff]
    exact subset_closure ⟨hT_prop0.hasFinitePropagation, hT_lc⟩
  exact ⟨fin2DiscreteMetric, sigmaFin2CDUMetric, T,
    hCDU, hUBG, hT_rank, hT_norm, hT_norm.le, hT_ql, hT_ql_all,
    roeAlgebra_subset_quasiLocalAlgebra hT_roe, hT_roe⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2609_23004
