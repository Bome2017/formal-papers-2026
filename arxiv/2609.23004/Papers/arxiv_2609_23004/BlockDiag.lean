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

public import Papers.arxiv_2609_23004.Operators

/-!
# Coarse Disjoint Unions and Block-Diagonal Operators

This module formalizes coarse disjoint unions $X = \bigsqcup_{n \in \mathbb{N}} X_n$, uniformly
bounded geometry, block-diagonal operators $T = \mathrm{(SOT)}\text{-}\sum_{n \in \mathbb{N}} T_n$,
and block-rank bounds from Section 1 of Jiawen Zhang and Jingming Zhu, *Quantitative decomposition
and approximation for quasi-local operators* (`arXiv:2609.23004`).

## Main definitions and results

* `Papers.arxiv_2609_23004.IsCoarseDisjointUnion`: coarse disjoint union metric condition.
* `Papers.arxiv_2609_23004.HasUniformlyBoundedGeometry`: uniformly bounded geometry of
  $\{(X_n, d_n)\}_{n \in \mathbb{N}}$.
* `Papers.arxiv_2609_23004.blockInclude`, `Papers.arxiv_2609_23004.blockRestrict`,
  `Papers.arxiv_2609_23004.blockDiagOp`: block inclusions, restrictions, and SOT-sum
  block-diagonal operators.
* `Papers.arxiv_2609_23004.HasBlockRankAtMost`, `Papers.arxiv_2609_23004.HasBlockRank`:
  block-rank predicates.
* `Papers.arxiv_2609_23004.isQuasiLocalAt_block_of_blockDiagOp`,
  `Papers.arxiv_2609_23004.isQuasiLocalAt_blockDiagOp`,
  `Papers.arxiv_2609_23004.isLocallyCompact_blockDiagOp`,
  `Papers.arxiv_2609_23004.hasPropagationLE_blockDiagOp`: transfer of quasi-locality, local
  compactness, and propagation between block-diagonal operators and their blocks.
-/

public section

open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2609_23004

universe u v

/-! ## Coarse Disjoint Unions and Block-Diagonal Operators -/

section CoarseDisjointUnion

variable (X : ℕ → Type u) [∀ n, PseudoMetricSpace (X n)]

/-- A metric on the disjoint union $\bigsqcup_{n \in \mathbb{N}} X_n$ (`Sigma X`) is a **coarse
disjoint union** if its restriction to each $X_n$ coincides with $d_n$ and
$d(X_n, X_m) \to \infty$ as $n + m \to \infty$ with $n \ne m$
(`Quantitative_decomposition.tex`, lines 172–175). -/
def IsCoarseDisjointUnion [PseudoMetricSpace (Sigma X)] : Prop :=
  (∀ (n : ℕ) (x y : X n), dist (⟨n, x⟩ : Sigma X) ⟨n, y⟩ = dist x y) ∧
    (∀ R : ℝ, ∃ N : ℕ, ∀ (n m : ℕ), n ≠ m → N ≤ n + m →
      ∀ (x : X n) (y : X m), R < dist (⟨n, x⟩ : Sigma X) ⟨m, y⟩)

lemma isCoarseDisjointUnion_def [PseudoMetricSpace (Sigma X)] :
    IsCoarseDisjointUnion X =
      ((∀ (n : ℕ) (x y : X n), dist (⟨n, x⟩ : Sigma X) ⟨n, y⟩ = dist x y) ∧
        (∀ R : ℝ, ∃ N : ℕ, ∀ (n m : ℕ), n ≠ m → N ≤ n + m →
          ∀ (x : X n) (y : X m), R < dist (⟨n, x⟩ : Sigma X) ⟨m, y⟩)) := by rfl

@[simp]
theorem isCoarseDisjointUnion_iff [PseudoMetricSpace (Sigma X)] :
    IsCoarseDisjointUnion X ↔
      (∀ (n : ℕ) (x y : X n), dist (⟨n, x⟩ : Sigma X) ⟨n, y⟩ = dist x y) ∧
        (∀ R : ℝ, ∃ N : ℕ, ∀ (n m : ℕ), n ≠ m → N ≤ n + m →
          ∀ (x : X n) (y : X m), R < dist (⟨n, x⟩ : Sigma X) ⟨m, y⟩) := by rfl

/-- A sequence of metric spaces $\{(X_n, d_n)\}_{n \in \mathbb{N}}$ has **uniformly bounded
geometry** if $\sup_n N_{X_n}(R) < \infty$ for each $R \ge 0$
(`Quantitative_decomposition.tex`, line 176). -/
def HasUniformlyBoundedGeometry : Prop :=
  ∀ R ≥ (0 : ℝ), ∃ M : ℕ, ∀ (n : ℕ) (x : X n),
    (Metric.closedBall x R).Finite ∧ (Metric.closedBall x R).ncard ≤ M

lemma hasUniformlyBoundedGeometry_def :
    HasUniformlyBoundedGeometry X =
      (∀ R ≥ (0 : ℝ), ∃ M : ℕ, ∀ (n : ℕ) (x : X n),
        (Metric.closedBall x R).Finite ∧ (Metric.closedBall x R).ncard ≤ M) := by rfl

@[simp]
theorem hasUniformlyBoundedGeometry_iff :
    HasUniformlyBoundedGeometry X ↔
      ∀ R ≥ (0 : ℝ), ∃ M : ℕ, ∀ (n : ℕ) (x : X n),
        (Metric.closedBall x R).Finite ∧ (Metric.closedBall x R).ncard ≤ M := by rfl

theorem HasUniformlyBoundedGeometry.hasBoundedGeometry (hX : HasUniformlyBoundedGeometry X)
    (n : ℕ) : HasBoundedGeometry (X n) := by
  rw [hasBoundedGeometry_iff]
  intro R hR
  obtain ⟨M, hM⟩ := hX R hR
  exact ⟨M, hM n⟩

theorem HasUniformlyBoundedGeometry.exists_ballGrowth_le (hX : HasUniformlyBoundedGeometry X)
    {R : ℝ} (hR : 0 ≤ R) : ∃ M : ℕ, ∀ n : ℕ, ballGrowth (X n) R ≤ M := by
  obtain ⟨M, hM⟩ := hX R hR
  refine ⟨M, fun n ↦ ?_⟩
  rw [ballGrowth_def]
  by_cases hne : Nonempty (X n)
  · refine csSup_le (Set.range_nonempty (fun x : X n ↦ (Metric.closedBall x R).ncard)) ?_
    rintro _ ⟨x, rfl⟩
    exact (hM n x).2
  · have hemp : (Set.range fun x : X n ↦ (Metric.closedBall x R).ncard) = ∅ := by
      ext k; simp [not_nonempty_iff.mp hne]
    rw [hemp]
    simp

end CoarseDisjointUnion

section BlockOps

variable {X : ℕ → Type u} {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]

private theorem sigma_mk_inj (n : ℕ) :
    Function.Injective (fun x : X n ↦ (⟨n, x⟩ : Sigma X)) :=
  fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2

omit [InnerProductSpace ℂ H₀] in
private theorem memℓp_blockInclude (n : ℕ) (f : Ell2 (X n) H₀) :
    Memℓp (fun p : Sigma X ↦ if h : p.1 = n then f (h ▸ p.2) else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hf := (lp.memℓp f).summable (by norm_num)
  refine ((sigma_mk_inj (X := X) n).summable_iff ?_).mp ?_
  · rintro ⟨m, x⟩ hnot
    have hmn : m ≠ n := fun h ↦ hnot ⟨h ▸ x, by subst h; rfl⟩
    simp [hmn]
  · exact hf.congr fun x ↦ by simp

omit [InnerProductSpace ℂ H₀] in
private theorem norm_blockInclude_fun_le (n : ℕ) (f : Ell2 (X n) H₀) :
    ‖(⟨fun p : Sigma X ↦ if h : p.1 = n then f (h ▸ p.2) else 0,
      memℓp_blockInclude n f⟩ : Ell2 (Sigma X) H₀)‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
  have heq : (∑' x : X n, ‖f x‖ ^ 2) =
      ∑' p : Sigma X,
        ‖(⟨fun p : Sigma X ↦ if h : p.1 = n then f (h ▸ p.2) else 0,
          memℓp_blockInclude n f⟩ : Ell2 (Sigma X) H₀) p‖ ^ 2 := by
    refine (tsum_congr fun x ↦ ?_).trans ((sigma_mk_inj (X := X) n).tsum_eq ?_)
    · change ‖f x‖ ^ 2 = ‖(if h : n = n then f (h ▸ x) else 0)‖ ^ 2
      simp
    · rintro ⟨m, x⟩ hsupp
      have hm : m = n := by
        by_contra hmn
        exact hsupp (by change ‖(if h : m = n then f (h ▸ x) else 0)‖ ^ 2 = 0; simp [hmn])
      subst hm
      exact ⟨x, rfl⟩
  exact le_of_eq heq.symm

/-- Isometric embedding of the $n$-th fiber Hilbert space $\ell^2(X_n; \mathcal{H}_0)$ into
$\ell^2(\bigsqcup_m X_m; \mathcal{H}_0)$. -/
noncomputable def blockInclude (n : ℕ) : Ell2 (X n) H₀ →L[ℂ] Ell2 (Sigma X) H₀ :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun p ↦ if h : p.1 = n then f (h ▸ p.2) else 0, memℓp_blockInclude n f⟩
      map_add' := fun f g ↦ by
        ext ⟨m, x⟩
        change (if h : m = n then (f + g) (h ▸ x) else 0) =
          (if h : m = n then f (h ▸ x) else 0) + (if h : m = n then g (h ▸ x) else 0)
        by_cases hm : m = n
        · subst hm; simp
        · simp [hm]
      map_smul' := fun c f ↦ by
        ext ⟨m, x⟩
        change (if h : m = n then (c • f) (h ▸ x) else 0) =
          c • (if h : m = n then f (h ▸ x) else 0)
        by_cases hm : m = n
        · subst hm; simp
        · simp [hm] }
    1
    (norm_blockInclude_fun_le n)

@[simp]
theorem blockInclude_apply_same (n : ℕ) (f : Ell2 (X n) H₀) (x : X n) :
    blockInclude n f ⟨n, x⟩ = f x := by
  change (if h : n = n then f (h ▸ x) else 0) = f x
  simp

theorem blockInclude_apply_ne {n m : ℕ} (hmn : m ≠ n) (f : Ell2 (X n) H₀) (x : X m) :
    blockInclude n f ⟨m, x⟩ = 0 := by
  change (if h : m = n then f (h ▸ x) else 0) = 0
  simp [hmn]

theorem norm_blockInclude (n : ℕ) (f : Ell2 (X n) H₀) :
    ‖blockInclude n f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
  refine ((sigma_mk_inj (X := X) n).tsum_eq ?_).symm.trans ?_
  · rintro ⟨m, x⟩ hsupp
    have hm : m = n := by
      by_contra hmn
      exact hsupp (by simp [blockInclude_apply_ne hmn])
    subst hm
    exact ⟨x, rfl⟩
  · exact tsum_congr fun x ↦ by simp

theorem norm_blockInclude_le (n : ℕ) :
    ‖(blockInclude n : Ell2 (X n) H₀ →L[ℂ] Ell2 (Sigma X) H₀)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simp [norm_blockInclude]

omit [InnerProductSpace ℂ H₀] in
private theorem memℓp_blockRestrict (n : ℕ) (f : Ell2 (Sigma X) H₀) :
    Memℓp (fun x : X n ↦ f ⟨n, x⟩) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  exact (((lp.memℓp f).summable (by norm_num)).comp_injective
    (sigma_mk_inj (X := X) n)).congr fun _ ↦ by simp

omit [InnerProductSpace ℂ H₀] in
private theorem norm_blockRestrict_fun_le (n : ℕ) (f : Ell2 (Sigma X) H₀) :
    ‖(⟨fun x : X n ↦ f ⟨n, x⟩, memℓp_blockRestrict n f⟩ : Ell2 (X n) H₀)‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
  have htot : Summable (fun p : Sigma X ↦ ‖f p‖ ^ 2) := by
    simpa using (lp.memℓp f).summable (by norm_num)
  have hsub : Summable (fun x : X n ↦ ‖f ⟨n, x⟩‖ ^ 2) :=
    htot.comp_injective (sigma_mk_inj (X := X) n)
  exact hsub.tsum_le_tsum_of_inj (fun x : X n ↦ (⟨n, x⟩ : Sigma X))
    (sigma_mk_inj (X := X) n) (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) htot

/-- Coordinate restriction from $\ell^2(\bigsqcup_m X_m; \mathcal{H}_0)$ onto the $n$-th block
$\ell^2(X_n; \mathcal{H}_0)$. -/
noncomputable def blockRestrict (n : ℕ) : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (X n) H₀ :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ f ⟨n, x⟩, memℓp_blockRestrict n f⟩
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    1
    (norm_blockRestrict_fun_le n)

@[simp]
theorem blockRestrict_apply (n : ℕ) (f : Ell2 (Sigma X) H₀) (x : X n) :
    blockRestrict n f x = f ⟨n, x⟩ := by rfl

@[simp]
theorem blockRestrict_comp_blockInclude_same (n : ℕ) :
    (blockRestrict n : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (X n) H₀).comp (blockInclude n) =
      ContinuousLinearMap.id ℂ (Ell2 (X n) H₀) := by
  ext f x; simp

theorem blockRestrict_comp_blockInclude_ne {n m : ℕ} (hnm : n ≠ m) :
    (blockRestrict n : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (X n) H₀).comp (blockInclude m) = 0 := by
  ext f x; simp [blockInclude_apply_ne hnm]

theorem blockInclude_comp_blockRestrict (n : ℕ) :
    (blockInclude n : Ell2 (X n) H₀ →L[ℂ] Ell2 (Sigma X) H₀).comp (blockRestrict n) =
      indicatorProj {p : Sigma X | p.1 = n} := by
  classical
  ext f ⟨m, x⟩
  by_cases hm : m = n
  · subst hm; simp
  · simp [hm, blockInclude_apply_ne hm]

theorem norm_blockRestrict_le (n : ℕ) :
    ‖(blockRestrict n : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (X n) H₀)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (norm_blockRestrict_fun_le n)

theorem hasSum_norm_blockRestrict_sq (f : Ell2 (Sigma X) H₀) :
    HasSum (fun n : ℕ ↦ ‖blockRestrict n f‖ ^ 2) (‖f‖ ^ 2) := by
  rw [ell2_norm_sq_eq_tsum]
  have htot : Summable (fun p : Sigma X ↦ ‖f p‖ ^ 2) := by
    simpa using (lp.memℓp f).summable (by norm_num)
  have hfib : ∀ n : ℕ, HasSum (fun x : X n ↦ ‖f ⟨n, x⟩‖ ^ 2) (‖blockRestrict n f‖ ^ 2) := fun n ↦ by
    rw [ell2_norm_sq_eq_tsum]
    exact (htot.comp_injective (sigma_mk_inj (X := X) n)).hasSum
  exact htot.hasSum.sigma hfib

private theorem memℓp_blockDiagOp (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hTC : ∀ n : ℕ, ‖T n‖ ≤ C) (f : Ell2 (Sigma X) H₀) :
    Memℓp (fun p : Sigma X ↦ T p.1 (blockRestrict p.1 f) p.2) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hfib : ∀ n : ℕ, Summable (fun x : X n ↦ ‖T n (blockRestrict n f) x‖ ^ (2 : ℝ)) :=
    fun n ↦ (lp.memℓp (T n (blockRestrict n f))).summable (by norm_num)
  have houter : Summable (fun n : ℕ ↦ ∑' x : X n, ‖T n (blockRestrict n f) x‖ ^ (2 : ℝ)) := by
    have hmain := (hasSum_norm_blockRestrict_sq f).summable.mul_left (C ^ 2)
    refine hmain.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ by positivity) fun n ↦ ?_
    have h1 : (∑' x : X n, ‖T n (blockRestrict n f) x‖ ^ (2 : ℝ)) =
        ‖T n (blockRestrict n f)‖ ^ 2 := by
      simpa using (ell2_norm_sq_eq_tsum (T n (blockRestrict n f))).symm
    rw [h1]
    have h2 : ‖T n (blockRestrict n f)‖ ≤ C * ‖blockRestrict n f‖ :=
      ((T n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hTC n) (norm_nonneg _))
    nlinarith [norm_nonneg (T n (blockRestrict n f)), norm_nonneg (blockRestrict n f)]
  exact (summable_sigma_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).mpr ⟨hfib, houter⟩

private theorem norm_blockDiagOp_fun_le (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C) (f : Ell2 (Sigma X) H₀) :
    ‖(⟨fun p : Sigma X ↦ T p.1 (blockRestrict p.1 f) p.2,
      memℓp_blockDiagOp T hTC f⟩ : Ell2 (Sigma X) H₀)‖ ≤ C * ‖f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg f)),
    mul_pow, ell2_norm_sq_eq_tsum]
  have hhas := (hasSum_norm_blockRestrict_sq f).mul_left (C ^ 2)
  have hfib : ∀ n : ℕ,
      HasSum (fun x : X n ↦ ‖T n (blockRestrict n f) x‖ ^ 2)
        (‖T n (blockRestrict n f)‖ ^ 2) := fun n ↦ by
    rw [ell2_norm_sq_eq_tsum]
    simpa using ((lp.memℓp (T n (blockRestrict n f))).summable (by norm_num)).hasSum
  have htot : Summable (fun p : Sigma X ↦ ‖T p.1 (blockRestrict p.1 f) p.2‖ ^ 2) := by
    simpa using (memℓp_blockDiagOp T hTC f).summable (by norm_num)
  have hsig : HasSum (fun n : ℕ ↦ ‖T n (blockRestrict n f)‖ ^ 2)
      (∑' p : Sigma X, ‖T p.1 (blockRestrict p.1 f) p.2‖ ^ 2) :=
    htot.hasSum.sigma hfib
  change (∑' p : Sigma X, ‖T p.1 (blockRestrict p.1 f) p.2‖ ^ 2) ≤ C ^ 2 * ‖f‖ ^ 2
  rw [← hsig.tsum_eq, ← hhas.tsum_eq]
  refine hsig.summable.tsum_le_tsum (fun n ↦ ?_) hhas.summable
  have h2 : ‖T n (blockRestrict n f)‖ ≤ C * ‖blockRestrict n f‖ :=
    ((T n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hTC n) (norm_nonneg _))
  nlinarith [norm_nonneg (T n (blockRestrict n f)), norm_nonneg (blockRestrict n f)]

/-- The **block-diagonal operator** $T = \mathrm{(SOT)}\text{-}\sum_{n \in \mathbb{N}} T_n$ in
$\mathfrak{B}(\ell^2(\bigsqcup_{n \in \mathbb{N}} X_n; \mathcal{H}_0))$ built from a uniformly
bounded family of block operators $T_n \in \mathfrak{B}(\ell^2(X_n; \mathcal{H}_0))$
(`Quantitative_decomposition.tex`, line 176). -/
noncomputable def blockDiagOp (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C) :
    Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀ :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun p ↦ T p.1 (blockRestrict p.1 f) p.2, memℓp_blockDiagOp T hTC f⟩
      map_add' := fun f g ↦ by
        ext ⟨n, x⟩
        change T n (blockRestrict n (f + g)) x =
          T n (blockRestrict n f) x + T n (blockRestrict n g) x
        simp
      map_smul' := fun c f ↦ by
        ext ⟨n, x⟩
        change T n (blockRestrict n (c • f)) x = c • T n (blockRestrict n f) x
        simp }
    C
    (norm_blockDiagOp_fun_le T hC hTC)

@[simp]
theorem blockDiagOp_apply (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C)
    (f : Ell2 (Sigma X) H₀) (n : ℕ) (x : X n) :
    blockDiagOp T hC hTC f ⟨n, x⟩ = T n (blockRestrict n f) x := by rfl

@[simp]
theorem blockRestrict_comp_blockDiagOp (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C) (n : ℕ) :
    (blockRestrict n).comp (blockDiagOp T hC hTC) = (T n).comp (blockRestrict n) := by
  ext f x; rfl

@[simp]
theorem blockDiagOp_comp_blockInclude (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C) (n : ℕ) :
    (blockDiagOp T hC hTC).comp (blockInclude n) = (blockInclude n).comp (T n) := by
  ext f ⟨m, x⟩
  by_cases hm : m = n
  · subst hm
    have hbr : blockRestrict m (blockInclude m f) = f := by ext y; simp
    simp [hbr]
  · have hbr : blockRestrict m (blockInclude n f) = 0 := by
      ext y; simp [blockInclude_apply_ne hm]
    simp [blockInclude_apply_ne hm, hbr]

theorem blockRestrict_comp_blockDiagOp_comp_blockInclude_same
    (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C) (n : ℕ) :
    (blockRestrict n).comp ((blockDiagOp T hC hTC).comp (blockInclude n)) = T n := by
  ext f x; simp

theorem norm_blockDiagOp_le (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C) :
    ‖blockDiagOp T hC hTC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC (norm_blockDiagOp_fun_le T hC hTC)

theorem norm_le_norm_blockDiagOp (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C) (n : ℕ) :
    ‖T n‖ ≤ ‖blockDiagOp T hC hTC‖ := by
  rw [← blockRestrict_comp_blockDiagOp_comp_blockInclude_same T hC hTC n]
  calc
    ‖(blockRestrict n).comp ((blockDiagOp T hC hTC).comp (blockInclude n))‖
        ≤ ‖(blockRestrict n : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (X n) H₀)‖ *
          (‖blockDiagOp T hC hTC‖ *
            ‖(blockInclude n : Ell2 (X n) H₀ →L[ℂ] Ell2 (Sigma X) H₀)‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖blockDiagOp T hC hTC‖ * 1) :=
      mul_le_mul (norm_blockRestrict_le n)
        (mul_le_mul_of_nonneg_left (norm_blockInclude_le n) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = ‖blockDiagOp T hC hTC‖ := by ring

theorem blockDiagOp_congr {T S : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀}
    (hTS : ∀ n, T n = S n) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hTC₁ : ∀ n, ‖T n‖ ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hSC₂ : ∀ n, ‖S n‖ ≤ C₂) :
    blockDiagOp T hC₁ hTC₁ = blockDiagOp S hC₂ hSC₂ := by
  ext f ⟨n, x⟩
  simp [hTS n]

theorem blockDiagOp_add (T S : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hTC₁ : ∀ n, ‖T n‖ ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hSC₂ : ∀ n, ‖S n‖ ≤ C₂) :
    blockDiagOp T hC₁ hTC₁ + blockDiagOp S hC₂ hSC₂ =
      blockDiagOp (fun n ↦ T n + S n) (add_nonneg hC₁ hC₂)
        (fun n ↦ (norm_add_le _ _).trans (add_le_add (hTC₁ n) (hSC₂ n))) := by
  ext f ⟨n, x⟩; rfl

theorem blockDiagOp_sub (T S : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hTC₁ : ∀ n, ‖T n‖ ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hSC₂ : ∀ n, ‖S n‖ ≤ C₂) :
    blockDiagOp T hC₁ hTC₁ - blockDiagOp S hC₂ hSC₂ =
      blockDiagOp (fun n ↦ T n - S n) (add_nonneg hC₁ hC₂)
        (fun n ↦ (norm_sub_le _ _).trans (add_le_add (hTC₁ n) (hSC₂ n))) := by
  ext f ⟨n, x⟩; rfl

theorem blockDiagOp_sum {ι : Type*} (s : Finset ι)
    (T : ι → ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i) (hTC : ∀ i n, ‖T i n‖ ≤ C i) :
    ∑ i ∈ s, blockDiagOp (T i) (hC i) (hTC i) =
      blockDiagOp (fun n ↦ ∑ i ∈ s, T i n)
        (Finset.sum_nonneg fun i _ ↦ hC i)
        (fun n ↦ (norm_sum_le s _).trans (Finset.sum_le_sum fun i _ ↦ hTC i n)) := by
  ext f ⟨n, x⟩
  rw [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply,
    blockDiagOp_apply, FunLike.coe_sum, Finset.sum_apply, lp.coeFn_sum,
    Finset.sum_apply]
  rfl

/-- Matrix entries of a block-diagonal operator vanish off the diagonal blocks and agree with the
block matrix entries on the diagonal blocks. -/
theorem matrixEntry_blockDiagOp_same (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C) (n : ℕ) (x y : X n) :
    matrixEntry (blockDiagOp T hC hTC) ⟨n, x⟩ ⟨n, y⟩ = matrixEntry (T n) x y := by
  ext ξ
  rw [matrixEntry_apply, blockDiagOp_apply, matrixEntry_apply]
  have harg : blockRestrict n (deltaTensor (⟨n, y⟩ : Sigma X) ξ) = deltaTensor y ξ := by
    ext z
    by_cases hz : z = y
    · subst hz; simp
    · have hne : (⟨n, z⟩ : Sigma X) ≠ ⟨n, y⟩ := fun h ↦ hz (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      simp [deltaTensor_apply_ne hz, deltaTensor_apply_ne hne]
  rw [harg]

theorem matrixEntry_blockDiagOp_ne (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C) {n m : ℕ} (hnm : n ≠ m)
    (x : X n) (y : X m) :
    matrixEntry (blockDiagOp T hC hTC) ⟨n, x⟩ ⟨m, y⟩ = 0 := by
  ext ξ
  rw [matrixEntry_apply, blockDiagOp_apply, zero_apply]
  have hzero : blockRestrict n (deltaTensor (⟨m, y⟩ : Sigma X) ξ) = 0 := by
    ext z
    have hne : (⟨n, z⟩ : Sigma X) ≠ ⟨m, y⟩ := fun h ↦ hnm (Sigma.mk.inj_iff.mp h).1
    simp [deltaTensor_apply_ne hne]
  simp [hzero]

theorem isLocallyCompact_blockDiagOp (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C)
    (hcomp : ∀ n : ℕ, IsLocallyCompact (T n)) :
    IsLocallyCompact (blockDiagOp T hC hTC) := by
  rw [isLocallyCompact_iff]
  rintro ⟨n, x⟩ ⟨m, y⟩
  by_cases hnm : n = m
  · subst hnm
    rw [matrixEntry_blockDiagOp_same]
    exact (isLocallyCompact_iff _).mp (hcomp n) x y
  · rw [matrixEntry_blockDiagOp_ne T hC hTC hnm]
    exact isCompactOperator_zero

/-- An operator $T \in \mathfrak{B}(\ell^2(\bigsqcup_n X_n; \mathcal{H}_0))$ is **block-diagonal**
with **block-rank at most $M$** if $T = \mathrm{(SOT)}\text{-}\sum_{n \in \mathbb{N}} T_n$ where
each $T_n$ has rank at most $M$ (`Quantitative_decomposition.tex`, line 176). -/
def HasBlockRankAtMost (M : ℕ) (T : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀) : Prop :=
  ∃ (Tn : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀) (C : ℝ) (hC : 0 ≤ C)
    (hTC : ∀ n : ℕ, ‖Tn n‖ ≤ C),
    T = blockDiagOp Tn hC hTC ∧ ∀ n : ℕ, HasRankLE M (Tn n)

lemma hasBlockRankAtMost_def (M : ℕ) (T : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀) :
    HasBlockRankAtMost M T =
      (∃ (Tn : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀) (C : ℝ) (hC : 0 ≤ C)
        (hTC : ∀ n : ℕ, ‖Tn n‖ ≤ C),
        T = blockDiagOp Tn hC hTC ∧ ∀ n : ℕ, HasRankLE M (Tn n)) := by rfl

@[simp]
theorem hasBlockRankAtMost_iff (M : ℕ) (T : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀) :
    HasBlockRankAtMost M T ↔
      ∃ (Tn : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀) (C : ℝ) (hC : 0 ≤ C)
        (hTC : ∀ n : ℕ, ‖Tn n‖ ≤ C),
        T = blockDiagOp Tn hC hTC ∧ ∀ n : ℕ, HasRankLE M (Tn n) := by rfl

/-- An operator $T \in \mathfrak{B}(\ell^2(\bigsqcup_n X_n; \mathcal{H}_0))$ is **block-diagonal**
with **block-rank $M$** if $T = \mathrm{(SOT)}\text{-}\sum_{n \in \mathbb{N}} T_n$ where each $T_n$
has rank exactly $M$ (`Quantitative_decomposition.tex`, line 176). -/
def HasBlockRank (M : ℕ) (T : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀) : Prop :=
  ∃ (Tn : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀) (C : ℝ) (hC : 0 ≤ C)
    (hTC : ∀ n : ℕ, ‖Tn n‖ ≤ C),
    T = blockDiagOp Tn hC hTC ∧ ∀ n : ℕ, HasRank M (Tn n)

lemma hasBlockRank_def (M : ℕ) (T : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀) :
    HasBlockRank M T =
      (∃ (Tn : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀) (C : ℝ) (hC : 0 ≤ C)
        (hTC : ∀ n : ℕ, ‖Tn n‖ ≤ C),
        T = blockDiagOp Tn hC hTC ∧ ∀ n : ℕ, HasRank M (Tn n)) := by rfl

@[simp]
theorem hasBlockRank_iff (M : ℕ) (T : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀) :
    HasBlockRank M T ↔
      ∃ (Tn : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀) (C : ℝ) (hC : 0 ≤ C)
        (hTC : ∀ n : ℕ, ‖Tn n‖ ≤ C),
        T = blockDiagOp Tn hC hTC ∧ ∀ n : ℕ, HasRank M (Tn n) := by rfl

theorem HasBlockRank.hasBlockRankAtMost {M : ℕ}
    {T : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (Sigma X) H₀} (hT : HasBlockRank M T) :
    HasBlockRankAtMost M T := by
  rcases hT with ⟨Tn, C, hC, hTC, rfl, hrank⟩
  exact ⟨Tn, C, hC, hTC, rfl, fun n ↦ (hrank n).hasRankLE⟩

end BlockOps

section MetricBlockOps

variable (X : ℕ → Type u) [∀ n, PseudoMetricSpace (X n)]
  {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]

theorem hasPropagationLE_blockDiagOp [PseudoMetricSpace (Sigma X)]
    (hX : IsCoarseDisjointUnion X)
    (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C)
    {R : ℝ} (hR : 0 ≤ R) (hprop : ∀ n : ℕ, HasPropagationLE R (T n)) :
    HasPropagationLE R (blockDiagOp T hC hTC) := by
  rw [hasPropagationLE_iff]
  refine ⟨hR, ?_⟩
  rintro ⟨n, x⟩ ⟨m, y⟩ hdist
  by_cases hnm : n = m
  · subst hnm
    rw [matrixEntry_blockDiagOp_same]
    rw [hX.1 n x y] at hdist
    exact ((hasPropagationLE_iff R (T n)).mp (hprop n)).2 x y hdist
  · exact matrixEntry_blockDiagOp_ne T hC hTC hnm x y

/-- If $T = \mathrm{(SOT)}\text{-}\sum_n T_n$ is $(\varepsilon, R)$-quasi-local on a coarse disjoint
union $X = \bigsqcup_n X_n$, then each block $T_n$ is $(\varepsilon, R)$-quasi-local
(`Quantitative_decomposition.tex`, lines 475, 572). -/
theorem isQuasiLocalAt_block_of_blockDiagOp [PseudoMetricSpace (Sigma X)]
    (hX : IsCoarseDisjointUnion X)
    (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C)
    {ε R : ℝ} (hql : IsQuasiLocalAt ε R (blockDiagOp T hC hTC)) (n : ℕ) :
    IsQuasiLocalAt ε R (T n) := by
  rw [isQuasiLocalAt_iff]
  intro A B hAB
  let A' : Set (Sigma X) := (fun x : X n ↦ (⟨n, x⟩ : Sigma X)) '' A
  let B' : Set (Sigma X) := (fun x : X n ↦ (⟨n, x⟩ : Sigma X)) '' B
  have hAB' : SetSeparatedGt R A' B' := by
    rw [setSeparatedGt_iff]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hX.1 n a b]
    exact hAB.lt ha hb
  have hcomp : (indicatorProj A).comp ((T n).comp (indicatorProj B)) =
      (blockRestrict n).comp
        (((indicatorProj A').comp ((blockDiagOp T hC hTC).comp (indicatorProj B'))).comp
          (blockInclude n)) := by
    classical
    ext f x
    have hmemA : (⟨n, x⟩ : Sigma X) ∈ A' ↔ x ∈ A :=
      ⟨fun ⟨a, ha, h⟩ ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2 ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hrestrictB : blockRestrict n (indicatorProj B' (blockInclude n f)) =
        indicatorProj B f := by
      ext y
      have hmemB : (⟨n, y⟩ : Sigma X) ∈ B' ↔ y ∈ B :=
        ⟨fun ⟨b, hb, h⟩ ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2 ▸ hb, fun hy ↦ ⟨y, hy, rfl⟩⟩
      by_cases hy : y ∈ B <;> simp [hy, hmemB]
    by_cases hx : x ∈ A <;> simp [hx, hmemA, hrestrictB]
  rw [hcomp]
  calc
    ‖(blockRestrict n).comp
        (((indicatorProj A').comp ((blockDiagOp T hC hTC).comp (indicatorProj B'))).comp
          (blockInclude n))‖
        ≤ ‖(blockRestrict n : Ell2 (Sigma X) H₀ →L[ℂ] Ell2 (X n) H₀)‖ *
          (‖(indicatorProj A').comp ((blockDiagOp T hC hTC).comp (indicatorProj B'))‖ *
            ‖(blockInclude n : Ell2 (X n) H₀ →L[ℂ] Ell2 (Sigma X) H₀)‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖(indicatorProj A').comp ((blockDiagOp T hC hTC).comp (indicatorProj B'))‖ * 1) :=
      mul_le_mul (norm_blockRestrict_le n)
        (mul_le_mul_of_nonneg_left (norm_blockInclude_le n) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = ‖(indicatorProj A').comp ((blockDiagOp T hC hTC).comp (indicatorProj B'))‖ := by ring
    _ < ε := (isQuasiLocalAt_iff _ _ _).mp hql A' B' hAB'

/-- Conversely, if every block $T_n$ is $(\varepsilon_0, R)$-quasi-local with
$0 \le \varepsilon_0 < \varepsilon$, then $T = \mathrm{(SOT)}\text{-}\sum_n T_n$ is
$(\varepsilon, R)$-quasi-local (`Quantitative_decomposition.tex`, line 479). -/
theorem isQuasiLocalAt_blockDiagOp [PseudoMetricSpace (Sigma X)]
    (hX : IsCoarseDisjointUnion X)
    (T : ∀ n : ℕ, Ell2 (X n) H₀ →L[ℂ] Ell2 (X n) H₀)
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ n : ℕ, ‖T n‖ ≤ C)
    {ε₀ ε R : ℝ} (hε₀ : 0 ≤ ε₀) (hlt : ε₀ < ε)
    (hql : ∀ n : ℕ, IsQuasiLocalAt ε₀ R (T n)) :
    IsQuasiLocalAt ε R (blockDiagOp T hC hTC) := by
  rw [isQuasiLocalAt_iff]
  intro A B hAB
  let An : ∀ n : ℕ, Set (X n) := fun n ↦ {x : X n | (⟨n, x⟩ : Sigma X) ∈ A}
  let Bn : ∀ n : ℕ, Set (X n) := fun n ↦ {x : X n | (⟨n, x⟩ : Sigma X) ∈ B}
  have hsep : ∀ n : ℕ, SetSeparatedGt R (An n) (Bn n) := fun n ↦ by
    rw [setSeparatedGt_iff]
    intro a ha b hb
    rw [← hX.1 n a b]
    exact hAB.lt ha hb
  have hbound : ∀ n : ℕ,
      ‖(indicatorProj (An n)).comp ((T n).comp (indicatorProj (Bn n)))‖ ≤ ε₀ :=
    fun n ↦ ((isQuasiLocalAt_iff _ _ _).mp (hql n) (An n) (Bn n) (hsep n)).le
  have heq : (indicatorProj A).comp ((blockDiagOp T hC hTC).comp (indicatorProj B)) =
      blockDiagOp
        (fun n ↦ (indicatorProj (An n)).comp ((T n).comp (indicatorProj (Bn n))))
        hε₀ hbound := by
    classical
    ext f ⟨n, x⟩
    have hB : blockRestrict n (indicatorProj B f) = indicatorProj (Bn n) (blockRestrict n f) := by
      ext y; simp [Bn]
    simp [An, hB]
  rw [heq]
  exact (norm_blockDiagOp_le _ hε₀ hbound).trans_lt hlt

end MetricBlockOps

end Papers.arxiv_2609_23004
