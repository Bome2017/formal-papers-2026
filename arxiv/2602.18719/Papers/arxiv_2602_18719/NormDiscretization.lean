module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Chkifa, Matthieu Dolbeault, David
   Krieg, Mario Ullrich, "Constructive discretization and approximation in reproducing kernel
   Hilbert spaces", arXiv:2602.18719, https://arxiv.org/abs/2602.18719. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2602_18719.SpectralSparsification
public import Papers.arxiv_2602_18719.UniformDiscretization

/-!
# Norm Discretization in Finite-Dimensional Subspaces and Reproducing Kernel Hilbert Spaces

This module formalizes two-sided and one-sided norm discretization inequalities deduced from
effective-dimension dual-set spectral sparsification and the Kiefer–Wolfowitz theorem, proved
under standard Lean axioms for `arXiv:2602.18719v1` (`arXiv:2602.18719`).

## Main declarations

* `Papers.«arxiv-2602.18719».dualSetSparsification_bdm`,
  `Papers.«arxiv-2602.18719».batsonSpielmanSrivastava`, and
  `Papers.«arxiv-2602.18719».bss_norm_discretization`: finite-domain Batson–Spielman–Srivastava
  and Boutsidis–Drineas–Magdon-Ismail spectral sparsification and two-sided $L_2$ norm
  discretization over the uniform distribution on a finite set.
* `Papers.«arxiv-2602.18719».exists_orthonormalBasis_subspace`: existence of an $L_2(D, \mu)$
  orthonormal basis of any $m$-dimensional subspace $V \subset L_2(D, \mu)$ on which the $L_2$
  seminorm is injective.
* `Papers.«arxiv-2602.18719».rkhs_norm_discretization`: simultaneous lower $L_2$ norm
  discretization on an $m$-dimensional subspace $V$ and upper empirical norm control on a
  trace-class embedded reproducing kernel Hilbert space $H$ in terms of its effective dimension.
* `Papers.«arxiv-2602.18719».rkhs_norm_discretization_weight_control`: weight-sum bounded RKHS /
  $L_2$ norm discretization for zero-mean reproducing kernel Hilbert spaces over probability
  spaces.
* `Papers.«arxiv-2602.18719».equal_weight_discretization_l2_sharp`,
  `Papers.«arxiv-2602.18719».equal_weight_discretization_l2`,
  `Papers.«arxiv-2602.18719».equal_weight_discretization_supNorm`,
  `Papers.«arxiv-2602.18719».equal_weight_supNorm_le_max`,
  `Papers.«arxiv-2602.18719».equal_weight_discretization_lp`, and
  `Papers.«arxiv-2602.18719».equal_weight_discretization_lpNorm`: one-sided equal-weight $L_2$,
  uniform, and $L_p$ ($2 \le p \le \infty$) norm discretization inequalities.

## Source correspondence

* Section 1 (`CDKU.tex`, Proposition 1 (`\label{thm:BSS}`), Proposition 2 (`\label{prop:BDM}`),
  and line 171, lines 95–138): `batsonSpielmanSrivastava`, `dualSetSparsification_bdm`.
* Section 2 (`CDKU.tex`, display (1) / `\eqref{eq:BSS-d}`, lines 248–257):
  `bss_norm_discretization`.
* Section 2 (`CDKU.tex`, Corollary 6 (`\label{coro:main}`), lines 283–333):
  `exists_orthonormalBasis_subspace`, `rkhs_norm_discretization`.
* Section 2 (`CDKU.tex`, Proposition 7 (`\label{rk:weight_control}`), lines 336–363):
  `rkhs_norm_discretization_weight_control`.
* Section 2 & Section 4.3 (`CDKU.tex`, Proposition 8 (`\label{coro:intro-equal}`) and uniform
  corollary, lines 380–414, 1127–1148): `equal_weight_discretization_l2_sharp`,
  `equal_weight_discretization_l2`, `equal_weight_discretization_supNorm`,
  `equal_weight_supNorm_le_max`, `equal_weight_discretization_lp`,
  `equal_weight_discretization_lpNorm`.

-/

public section

namespace Papers.arxiv_2602_18719

open Filter Finset Function Matrix MeasureTheory Metric InnerProductSpace
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal NNReal Matrix MatrixOrder
  InnerProductSpace lp Topology

/-! ### Diagonal Gram operators and subspace orthonormal bases -/

section Helpers

private lemma hasSum_option {α G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {f : Option α → G} {s : G}
    (hs : HasSum (fun a : α ↦ f (some a)) s) :
    HasSum f (f none + s) := by
  let f₁ : Option α → G := fun o ↦ if o = none then f none else 0
  let f₂ : Option α → G := fun o ↦ Option.elim o 0 (fun a ↦ f (some a))
  have hf₁ : HasSum f₁ (f none) := hasSum_ite_eq none (f none)
  have hf₂ : HasSum f₂ s := by
    refine ((Option.some_injective α).hasSum_iff ?_).mp hs
    intro o ho
    cases o with
    | none => rfl
    | some a => exact (ho ⟨a, rfl⟩).elim
  refine (hf₁.add hf₂).congr_fun fun o ↦ ?_
  cases o <;> simp [f₁, f₂]

private lemma summable_option {α G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {f : Option α → G}
    (hs : Summable fun a : α ↦ f (some a)) : Summable f :=
  (hasSum_option hs.hasSum).summable

private lemma tsum_option_eq {α G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] {f : Option α → G}
    (hs : Summable fun a : α ↦ f (some a)) :
    (∑' o : Option α, f o) = f none + ∑' a : α, f (some a) :=
  (hasSum_option hs.hasSum).tsum_eq

private lemma nontrivial_ell2_local (𝕀 : Type*) [Nonempty 𝕀] : Nontrivial (Ell2 𝕀) := by
  classical
  let k₀ : 𝕀 := Classical.arbitrary 𝕀
  refine ⟨ell2Basis 𝕀 k₀, 0, fun h ↦ ?_⟩
  have h1 : ⟪ell2Basis 𝕀 k₀, ell2Basis 𝕀 k₀⟫_ℂ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, (ell2Basis 𝕀).orthonormal.1 k₀]; simp
  have h2 : ⟪ell2Basis 𝕀 k₀, ell2Basis 𝕀 k₀⟫_ℂ = 0 := by nth_rw 1 [h]; rw [inner_zero_left]
  exact one_ne_zero (h1.symm.trans h2)

private lemma inner_ell2Basis_left {𝕀 : Type*} (k : 𝕀) (v : Ell2 𝕀) :
    ⟪ell2Basis 𝕀 k, v⟫_ℂ = (v : 𝕀 → ℂ) k := by
  classical
  rw [ell2Basis_apply, lp.inner_single_left]
  simp

private lemma ell2_norm_sq_eq_tsum {𝕀 : Type*} (v : Ell2 𝕀) :
    ‖v‖ ^ 2 = ∑' k : 𝕀, ‖(v : 𝕀 → ℂ) k‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v

/-- Diagonal Gram operator characterization: if a square-integrable family `b : 𝕀 → D → ℂ` with
summable $L_2$ squared norms has pairwise orthogonal functions in $L_2(D, \mu)$ and strictly
positive diagonal integrals $\sigma_k = \int_D \|b_k(x)\|^2 \, d\mu(x) > 0$, then
`gramOperator μ b` is positive-definite trace-class and has operator norm equal to `⨆ k, σ_k`. -/
private lemma isTraceClassPosDef_and_opMaxEigenvalue_of_orthogonal {D 𝕀 : Type*}
    [MeasurableSpace D] [Nonempty 𝕀] {μ : Measure D} {b : 𝕀 → D → ℂ}
    (hb : ∀ k, MemLp (b k) 2 μ) (hsum : Summable fun k : 𝕀 ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ)
    (horth : Pairwise fun j k : 𝕀 ↦ ∫ x, b j x * star (b k x) ∂μ = 0)
    (hpos : ∀ k : 𝕀, 0 < ∫ x, ‖b k x‖ ^ 2 ∂μ) :
    IsTraceClassPosDef (gramOperator μ b) ∧
      opMaxEigenvalue (gramOperator μ b) = ⨆ k : 𝕀, ∫ x, ‖b k x‖ ^ 2 ∂μ := by
  classical
  have := nontrivial_ell2_local 𝕀
  set J : Ell2 𝕀 →L[ℂ] Ell2 𝕀 := gramOperator μ b
  let σ : 𝕀 → ℝ := fun k ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ
  have hJ_pos : J.IsPositive := isPositive_gramOperator hb hsum
  have hJ_fin : J.nuclearENorm < ⊤ := nuclearENorm_gramOperator_lt_top hb hsum
  have hdiag (k : 𝕀) : ∫ x, b k x * star (b k x) ∂μ = (σ k : ℂ) := by
    have heq : (fun x ↦ b k x * star (b k x)) = fun x ↦ ((‖b k x‖ ^ 2 : ℝ) : ℂ) := by
      ext x; rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [heq, integral_complex_ofReal]
  have hJ_basis (k : 𝕀) : J (ell2Basis 𝕀 k) = (σ k : ℂ) • ell2Basis 𝕀 k := by
    apply (ell2Basis 𝕀).repr.injective
    ext j
    simp only [HilbertBasis.repr_apply_apply, inner_smul_right]
    have hLHS : ⟪ell2Basis 𝕀 j, J (ell2Basis 𝕀 k)⟫_ℂ = ∫ x, b j x * star (b k x) ∂μ := by
      rw [ell2Basis_apply j, ell2Basis_apply k]
      exact inner_single_gramOperator_single hb hsum j k
    rw [hLHS]
    by_cases hjk : j = k
    · subst hjk
      rw [hdiag j]
      have h1 : ⟪ell2Basis 𝕀 j, ell2Basis 𝕀 j⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, (ell2Basis 𝕀).orthonormal.1 j]; simp
      rw [h1, mul_one]
    · rw [horth hjk, (ell2Basis 𝕀).orthonormal.2 hjk, mul_zero]
  have hJv_sum (v : Ell2 𝕀) :
      HasSum (fun k : 𝕀 ↦ σ k * ‖(v : 𝕀 → ℂ) k‖ ^ 2) (⟪v, J v⟫_ℂ).re := by
    have h1 := (((ell2Basis 𝕀).hasSum_repr v).mapL J).mapL ((innerSL ℂ v).restrictScalars ℝ)
    refine (h1.map Complex.reCLM Complex.reCLM.continuous).congr_fun fun k ↦ ?_
    have hk : ⟪ell2Basis 𝕀 k, v⟫_ℂ = (v : 𝕀 → ℂ) k := inner_ell2Basis_left k v
    have hvk : ⟪v, ell2Basis 𝕀 k⟫_ℂ = conj ((v : 𝕀 → ℂ) k) :=
      (inner_conj_symm v (ell2Basis 𝕀 k)).symm.trans (congrArg (starRingEnd ℂ) hk)
    simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      innerSL_apply_apply, (ell2Basis 𝕀).repr_apply_apply, map_smul, hJ_basis k,
      inner_smul_right, Complex.reCLM_apply, smul_eq_mul, hk, hvk]
    have hself : conj ((v : 𝕀 → ℂ) k) * (v : 𝕀 → ℂ) k = ((‖(v : 𝕀 → ℂ) k‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    symm
    calc ((v : 𝕀 → ℂ) k * ((σ k : ℂ) * conj ((v : 𝕀 → ℂ) k))).re
        = ((σ k : ℂ) * (conj ((v : 𝕀 → ℂ) k) * (v : 𝕀 → ℂ) k)).re := by ring_nf
      _ = σ k * ‖(v : 𝕀 → ℂ) k‖ ^ 2 := by rw [hself, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hJ_tcpd : IsTraceClassPosDef J := by
    rw [isTraceClassPosDef_iff]
    refine ⟨hJ_pos, hJ_fin, fun v hv ↦ ?_⟩
    have hex : ∃ k₀ : 𝕀, (v : 𝕀 → ℂ) k₀ ≠ 0 := by
      by_contra! hall
      exact hv (by ext k; exact hall k)
    obtain ⟨k₀, hk₀⟩ := hex
    rw [← (hJv_sum v).tsum_eq]
    exact lt_of_lt_of_le (mul_pos (hpos k₀) (sq_pos_of_pos (norm_pos_iff.mpr hk₀)))
      ((hJv_sum v).summable.le_tsum k₀ fun k _ ↦ mul_nonneg (hpos k).le (sq_nonneg _))
  refine ⟨hJ_tcpd, ?_⟩
  have hσ_le (k : 𝕀) : σ k ≤ opMaxEigenvalue J := by
    have hnorm : ‖J (ell2Basis 𝕀 k)‖ = σ k := by
      rw [hJ_basis k, norm_smul, (ell2Basis 𝕀).orthonormal.1 k, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hpos k).le]
    calc σ k = ‖J (ell2Basis 𝕀 k)‖ := hnorm.symm
      _ ≤ ‖J‖ * ‖ell2Basis 𝕀 k‖ := J.le_opNorm _
      _ = opMaxEigenvalue J := by rw [(ell2Basis 𝕀).orthonormal.1 k, mul_one, opMaxEigenvalue_def]
  have hbdd : BddAbove (Set.range σ) := by
    refine ⟨opMaxEigenvalue J, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hσ_le k
  refine le_antisymm ?_ (ciSup_le hσ_le)
  set S : ℝ := ⨆ k : 𝕀, σ k
  rw [opMaxEigenvalue_le_iff_isPositive hJ_pos S]
  refine ContinuousLinearMap.isPositive_def'.mpr
    ⟨(IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
      (IsSelfAdjoint.one (Ell2 𝕀 →L[ℂ] Ell2 𝕀))).sub hJ_pos.isSelfAdjoint, fun v ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  have hre : RCLike.re ⟪(((S : ℂ) • ContinuousLinearMap.id ℂ (Ell2 𝕀)) - J) v, v⟫_ℂ =
      S * ‖v‖ ^ 2 - (⟪v, J v⟫_ℂ).re := by
    rw [inner_re_symm, RCLike.re_to_complex, sub_apply, inner_sub_right, Complex.sub_re,
      smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, sq]
  rw [hre, sub_nonneg]
  have hv_sum : HasSum (fun k : 𝕀 ↦ ‖(v : 𝕀 → ℂ) k‖ ^ 2) (‖v‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) v
  rw [← (hJv_sum v).tsum_eq, ← (hv_sum.mul_left S).tsum_eq]
  exact (hJv_sum v).summable.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (le_ciSup hbdd k) (sq_nonneg _))
    (hv_sum.mul_left S).summable

private lemma minEigenvalue_one {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    minEigenvalue (1 : Matrix ι ι ℂ) = 1 := by
  have h1_herm : (1 : Matrix ι ι ℂ).IsHermitian := Matrix.isHermitian_one
  refine le_antisymm ?_ ?_
  · let i₀ : ι := Classical.arbitrary ι
    have hv := minEigenvalue_mul_sum_norm_sq_le h1_herm (Pi.single i₀ (1 : ℂ))
    have hsum : ∑ k : ι, ‖(Pi.single i₀ (1 : ℂ) : ι → ℂ) k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    have hdot : (star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ Pi.single i₀ 1)).re = 1 := by
      rw [one_mulVec, dotProduct, Finset.sum_eq_single i₀]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    rw [hsum, mul_one, hdot] at hv
    exact hv
  · rw [le_minEigenvalue_iff h1_herm 1]
    simp only [Complex.ofReal_one, one_smul, sub_self]
    exact Matrix.PosSemidef.zero

private lemma isTraceClassPosDef_and_opMaxEigenvalue_of_gramMatrix_eq_one {D κ : Type*}
    [MeasurableSpace D] [Fintype κ] [Nonempty κ] [DecidableEq κ] {μ : Measure D} {b : κ → D → ℂ}
    (hb : ∀ k, MemLp (b k) 2 μ) (hGb : gramMatrix μ b = 1) :
    Summable (fun k : κ ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ) ∧
      IsTraceClassPosDef (gramOperator μ b) ∧
      realTrace (gramOperator μ b) = Fintype.card κ ∧
      opMaxEigenvalue (gramOperator μ b) = 1 := by
  have hsum : Summable fun k : κ ↦ ∫ x, ‖b k x‖ ^ 2 ∂μ := Summable.of_finite
  have hdiag_one (k : κ) : ∫ x, ‖b k x‖ ^ 2 ∂μ = 1 := by
    have h1 := congrArg (fun M : Matrix κ κ ℂ ↦ (M k k).re) hGb
    simp only [gramMatrix_apply, Matrix.one_apply_eq, Complex.one_re] at h1
    have hfun : (fun x ↦ (b k x * star (b k x)).re) = fun x ↦ ‖b k x‖ ^ 2 := by
      ext x; rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [← hfun]
    simpa [RCLike.re_eq_complex_re] using (integral_re ((hb k).integrable_mul (hb k).star)).trans h1
  have horth : Pairwise fun j k : κ ↦ ∫ x, b j x * star (b k x) ∂μ = 0 := by
    intro j k hjk
    have h0 := congrArg (fun M : Matrix κ κ ℂ ↦ M j k) hGb
    simpa [gramMatrix_apply, Matrix.one_apply, hjk] using h0
  obtain ⟨hJ, hlmax⟩ := isTraceClassPosDef_and_opMaxEigenvalue_of_orthogonal hb hsum horth
    (fun k ↦ by rw [hdiag_one k]; exact one_pos)
  have htr : realTrace (gramOperator μ b) = Fintype.card κ := by
    rw [realTrace_gramOperator hb hsum, tsum_fintype]
    simp [hdiag_one]
  have hlmax1 : opMaxEigenvalue (gramOperator μ b) = 1 := by
    rw [hlmax]
    simp [hdiag_one]
  exact ⟨hsum, hJ, htr, hlmax1⟩

private lemma maxEigenvalue_discreteGramMatrix_le_opMaxEigenvalue {D κ : Type*}
    [Fintype κ] [Nonempty κ] {n : ℕ} (b : κ → D → ℂ) (x : Fin n → D) (w : Fin n → ℝ) :
    maxEigenvalue (discreteGramMatrix b x w) ≤ opMaxEigenvalue (discreteGramOperator b x w) := by
  rw [maxEigenvalue_le_iff_rayleigh (isHermitian_discreteGramMatrix b x w)]
  intro v
  have hv_mem : Memℓp v 2 := by
    rw [memℓp_gen_iff (by norm_num)]; exact Summable.of_finite
  let u : Ell2 κ := ⟨v, hv_mem⟩
  have hu_norm : ‖u‖ ^ 2 = ∑ k : κ, ‖v k‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
    simpa [u, tsum_fintype] using h
  have hquad : (star v ⬝ᵥ (discreteGramMatrix b x w *ᵥ v)).re =
      (⟪u, discreteGramOperator b x w u⟫_ℂ).re := by
    rw [re_dotProduct_discreteGramMatrix_mulVec, re_inner_discreteGramOperator]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hb_mem : Memℓp (fun k : κ ↦ b k (x i)) 2 := by
      rw [memℓp_gen_iff (by norm_num)]; exact Summable.of_finite
    have hinner : ⟪evalEll2 b (x i), u⟫_ℂ = star (∑ k : κ, star (v k) * b k (x i)) := by
      rw [← ((ell2Basis κ).hasSum_inner_mul_inner (evalEll2 b (x i)) u).tsum_eq, tsum_fintype,
        star_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : ⟪ell2Basis κ k, evalEll2 b (x i)⟫_ℂ = b k (x i) := by
        rw [inner_ell2Basis_left, evalEll2_apply_of_memℓp hb_mem k]
      have hk2 : ⟪ell2Basis κ k, u⟫_ℂ = v k := inner_ell2Basis_left k u
      rw [← inner_conj_symm (evalEll2 b (x i)) (ell2Basis κ k), hk1, hk2, star_mul', star_star,
        RCLike.star_def, mul_comm]
    rw [hinner, norm_star]
  rw [hquad, ← hu_norm]
  exact re_inner_le_opMaxEigenvalue_mul_norm_sq u

/-- Existence of an $L_2(D, \mu)$-orthonormal basis `a : Fin m → D → ℂ` of an $m$-dimensional
subspace `V` of complex-valued functions on `D` on which the $L_2(D, \mu)$ seminorm is injective. -/
theorem exists_orthonormalBasis_subspace {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {V : Submodule ℂ (D → ℂ)} {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank ℂ V = m)
    (hV_l2 : ∀ f ∈ V, MemLp f 2 μ) (hV_inj : ∀ f ∈ V, f ≠ 0 → eLpNorm f 2 μ ≠ 0) :
    ∃ a : Fin m → D → ℂ,
      (∀ j, a j ∈ V) ∧
      gramMatrix μ a = 1 ∧
      (∀ hmem : (∀ j, MemLp (a j) 2 μ), Orthonormal ℂ (fun j ↦ (hmem j).toLp (a j))) ∧
      ∀ f ∈ V, ∃ c : Fin m → ℂ, f = ∑ j, c j • a j ∧ lpNorm f 2 μ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  have hfd : FiniteDimensional ℂ V :=
    FiniteDimensional.of_finrank_pos (K := ℂ) (V := V) (by lia)
  let toL2 : V →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun v ↦ (hV_l2 v.1 v.2).toLp v.1
      map_add' := fun u v ↦ MemLp.toLp_add (hV_l2 u.1 u.2) (hV_l2 v.1 v.2)
      map_smul' := fun c v ↦ MemLp.toLp_const_smul c (hV_l2 v.1 v.2) }
  have htoL2_inj : Function.Injective toL2 := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hv_val : v.1 ≠ 0 := Submodule.coe_eq_zero.not.mpr hv0
    have hnorm : ‖(hV_l2 v.1 v.2).toLp v.1‖ = 0 := by
      change ‖toL2 v‖ = 0
      rw [hv, norm_zero]
    rw [Lp.norm_toLp, ENNReal.toReal_eq_zero_iff] at hnorm
    exact hnorm.elim (hV_inj v.1 v.2 hv_val) (hV_l2 v.1 v.2).eLpNorm_ne_top
  let W : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range toL2
  let eV : V ≃ₗ[ℂ] W := LinearEquiv.ofInjective toL2 htoL2_inj
  have : FiniteDimensional ℂ W := Module.Finite.equiv eV
  have hdimW : Module.finrank ℂ W = m := eV.finrank_eq.symm.trans hdim
  let bW : OrthonormalBasis (Fin m) ℂ W := (stdOrthonormalBasis ℂ W).reindex (finCongr hdimW)
  let a : Fin m → D → ℂ := fun j ↦ (eV.symm (bW j)).1
  have ha_mem (j : Fin m) : a j ∈ V := (eV.symm (bW j)).2
  have ha_toLp (hmem : ∀ j, MemLp (a j) 2 μ) (j : Fin m) :
      (hmem j).toLp (a j) = (bW j : Lp ℂ 2 μ) := by
    have h1 : (hmem j).toLp (a j) = (hV_l2 (a j) (ha_mem j)).toLp (a j) :=
      MemLp.toLp_congr (hmem j) (hV_l2 (a j) (ha_mem j)) .rfl
    have h2 : toL2 (eV.symm (bW j)) = (bW j : Lp ℂ 2 μ) :=
      congrArg Subtype.val (eV.apply_symm_apply (bW j))
    exact h1.trans h2
  have horth_fn (hmem : ∀ j, MemLp (a j) 2 μ) :
      Orthonormal ℂ (fun j ↦ (hmem j).toLp (a j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [ha_toLp hmem i, ha_toLp hmem j]
    exact orthonormal_iff_ite.mp bW.orthonormal i j
  have ha_l2 (j : Fin m) : MemLp (a j) 2 μ := hV_l2 (a j) (ha_mem j)
  refine ⟨a, ha_mem, gramMatrix_eq_one_of_orthonormal ha_l2 (horth_fn ha_l2), horth_fn,
    fun f hf ↦ ?_⟩
  let v : V := ⟨f, hf⟩
  let w : W := eV v
  let c : Fin m → ℂ := fun j ↦ ⟪bW j, w⟫_ℂ
  have hw_exp : w = ∑ j : Fin m, c j • bW j := (bW.sum_repr' w).symm
  have hv_exp : v = ∑ j : Fin m, c j • eV.symm (bW j) := by
    calc v = eV.symm w := (eV.symm_apply_apply v).symm
      _ = eV.symm (∑ j : Fin m, c j • bW j) := by rw [hw_exp]
      _ = ∑ j : Fin m, c j • eV.symm (bW j) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ eV.symm.map_smul (c j) (bW j)
  have hf_exp : f = ∑ j : Fin m, c j • a j := by
    have h := congrArg Subtype.val hv_exp
    simpa [v, a, Submodule.coe_sum, Submodule.coe_smul] using h
  have hnorm_sq : lpNorm f 2 μ ^ 2 = ∑ j : Fin m, ‖c j‖ ^ 2 := by
    have hw_norm : ‖w‖ = lpNorm f 2 μ := by
      have h1 : ‖w‖ = ‖(hV_l2 f hf).toLp f‖ := Submodule.norm_coe w
      rw [h1, Lp.norm_toLp, toReal_eLpNorm]
    rw [← hw_norm]
    exact (bW.sum_sq_norm_inner_right w).symm
  exact ⟨c, hf_exp, hnorm_sq⟩

private lemma exists_orthonormalBasis_posDef {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {V : Submodule ℂ (D → ℂ)} {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank ℂ V = m)
    (hV_l2 : ∀ f ∈ V, MemLp f 2 μ) (hV_inj : ∀ f ∈ V, f ≠ 0 → eLpNorm f 2 μ ≠ 0) :
    ∃ a : Fin m → D → ℂ,
      (∀ j, MemLp (a j) 2 μ) ∧
      gramMatrix μ a = 1 ∧
      (gramMatrix μ a).PosDef ∧
      ∀ f ∈ V, ∃ c : Fin m → ℂ, f = ∑ j, c j • a j ∧ lpNorm f 2 μ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  obtain ⟨a, ha_V, hGa, -, hexp⟩ := exists_orthonormalBasis_subspace hm hdim hV_l2 hV_inj
  exact ⟨a, fun j ↦ hV_l2 (a j) (ha_V j), hGa, hGa ▸ Matrix.PosDef.one, hexp⟩

private lemma lower_norm_bound_of_discreteGramMatrix {D : Type*} [MeasurableSpace D]
    {μ : Measure D} {m n : ℕ} [Nonempty (Fin m)] {a : Fin m → D → ℂ} {x : Fin n → D}
    {w : Fin n → ℝ} {C : ℝ}
    (hmin : 0 ≤ C → C ^ 2 ≤ minEigenvalue (discreteGramMatrix a x w))
    {f : D → ℂ} {c : Fin m → ℂ} (hf : f = ∑ j : Fin m, c j • a j)
    (hnorm : lpNorm f 2 μ ^ 2 = ∑ j : Fin m, ‖c j‖ ^ 2) :
    C * lpNorm f 2 μ ≤ √(∑ i : Fin n, w i * ‖f (x i)‖ ^ 2) := by
  rcases le_or_gt C 0 with hC0 | hC_pos
  · exact (mul_nonpos_of_nonpos_of_nonneg hC0 lpNorm_nonneg).trans (Real.sqrt_nonneg _)
  · have hquad : (star (star c) ⬝ᵥ (discreteGramMatrix a x w *ᵥ star c)).re =
        ∑ i : Fin n, w i * ‖f (x i)‖ ^ 2 := by
      rw [re_dotProduct_discreteGramMatrix_mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      rw [hf, Finset.sum_apply]
      simp [Pi.star_apply]
    have hsc : ∑ j : Fin m, ‖(star c : Fin m → ℂ) j‖ ^ 2 = lpNorm f 2 μ ^ 2 := by
      rw [hnorm]; exact Finset.sum_congr rfl fun j _ ↦ by simp
    have hsq : (C * lpNorm f 2 μ) ^ 2 ≤ ∑ i : Fin n, w i * ‖f (x i)‖ ^ 2 := by
      calc (C * lpNorm f 2 μ) ^ 2
          = C ^ 2 * ∑ j : Fin m, ‖(star c : Fin m → ℂ) j‖ ^ 2 := by rw [mul_pow, hsc]
        _ ≤ minEigenvalue (discreteGramMatrix a x w) *
              ∑ j : Fin m, ‖(star c : Fin m → ℂ) j‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hmin hC_pos.le)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ ≤ (star (star c) ⬝ᵥ (discreteGramMatrix a x w *ᵥ star c)).re :=
            minEigenvalue_mul_sum_norm_sq_le (isHermitian_discreteGramMatrix a x w) (star c)
        _ = ∑ i : Fin n, w i * ‖f (x i)‖ ^ 2 := hquad
    rw [← Real.sqrt_sq (mul_nonneg hC_pos.le lpNorm_nonneg)]
    exact Real.sqrt_le_sqrt hsq

end Helpers

/-! ### Finite-Domain BSS & BDM Propositions -/

section FiniteDomainBSS

/-- Finite-domain dual-set spectral sparsification (Boutsidis–Drineas–Magdon-Ismail): for two
$L_2(D, \mu)$-orthonormal families `a : ι → D → ℂ` and `b : κ → D → ℂ` over the uniform
distribution $\mu$ on a finite set $D$ and any $n > |\iota|$, there exist sample points
$x_1, \dots, x_n \in D$ and positive weights $w_1, \dots, w_n > 0$ simultaneously achieving the
lower eigenvalue bound $(1 - \sqrt{|\iota| / n})^2$ for `a` and the upper eigenvalue bound
$(1 + \sqrt{|\kappa| / n})^2$ for `b`. -/
theorem dualSetSparsification_bdm {D ι κ : Type*} [Finite D] [MeasurableSpace D]
    [DiscreteMeasurableSpace D] [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {a : ι → D → ℂ} {b : κ → D → ℂ} {n : ℕ}
    (ha : Orthonormal ℂ (fun j ↦
      (MemLp.of_discrete (p := 2) (μ := ProbabilityTheory.uniformOn (Set.univ : Set D))
        (f := a j)).toLp (a j)))
    (hb : Orthonormal ℂ (fun k ↦
      (MemLp.of_discrete (p := 2) (μ := ProbabilityTheory.uniformOn (Set.univ : Set D))
        (f := b k)).toLp (b k)))
    (hn : Fintype.card ι < n) :
    ∃ (x : Fin n → D) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧
      (1 - √((Fintype.card ι : ℝ) / n)) ^ 2 ≤ minEigenvalue (discreteGramMatrix a x w) ∧
      maxEigenvalue (discreteGramMatrix b x w) ≤ (1 + √((Fintype.card κ : ℝ) / n)) ^ 2 := by
  classical
  let μ : Measure D := ProbabilityTheory.uniformOn (Set.univ : Set D)
  have ha_mem : ∀ j : ι, MemLp (a j) 2 μ := fun _ ↦ MemLp.of_discrete
  have hb_mem : ∀ k : κ, MemLp (b k) 2 μ := fun _ ↦ MemLp.of_discrete
  have hGa : gramMatrix μ a = 1 := gramMatrix_eq_one_of_orthonormal ha_mem ha
  have hGb : gramMatrix μ b = 1 := gramMatrix_eq_one_of_orthonormal hb_mem hb
  have hIa : (gramMatrix μ a).PosDef := hGa ▸ Matrix.PosDef.one
  obtain ⟨hsum_b, hJb, htr_b, hlmax_b⟩ :=
    isTraceClassPosDef_and_opMaxEigenvalue_of_gramMatrix_eq_one hb_mem hGb
  obtain ⟨x, w, hw, -, hlow, hup⟩ :=
    spectralSparsification ha_mem hb_mem hIa hsum_b hJb hn.le
  rw [hGa, minEigenvalue_one, mul_one] at hlow
  rw [htr_b, hlmax_b, div_one, mul_one] at hup
  have hm_pos : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hM_pos : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos (α := κ)
  have hn_gt : (Fintype.card ι : ℝ) < n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsqrt_m_lt : √((Fintype.card ι : ℝ) / n) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg (by positivity) hn_pos.le) ((div_lt_one hn_pos).mpr hn_gt)
  have hsqrt_m_le : √(((Fintype.card ι : ℝ) - 1) / n) ≤ √((Fintype.card ι : ℝ) / n) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
  have hlow' : (1 - √((Fintype.card ι : ℝ) / n)) ^ 2 ≤
      (1 - √(((Fintype.card ι : ℝ) - 1) / n)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hsqrt_M_le : √(((Fintype.card κ : ℝ) - 1) / n) ≤ √((Fintype.card κ : ℝ) / n) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
  have hup' : (1 + √(((Fintype.card κ : ℝ) - 1) / n)) ^ 2 ≤
      (1 + √((Fintype.card κ : ℝ) / n)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine ⟨x, w, hw, hlow'.trans hlow, ?_⟩
  exact (maxEigenvalue_discreteGramMatrix_le_opMaxEigenvalue b x w).trans (hup.trans hup')

/-- Finite-domain Batson–Spielman–Srivastava spectral sparsification: for any $L_2(D, \mu)$
orthonormal family `a : ι → D → ℂ` over the uniform distribution $\mu$ on a finite set $D$ and any
$n > |\iota|$, there exist sample points $x_1, \dots, x_n \in D$ and positive weights
$w_1, \dots, w_n > 0$ whose empirical Gram matrix has all eigenvalues in
$[(1 - \sqrt{|\iota| / n})^2, (1 + \sqrt{|\iota| / n})^2]$. -/
theorem batsonSpielmanSrivastava {D ι : Type*} [Finite D] [MeasurableSpace D]
    [DiscreteMeasurableSpace D] [Fintype ι] [Nonempty ι]
    {a : ι → D → ℂ} {n : ℕ}
    (ha : Orthonormal ℂ (fun j ↦
      (MemLp.of_discrete (p := 2) (μ := ProbabilityTheory.uniformOn (Set.univ : Set D))
        (f := a j)).toLp (a j)))
    (hn : Fintype.card ι < n) :
    ∃ (x : Fin n → D) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧
      (1 - √((Fintype.card ι : ℝ) / n)) ^ 2 ≤ minEigenvalue (discreteGramMatrix a x w) ∧
      maxEigenvalue (discreteGramMatrix a x w) ≤ (1 + √((Fintype.card ι : ℝ) / n)) ^ 2 :=
  dualSetSparsification_bdm ha ha hn

/-- Two-sided $L_2$-norm discretization form of Batson–Spielman–Srivastava over the uniform
distribution $\mu$ on a nonempty finite set $D$: for any $m$-dimensional subspace
$V \subset (D \to \mathbb{C})$ and every $n > m$, there exist points $x_1, \dots, x_n \in D$ and
positive weights $w_1, \dots, w_n > 0$ satisfying
$(1 - \sqrt{m / n}) \|f\|_{L_2(\mu)} \le \sqrt{\sum_{i=1}^n w_i |f(x_i)|^2}
\le (1 + \sqrt{m / n}) \|f\|_{L_2(\mu)}$ for all $f \in V$. -/
theorem bss_norm_discretization {D : Type*} [Finite D] [Nonempty D] [MeasurableSpace D]
    [DiscreteMeasurableSpace D] {V : Submodule ℂ (D → ℂ)} {m n : ℕ}
    (hdim : Module.finrank ℂ V = m) (hm : m < n) :
    let μ := ProbabilityTheory.uniformOn (Set.univ : Set D)
    ∃ (x : Fin n → D) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧
      ∀ f ∈ V,
        (1 - √((m : ℝ) / n)) * lpNorm f 2 μ ≤ √(∑ i : Fin n, w i * ‖f (x i)‖ ^ 2) ∧
        √(∑ i : Fin n, w i * ‖f (x i)‖ ^ 2) ≤ (1 + √((m : ℝ) / n)) * lpNorm f 2 μ := by
  intro μ
  have := Fintype.ofFinite D
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hV_bot : V = ⊥ := Submodule.finrank_eq_zero.mp hdim
    refine ⟨fun _ ↦ Classical.arbitrary D, fun _ ↦ 1, fun _ ↦ one_pos, fun f hf ↦ ?_⟩
    rw [hV_bot, Submodule.mem_bot] at hf
    subst hf
    simp
  · have hm1 : 1 ≤ m := hm_pos
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm1
    have hV_l2 : ∀ f ∈ V, MemLp f 2 μ := fun _ _ ↦ MemLp.of_discrete
    have hV_inj : ∀ f ∈ V, f ≠ 0 → eLpNorm f 2 μ ≠ 0 := by
      intro f _ hf0 he0
      have hae : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff two_ne_zero).mp he0
      have hex : ∃ y : D, f y ≠ 0 := by
        by_contra! hall
        exact hf0 (funext hall)
      obtain ⟨y₀, hy₀⟩ := hex
      have hmeas_zero : μ {y : D | f y ≠ 0} = 0 := ae_iff.mp hae
      have hsing_pos : μ {y₀} ≠ 0 := by
        rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
        exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.natCast_ne_top _⟩
      exact hsing_pos (measure_mono_null (Set.singleton_subset_iff.mpr hy₀) hmeas_zero)
    obtain ⟨a, _, _, horth_fn, hexp⟩ :=
      exists_orthonormalBasis_subspace hm1 hdim hV_l2 hV_inj
    have hcard_lt : Fintype.card (Fin m) < n := by simpa using hm
    obtain ⟨x, w, hw, hlow, hup⟩ :=
      batsonSpielmanSrivastava (horth_fn fun _ ↦ MemLp.of_discrete) hcard_lt
    rw [Fintype.card_fin] at hlow hup
    refine ⟨x, w, hw, fun f hf ↦ ?_⟩
    obtain ⟨c, hfc, hnorm⟩ := hexp f hf
    refine ⟨lower_norm_bound_of_discreteGramMatrix (fun _ ↦ hlow) hfc hnorm, ?_⟩
    have hquad : (star (star c) ⬝ᵥ (discreteGramMatrix a x w *ᵥ star c)).re =
        ∑ i : Fin n, w i * ‖f (x i)‖ ^ 2 := by
      rw [re_dotProduct_discreteGramMatrix_mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      rw [hfc, Finset.sum_apply]
      simp [Pi.star_apply]
    have hsc : ∑ j : Fin m, ‖(star c : Fin m → ℂ) j‖ ^ 2 = lpNorm f 2 μ ^ 2 := by
      rw [hnorm]; exact Finset.sum_congr rfl fun j _ ↦ by simp
    have hsq : ∑ i : Fin n, w i * ‖f (x i)‖ ^ 2 ≤ ((1 + √((m : ℝ) / n)) * lpNorm f 2 μ) ^ 2 := by
      calc ∑ i : Fin n, w i * ‖f (x i)‖ ^ 2
          = (star (star c) ⬝ᵥ (discreteGramMatrix a x w *ᵥ star c)).re := hquad.symm
        _ ≤ maxEigenvalue (discreteGramMatrix a x w) *
              ∑ j : Fin m, ‖(star c : Fin m → ℂ) j‖ ^ 2 :=
            re_dotProduct_le_maxEigenvalue_mul_sum_norm_sq
              (isHermitian_discreteGramMatrix a x w) (star c)
        _ ≤ (1 + √((m : ℝ) / n)) ^ 2 * ∑ j : Fin m, ‖(star c : Fin m → ℂ) j‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hup (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = ((1 + √((m : ℝ) / n)) * lpNorm f 2 μ) ^ 2 := by rw [mul_pow, hsc]
    have hrhs_nn : 0 ≤ (1 + √((m : ℝ) / n)) * lpNorm f 2 μ :=
      mul_nonneg (by positivity) lpNorm_nonneg
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hrhs_nn)

end FiniteDomainBSS

/-! ### RKHS / $L_2$ Norm Discretization and Weight-Sum Control -/

section RKHSNormDiscretization

private lemma summable_singularHilbertBasis_l2 {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (H_ty : Type*) [NormedAddCommGroup H_ty] [InnerProductSpace ℂ H_ty] [CompleteSpace H_ty]
    [RKHS ℂ H_ty D ℂ] [IsTraceClassEmbeddedRKHS μ H_ty] {ι : Type*}
    (bH : HilbertBasis ι ℂ H_ty) :
    Summable fun k : ι ↦ ∫ x, ‖bH k x‖ ^ 2 ∂μ := by
  simpa only [norm_rkhsEmbeddingCLM_sq] using
    ((rkhsEmbeddingCLM μ H_ty).hilbertSchmidtEnergy_ne_top_iff_summable bH).mp
      (hilbertSchmidtEnergy_rkhsEmbeddingCLM_ne_top μ H_ty bH)

private lemma memℓp_inner_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (bH : HilbertBasis ι ℂ H) (g : H) :
    Memℓp (fun k : ι ↦ ⟪g, bH k⟫_ℂ) 2 ∧
      ∑' k : ι, ‖⟪g, bH k⟫_ℂ‖ ^ 2 = ‖g‖ ^ 2 := by
  have hrepr_eq : (⇑(bH.repr g) : ι → ℂ) = fun k ↦ ⟪bH k, g⟫_ℂ :=
    funext (bH.repr_apply_apply g)
  have hrepr : Memℓp (fun k : ι ↦ ⟪bH k, g⟫_ℂ) 2 := hrepr_eq ▸ lp.memℓp (bH.repr g)
  have hnorm_eq (k : ι) : ‖⟪g, bH k⟫_ℂ‖ = ‖⟪bH k, g⟫_ℂ‖ := norm_inner_symm g (bH k)
  have hmem : Memℓp (fun k : ι ↦ ⟪g, bH k⟫_ℂ) 2 := by
    rw [memℓp_gen_iff (by norm_num)] at hrepr ⊢
    exact hrepr.congr fun k ↦ by rw [hnorm_eq k]
  have htsum : ∑' k : ι, ‖⟪g, bH k⟫_ℂ‖ ^ 2 = ‖g‖ ^ 2 := by
    calc ∑' k : ι, ‖⟪g, bH k⟫_ℂ‖ ^ 2
        = ∑' k : ι, ‖⟪bH k, g⟫_ℂ‖ ^ 2 := tsum_congr fun k ↦ by rw [hnorm_eq k]
      _ = ∑' k : ι, ‖(bH.repr g : ι → ℂ) k‖ ^ 2 :=
          tsum_congr fun k ↦ by rw [bH.repr_apply_apply]
      _ = ‖bH.repr g‖ ^ 2 := (ell2_norm_sq_eq_tsum (bH.repr g)).symm
      _ = ‖g‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
  exact ⟨hmem, htsum⟩

/-- Simultaneous lower $L_2(D, \mu)$-norm discretization on an $m$-dimensional subspace
$V \subset L_2(D, \mu)$ and upper empirical norm bound on a trace-class embedded reproducing kernel
Hilbert space $H$ in terms of its maximal embedding eigenvalue $\lambda$ and effective dimension
$M = \mathrm{Tr}(K) / \lambda$. -/
theorem rkhs_norm_discretization {D H : Type*} [MeasurableSpace D] {μ : Measure D}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    {V : Submodule ℂ (D → ℂ)} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdim : Module.finrank ℂ V = m) (hV_l2 : ∀ f ∈ V, MemLp f 2 μ)
    (hV_inj : ∀ f ∈ V, f ≠ 0 → eLpNorm f 2 μ ≠ 0) :
    ∃ (x : Fin n → D) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧
      (∀ f ∈ V, (1 - √(((m : ℝ) - 1) / n)) * lpNorm f 2 μ ≤
        √(∑ i : Fin n, w i * ‖f (x i)‖ ^ 2)) ∧
      (∀ g : H, √(∑ i : Fin n, w i * ‖g (x i)‖ ^ 2) ≤
        (1 + √((rkhsEffectiveDim μ H - 1) / n)) * √(rkhsMaxEigenvalue μ H) * ‖g‖) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨a, ha_l2, hGa, hIa, hexp⟩ := exists_orthonormalBasis_posDef hm hdim hV_l2 hV_inj
  by_cases hH : Nontrivial H
  · obtain ⟨s, bH, hs_count, hne, horth, hpos, htsum, hsup, -, hmemℓp, hhasSum⟩ :=
      exists_singularHilbertBasis μ H
    have : Countable s := hs_count
    have : Nonempty s := hne hH
    let b : s → D → ℂ := fun k y ↦ bH k y
    have hb_l2 : ∀ k : s, MemLp (b k) 2 μ := fun k ↦ IsTraceClassEmbeddedRKHS.memLp_two (bH k)
    have hsum_b : Summable fun k : s ↦ ∫ y, ‖b k y‖ ^ 2 ∂μ :=
      summable_singularHilbertBasis_l2 μ H bH
    have horth_b : Pairwise fun j k : s ↦ ∫ y, b j y * star (b k y) ∂μ = 0 := by
      intro j k hjk
      calc ∫ y, b j y * star (b k y) ∂μ
          = ∫ y, ⟪bH k y, bH j y⟫_ℂ ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
              dsimp only [b]; rw [RCLike.inner_apply, RCLike.star_def, mul_comm])
        _ = ⟪rkhsEmbeddingCLM μ H (bH k), rkhsEmbeddingCLM μ H (bH j)⟫_ℂ :=
            (inner_rkhsEmbeddingCLM μ H (bH k) (bH j)).symm
        _ = 0 := horth hjk.symm
    obtain ⟨hJb, hlmax_b⟩ :=
      isTraceClassPosDef_and_opMaxEigenvalue_of_orthogonal hb_l2 hsum_b horth_b hpos
    have htr_b : realTrace (gramOperator μ b) = rkhsKernelTrace μ H :=
      (realTrace_gramOperator hb_l2 hsum_b).trans htsum
    have hlmax_eq : opMaxEigenvalue (gramOperator μ b) = rkhsMaxEigenvalue μ H :=
      hlmax_b.trans (@hsup hH)
    have hM_eq : realTrace (gramOperator μ b) / opMaxEigenvalue (gramOperator μ b) =
        rkhsEffectiveDim μ H := by
      rw [htr_b, hlmax_eq, @rkhsEffectiveDim_of_nontrivial D _ μ H _ _ _ _ _ hH]
    obtain ⟨x, w, hw, -, hlow, hup⟩ :=
      spectralSparsification ha_l2 hb_l2 hIa hsum_b hJb ((Fintype.card_fin m).symm ▸ hmn)
    rw [Fintype.card_fin, hGa, minEigenvalue_one, mul_one] at hlow
    rw [hM_eq, hlmax_eq] at hup
    refine ⟨x, w, hw, fun f hf ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨c, hfc, hnorm⟩ := hexp f hf
      exact lower_norm_bound_of_discreteGramMatrix (fun _ ↦ hlow) hfc hnorm
    · obtain ⟨hv_mem, hv_tsum⟩ := memℓp_inner_right bH g
      let v : Ell2 s := ⟨fun k : s ↦ ⟪g, bH k⟫_ℂ, hv_mem⟩
      have hv_norm : ‖v‖ ^ 2 = ‖g‖ ^ 2 := (ell2_norm_sq_eq_tsum v).trans hv_tsum
      have hinner_eval (i : Fin n) : ‖⟪evalEll2 b (x i), v⟫_ℂ‖ = ‖g (x i)‖ := by
        have h1 : HasSum (fun k : s ↦ conj (b k (x i)) * ⟪g, bH k⟫_ℂ)
            ⟪evalEll2 b (x i), v⟫_ℂ := by
          refine ((ell2Basis s).hasSum_inner_mul_inner (evalEll2 b (x i)) v).congr_fun fun k ↦ ?_
          have hk1 : ⟪ell2Basis s k, evalEll2 b (x i)⟫_ℂ = b k (x i) := by
            rw [inner_ell2Basis_left, evalEll2_apply_of_memℓp (hmemℓp (x i)) k]
          have hk2 : ⟪ell2Basis s k, v⟫_ℂ = ⟪g, bH k⟫_ℂ := inner_ell2Basis_left k v
          rw [← inner_conj_symm (evalEll2 b (x i)) (ell2Basis s k), hk1, hk2]
        have h2 : HasSum (fun k : s ↦ conj (b k (x i)) * ⟪g, bH k⟫_ℂ) (conj (g (x i))) := by
          have h2s := (hhasSum g (x i)).star
          rw [RCLike.star_def] at h2s
          refine h2s.congr_fun fun k ↦ ?_
          dsimp only [b]
          rw [map_mul, inner_conj_symm, mul_comm]
        rw [h1.unique h2, RCLike.norm_conj]
      have hsq : ∑ i : Fin n, w i * ‖g (x i)‖ ^ 2 ≤
          ((1 + √((rkhsEffectiveDim μ H - 1) / n)) * √(rkhsMaxEigenvalue μ H) * ‖g‖) ^ 2 := by
        calc ∑ i : Fin n, w i * ‖g (x i)‖ ^ 2
            = (⟪v, discreteGramOperator b x w v⟫_ℂ).re := by
                rw [re_inner_discreteGramOperator]
                exact Finset.sum_congr rfl fun i _ ↦ by rw [hinner_eval i]
          _ ≤ opMaxEigenvalue (discreteGramOperator b x w) * ‖v‖ ^ 2 :=
                re_inner_le_opMaxEigenvalue_mul_norm_sq v
          _ ≤ ((1 + √((rkhsEffectiveDim μ H - 1) / n)) ^ 2 * rkhsMaxEigenvalue μ H) * ‖g‖ ^ 2 := by
                rw [hv_norm]
                exact mul_le_mul_of_nonneg_right hup (sq_nonneg _)
          _ = ((1 + √((rkhsEffectiveDim μ H - 1) / n)) * √(rkhsMaxEigenvalue μ H) * ‖g‖) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (rkhsMaxEigenvalue_nonneg μ H)]
      have hrhs_nn :
          0 ≤ (1 + √((rkhsEffectiveDim μ H - 1) / n)) * √(rkhsMaxEigenvalue μ H) * ‖g‖ :=
        mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (norm_nonneg _)
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hrhs_nn)
  · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    classical
    obtain ⟨hsum_a, hJa, -, -⟩ :=
      isTraceClassPosDef_and_opMaxEigenvalue_of_gramMatrix_eq_one ha_l2 hGa
    obtain ⟨x, w, hw, -, hlow, -⟩ :=
      spectralSparsification ha_l2 ha_l2 hIa hsum_a hJa ((Fintype.card_fin m).symm ▸ hmn)
    rw [Fintype.card_fin, hGa, minEigenvalue_one, mul_one] at hlow
    refine ⟨x, w, hw, fun f hf ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨c, hfc, hnorm⟩ := hexp f hf
      exact lower_norm_bound_of_discreteGramMatrix (fun _ ↦ hlow) hfc hnorm
    · rw [Subsingleton.elim g 0]
      simp

/-- Weight-sum controlled RKHS / $L_2$-norm discretization on a probability space: if
$\int_D g \, d\mu = 0$ for all $g \in H$, then for every $n \ge m$ there exist points
$x_1, \dots, x_n \in D$ and positive weights $w_1, \dots, w_n > 0$ achieving the $(m - 1) / n$
lower $L_2$ bound on $V$, the upper RKHS bound with $M = \mathrm{Tr}(K) / \lambda$, and the total
weight bound $\sum_{i=1}^n w_i \le (1 + \sqrt{M / n})^2$. -/
theorem rkhs_norm_discretization_weight_control {D H : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]
    (hzero : ∀ g : H, ∫ x, (g x : ℂ) ∂μ = 0)
    {V : Submodule ℂ (D → ℂ)} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdim : Module.finrank ℂ V = m) (hV_l2 : ∀ f ∈ V, MemLp f 2 μ)
    (hV_inj : ∀ f ∈ V, f ≠ 0 → eLpNorm f 2 μ ≠ 0) :
    ∃ (x : Fin n → D) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧
      (∀ f ∈ V, (1 - √(((m : ℝ) - 1) / n)) * lpNorm f 2 μ ≤
        √(∑ i : Fin n, w i * ‖f (x i)‖ ^ 2)) ∧
      (∀ g : H, √(∑ i : Fin n, w i * ‖g (x i)‖ ^ 2) ≤
        (1 + √(rkhsEffectiveDim μ H / n)) * √(rkhsMaxEigenvalue μ H) * ‖g‖) ∧
      ∑ i : Fin n, w i ≤ (1 + √(rkhsEffectiveDim μ H / n)) ^ 2 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨a, ha_l2, hGa, hIa, hexp⟩ := exists_orthonormalBasis_posDef hm hdim hV_l2 hV_inj
  by_cases hH : Nontrivial H
  · have hlmax_pos : 0 < rkhsMaxEigenvalue μ H := @rkhsMaxEigenvalue_pos D _ μ H _ _ _ _ _ hH
    obtain ⟨s, bH, hs_count, hne, horth, hpos, htsum, -, -, hmemℓp, hhasSum⟩ :=
      exists_singularHilbertBasis μ H
    have : Countable s := hs_count
    have : Nonempty s := hne hH
    let b_tilde : Option s → D → ℂ := fun o y ↦
      match o with
      | none => ((√(rkhsMaxEigenvalue μ H) : ℝ) : ℂ)
      | some k => bH k y
    have hb_l2 : ∀ o : Option s, MemLp (b_tilde o) 2 μ := fun o ↦ by
      cases o with
      | none => exact memLp_const _
      | some k => exact IsTraceClassEmbeddedRKHS.memLp_two (bH k)
    have hsum_some : Summable fun k : s ↦ ∫ y, ‖b_tilde (some k) y‖ ^ 2 ∂μ :=
      summable_singularHilbertBasis_l2 μ H bH
    have hsum_tilde : Summable fun o : Option s ↦ ∫ y, ‖b_tilde o y‖ ^ 2 ∂μ :=
      summable_option hsum_some
    have hnone_sq : ∫ y, ‖b_tilde none y‖ ^ 2 ∂μ = rkhsMaxEigenvalue μ H := by
      have hnorm : ∀ y : D, ‖b_tilde none y‖ ^ 2 = rkhsMaxEigenvalue μ H := fun _ ↦ by
        dsimp [b_tilde]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hlmax_pos.le]
      simp [hnorm, Measure.real]
    have horth_tilde : Pairwise fun o₁ o₂ : Option s ↦
        ∫ y, b_tilde o₁ y * star (b_tilde o₂ y) ∂μ = 0 := by
      intro o₁ o₂ hne_o
      cases o₁ with
      | none =>
        cases o₂ with
        | none => exact (hne_o rfl).elim
        | some k =>
          have hconst : ∀ y : D, b_tilde none y * star (b_tilde (some k) y) =
              ((√(rkhsMaxEigenvalue μ H) : ℝ) : ℂ) * star (bH k y) := fun _ ↦ rfl
          simp_rw [hconst, integral_const_mul, RCLike.star_def, integral_conj, hzero (bH k),
            map_zero, mul_zero]
      | some j =>
        cases o₂ with
        | none =>
          have hconst : ∀ y : D, b_tilde (some j) y * star (b_tilde none y) =
              bH j y * ((√(rkhsMaxEigenvalue μ H) : ℝ) : ℂ) := fun _ ↦ by
            simp [b_tilde]
          simp_rw [hconst, integral_mul_const, hzero (bH j), zero_mul]
        | some k =>
          have hjk : j ≠ k := fun h ↦ hne_o (congrArg Option.some h)
          calc ∫ y, b_tilde (some j) y * star (b_tilde (some k) y) ∂μ
              = ∫ y, ⟪bH k y, bH j y⟫_ℂ ∂μ :=
                integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
                  dsimp only [b_tilde]; rw [RCLike.inner_apply, RCLike.star_def, mul_comm])
            _ = ⟪rkhsEmbeddingCLM μ H (bH k), rkhsEmbeddingCLM μ H (bH j)⟫_ℂ :=
                (inner_rkhsEmbeddingCLM μ H (bH k) (bH j)).symm
            _ = 0 := horth hjk.symm
    have hpos_tilde : ∀ o : Option s, 0 < ∫ y, ‖b_tilde o y‖ ^ 2 ∂μ := fun o ↦ by
      cases o with
      | none => rw [hnone_sq]; exact hlmax_pos
      | some k => exact hpos k
    obtain ⟨hJ_tilde, hlmax_tilde⟩ :=
      isTraceClassPosDef_and_opMaxEigenvalue_of_orthogonal hb_l2 hsum_tilde horth_tilde hpos_tilde
    have htr_tilde : realTrace (gramOperator μ b_tilde) =
        rkhsMaxEigenvalue μ H + rkhsKernelTrace μ H := by
      rw [realTrace_gramOperator hb_l2 hsum_tilde, tsum_option_eq hsum_some, hnone_sq, htsum]
    have hlmax_tilde_eq : opMaxEigenvalue (gramOperator μ b_tilde) = rkhsMaxEigenvalue μ H := by
      rw [hlmax_tilde]
      have hbdd : BddAbove (Set.range fun o : Option s ↦ ∫ y, ‖b_tilde o y‖ ^ 2 ∂μ) := by
        refine ⟨rkhsMaxEigenvalue μ H, ?_⟩
        rintro _ ⟨o, rfl⟩
        cases o with
        | none => exact hnone_sq.le
        | some k =>
          simpa [b_tilde, bH.orthonormal.1 k] using
            integral_norm_sq_le_rkhsMaxEigenvalue_mul μ H (bH k)
      refine le_antisymm (ciSup_le fun o ↦ ?_) ?_
      · cases o with
        | none => exact hnone_sq.le
        | some k =>
          simpa [b_tilde, bH.orthonormal.1 k] using
            integral_norm_sq_le_rkhsMaxEigenvalue_mul μ H (bH k)
      · exact hnone_sq ▸ le_ciSup hbdd none
    have hM_tilde_sub : realTrace (gramOperator μ b_tilde) /
        opMaxEigenvalue (gramOperator μ b_tilde) - 1 = rkhsEffectiveDim μ H := by
      rw [htr_tilde, hlmax_tilde_eq, @rkhsEffectiveDim_of_nontrivial D _ μ H _ _ _ _ _ hH]
      field_simp [hlmax_pos.ne']
      ring
    obtain ⟨x, w, hw, -, hlow, hup⟩ :=
      spectralSparsification ha_l2 hb_l2 hIa hsum_tilde hJ_tilde ((Fintype.card_fin m).symm ▸ hmn)
    rw [Fintype.card_fin, hGa, minEigenvalue_one, mul_one] at hlow
    rw [hM_tilde_sub, hlmax_tilde_eq] at hup
    have hmemℓp_tilde (y : D) : Memℓp (fun o : Option s ↦ b_tilde o y) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      refine summable_option ?_
      have hy := (memℓp_gen_iff (by norm_num)).mp (hmemℓp y)
      exact hy
    refine ⟨x, w, hw, fun f hf ↦ ?_, fun g ↦ ?_, ?_⟩
    · obtain ⟨c, hfc, hnorm⟩ := hexp f hf
      exact lower_norm_bound_of_discreteGramMatrix (fun _ ↦ hlow) hfc hnorm
    · obtain ⟨hv_mem, hv_tsum⟩ := memℓp_inner_right bH g
      let vg_fn : Option s → ℂ := fun o ↦ Option.elim o 0 (fun k ↦ ⟪g, bH k⟫_ℂ)
      have hvg_mem : Memℓp vg_fn 2 := by
        rw [memℓp_gen_iff (by norm_num)]
        refine summable_option ?_
        simpa only [vg_fn, Option.elim_some] using (memℓp_gen_iff (by norm_num)).mp hv_mem
      let vg : Ell2 (Option s) := ⟨vg_fn, hvg_mem⟩
      have hvg_norm : ‖vg‖ ^ 2 = ‖g‖ ^ 2 := by
        have hsome : Summable fun k : s ↦ ‖vg_fn (some k)‖ ^ 2 := by
          simpa only [vg_fn, Option.elim_some, ENNReal.toReal_ofNat, Real.rpow_two] using
            (memℓp_gen_iff (by norm_num)).mp hv_mem
        have hts : ∑' o : Option s, ‖vg_fn o‖ ^ 2 = ‖g‖ ^ 2 := by
          rw [tsum_option_eq hsome]
          simpa only [vg_fn, Option.elim_none, Option.elim_some, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] using hv_tsum
        exact (ell2_norm_sq_eq_tsum vg).trans hts
      have hinner_vg (i : Fin n) : ‖⟪evalEll2 b_tilde (x i), vg⟫_ℂ‖ = ‖g (x i)‖ := by
        have h1 : HasSum (fun o : Option s ↦ conj (b_tilde o (x i)) * vg_fn o)
            ⟪evalEll2 b_tilde (x i), vg⟫_ℂ := by
          refine ((ell2Basis (Option s)).hasSum_inner_mul_inner
            (evalEll2 b_tilde (x i)) vg).congr_fun fun o ↦ ?_
          have ho1 : ⟪ell2Basis (Option s) o, evalEll2 b_tilde (x i)⟫_ℂ = b_tilde o (x i) := by
            rw [inner_ell2Basis_left, evalEll2_apply_of_memℓp (hmemℓp_tilde (x i)) o]
          have ho2 : ⟪ell2Basis (Option s) o, vg⟫_ℂ = vg_fn o := inner_ell2Basis_left o vg
          rw [← inner_conj_symm (evalEll2 b_tilde (x i)) (ell2Basis (Option s) o), ho1, ho2]
        have h2_some : HasSum (fun k : s ↦ conj (b_tilde (some k) (x i)) * vg_fn (some k))
            (conj (g (x i))) := by
          have h2s := (hhasSum g (x i)).star
          rw [RCLike.star_def] at h2s
          refine h2s.congr_fun fun k ↦ ?_
          dsimp only [b_tilde, vg_fn, Option.elim_some]
          rw [map_mul, inner_conj_symm, mul_comm]
        have h2 : HasSum (fun o : Option s ↦ conj (b_tilde o (x i)) * vg_fn o)
            (conj (g (x i))) := by
          have hopt := hasSum_option
            (f := fun o : Option s ↦ conj (b_tilde o (x i)) * vg_fn o) h2_some
          simpa only [vg_fn, Option.elim_none, mul_zero, zero_add] using hopt
        rw [h1.unique h2, RCLike.norm_conj]
      have hsq : ∑ i : Fin n, w i * ‖g (x i)‖ ^ 2 ≤
          ((1 + √(rkhsEffectiveDim μ H / n)) * √(rkhsMaxEigenvalue μ H) * ‖g‖) ^ 2 := by
        calc ∑ i : Fin n, w i * ‖g (x i)‖ ^ 2
            = (⟪vg, discreteGramOperator b_tilde x w vg⟫_ℂ).re := by
                rw [re_inner_discreteGramOperator]
                exact Finset.sum_congr rfl fun i _ ↦ by rw [hinner_vg i]
          _ ≤ opMaxEigenvalue (discreteGramOperator b_tilde x w) * ‖vg‖ ^ 2 :=
                re_inner_le_opMaxEigenvalue_mul_norm_sq vg
          _ ≤ ((1 + √(rkhsEffectiveDim μ H / n)) ^ 2 * rkhsMaxEigenvalue μ H) * ‖g‖ ^ 2 := by
                rw [hvg_norm]
                exact mul_le_mul_of_nonneg_right hup (sq_nonneg _)
          _ = ((1 + √(rkhsEffectiveDim μ H / n)) * √(rkhsMaxEigenvalue μ H) * ‖g‖) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt hlmax_pos.le]
      have hrhs_nn : 0 ≤ (1 + √(rkhsEffectiveDim μ H / n)) * √(rkhsMaxEigenvalue μ H) * ‖g‖ :=
        mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (norm_nonneg _)
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hrhs_nn)
    · let e0 : Ell2 (Option s) := ell2Basis (Option s) none
      have he0_norm : ‖e0‖ ^ 2 = 1 := by
        rw [(ell2Basis (Option s)).orthonormal.1 none, one_pow]
      have hinner_e0 (i : Fin n) : ‖⟪evalEll2 b_tilde (x i), e0⟫_ℂ‖ ^ 2 =
          rkhsMaxEigenvalue μ H := by
        have heval : ⟪e0, evalEll2 b_tilde (x i)⟫_ℂ =
            ((√(rkhsMaxEigenvalue μ H) : ℝ) : ℂ) := by
          dsimp only [e0]
          rw [inner_ell2Basis_left, evalEll2_apply_of_memℓp (hmemℓp_tilde (x i)) none]
        rw [norm_inner_symm, heval, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hlmax_pos.le]
      have hquad_e0 : (∑ i : Fin n, w i) * rkhsMaxEigenvalue μ H ≤
          (1 + √(rkhsEffectiveDim μ H / n)) ^ 2 * rkhsMaxEigenvalue μ H := by
        calc (∑ i : Fin n, w i) * rkhsMaxEigenvalue μ H
            = (⟪e0, discreteGramOperator b_tilde x w e0⟫_ℂ).re := by
                rw [re_inner_discreteGramOperator, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ ↦ by rw [hinner_e0 i]
          _ ≤ opMaxEigenvalue (discreteGramOperator b_tilde x w) * ‖e0‖ ^ 2 :=
                re_inner_le_opMaxEigenvalue_mul_norm_sq e0
          _ ≤ (1 + √(rkhsEffectiveDim μ H / n)) ^ 2 * rkhsMaxEigenvalue μ H := by
                rw [he0_norm, mul_one]; exact hup
      exact le_of_mul_le_mul_right hquad_e0 hlmax_pos
  · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    obtain ⟨x, hlow⟩ :=
      spectralSparsification_equal_weights ha_l2 hIa ((Fintype.card_fin m).symm ▸ hmn)
    rw [Fintype.card_fin, hGa, minEigenvalue_one, mul_one] at hlow
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hm.trans hmn)
    refine ⟨x, fun _ ↦ (1 : ℝ) / n, fun _ ↦ one_div_pos.mpr hn_pos, fun f hf ↦ ?_,
      fun g ↦ ?_, ?_⟩
    · obtain ⟨c, hfc, hnorm⟩ := hexp f hf
      exact lower_norm_bound_of_discreteGramMatrix (fun _ ↦ hlow) hfc hnorm
    · rw [Subsingleton.elim g 0]
      simp
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hn_pos.ne', rkhsEffectiveDim_of_subsingleton]
      simp

end RKHSNormDiscretization

/-! ### Equal-Weight One-Sided $L_p$ Discretization -/

section EqualWeightLpDiscretization

/-- Sharp $n$-point equal-weight one-sided lower $L_2(D, \mu)$-norm discretization on a probability
space $(D, \mu)$: for any $m$-dimensional subspace $V \subset L_2(D, \mu)$ with $1 \le m \le n$,
there exist $x_1, \dots, x_n \in D$ such that
$(1 - \sqrt{(m - 1) / n}) \|f\|_{L_2(\mu)} \le \sqrt{\frac{1}{n} \sum_{i=1}^n |f(x_i)|^2}$ for all
$f \in V$. -/
theorem equal_weight_discretization_l2_sharp {D : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ]
    {V : Submodule ℂ (D → ℂ)} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdim : Module.finrank ℂ V = m) (hV_l2 : ∀ f ∈ V, MemLp f 2 μ)
    (hV_inj : ∀ f ∈ V, f ≠ 0 → eLpNorm f 2 μ ≠ 0) :
    ∃ x : Fin n → D, ∀ f ∈ V,
      (1 - √(((m : ℝ) - 1) / n)) * lpNorm f 2 μ ≤
        √(((1 : ℝ) / n) * ∑ i : Fin n, ‖f (x i)‖ ^ 2) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨a, ha_l2, hGa, hIa, hexp⟩ := exists_orthonormalBasis_posDef hm hdim hV_l2 hV_inj
  obtain ⟨x, hlow⟩ :=
    spectralSparsification_equal_weights ha_l2 hIa ((Fintype.card_fin m).symm ▸ hmn)
  rw [Fintype.card_fin, hGa, minEigenvalue_one, mul_one] at hlow
  refine ⟨x, fun f hf ↦ ?_⟩
  obtain ⟨c, hfc, hnorm⟩ := hexp f hf
  rw [Finset.mul_sum]
  exact lower_norm_bound_of_discreteGramMatrix (fun _ ↦ hlow) hfc hnorm

/-- Equal-weight $n$-point one-sided lower $L_2(D, \mu)$-norm discretization on a probability space
$(D, \mu)$ with factor $\max(1 - \sqrt{m / n},\, \frac{1}{2 m})$. -/
theorem equal_weight_discretization_l2 {D : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ]
    {V : Submodule ℂ (D → ℂ)} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdim : Module.finrank ℂ V = m) (hV_l2 : ∀ f ∈ V, MemLp f 2 μ)
    (hV_inj : ∀ f ∈ V, f ≠ 0 → eLpNorm f 2 μ ≠ 0) :
    ∃ x : Fin n → D, ∀ f ∈ V,
      max (1 - √((m : ℝ) / n)) (1 / (2 * (m : ℝ))) * lpNorm f 2 μ ≤
        √(((1 : ℝ) / n) * ∑ i : Fin n, ‖f (x i)‖ ^ 2) := by
  obtain ⟨x, hx⟩ := equal_weight_discretization_l2_sharp hm hmn hdim hV_l2 hV_inj
  refine ⟨x, fun f hf ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right (one_sub_sqrt_pred_div_gt_max hm hmn).le lpNorm_nonneg).trans
    (hx f hf)

/-- Equal-weight $n$-point one-sided uniform-norm discretization on an arbitrary set $D$: for any
$m$-dimensional subspace $V \subset B(D)$ with $1 \le m \le n$, there exist points
$x_1, \dots, x_n \in D$ such that
$\max(1 - \sqrt{m / n},\, \frac{1}{2 m}) \|f\|_\infty
\le \sqrt{m} \sqrt{\frac{1}{n} \sum_{i=1}^n |f(x_i)|^2}$ for all $f \in V$. -/
theorem equal_weight_discretization_supNorm {D : Type*}
    {V : Submodule ℂ (D → ℂ)} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdim : Module.finrank ℂ V = m) (hV_bdd : ∀ f ∈ V, Memℓp f ∞) :
    ∃ x : Fin n → D, ∀ f ∈ V,
      max (1 - √((m : ℝ) / n)) (1 / (2 * (m : ℝ))) * supNorm f ≤
        √(m : ℝ) * √(((1 : ℝ) / n) * ∑ i : Fin n, ‖f (x i)‖ ^ 2) := by
  have hfd : FiniteDimensional ℂ V :=
    FiniteDimensional.of_finrank_pos (K := ℂ) (V := V) (by lia)
  have hntV : Nontrivial V :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (M := V) (by lia)
  have : Nonempty D := by
    by_contra hemp
    have : IsEmpty D := not_nonempty_iff.mp hemp
    exact not_subsingleton V inferInstance
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  set c_max : ℝ := max (1 - √((m : ℝ) / n)) (1 / (2 * (m : ℝ)))
  set c_sharp : ℝ := 1 - √(((m : ℝ) - 1) / n)
  have hc_max_pos : 0 < c_max := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hlt : c_max < c_sharp := one_sub_sqrt_pred_div_gt_max hm hmn
  have hc_sharp_pos : 0 < c_sharp := hc_max_pos.trans hlt
  have hratio_gt : 1 < c_sharp / c_max := (one_lt_div hc_max_pos).mpr hlt
  have hsq_gt : 1 < (c_sharp / c_max) ^ 2 := by nlinarith
  set ε : ℝ := (m : ℝ) * ((c_sharp / c_max) ^ 2 - 1)
  have hε_pos : 0 < ε := mul_pos hm_pos (sub_pos.mpr hsq_gt)
  obtain ⟨μ_ε, -, hprob, hkw⟩ := kieferWolfowitz_prob hV_bdd hdim hε_pos
  let _ : MeasurableSpace D := ⊤
  have : DiscreteMeasurableSpace D := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure μ_ε := hprob
  have hV_l2 : ∀ f ∈ V, MemLp f 2 μ_ε := fun f hf ↦
    memLp_of_discrete_memℓp_infty μ_ε 2 (hV_bdd f hf)
  have hV_inj : ∀ f ∈ V, f ≠ 0 → eLpNorm f 2 μ_ε ≠ 0 := by
    intro f hf hf0 he0
    have hlp0 : lpNorm f 2 μ_ε = 0 := by
      rw [← toReal_eLpNorm, he0, ENNReal.toReal_zero]
    have hsup0 : supNorm f ≤ 0 := by
      simpa [hlp0] using hkw f hf
    refine hf0 (funext fun y ↦ norm_eq_zero.mp ?_)
    exact le_antisymm ((norm_apply_le_supNorm (hV_bdd f hf) y).trans hsup0) (norm_nonneg _)
  obtain ⟨x, hx⟩ := equal_weight_discretization_l2_sharp hm hmn hdim hV_l2 hV_inj
  have hfactor : c_max * √((m : ℝ) + ε) = √(m : ℝ) * c_sharp := by
    have hmε : (m : ℝ) + ε = (√(m : ℝ) * (c_sharp / c_max)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le]
      dsimp [ε]
      ring
    have hr_nn : 0 ≤ √(m : ℝ) * (c_sharp / c_max) :=
      mul_nonneg (Real.sqrt_nonneg _) (div_pos hc_sharp_pos hc_max_pos).le
    rw [hmε, Real.sqrt_sq hr_nn]
    field_simp [hc_max_pos.ne']
  refine ⟨x, fun f hf ↦ ?_⟩
  calc c_max * supNorm f
      ≤ c_max * (√((m : ℝ) + ε) * lpNorm f 2 μ_ε) :=
        mul_le_mul_of_nonneg_left (hkw f hf) hc_max_pos.le
    _ = √(m : ℝ) * (c_sharp * lpNorm f 2 μ_ε) := by
        rw [← mul_assoc, hfactor, mul_assoc]
    _ ≤ √(m : ℝ) * √(((1 : ℝ) / n) * ∑ i : Fin n, ‖f (x i)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hx f hf) (Real.sqrt_nonneg _)

/-- Uniform $2 m$-point sampling bound on $B(D)$: for any $m$-dimensional subspace $V \subset B(D)$
with $m \ge 1$, there exist points $x_1, \dots, x_{2 m} \in D$ such that
$\|f\|_\infty \le (2 + \sqrt{2}) \sqrt{m} \max_{1 \le i \le 2 m} |f(x_i)|$ for all $f \in V$. -/
theorem equal_weight_supNorm_le_max {D : Type*}
    {V : Submodule ℂ (D → ℂ)} {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank ℂ V = m) (hV_bdd : ∀ f ∈ V, Memℓp f ∞) :
    ∃ x : Fin (2 * m) → D, ∀ f ∈ V,
      supNorm f ≤ (2 + √2) * √(m : ℝ) * ⨆ i : Fin (2 * m), ‖f (x i)‖ := by
  obtain ⟨x, hx⟩ := equal_weight_discretization_supNorm hm (by lia : m ≤ 2 * m) hdim hV_bdd
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m_pos_nat : 0 < 2 * m := by lia
  have h2m_pos : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast h2m_pos_nat
  have : Nonempty (Fin (2 * m)) := Fin.pos_iff_nonempty.mp h2m_pos_nat
  have hsqrt_half : √((1 : ℝ) / 2) = √2 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hinv_const : (2 + √2) * (1 - √((1 : ℝ) / 2)) = 1 := by
    rw [hsqrt_half]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hratio : (m : ℝ) / ((2 * m : ℕ) : ℝ) = (1 : ℝ) / 2 := by
    push_cast
    field_simp [hm_pos.ne']
  refine ⟨x, fun f hf ↦ ?_⟩
  set M_x : ℝ := ⨆ i : Fin (2 * m), ‖f (x i)‖
  have hbdd : BddAbove (Set.range fun i : Fin (2 * m) ↦ ‖f (x i)‖) :=
    (Set.finite_range _).bddAbove
  have hMx_nn : 0 ≤ M_x :=
    (norm_nonneg (f (x (Classical.arbitrary (Fin (2 * m)))))).trans (le_ciSup hbdd _)
  have hsum_le : ((1 : ℝ) / (2 * m : ℕ)) * ∑ i : Fin (2 * m), ‖f (x i)‖ ^ 2 ≤ M_x ^ 2 := by
    have hs : ∑ i : Fin (2 * m), ‖f (x i)‖ ^ 2 ≤ ((2 * m : ℕ) : ℝ) * M_x ^ 2 := by
      calc ∑ i : Fin (2 * m), ‖f (x i)‖ ^ 2
          ≤ ∑ _i : Fin (2 * m), M_x ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (le_ciSup hbdd i) 2
        _ = ((2 * m : ℕ) : ℝ) * M_x ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ((1 : ℝ) / (2 * m : ℕ)) * ∑ i : Fin (2 * m), ‖f (x i)‖ ^ 2
        ≤ ((1 : ℝ) / (2 * m : ℕ)) * (((2 * m : ℕ) : ℝ) * M_x ^ 2) :=
          mul_le_mul_of_nonneg_left hs (one_div_pos.mpr h2m_pos).le
      _ = M_x ^ 2 := by field_simp [h2m_pos.ne']
  have hsqrt_le : √(((1 : ℝ) / (2 * m : ℕ)) * ∑ i : Fin (2 * m), ‖f (x i)‖ ^ 2) ≤ M_x :=
    (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq hMx_nn)
  have : Nonempty D := ⟨x ⟨0, h2m_pos_nat⟩⟩
  have hlow_f : (1 - √((1 : ℝ) / 2)) * supNorm f ≤ √(m : ℝ) * M_x := by
    calc (1 - √((1 : ℝ) / 2)) * supNorm f
        = (1 - √((m : ℝ) / (2 * m : ℕ))) * supNorm f := by rw [hratio]
      _ ≤ max (1 - √((m : ℝ) / (2 * m : ℕ))) (1 / (2 * (m : ℝ))) * supNorm f :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (supNorm_nonneg (hV_bdd f hf))
      _ ≤ √(m : ℝ) * √(((1 : ℝ) / (2 * m : ℕ)) * ∑ i : Fin (2 * m), ‖f (x i)‖ ^ 2) := hx f hf
      _ ≤ √(m : ℝ) * M_x := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
  calc supNorm f
      = ((2 + √2) * (1 - √((1 : ℝ) / 2))) * supNorm f := by rw [hinv_const, one_mul]
    _ = (2 + √2) * ((1 - √((1 : ℝ) / 2)) * supNorm f) := by ring
    _ ≤ (2 + √2) * (√(m : ℝ) * M_x) := mul_le_mul_of_nonneg_left hlow_f (by positivity)
    _ = (2 + √2) * √(m : ℝ) * M_x := by ring

/-- Equal-weight $2 n$-point one-sided $L_p$ norm discretization across all $2 \le p \le \infty$ on
a probability space $(D, \mu)$: for any $m$-dimensional subspace $V \subset L_2(D, \mu) \cap B(D)$
with $1 \le m \le n$, there exist points $x_1, \dots, x_{2 n} \in D$ simultaneously satisfying
$\max(1 - \sqrt{m / n},\, \frac{1}{2 m}) \|f\|_p
\le m^{1/2 - 1/p} \sqrt{\frac{1}{n} \sum_{i=1}^{2 n} |f(x_i)|^2}$ for all $f \in V$ and all
$2 \le p \le \infty$. -/
theorem equal_weight_discretization_lp {D : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ]
    {V : Submodule ℂ (D → ℂ)} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdim : Module.finrank ℂ V = m) (hV_l2 : ∀ f ∈ V, MemLp f 2 μ)
    (hV_inj : ∀ f ∈ V, f ≠ 0 → eLpNorm f 2 μ ≠ 0) (hV_bdd : ∀ f ∈ V, Memℓp f ∞) :
    ∃ x : Fin (2 * n) → D, ∀ f ∈ V, ∀ p : ℝ≥0∞, 2 ≤ p →
      max (1 - √((m : ℝ) / n)) (1 / (2 * (m : ℝ))) * mixedLpNorm μ p f ≤
        (m : ℝ) ^ ((1 : ℝ) / 2 - (p⁻¹).toReal) *
          √(((1 : ℝ) / n) * ∑ i : Fin (2 * n), ‖f (x i)‖ ^ 2) := by
  have : Nonempty D := nonempty_of_isProbabilityMeasure μ
  obtain ⟨x₂, hx₂⟩ := equal_weight_discretization_l2 hm hmn hdim hV_l2 hV_inj
  obtain ⟨x_inf, hx_inf⟩ := equal_weight_discretization_supNorm hm hmn hdim hV_bdd
  let x : Fin (2 * n) → D := fun i ↦ Fin.append x₂ x_inf ((finCongr (Nat.two_mul n)) i)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hm.trans hmn)
  set c_max : ℝ := max (1 - √((m : ℝ) / n)) (1 / (2 * (m : ℝ)))
  have hc_max_pos : 0 < c_max := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hsum_split (f : D → ℂ) :
      ∑ i : Fin (2 * n), ‖f (x i)‖ ^ 2 =
        (∑ i : Fin n, ‖f (x₂ i)‖ ^ 2) + ∑ i : Fin n, ‖f (x_inf i)‖ ^ 2 := by
    calc ∑ i : Fin (2 * n), ‖f (x i)‖ ^ 2
        = ∑ j : Fin (n + n), ‖f (Fin.append x₂ x_inf j)‖ ^ 2 :=
          Equiv.sum_comp (finCongr (Nat.two_mul n))
            (fun j ↦ ‖f (Fin.append x₂ x_inf j)‖ ^ 2)
      _ = (∑ i : Fin n, ‖f (x₂ i)‖ ^ 2) + ∑ i : Fin n, ‖f (x_inf i)‖ ^ 2 := by
          rw [Fin.sum_univ_add]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
          · rw [Fin.append_left]
          · rw [Fin.append_right]
  refine ⟨x, fun f hf p hp ↦ ?_⟩
  set S : ℝ := √(((1 : ℝ) / n) * ∑ i : Fin (2 * n), ‖f (x i)‖ ^ 2)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have h2_bound : c_max * lpNorm f 2 μ ≤ S := by
    refine (hx₂ f hf).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_
      (one_div_pos.mpr hn_pos).le))
    rw [hsum_split f]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hinf_bound : c_max * supNorm f ≤ √(m : ℝ) * S := by
    refine (hx_inf f hf).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hn_pos).le))
      (Real.sqrt_nonneg _))
    rw [hsum_split f]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [mixedLpNorm_top, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ← Real.sqrt_eq_rpow]
    exact hinf_bound
  · rcases eq_or_lt_of_le hp with rfl | hp_gt
    · have hexp0 : (1 : ℝ) / 2 - ((2 : ℝ≥0∞)⁻¹).toReal = 0 := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        norm_num
      rw [mixedLpNorm_two, hexp0, Real.rpow_zero, one_mul]
      exact h2_bound
    · rw [mixedLpNorm_of_ne_top μ hp_top f]
      have hp_real : 2 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp_top).mpr hp_gt
      have hp_pos : 0 < p.toReal := by linarith
      set θ : ℝ := 2 / p.toReal
      have hθ_pos : 0 < θ := div_pos zero_lt_two hp_pos
      have hθ_lt1 : θ < 1 := (div_lt_one hp_pos).mpr hp_real
      have h1θ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_lt1.le
      have hinterp := lpNorm_le_interpolation μ hp_gt hp_top
        (hV_l2 f hf).aestronglyMeasurable (hV_bdd f hf)
      have hc_split : c_max = c_max ^ θ * c_max ^ (1 - θ) := by
        rw [← Real.rpow_add hc_max_pos, add_sub_cancel, Real.rpow_one]
      have hS_split : S ^ θ * S ^ (1 - θ) = S := by
        rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
        · rw [← hS0, Real.zero_rpow hθ_pos.ne', zero_mul]
        · rw [← Real.rpow_add hS_pos, add_sub_cancel, Real.rpow_one]
      have hm_exp : (√(m : ℝ)) ^ (1 - θ) = (m : ℝ) ^ ((1 : ℝ) / 2 - (p⁻¹).toReal) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]
        congr 1
        rw [ENNReal.toReal_inv]
        dsimp [θ]
        ring
      calc c_max * lpNorm f p μ
          ≤ c_max * ((lpNorm f 2 μ) ^ θ * (supNorm f) ^ (1 - θ)) :=
            mul_le_mul_of_nonneg_left hinterp hc_max_pos.le
        _ = (c_max ^ θ * (lpNorm f 2 μ) ^ θ) * (c_max ^ (1 - θ) * (supNorm f) ^ (1 - θ)) := by
            conv_lhs => rw [hc_split]
            ring
        _ = (c_max * lpNorm f 2 μ) ^ θ * (c_max * supNorm f) ^ (1 - θ) := by
            rw [← Real.mul_rpow hc_max_pos.le lpNorm_nonneg,
              ← Real.mul_rpow hc_max_pos.le (supNorm_nonneg (hV_bdd f hf))]
        _ ≤ S ^ θ * (√(m : ℝ) * S) ^ (1 - θ) :=
            mul_le_mul
              (Real.rpow_le_rpow (mul_nonneg hc_max_pos.le lpNorm_nonneg) h2_bound hθ_pos.le)
              (Real.rpow_le_rpow (mul_nonneg hc_max_pos.le (supNorm_nonneg (hV_bdd f hf)))
                hinf_bound h1θ_nn)
              (Real.rpow_nonneg (mul_nonneg hc_max_pos.le (supNorm_nonneg (hV_bdd f hf))) _)
              (Real.rpow_nonneg hS_nn _)
        _ = (√(m : ℝ)) ^ (1 - θ) * (S ^ θ * S ^ (1 - θ)) := by
            rw [Real.mul_rpow (Real.sqrt_nonneg _) hS_nn]; ring
        _ = (m : ℝ) ^ ((1 : ℝ) / 2 - (p⁻¹).toReal) * S := by rw [hm_exp, hS_split]

/-- Measure-theoretic `lpNorm` corollary of `equal_weight_discretization_lp` across all
$2 \le p \le \infty$. -/
theorem equal_weight_discretization_lpNorm {D : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ]
    {V : Submodule ℂ (D → ℂ)} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hdim : Module.finrank ℂ V = m) (hV_l2 : ∀ f ∈ V, MemLp f 2 μ)
    (hV_inj : ∀ f ∈ V, f ≠ 0 → eLpNorm f 2 μ ≠ 0) (hV_bdd : ∀ f ∈ V, Memℓp f ∞) :
    ∃ x : Fin (2 * n) → D, ∀ f ∈ V, ∀ p : ℝ≥0∞, 2 ≤ p →
      max (1 - √((m : ℝ) / n)) (1 / (2 * (m : ℝ))) * lpNorm f p μ ≤
        (m : ℝ) ^ ((1 : ℝ) / 2 - (p⁻¹).toReal) *
          √(((1 : ℝ) / n) * ∑ i : Fin (2 * n), ‖f (x i)‖ ^ 2) := by
  have : Nonempty D := nonempty_of_isProbabilityMeasure μ
  obtain ⟨x, hx⟩ := equal_weight_discretization_lp hm hmn hdim hV_l2 hV_inj hV_bdd
  refine ⟨x, fun f hf p hp ↦ ?_⟩
  have hc_nn : 0 ≤ max (1 - √((m : ℝ) / n)) (1 / (2 * (m : ℝ))) :=
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (m : ℝ))).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_left (lpNorm_le_mixedLpNorm μ p (hV_bdd f hf)) hc_nn).trans
    (hx f hf p hp)

end EqualWeightLpDiscretization

end Papers.arxiv_2602_18719
