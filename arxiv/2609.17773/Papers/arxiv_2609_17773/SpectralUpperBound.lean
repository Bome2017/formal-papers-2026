module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, Zixuan Xu, "Generalized short
   monochromatic odd cycles", arXiv:2609.17773, https://arxiv.org/abs/2609.17773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LovaszThetaSpectral
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2609_17773.Defs

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate
import PaperLib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Chebyshev Spectral Upper Bound on $L_r(k)$

This module formalizes the Chebyshev polynomial spectral method and upper bounds on $L_r(k)$ from
Sammy Luo and Zixuan Xu, "Generalized Short Monochromatic Odd Cycles" (`arXiv:2609.17773`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_17773.chebyshevT_eval_abs_le_one`,
  `Papers.arxiv_2609_17773.chebyshevT_eval_eq_rpow_of_one_le`,
  `Papers.arxiv_2609_17773.chebyshevT_eval_ge_half_pow_of_one_le`: Chebyshev polynomial bounds
  on $[-1, 1]$ and $[1, \infty)$.
- `Papers.arxiv_2609_17773.maxEigenvalue_induce_le_of_chromaticNumber`,
  `Papers.arxiv_2609_17773.maxEigenvalue_subgraph_le_of_chromaticNumber`: local chromatic-number
  bound on principal submatrices of Lovász Gram matrices.
- `Papers.arxiv_2609_17773.aeval_lovaszGram_mulVec_single_eq_induce`: polynomial localization
  of $p(M) e_v$ to the closed ball $B_G(v, \rho)$.
- `Papers.arxiv_2609_17773.trace_sq_aeval_lovaszGram_le`: trace bound
  $\mathrm{tr}(p(M)^2) \le n$ when all radius-$\rho$ balls are $r$-colorable.
- `Papers.arxiv_2609_17773.lovaszTheta_compl_le_chebyshev_bound`: Chebyshev bound on
  $\vartheta(\overline{G})$.
- `Papers.arxiv_2609_17773.exists_highChromatic_smallDiam_of_edgeLabeling`,
  `Papers.arxiv_2609_17773.chromaticDiam_upper_bound_general`: general upper bound on the
  diameter of a monochromatic high-chromatic subgraph in $K_{(1+\delta)r^k}$.
- `Papers.arxiv_2609_17773.chromaticDiamRamsey_upper_bound`,
  `Papers.arxiv_2609_17773.chromaticDiamRamsey_upper_bound_exists`,
  `Papers.arxiv_2609_17773.chromaticDiamRamsey_isBigO`: upper bound
  $L_r(k) = O(k^{3/2} r^{k/2} \log r)$.
-/

public section

namespace Papers.arxiv_2609_17773

open scoped Matrix Polynomial

/-! ### 1. Chebyshev Polynomial Bounds -/

section ChebyshevBounds

/-- On `[-1, 1]`, the real Chebyshev polynomial `T_ρ` satisfies `|T_ρ(x)| ≤ 1`. -/
theorem chebyshevT_eval_abs_le_one (ρ : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ (ρ : ℤ)).eval x| ≤ 1 :=
  Polynomial.Chebyshev.abs_eval_T_real_le_one_on_Icc ρ hx

/-- For `1 ≤ x`, the real Chebyshev polynomial `T_ρ` evaluates to
`((x + √(x^2 - 1))^ρ + (x - √(x^2 - 1))^ρ) / 2`. -/
theorem chebyshevT_eval_eq_rpow_of_one_le (ρ : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (Polynomial.Chebyshev.T ℝ (ρ : ℤ)).eval x =
      ((x + Real.sqrt (x ^ 2 - 1)) ^ ρ + (x - Real.sqrt (x ^ 2 - 1)) ^ ρ) / 2 := by
  have hcos : (Polynomial.Chebyshev.T ℝ (ρ : ℤ)).eval x =
      Real.cosh ((ρ : ℤ) * Real.arcosh x) := by
    conv_lhs => rw [← Real.cosh_arcosh hx]
    exact Polynomial.Chebyshev.T_real_cosh (Real.arcosh x) (ρ : ℤ)
  rw [hcos, Real.cosh_eq]
  have hpos : Real.exp ((ρ : ℤ) * Real.arcosh x) = (x + Real.sqrt (x ^ 2 - 1)) ^ ρ := by
    rw [Int.cast_natCast, Real.exp_nat_mul, Real.exp_arcosh hx]
  have hneg : Real.exp (-((ρ : ℤ) * Real.arcosh x)) = (x - Real.sqrt (x ^ 2 - 1)) ^ ρ := by
    rw [Int.cast_natCast, show -((ρ : ℝ) * Real.arcosh x) = (ρ : ℝ) * (-Real.arcosh x) by ring,
      Real.exp_nat_mul, Real.exp_neg_arcosh hx]
  rw [hpos, hneg]

/-- For `1 ≤ x`, `(x + √(x^2 - 1))^ρ / 2 ≤ T_ρ(x)`. -/
theorem chebyshevT_eval_ge_half_pow_of_one_le (ρ : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (x + Real.sqrt (x ^ 2 - 1)) ^ ρ / 2 ≤ (Polynomial.Chebyshev.T ℝ (ρ : ℤ)).eval x := by
  rw [chebyshevT_eval_eq_rpow_of_one_le ρ hx]
  have hsub : 0 ≤ x - Real.sqrt (x ^ 2 - 1) := by
    rw [← Real.exp_neg_arcosh hx]
    positivity
  linarith [pow_nonneg hsub ρ]

end ChebyshevBounds

/-! ### 2. Local Chromatic Spectral Bound and Polynomial Localization -/

section SpectralLocalization

/-- If an induced subgraph `G.induce s` on a finite nonempty vertex subset `s` has chromatic
number at most `r`, then every `M ∈ G.lovaszGramSet` restricted to `s` has maximum eigenvalue at
most `r`. -/
theorem maxEigenvalue_induce_le_of_chromaticNumber {V : Type*} {G : SimpleGraph V}
    {M : Matrix V V ℝ} (hM : M ∈ G.lovaszGramSet) (s : Set V)
    [Fintype s] [DecidableEq s] [Nonempty s] {r : ℕ}
    (hchi : (G.induce s).chromaticNumber ≤ (r : ℕ∞)) :
    ((SimpleGraph.posSemidef_of_mem_lovaszGramSet hM).submatrix
      (Subtype.val : s → V)).isHermitian.maxEigenvalue ≤ r :=
  SimpleGraph.maxEigenvalue_induce_le_of_colorable hM s
    (SimpleGraph.chromaticNumber_le_iff_colorable.mp hchi)

/-- Induced `G.Subgraph` form of `maxEigenvalue_induce_le_of_chromaticNumber`. -/
theorem maxEigenvalue_subgraph_le_of_chromaticNumber {V : Type*} {G : SimpleGraph V}
    {M : Matrix V V ℝ} (hM : M ∈ G.lovaszGramSet) {H : G.Subgraph} (hH : H.IsInduced)
    [Fintype H.verts] [DecidableEq H.verts] [Nonempty H.verts] {r : ℕ}
    (hchi : H.coe.chromaticNumber ≤ (r : ℕ∞)) :
    ((SimpleGraph.posSemidef_of_mem_lovaszGramSet hM).submatrix
      (Subtype.val : H.verts → V)).isHermitian.maxEigenvalue ≤ r := by
  have hcoe : H.coe = G.induce H.verts := by
    ext x y
    exact hH.adj
  rw [hcoe] at hchi
  exact maxEigenvalue_induce_le_of_chromaticNumber hM H.verts hchi

private lemma pow_lovaszGram_eq_zero_of_not_mem_closedBallVerts {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : M ∈ G.lovaszGramSet)
    (v : V) :
    ∀ (s : ℕ) (w : V), w ∉ closedBallVerts G v s → (M ^ s) w v = 0 := by
  intro s
  induction s with
  | zero =>
    intro w hw
    rw [pow_zero]
    have hne : w ≠ v := fun h ↦ hw (h ▸ mem_closedBallVerts_self G v 0)
    exact Matrix.one_apply_ne hne
  | succ s ih =>
    intro w hw
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hMu : M w u = 0
    · simp [hMu]
    · by_cases hus : u ∈ closedBallVerts G v s
      · have hne_adj : w = u ∨ G.Adj w u := by
          by_contra! h
          exact hMu ((SimpleGraph.mem_lovaszGramSet_iff.mp hM).2.2 w u h.1 h.2)
        have hwu : G.edist w u ≤ 1 := SimpleGraph.edist_le_one_iff_adj_or_eq.mpr hne_adj.symm
        have huv : G.edist u v ≤ (s : ℕ∞) := mem_closedBallVerts_iff.mp hus
        have hwv : G.edist w v ≤ ((s + 1 : ℕ) : ℕ∞) := by
          calc G.edist w v ≤ G.edist w u + G.edist u v := SimpleGraph.edist_triangle
            _ ≤ 1 + (s : ℕ∞) := add_le_add hwu huv
            _ = ((s + 1 : ℕ) : ℕ∞) := by push_cast; ring
        exact absurd (mem_closedBallVerts_iff.mpr hwv) hw
      · simp [ih u hus]

private lemma pow_lovaszGram_apply_eq_submatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : M ∈ G.lovaszGramSet)
    (ρ : ℕ) (v : V) [Fintype (closedBallVerts G v ρ)] :
    ∀ (s : ℕ), s ≤ ρ → ∀ (w : V) (hw : w ∈ closedBallVerts G v ρ),
      (M ^ s) w v =
        ((M.submatrix (Subtype.val : closedBallVerts G v ρ → V) Subtype.val) ^ s)
          ⟨w, hw⟩ ⟨v, mem_closedBallVerts_self G v ρ⟩ := by
  intro s
  induction s with
  | zero =>
    intro _ w hw
    simp only [pow_zero]
    by_cases hwv : w = v
    · subst hwv; simp
    · have hne : (⟨w, hw⟩ : closedBallVerts G v ρ) ≠ ⟨v, mem_closedBallVerts_self G v ρ⟩ := by
        simpa [Subtype.ext_iff] using hwv
      rw [Matrix.one_apply_ne hwv, Matrix.one_apply_ne hne]
  | succ s ih =>
    intro hs w hw
    have hsρ : s ≤ ρ := Nat.le_of_succ_le hs
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    let t : Finset V := Finset.univ.image (Subtype.val : closedBallVerts G v ρ → V)
    have hsub : (∑ u : V, M w u * (M ^ s) u v) = ∑ u ∈ t, M w u * (M ^ s) u v := by
      refine (Finset.sum_subset (Finset.subset_univ t) fun u _ hut ↦ ?_).symm
      have huρ : u ∉ closedBallVerts G v ρ := fun hu ↦
        hut (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩)
      have hus : u ∉ closedBallVerts G v s := fun hu ↦
        huρ (closedBallVerts_mono hsρ hu)
      simp [pow_lovaszGram_eq_zero_of_not_mem_closedBallVerts hM v s u hus]
    rw [hsub, Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.submatrix_apply, ih hsρ u.1 u.2]

private lemma aeval_eq_sum_range_smul_pow {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (p : ℝ[X]) :
    Polynomial.aeval A p = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • A ^ i := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma sum_range_mulVec {m : Type*} [Fintype m]
    (f : ℕ → Matrix m m ℝ) (k : ℕ) (x : m → ℝ) :
    (∑ i ∈ Finset.range k, f i) *ᵥ x = ∑ i ∈ Finset.range k, f i *ᵥ x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Matrix.add_mulVec, ih, Finset.sum_range_succ]

/-- **Polynomial localization on closed balls**: for `M ∈ G.lovaszGramSet` and `p : ℝ[X]` with
`p.natDegree ≤ ρ`, `p(M) e_v` vanishes outside `B_G(v, ρ)` and agrees inside `B_G(v, ρ)` with
`p(M[B_G(v, ρ)]) e_v`. -/
theorem aeval_lovaszGram_mulVec_single_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : M ∈ G.lovaszGramSet)
    {ρ : ℕ} {v : V} [Fintype (closedBallVerts G v ρ)] {p : ℝ[X]} (hp : p.natDegree ≤ ρ) :
    (∀ w (hw : w ∈ closedBallVerts G v ρ),
      (Polynomial.aeval M p *ᵥ Pi.single v (1 : ℝ)) w =
        (Polynomial.aeval
          (M.submatrix (Subtype.val : closedBallVerts G v ρ → V) Subtype.val) p *ᵥ
            Pi.single ⟨v, mem_closedBallVerts_self G v ρ⟩ (1 : ℝ)) ⟨w, hw⟩) ∧
      (∀ w, w ∉ closedBallVerts G v ρ →
        (Polynomial.aeval M p *ᵥ Pi.single v (1 : ℝ)) w = 0) := by
  let B : Matrix (closedBallVerts G v ρ) (closedBallVerts G v ρ) ℝ :=
    M.submatrix Subtype.val Subtype.val
  constructor
  · intro w hw
    rw [aeval_eq_sum_range_smul_pow M p, aeval_eq_sum_range_smul_pow B p,
      sum_range_mulVec, sum_range_mulVec]
    simp only [Finset.sum_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiρ : i ≤ ρ := Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp
    rw [pow_lovaszGram_apply_eq_submatrix hM ρ v i hiρ w hw]
  · intro w hw
    rw [aeval_eq_sum_range_smul_pow M p, sum_range_mulVec]
    simp only [Finset.sum_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiρ : i ≤ ρ := Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp
    have hwi : w ∉ closedBallVerts G v i := fun hmem ↦ hw (closedBallVerts_mono hiρ hmem)
    rw [pow_lovaszGram_eq_zero_of_not_mem_closedBallVerts hM v i w hwi, mul_zero]

end SpectralLocalization

/-! ### 3. Polynomial Trace Bound and Chebyshev Bound on $\vartheta(\overline{G})$ -/

section TraceAndChebyshev

private lemma dotProduct_eq_sum_repr_sq {m : Type*} [Fintype m]
    (b : OrthonormalBasis m ℝ (EuclideanSpace ℝ m)) (z : m → ℝ) :
    z ⬝ᵥ z = ∑ i : m, (b.repr (WithLp.toLp 2 z) i) ^ 2 := by
  have h1 : z ⬝ᵥ z = ‖(WithLp.toLp 2 z : EuclideanSpace ℝ m)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    simp [dotProduct, sq]
  rw [h1, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]

/-- Spectral operator-norm contraction for polynomials of a real Hermitian matrix: if every
eigenvalue `hA.eigenvalues i` satisfies `|p.eval (hA.eigenvalues i)| ≤ 1`, then
`‖p(A) y‖₂² ≤ ‖y‖₂²`. -/
theorem dotProduct_aeval_mulVec_self_le {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) {p : ℝ[X]}
    (hp : ∀ i : m, |p.eval (hA.eigenvalues i)| ≤ 1) (y : m → ℝ) :
    (Polynomial.aeval A p *ᵥ y) ⬝ᵥ (Polynomial.aeval A p *ᵥ y) ≤ y ⬝ᵥ y := by
  let b := hA.eigenvectorBasis
  let ye : EuclideanSpace ℝ m := WithLp.toLp 2 y
  let T : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m := (Polynomial.aeval A p).toEuclideanLin
  have hT_sym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.aeval p)
  have hcoord : ∀ i : m, b.repr (T ye) i = p.eval (hA.eigenvalues i) * b.repr ye i := by
    intro i
    rw [OrthonormalBasis.repr_apply_apply, ← hT_sym (b i) ye]
    have hTi : T (b i) = p.eval (hA.eigenvalues i) • b i := by
      apply WithLp.ofLp_injective 2
      simpa only [T, Matrix.toLpLin_apply, WithLp.ofLp_smul] using
        hA.aeval_mulVec_eigenvectorBasis p i
    rw [hTi, inner_smul_left, RCLike.conj_to_real, b.repr_apply_apply]
  have hTe : WithLp.toLp 2 (Polynomial.aeval A p *ᵥ y) = T ye := by
    apply WithLp.ofLp_injective 2; rfl
  rw [dotProduct_eq_sum_repr_sq b, dotProduct_eq_sum_repr_sq b, hTe]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hcoord i, mul_pow]
  have hsq : (p.eval (hA.eigenvalues i)) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hp i)]
  exact mul_le_of_le_one_left (sq_nonneg _) hsq

/-- Trace bound: if every closed ball of radius `ρ` in `G` is `r`-colorable and `|p(x)| ≤ 1` for
all `x ∈ [0, r]` with `p.natDegree ≤ ρ`, then `tr(p(M)^2) ≤ |V|` for all `M ∈ G.lovaszGramSet`. -/
theorem trace_sq_aeval_lovaszGram_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : M ∈ G.lovaszGramSet)
    {ρ r : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ ρ)
    (hp_bound : ∀ x ∈ Set.Icc (0 : ℝ) r, |p.eval x| ≤ 1)
    (hcol : ∀ v : V, (closedBall G v ρ).Colorable r) :
    (Polynomial.aeval M p ^ 2).trace ≤ Fintype.card V := by
  classical
  have hM_herm : M.IsHermitian := SimpleGraph.isHermitian_of_mem_lovaszGramSet hM
  have hAp_symm : (Polynomial.aeval M p).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (hM_herm.aeval p)
  have hcard : (Fintype.card V : ℝ) = ∑ _ : V, (1 : ℝ) := by simp
  rw [Matrix.trace, hcard]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hdiag : (Polynomial.aeval M p ^ 2).diag v =
      (Polynomial.aeval M p *ᵥ Pi.single v (1 : ℝ)) ⬝ᵥ
        (Polynomial.aeval M p *ᵥ Pi.single v (1 : ℝ)) := by
    rw [Matrix.diag_apply, sq, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
    rw [hAp_symm.apply v u]
  rw [hdiag]
  let s := closedBallVerts G v ρ
  let B : Matrix s s ℝ := M.submatrix Subtype.val Subtype.val
  let e' : s → ℝ := Pi.single ⟨v, mem_closedBallVerts_self G v ρ⟩ (1 : ℝ)
  obtain ⟨hin, hout⟩ := aeval_lovaszGram_mulVec_single_eq_induce hM hp (v := v)
  let t : Finset V := Finset.univ.image (Subtype.val : s → V)
  have hdot : (Polynomial.aeval M p *ᵥ Pi.single v (1 : ℝ)) ⬝ᵥ
      (Polynomial.aeval M p *ᵥ Pi.single v (1 : ℝ)) =
      (Polynomial.aeval B p *ᵥ e') ⬝ᵥ (Polynomial.aeval B p *ᵥ e') := by
    simp only [dotProduct]
    have hsub : (∑ w : V, (Polynomial.aeval M p *ᵥ Pi.single v (1 : ℝ)) w *
        (Polynomial.aeval M p *ᵥ Pi.single v (1 : ℝ)) w) =
        ∑ w ∈ t, (Polynomial.aeval M p *ᵥ Pi.single v (1 : ℝ)) w *
          (Polynomial.aeval M p *ᵥ Pi.single v (1 : ℝ)) w := by
      refine (Finset.sum_subset (Finset.subset_univ t) fun w _ hwt ↦ ?_).symm
      have hws : w ∉ s := fun hw ↦ hwt (Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩)
      simp [hout w hws]
    rw [hsub, Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hin w.1 w.2]
  have hB_psd : B.PosSemidef :=
    (SimpleGraph.posSemidef_of_mem_lovaszGramSet hM).submatrix Subtype.val
  have hB_herm : B.IsHermitian := hB_psd.isHermitian
  have : Nonempty s := ⟨⟨v, mem_closedBallVerts_self G v ρ⟩⟩
  have hB_max : hB_herm.maxEigenvalue ≤ r :=
    SimpleGraph.maxEigenvalue_induce_le_of_colorable hM s (hcol v)
  have hp_eig : ∀ i : s, |p.eval (hB_herm.eigenvalues i)| ≤ 1 := fun i ↦
    hp_bound (hB_herm.eigenvalues i)
      ⟨hB_psd.eigenvalues_nonneg i, (hB_herm.eigenvalues_le_maxEigenvalue i).trans hB_max⟩
  have he'_dot : e' ⬝ᵥ e' = 1 := by
    simp only [dotProduct, e', Pi.single_apply, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hdot]
  exact (dotProduct_aeval_mulVec_self_le hB_herm hp_eig e').trans_eq he'_dot

private lemma trace_sq_aeval_eq_sum_eval_sq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval A p ^ 2).trace = ∑ i : m, (p.eval (hA.eigenvalues i)) ^ 2 := by
  have hconj := hA.aeval_eq_conj_diagonal (p ^ 2)
  rw [map_pow] at hconj
  rw [hconj, Matrix.trace_mul_cycle]
  have hunit : (hA.eigenvectorUnitary : Matrix m m ℝ)ᴴ *
      (hA.eigenvectorUnitary : Matrix m m ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [hunit, Matrix.one_mul, Matrix.trace_diagonal]
  simp [RCLike.ofReal_real_eq_id]

private lemma lovaszTheta_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : G.lovaszTheta = 0 := by
  have hS : G.lovaszThetaSet = ∅ := Set.eq_empty_of_forall_notMem fun B hB ↦ by
    have htr := hB.2.1
    simp [Matrix.trace] at htr
  simp [SimpleGraph.lovaszTheta_def, hS]

/-- Chebyshev spectral bound on `ϑ(Gᶜ)`: if every closed ball of radius `ρ` (`1 ≤ ρ`) in `G` is
`r`-colorable (`1 ≤ r`), then `ϑ(Gᶜ) ≤ r + (r / 4) * ((2 * √|V|)^(1/ρ) - 1)^2`. -/
theorem lovaszTheta_compl_le_chebyshev_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) {ρ r : ℕ} (hρ : 1 ≤ ρ) (hr : 1 ≤ r)
    (hcol : ∀ v : V, (closedBall G v ρ).Colorable r) :
    Gᶜ.lovaszTheta ≤
      (r : ℝ) + (r : ℝ) / 4 * ((2 * Real.sqrt (Fintype.card V)) ^ (1 / (ρ : ℝ)) - 1) ^ 2 := by
  by_cases hV : Nonempty V
  · classical
    obtain ⟨M, hM, hM_max⟩ := G.exists_mem_lovaszGramSet_maxEigenvalue_eq_lovaszTheta_compl
    set lam : ℝ := (SimpleGraph.isHermitian_of_mem_lovaszGramSet hM).maxEigenvalue
    rw [← hM_max]
    by_cases hle : lam ≤ (r : ℝ)
    · have hnonneg : 0 ≤ (r : ℝ) / 4 *
          ((2 * Real.sqrt (Fintype.card V)) ^ (1 / (ρ : ℝ)) - 1) ^ 2 := by positivity
      linarith
    · have hlt : (r : ℝ) < lam := lt_of_not_ge hle
      let η : ℝ := lam - (r : ℝ)
      have hη : 0 < η := sub_pos.mpr hlt
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      let q : ℝ[X] := Polynomial.C (2 / (r : ℝ)) * Polynomial.X - 1
      let p : ℝ[X] := (Polynomial.Chebyshev.T ℝ (ρ : ℤ)).comp q
      have hq_deg : q.natDegree = 1 := by
        have h2r : (2 / (r : ℝ)) ≠ 0 := div_ne_zero two_ne_zero hr_pos.ne'
        rw [show q = Polynomial.C (2 / (r : ℝ)) * Polynomial.X - Polynomial.C (1 : ℝ) by rfl,
          Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X _ h2r]
      have hp_deg : p.natDegree ≤ ρ := by
        refine (Polynomial.natDegree_comp_le).trans ?_
        rw [Polynomial.Chebyshev.natDegree_T_real, hq_deg, mul_one]
      have hp_bound : ∀ x ∈ Set.Icc (0 : ℝ) r, |p.eval x| ≤ 1 := by
        intro x hx
        simp only [p, q, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
        refine chebyshevT_eval_abs_le_one ρ ⟨?_, ?_⟩
        · have : 0 ≤ 2 / (r : ℝ) * x := by positivity [hx.1]
          linarith
        · have : 2 / (r : ℝ) * x ≤ 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]; linarith [hx.2]
          linarith
      have hM_herm := SimpleGraph.isHermitian_of_mem_lovaszGramSet hM
      obtain ⟨i₀, hi₀⟩ := hM_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
      have hlam_sq_le : (p.eval lam) ^ 2 ≤ Fintype.card V := by
        calc (p.eval lam) ^ 2
          _ = (p.eval (hM_herm.eigenvalues i₀)) ^ 2 := by rw [hi₀]
          _ ≤ ∑ i : V, (p.eval (hM_herm.eigenvalues i)) ^ 2 :=
            Finset.single_le_sum (fun i _ ↦ sq_nonneg (p.eval (hM_herm.eigenvalues i)))
              (Finset.mem_univ i₀)
          _ = (Polynomial.aeval M p ^ 2).trace := (trace_sq_aeval_eq_sum_eval_sq hM_herm p).symm
          _ ≤ Fintype.card V := trace_sq_aeval_lovaszGram_le hM hp_deg hp_bound hcol
      have hx_eq : q.eval lam = 1 + 2 * (η / r) := by
        simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one, η]
        field_simp; ring
      have hT_le_sqrt : (Polynomial.Chebyshev.T ℝ (ρ : ℤ)).eval (1 + 2 * (η / r)) ≤
          Real.sqrt (Fintype.card V) := by
        have hT_sq : ((Polynomial.Chebyshev.T ℝ (ρ : ℤ)).eval (1 + 2 * (η / r))) ^ 2 ≤
            Fintype.card V := by simpa only [p, Polynomial.eval_comp, hx_eq] using hlam_sq_le
        exact (le_abs_self _).trans (Real.abs_le_sqrt hT_sq)
      have hu_pos : 0 < η / r := div_pos hη hr_pos
      have hcheb_lb : (1 + 2 * Real.sqrt (η / r)) ^ ρ / 2 ≤
          (Polynomial.Chebyshev.T ℝ (ρ : ℤ)).eval (1 + 2 * (η / r)) := by
        have hsq : 4 * (η / r) ≤ (1 + 2 * (η / r)) ^ 2 - 1 := by
          have : (1 + 2 * (η / r)) ^ 2 - 1 = 4 * (η / r) + 4 * (η / r) ^ 2 := by ring
          linarith [sq_nonneg (η / r)]
        have hsqrt : 2 * Real.sqrt (η / r) ≤ Real.sqrt ((1 + 2 * (η / r)) ^ 2 - 1) := by
          calc 2 * Real.sqrt (η / r) = Real.sqrt (4 * (η / r)) := by
                rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
            _ ≤ Real.sqrt ((1 + 2 * (η / r)) ^ 2 - 1) := Real.sqrt_le_sqrt hsq
        have hpow : (1 + 2 * Real.sqrt (η / r)) ^ ρ ≤
            ((1 + 2 * (η / r)) + Real.sqrt ((1 + 2 * (η / r)) ^ 2 - 1)) ^ ρ :=
          pow_le_pow_left₀ (by positivity) (by linarith) ρ
        exact (div_le_div_of_nonneg_right hpow (by norm_num)).trans
          (chebyshevT_eval_ge_half_pow_of_one_le ρ (by linarith))
      have hpow_le : (1 + 2 * Real.sqrt (η / r)) ^ ρ ≤ 2 * Real.sqrt (Fintype.card V) := by
        linarith
      have hr_ρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
      have hrpow_le : 1 + 2 * Real.sqrt (η / r) ≤
          (2 * Real.sqrt (Fintype.card V)) ^ (1 / (ρ : ℝ)) := by
        have h1 : ((1 + 2 * Real.sqrt (η / r)) ^ (ρ : ℝ)) ^ (1 / (ρ : ℝ)) ≤
            (2 * Real.sqrt (Fintype.card V)) ^ (1 / (ρ : ℝ)) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          simpa only [Real.rpow_natCast] using hpow_le
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hr_ρ_pos.ne',
          Real.rpow_one] at h1
      have hsq_le : 4 * (η / r) ≤
          ((2 * Real.sqrt (Fintype.card V)) ^ (1 / (ρ : ℝ)) - 1) ^ 2 := by
        have h4 : (2 * Real.sqrt (η / r)) ^ 2 = 4 * (η / r) := by
          rw [mul_pow, Real.sq_sqrt hu_pos.le]; ring
        rw [← h4]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hη_le : η ≤ (r : ℝ) / 4 *
          ((2 * Real.sqrt (Fintype.card V)) ^ (1 / (ρ : ℝ)) - 1) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
        rw [show η * 4 = r * (4 * (η / r)) by field_simp]
        exact mul_le_mul_of_nonneg_left hsq_le hr_pos.le
      linarith
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [lovaszTheta_eq_zero_of_isEmpty]
    positivity

end TraceAndChebyshev

/-! ### 4. Main Upper Bounds -/

section MainUpperBounds

private lemma exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.exp (x / 2) ≤ 1 + x := by
  have hx_lt : x / 2 < 2 := by linarith
  have hexp := Real.exp_le_two_add_div_two_sub (by linarith) hx_lt
  have hden : 0 < 2 - x / 2 := by linarith
  refine hexp.trans ?_
  rw [div_le_iff₀ hden]
  nlinarith

private lemma half_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    x / 2 ≤ Real.log (1 + x) := by
  rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
  exact exp_half_le_one_add hx0 hx2

private lemma exists_color_le_lovaszTheta_compl_pow_inv {n k : ℕ} (hk : 1 ≤ k)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) :
    ∃ i : Fin k, (n : ℝ) ^ (1 / (k : ℝ)) ≤ (C.labelGraph i)ᶜ.lovaszTheta := by
  by_cases hn : n = 0
  · subst hn
    have h0 : ((0 : ℕ) : ℝ) ^ (1 / (k : ℝ)) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by positivity)]
    let i₀ : Fin k := ⟨0, hk⟩
    refine ⟨i₀, ?_⟩
    rw [h0]
    have : IsEmpty (Fin 0) := inferInstance
    rw [lovaszTheta_eq_zero_of_isEmpty]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
    have hprod := SimpleGraph.card_le_prod_lovaszTheta_compl_labelGraph C
    rw [Fintype.card_fin] at hprod
    by_contra! hlt
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hnonneg : ∀ i : Fin k, 0 ≤ (C.labelGraph i)ᶜ.lovaszTheta := fun i ↦
      zero_le_one.trans (C.labelGraph i)ᶜ.one_le_lovaszTheta
    let i₀ : Fin k := ⟨0, hk⟩
    have hrest_le : (∏ i ∈ Finset.univ.erase i₀, (C.labelGraph i)ᶜ.lovaszTheta) ≤
        ∏ _ ∈ Finset.univ.erase i₀, (n : ℝ) ^ (1 / (k : ℝ)) := by
      have hgen : ∀ s : Finset (Fin k),
          (∏ i ∈ s, (C.labelGraph i)ᶜ.lovaszTheta) ≤ ∏ _ ∈ s, (n : ℝ) ^ (1 / (k : ℝ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hlt a).le ih (Finset.prod_nonneg fun i _ ↦ hnonneg i)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      exact hgen _
    have hrest_pos : 0 < ∏ _ ∈ Finset.univ.erase i₀, (n : ℝ) ^ (1 / (k : ℝ)) :=
      Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn_pos) _
    have hprod_lt : (∏ i : Fin k, (C.labelGraph i)ᶜ.lovaszTheta) <
        ∏ _ : Fin k, (n : ℝ) ^ (1 / (k : ℝ)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun _ ↦ (n : ℝ) ^ (1 / (k : ℝ))) (Finset.mem_univ i₀)]
      calc (C.labelGraph i₀)ᶜ.lovaszTheta *
            ∏ i ∈ Finset.univ.erase i₀, (C.labelGraph i)ᶜ.lovaszTheta
        _ ≤ (C.labelGraph i₀)ᶜ.lovaszTheta *
            ∏ _ ∈ Finset.univ.erase i₀, (n : ℝ) ^ (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hrest_le (hnonneg i₀)
        _ < (n : ℝ) ^ (1 / (k : ℝ)) *
            ∏ _ ∈ Finset.univ.erase i₀, (n : ℝ) ^ (1 / (k : ℝ)) :=
          mul_lt_mul_of_pos_right (hlt i₀) hrest_pos
    have hrhs : (∏ _ : Fin k, (n : ℝ) ^ (1 / (k : ℝ))) = (n : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    linarith

/-- General upper bound: for integers `r ≥ 2`, `k ≥ 1` and `0 < δ ≤ 1` with `n = (1 + δ) r^k`,
every `k`-edge-coloring of `K_n` contains a monochromatic connected subgraph with chromatic number
at least `r + 1` and diameter at most `10 * k^(3/2) * δ^(-1/2) * log r`. -/
theorem exists_highChromatic_smallDiam_of_edgeLabeling {r k n : ℕ} {δ : ℝ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hn : (n : ℝ) = (1 + δ) * (r : ℝ) ^ k)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) :
    ∃ i : Fin k, ∃ d : ℕ,
      (d : ℝ) ≤ 10 * (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) * Real.log r ∧
        HasSmallHighChromaticSubgraph (C.labelGraph i) r d := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hrk_pos : (0 : ℝ) < (r : ℝ) ^ k := pow_pos hr_pos k
  have hn_gt : (r : ℝ) ^ k < (n : ℝ) := by rw [hn]; nlinarith
  have hn_pos : 0 < n := by exact_mod_cast (hrk_pos.trans hn_gt)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  obtain ⟨i, hi⟩ := exists_color_le_lovaszTheta_compl_pow_inv hk C
  let G := C.labelGraph i
  have hr_lt_pow : (r : ℝ) < (n : ℝ) ^ (1 / (k : ℝ)) := by
    calc (r : ℝ) = ((r : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)) := by
          rw [← Real.rpow_mul hr_pos.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      _ = ((r : ℝ) ^ k) ^ (1 / (k : ℝ)) := by rw [Real.rpow_natCast]
      _ < (n : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_lt_rpow hrk_pos.le hn_gt (by positivity)
  have hr_lt_theta : (r : ℝ) < Gᶜ.lovaszTheta := hr_lt_pow.trans_le hi
  have hex_nc : ∃ ρ' : ℕ, ∃ v : Fin n, ¬ (closedBall G v ρ').Colorable r := by
    by_contra! hcol_all
    have hG_col : G.Colorable r :=
      colorable_of_forall_closedBall_colorable fun v ↦
        (Fintype.card_fin n).symm ▸ hcol_all n v
    linarith [SimpleGraph.lovaszTheta_compl_le_of_colorable hG_col]
  let ρ' := Nat.find hex_nc
  have hρ'_spec : ∃ v : Fin n, ¬ (closedBall G v ρ').Colorable r := Nat.find_spec hex_nc
  have hρ'_pos : 1 ≤ ρ' := by
    by_contra! h0
    obtain ⟨v, hv⟩ := hρ'_spec
    rw [show ρ' = 0 by omega] at hv
    exact hv (colorable_closedBall_zero G v (by omega))
  let ρ := ρ' - 1
  have hρ_succ : ρ' = ρ + 1 := (Nat.sub_add_cancel hρ'_pos).symm
  have hcol_ρ : ∀ v : Fin n, (closedBall G v ρ).Colorable r := by
    by_contra! hnot
    exact Nat.find_min hex_nc (by omega : ρ < ρ') hnot
  obtain ⟨v₀, hv₀⟩ := hρ'_spec
  rw [hρ_succ] at hv₀
  have hsub : HasSmallHighChromaticSubgraph G r (2 * (ρ + 1)) :=
    hasSmallHighChromaticSubgraph_of_closedBall hv₀
  have hk_rpow : 1 ≤ (k : ℝ) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have hδ_rpow : 1 ≤ δ ^ (-1 / 2 : ℝ) := by
    have h1 : δ ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le (by norm_num)
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hδ_pos.le]
    exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hδ_pos _, h1⟩
  have hlog2_le_logr : Real.log 2 ≤ Real.log r :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hr)
  have hlog_nonneg : 0 ≤ Real.log r := by linarith [Real.log_two_gt_d9]
  have htwo_term : (2 : ℝ) ≤ 3 * (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) * Real.log r := by
    have hprod_ge : 1 ≤ (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) :=
      one_le_mul_of_one_le_of_one_le hk_rpow hδ_rpow
    calc (2 : ℝ) ≤ 3 * Real.log r := by linarith [Real.log_two_gt_d9]
      _ = 3 * 1 * Real.log r := by ring
      _ ≤ 3 * ((k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ)) * Real.log r := by gcongr
      _ = 3 * (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) * Real.log r := by ring
  refine ⟨i, 2 * (ρ + 1), ?_, hsub⟩
  by_cases hρ0 : ρ = 0
  · rw [hρ0]; push_cast
    have h3_le_10 : 3 * (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) * Real.log r ≤
        10 * (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) * Real.log r := by gcongr; norm_num
    linarith
  · have hρ_pos : 1 ≤ ρ := Nat.pos_of_ne_zero hρ0
    have hcheb := lovaszTheta_compl_le_chebyshev_bound G hρ_pos (by omega) hcol_ρ
    rw [Fintype.card_fin] at hcheb
    have hn_pow_eq : (n : ℝ) ^ (1 / (k : ℝ)) = (r : ℝ) * (1 + δ) ^ (1 / (k : ℝ)) := by
      rw [hn, Real.mul_rpow (by positivity) (pow_nonneg hr_pos.le k),
        ← Real.rpow_natCast (r : ℝ) k, ← Real.rpow_mul hr_pos.le,
        mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      ring
    set t : ℝ := (2 * Real.sqrt n) ^ (1 / (ρ : ℝ)) - 1
    have h1d_le : (1 + δ) ^ (1 / (k : ℝ)) ≤ 1 + 1 / 4 * t ^ 2 := by
      have hcomb : (r : ℝ) * (1 + δ) ^ (1 / (k : ℝ)) ≤ (r : ℝ) * (1 + 1 / 4 * t ^ 2) := by
        calc (r : ℝ) * (1 + δ) ^ (1 / (k : ℝ)) = (n : ℝ) ^ (1 / (k : ℝ)) := hn_pow_eq.symm
          _ ≤ Gᶜ.lovaszTheta := hi
          _ ≤ (r : ℝ) + (r : ℝ) / 4 * t ^ 2 := hcheb
          _ = (r : ℝ) * (1 + 1 / 4 * t ^ 2) := by ring
      exact le_of_mul_le_mul_left hcomb hr_pos
    have hexp_lb : Real.exp (δ / (2 * (k : ℝ))) ≤ (1 + δ) ^ (1 / (k : ℝ)) := by
      have hexp_δ : Real.exp (δ / 2) ≤ 1 + δ :=
        exp_half_le_one_add hδ_pos.le (hδ_le.trans (by norm_num))
      calc Real.exp (δ / (2 * (k : ℝ))) = (Real.exp (δ / 2)) ^ (1 / (k : ℝ)) := by
            rw [← Real.exp_mul, show δ / 2 * (1 / (k : ℝ)) = δ / (2 * (k : ℝ)) by ring]
        _ ≤ (1 + δ) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (Real.exp_pos _).le hexp_δ (by positivity)
    have hquad : δ / (2 * (k : ℝ)) ≤ 1 / 4 * t ^ 2 := by
      have hexp_ub : 1 + 1 / 4 * t ^ 2 ≤ Real.exp (1 / 4 * t ^ 2) := by
        linarith [Real.add_one_le_exp (1 / 4 * t ^ 2)]
      exact Real.exp_le_exp.mp (hexp_lb.trans (h1d_le.trans hexp_ub))
    have ht_nonneg : 0 ≤ t := by
      have h2sqrt : 1 ≤ 2 * Real.sqrt n := by
        linarith [Real.one_le_sqrt.mpr (by exact_mod_cast hn_pos : (1 : ℝ) ≤ n)]
      linarith [Real.one_le_rpow h2sqrt (by positivity : (0 : ℝ) ≤ 1 / (ρ : ℝ))]
    have hsqrt_le_t : Real.sqrt (2 * δ / (k : ℝ)) ≤ t := by
      refine Real.sqrt_le_iff.mpr ⟨ht_nonneg, ?_⟩
      rw [show 2 * δ / (k : ℝ) = 4 * (δ / (2 * (k : ℝ))) by ring]
      linarith
    have h2sqrt_pos : 0 < 2 * Real.sqrt n := by positivity
    have hlog_le : Real.log (1 + Real.sqrt (2 * δ / (k : ℝ))) ≤
        1 / (ρ : ℝ) * Real.log (2 * Real.sqrt n) := by
      calc Real.log (1 + Real.sqrt (2 * δ / (k : ℝ)))
        _ ≤ Real.log ((2 * Real.sqrt n) ^ (1 / (ρ : ℝ))) :=
          Real.log_le_log (by positivity) (by linarith)
        _ = 1 / (ρ : ℝ) * Real.log (2 * Real.sqrt n) := Real.log_rpow h2sqrt_pos _
    have hu_le2 : Real.sqrt (2 * δ / (k : ℝ)) ≤ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have : (2 * δ : ℝ) / (k : ℝ) ≤ 2 * 1 / 1 := by gcongr; exact_mod_cast hk
      linarith
    have hlog_num : Real.log (2 * Real.sqrt n) ≤ ((k + 3 : ℕ) : ℝ) / 2 * Real.log r := by
      have hn_le : (n : ℝ) ≤ 2 * (r : ℝ) ^ k := by rw [hn]; nlinarith
      have hsq_le : (2 * Real.sqrt n) ^ 2 ≤ (r : ℝ) ^ (k + 3) := by
        calc (2 * Real.sqrt n) ^ 2 = 4 * (n : ℝ) := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; norm_num
          _ ≤ 4 * (2 * (r : ℝ) ^ k) := by linarith
          _ = 2 ^ 3 * (r : ℝ) ^ k := by ring
          _ ≤ (r : ℝ) ^ 3 * (r : ℝ) ^ k := by gcongr; exact_mod_cast hr
          _ = (r : ℝ) ^ (k + 3) := by rw [pow_add, mul_comm]
      have hlog_sq := Real.log_le_log (pow_pos h2sqrt_pos 2) hsq_le
      rw [Real.log_pow, Real.log_pow] at hlog_sq
      push_cast at hlog_sq ⊢
      linarith
    have hρ_real_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ_pos
    have hsqrt_pos : 0 < Real.sqrt (2 * δ / (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hρ_mul : 2 * (ρ : ℝ) * Real.sqrt (2 * δ / (k : ℝ)) ≤
        2 * ((k : ℝ) + 3) * Real.log r := by
      have hlog_lb := half_le_log_one_add (Real.sqrt_nonneg _) hu_le2
      have h1 : (ρ : ℝ) * Real.log (1 + Real.sqrt (2 * δ / (k : ℝ))) ≤
          Real.log (2 * Real.sqrt n) := by
        calc (ρ : ℝ) * Real.log (1 + Real.sqrt (2 * δ / (k : ℝ)))
          _ ≤ (ρ : ℝ) * (1 / (ρ : ℝ) * Real.log (2 * Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left hlog_le hρ_real_pos.le
          _ = Real.log (2 * Real.sqrt n) := by field_simp
      have h2 := (mul_le_mul_of_nonneg_left hlog_lb hρ_real_pos.le).trans (h1.trans hlog_num)
      push_cast at h2; linarith
    have h2ρ_clean : 2 * (ρ : ℝ) ≤
        6 * (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) * Real.log r := by
      refine le_of_mul_le_mul_right ?_ hsqrt_pos
      have hsqrt_split : Real.sqrt (2 * δ / (k : ℝ)) =
          Real.sqrt 2 * δ ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow δ,
          Real.sqrt_eq_rpow (k : ℝ), show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
          Real.rpow_neg hk_pos.le]
        ring
      have hrhs_eq : 6 * (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) * Real.log r *
            Real.sqrt (2 * δ / (k : ℝ)) = 6 * Real.sqrt 2 * (k : ℝ) * Real.log r := by
        rw [hsqrt_split]
        calc 6 * (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) * Real.log r *
              (Real.sqrt 2 * δ ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-1 / 2 : ℝ))
          _ = 6 * Real.sqrt 2 * ((k : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-1 / 2 : ℝ)) *
              (δ ^ (-1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) * Real.log r := by ring
          _ = 6 * Real.sqrt 2 * (k : ℝ) ^ (3 / 2 + (-1 / 2) : ℝ) *
              δ ^ (-1 / 2 + 1 / 2 : ℝ) * Real.log r := by
            rw [← Real.rpow_add hk_pos, ← Real.rpow_add hδ_pos]
          _ = 6 * Real.sqrt 2 * (k : ℝ) * Real.log r := by norm_num
      have h8_le : (8 : ℝ) ≤ 6 * Real.sqrt 2 := by
        nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hk3 : 2 * ((k : ℝ) + 3) ≤ 8 * (k : ℝ) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      rw [hrhs_eq]
      calc 2 * (ρ : ℝ) * Real.sqrt (2 * δ / (k : ℝ)) ≤ 2 * ((k : ℝ) + 3) * Real.log r := hρ_mul
        _ ≤ 8 * (k : ℝ) * Real.log r := by gcongr
        _ ≤ 6 * Real.sqrt 2 * (k : ℝ) * Real.log r := by gcongr
    push_cast
    linarith

/-- Existential-constant form of `exists_highChromatic_smallDiam_of_edgeLabeling`. -/
theorem chromaticDiam_upper_bound_general :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {r k n : ℕ} {δ : ℝ}, 2 ≤ r → 1 ≤ k → 0 < δ → δ ≤ 1 →
      (n : ℝ) = (1 + δ) * (r : ℝ) ^ k →
      ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
        ∃ i : Fin k, ∃ d : ℕ,
          (d : ℝ) ≤ C₀ * (k : ℝ) ^ (3 / 2 : ℝ) * δ ^ (-1 / 2 : ℝ) * Real.log r ∧
            HasSmallHighChromaticSubgraph (C.labelGraph i) r d :=
  ⟨10, by norm_num, fun hr hk hδ0 hδ1 hn C ↦
    exists_highChromatic_smallDiam_of_edgeLabeling hr hk hδ0 hδ1 hn C⟩

/-- Upper bound on the generalized chromatic-diameter Ramsey function: for all `r ≥ 2` and
`k ≥ 1`, `L_r(k) ≤ 10 * k^(3/2) * r^(k/2) * log r`. -/
theorem chromaticDiamRamsey_upper_bound {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (chromaticDiamRamsey r k : ℝ) ≤
      10 * (k : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ ((k : ℝ) / 2) * Real.log r := by
  let δ : ℝ := ((r : ℝ) ^ k)⁻¹
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hrk_ge : (1 : ℝ) ≤ (r : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
  have hrk_pos : (0 : ℝ) < (r : ℝ) ^ k := by positivity
  have hδ_pos : 0 < δ := inv_pos.mpr hrk_pos
  have hδ_le : δ ≤ 1 := inv_le_one_of_one_le₀ hrk_ge
  have hn : ((r ^ k + 1 : ℕ) : ℝ) = (1 + δ) * (r : ℝ) ^ k := by
    push_cast; simp only [δ]; field_simp
  have hδ_rpow : δ ^ (-1 / 2 : ℝ) = (r : ℝ) ^ ((k : ℝ) / 2) := by
    simp only [δ]
    rw [Real.inv_rpow hrk_pos.le, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hrk_pos.le, inv_inv, ← Real.rpow_natCast (r : ℝ) k,
      ← Real.rpow_mul hr_pos.le, mul_one_div]
  let B : ℝ := 10 * (k : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ ((k : ℝ) / 2) * Real.log r
  have hB_nonneg : 0 ≤ B := by
    have hlog_nonneg : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
    positivity
  have hram : chromaticDiamRamsey r k ≤ Nat.floor B := by
    rw [chromaticDiamRamsey_le_iff]
    intro C
    obtain ⟨i, d, hd, hsub⟩ :=
      exists_highChromatic_smallDiam_of_edgeLabeling hr hk hδ_pos hδ_le hn C
    rw [hδ_rpow] at hd
    exact ⟨i, hsub.mono (Nat.le_floor hd)⟩
  exact (Nat.cast_le.mpr hram).trans (Nat.floor_le hB_nonneg)

/-- Existential-constant form of `chromaticDiamRamsey_upper_bound`. -/
theorem chromaticDiamRamsey_upper_bound_exists :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ r : ℕ, 2 ≤ r → ∀ k : ℕ, 1 ≤ k →
      (chromaticDiamRamsey r k : ℝ) ≤
        C₀ * (k : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ ((k : ℝ) / 2) * Real.log r :=
  ⟨10, by norm_num, fun _ hr _ hk ↦ chromaticDiamRamsey_upper_bound hr hk⟩

/-- Asymptotic upper bound: for each fixed integer `r ≥ 2`,
`L_r(k) = O(k^(3/2) * r^(k/2))` as `k → ∞`. -/
theorem chromaticDiamRamsey_isBigO {r : ℕ} (hr : 2 ≤ r) :
    (fun k : ℕ ↦ (chromaticDiamRamsey r k : ℝ)) =O[Filter.atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ ((k : ℝ) / 2) := by
  refine Asymptotics.IsBigO.of_bound (10 * Real.log r) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have h1 : ‖(chromaticDiamRamsey r k : ℝ)‖ = (chromaticDiamRamsey r k : ℝ) :=
    Real.norm_of_nonneg (Nat.cast_nonneg _)
  have h2 : ‖(k : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ ((k : ℝ) / 2)‖ =
      (k : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ ((k : ℝ) / 2) :=
    Real.norm_of_nonneg (by positivity)
  rw [h1, h2]
  calc (chromaticDiamRamsey r k : ℝ)
    _ ≤ 10 * (k : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ ((k : ℝ) / 2) * Real.log r :=
      chromaticDiamRamsey_upper_bound hr hk
    _ = 10 * Real.log r * ((k : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ ((k : ℝ) / 2)) := by ring

end MainUpperBounds

end Papers.arxiv_2609_17773
