module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06755.GowersHatami
public import Papers.arxiv_2610_06755.VectorRigidity
public import TauCeti.LinearAlgebra.CliffordAlgebra.MonomialGroup.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite Clifford Group, Ordered Majorana Monomials, and Irreducible Spinor Representations

This module formalizes the canonical Majorana quantum strategy for the even-dimensional
Grothendieck game, the orthogonal basis of ordered Majorana monomials in
$\mathrm{M}_{2^m}(\mathbb{C})$, a general irreducibility criterion for matrix group
representations, and the finite Clifford group $C_n$ together with its normal form, Majorana
irreducible representations $\lambda, \lambda^\star$, and characters from *The Grothendieck Game
and Self-Testing Continuous Groups* (arXiv:2610.06755v1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_06755.majoranaQuantumStrategy`,
  `Papers.arxiv_2610_06755.majoranaQuantumStrategy_corr`,
  `Papers.arxiv_2610_06755.grothendieckGame_quantumBias_majoranaQuantumStrategy`,
  `Papers.arxiv_2610_06755.isEpsOptimalQuantum_zero_majoranaQuantumStrategy`.
* `Papers.arxiv_2610_06755.majoranaSubsetMat`,
  `Papers.arxiv_2610_06755.majoranaMat_mul_majoranaSubsetMat`,
  `Papers.arxiv_2610_06755.majoranaSubsetMat_mul_majoranaMat`,
  `Papers.arxiv_2610_06755.sum_majoranaMat_mul_majoranaSubsetMat_mul`,
  `Papers.arxiv_2610_06755.majoranaSubsetMat_trace_of_nonempty`,
  `Papers.arxiv_2610_06755.majoranaSubsetMat_conjTranspose_mul_trace`,
  `Papers.arxiv_2610_06755.linearIndependent_majoranaSubsetMat`,
  `Papers.arxiv_2610_06755.span_majoranaSubsetMat_eq_top`.
* `Papers.arxiv_2610_06755.isIrreducible_matrixRepresentation_of_span_eq_top`.
* `Papers.arxiv_2610_06755.cliffordQuadForm`, `Papers.arxiv_2610_06755.CliffordGroupFin`,
  `Papers.arxiv_2610_06755.cliffordGroupFinEquivMonomialGroup`,
  `Papers.arxiv_2610_06755.cliffordJ`, `Papers.arxiv_2610_06755.cliffordGen`,
  `Papers.arxiv_2610_06755.cliffordNormalFormEquiv`,
  `Papers.arxiv_2610_06755.card_cliffordGroupFin`,
  `Papers.arxiv_2610_06755.cliffordNormalFormEquiv_mul_cliffordGen`.
* `Papers.arxiv_2610_06755.majoranaCliffordAlgHom`,
  `Papers.arxiv_2610_06755.majoranaCliffordRep`,
  `Papers.arxiv_2610_06755.majoranaCliffordDualRep`,
  `Papers.arxiv_2610_06755.isIrreducible_majoranaCliffordRep`,
  `Papers.arxiv_2610_06755.isIrreducible_majoranaCliffordDualRep`,
  `Papers.arxiv_2610_06755.majoranaCliffordRep_trace`,
  `Papers.arxiv_2610_06755.majoranaCliffordDualRep_trace`,
  `Papers.arxiv_2610_06755.majoranaCliffordRep_char_proj`,
  `Papers.arxiv_2610_06755.majoranaCliffordDualRep_char_proj`.

## Source correspondence

* `intro.tex` (lines 23–26, 70–79) and
  `self-testing.tex` (lines 4–5): `majoranaQuantumStrategy`,
  `majoranaQuantumStrategy_corr`, `grothendieckGame_quantumBias_majoranaQuantumStrategy`,
  `isEpsOptimalQuantum_zero_majoranaQuantumStrategy`.
* `self-testing.tex` (lines 200–250, 302–305, 365–386):
  , , .

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace Kronecker symmDiff

namespace Papers.arxiv_2610_06755

attribute [local instance] ClassicalStrategy.isProb
/-! ### 1. Ideal Majorana Quantum Strategy -/

private lemma matrix_map_star_one {d : Type*} [DecidableEq d] :
    (1 : Matrix d d ℂ).map star = 1 := by
  ext a b; by_cases h : a = b; · { subst h; simp }; · simp [h]

private lemma matrix_map_star_neg_one {d : Type*} [DecidableEq d] :
    (-1 : Matrix d d ℂ).map star = -1 := by
  ext a b; by_cases h : a = b; · { subst h; simp }; · simp [h]

private lemma matrix_map_star_mul {d : Type*} [Fintype d] (M N : Matrix d d ℂ) :
    M.map star * N.map star = (M * N).map star := by ext a b; simp [Matrix.mul_apply]

private lemma matrix_map_star_isHermitian {d : Type*} {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    (M.map star).IsHermitian := by
  ext a b; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_star]
  exact (congrFun (congrFun hM b) a).symm

private lemma complex_coe_smul_matrix {d : Type*} (r : ℝ) (M : Matrix d d ℂ) :
    (r : ℂ) • M = r • M := by ext a b; simp [Complex.real_smul]

private lemma measurable_majoranaVec_sphere (m : ℕ) :
    Measurable (fun x : Sphere (2 * m) ↦
      majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m)))) := by
  rw [Matrix.measurable_iff]; intro a b
  simp only [majoranaVec_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (Complex.continuous_ofReal.measurable.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin (2 * m) ↦ ℝ) i).measurable.comp
        measurable_subtype_coe)).mul measurable_const

/-- The canonical Majorana quantum strategy $(|\psi^+_{2^m}\rangle, \gamma(x),
\overline{\gamma(y)})$ for the Grothendieck game $G_{2m}$ on $S^{2m-1} \times S^{2m-1}$. -/
noncomputable def majoranaQuantumStrategy (m : ℕ) :
    QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) (Fin m → Bool) (Fin m → Bool) where
  ψ := maxEntangledState m
  norm_ψ := norm_maxEntangledState m
  A x := majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m)))
  B y := (majoranaVec m (y : EuclideanSpace ℝ (Fin (2 * m)))).map star
  measurable_A := measurable_majoranaVec_sphere m
  measurable_B := Matrix.measurable_iff.mpr fun _ _ ↦
    continuous_star.measurable.comp ((measurable_majoranaVec_sphere m).eval_matrix)
  isHermitian_A x := majoranaVec_isHermitian m (x : EuclideanSpace ℝ (Fin (2 * m)))
  sq_A x := majoranaVec_mul_self_of_mem_sphere m x
  isHermitian_B y :=
    matrix_map_star_isHermitian (majoranaVec_isHermitian m (y : EuclideanSpace ℝ (Fin (2 * m))))
  sq_B y := by rw [matrix_map_star_mul, majoranaVec_mul_self_of_mem_sphere, matrix_map_star_one]

/-- Shared bipartite state of `majoranaQuantumStrategy m`. -/
@[simp, grind =]
theorem majoranaQuantumStrategy_ψ (m : ℕ) :
    (majoranaQuantumStrategy m).ψ = maxEntangledState m := by rfl

/-- Alice's observable in `majoranaQuantumStrategy m`. -/
@[simp, grind =]
theorem majoranaQuantumStrategy_A (m : ℕ) (x : Sphere (2 * m)) :
    (majoranaQuantumStrategy m).A x = majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) := by rfl

/-- Bob's observable in `majoranaQuantumStrategy m`. -/
@[simp, grind =]
theorem majoranaQuantumStrategy_B (m : ℕ) (y : Sphere (2 * m)) :
    (majoranaQuantumStrategy m).B y =
      (majoranaVec m (y : EuclideanSpace ℝ (Fin (2 * m)))).map star := by rfl

/-- Pointwise correlation $\langle x, y \rangle_{\mathbb{R}}$ of `majoranaQuantumStrategy m`. -/
@[grind =]
theorem majoranaQuantumStrategy_corr (m : ℕ) (x y : Sphere (2 * m)) :
    (majoranaQuantumStrategy m).corr x y =
      ⟪(x : EuclideanSpace ℝ (Fin (2 * m))), (y : EuclideanSpace ℝ (Fin (2 * m)))⟫_ℝ := by
  rw [QuantumStrategy.corr_apply, majoranaQuantumStrategy_ψ, majoranaQuantumStrategy_A,
    majoranaQuantumStrategy_B, inner_maxEntangledState_majoranaVec, Complex.ofReal_re]

/-- For $m \ge 1$, `majoranaQuantumStrategy m` achieves bias $\frac{1}{2m z_{2m}}$ in $G_{2m}$. -/
theorem grothendieckGame_quantumBias_majoranaQuantumStrategy {m : ℕ} (hm : 1 ≤ m) :
    (grothendieckGame (2 * m) (by omega)).quantumBias (majoranaQuantumStrategy m) =
      1 / (((2 * m : ℕ) : ℝ) * zConst (2 * m)) := by
  have h2m : 1 ≤ 2 * m := by omega
  rw [grothendieckGame_quantumBias_eq (2 * m) h2m]; simp_rw [majoranaQuantumStrategy_corr]
  rw [← vectorBias_idVectorStrategy h2m, grothendieckGame_vectorBias_eq (2 * m) h2m]; rfl

/-- For $m \ge 1$, `majoranaQuantumStrategy m` is $0$-optimal for $G_{2m}$. -/
theorem isEpsOptimalQuantum_zero_majoranaQuantumStrategy {m : ℕ} (hm : 1 ≤ m) :
    (grothendieckGame (2 * m) (by omega)).IsEpsOptimalQuantum 0 (majoranaQuantumStrategy m) := by
  rw [XORGame.isEpsOptimalQuantum_iff, sub_zero, one_mul,
    grothendieckGame_optQuantumBias (by omega),
    grothendieckGame_quantumBias_majoranaQuantumStrategy hm]

/-! ### 2. Euclidean Clifford Algebra Infrastructure -/

/-- The standard Euclidean quadratic form $Q_n(v) = \sum_{i=1}^n v_i^2$ on $\mathbb{R}^n$. -/
noncomputable def cliffordQuadForm (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (1 : Fin n → ℝ)

/-- Evaluation of `cliffordQuadForm n` on $v : \mathrm{Fin}\,n \to \mathbb{R}$. -/
@[simp, grind =]
theorem cliffordQuadForm_apply (n : ℕ) (v : Fin n → ℝ) :
    cliffordQuadForm n v = ∑ i : Fin n, v i * v i := by
  simp [cliffordQuadForm, QuadraticMap.weightedSumSquares_apply]

private lemma cliffordQuadForm_basisFun (n : ℕ) (i : Fin n) :
    cliffordQuadForm n (Pi.basisFun ℝ (Fin n) i) = 1 := by
  rw [cliffordQuadForm_apply, Pi.basisFun_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma cliffordQuadForm_basisFun_pm (n : ℕ) (i : Fin n) :
    cliffordQuadForm n (Pi.basisFun ℝ (Fin n) i) = 1 ∨
      cliffordQuadForm n (Pi.basisFun ℝ (Fin n) i) = -1 := Or.inl (cliffordQuadForm_basisFun n i)

private lemma isOrtho_cliffordQuadForm_basisFun (n : ℕ) :
    (QuadraticMap.associated (cliffordQuadForm n)).IsOrthoᵢ (Pi.basisFun ℝ (Fin n)) := by
  rw [LinearMap.isOrthoᵢ_def]; intro i j hij
  rw [QuadraticMap.associated_isOrtho, QuadraticMap.IsOrtho, cliffordQuadForm_apply,
    cliffordQuadForm_apply, cliffordQuadForm_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.add_apply, Pi.basisFun_apply]
  by_cases hki : k = i
  · subst hki; simp [Pi.single_eq_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Pi.single_eq_of_ne hij.symm]
    · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]

private lemma symmDiff_singleton_eq {α : Type*} [DecidableEq α] (S : Finset α) (i : α) :
    S ∆ {i} = if i ∈ S then S.erase i else insert i S := by
  ext x; by_cases hi : i ∈ S <;> simp [Finset.mem_symmDiff, hi] <;> grind

private lemma card_filter_lt_add_gt {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (S.filter (· < i)).card + (S.filter (i < ·)).card = (S.erase i).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
  congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun h ↦ h.elim (fun ⟨hj, hlt⟩ ↦ ⟨hlt.ne, hj⟩) (fun ⟨hj, hgt⟩ ↦ ⟨hgt.ne', hj⟩),
    fun ⟨hne, hj⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨hj, ·⟩) (⟨hj, ·⟩)⟩

private lemma neg_one_pow_cancel_left {R : Type*} [CommRing R] (a b : ℕ) :
    (-1 : R) ^ (a + b) * (-1 : R) ^ a = (-1 : R) ^ b := by
  calc (-1 : R) ^ (a + b) * (-1 : R) ^ a
      = ((-1 : R) ^ a * (-1 : R) ^ a) * (-1 : R) ^ b := by rw [pow_add]; ring
    _ = (-1 : R) ^ b := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma cliffordBasis_ι_mul (n : ℕ) (i : Fin n) (S : Finset (Fin n)) :
    CliffordAlgebra.ι (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n) i) *
        CliffordAlgebra.basis (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n)) S =
      ((-1 : ℝ) ^ (S.filter (· < i)).card) •
        CliffordAlgebra.basis (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n))
          (if i ∈ S then S.erase i else insert i S) := by
  rw [CliffordAlgebra.ι_mul_basis (isOrtho_cliffordQuadForm_basisFun n) i S,
    cliffordQuadForm_basisFun, ite_self, mul_one, symmDiff_singleton_eq]

private lemma cliffordBasis_mul_ι (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    CliffordAlgebra.basis (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n)) S *
        CliffordAlgebra.ι (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n) i) =
      ((-1 : ℝ) ^ (S.filter (i < ·)).card) •
        CliffordAlgebra.basis (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n))
          (if i ∈ S then S.erase i else insert i S) := by
  by_cases hi : i ∈ S
  · rw [CliffordAlgebra.basis_mul_ι_of_mem (isOrtho_cliffordQuadForm_basisFun n) hi,
      cliffordBasis_ι_mul, smul_smul, ← Finset.card_erase_of_mem hi, ← card_filter_lt_add_gt,
      neg_one_pow_cancel_left]
  · rw [CliffordAlgebra.basis_mul_ι_of_notMem (isOrtho_cliffordQuadForm_basisFun n) hi,
      cliffordBasis_ι_mul, smul_smul, ← Finset.erase_eq_of_notMem hi, ← card_filter_lt_add_gt,
      Finset.erase_eq_of_notMem hi, neg_one_pow_cancel_left]

private lemma list_filter_map_prod {α M : Type*} [Monoid M] (L : List α) (p : α → Bool)
    (f : α → M) : ((L.filter p).map f).prod = (L.map fun x ↦ if p x then f x else 1).prod := by
  induction L with
  | nil => rfl
  | cons x xs ih => cases hpx : p x <;> simp [hpx, ih]

private lemma finset_sort_filter_eq_finRange_filter (n : ℕ) (a : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n ↦ a i = true).sort (· ≤ ·) = (List.finRange n).filter a := by
  have hfin : ((List.finRange n).filter a).toFinset =
      Finset.univ.filter fun i : Fin n ↦ a i = true := by ext i; simp
  rw [← hfin]
  exact (List.toFinset_sort (· ≤ ·) ((List.nodup_finRange n).filter a)).mpr
    (((List.pairwise_lt_finRange n).filter a).imp le_of_lt)

/-- The Clifford algebra homomorphism $\pi : \mathrm{Cl}_{2m}(\mathbb{R}) \to
\mathrm{M}_{2^m}(\mathbb{C})$ sending $v \in \mathbb{R}^{2m}$ to $\gamma(v)$. -/
noncomputable def majoranaCliffordAlgHom (m : ℕ) :
    CliffordAlgebra (cliffordQuadForm (2 * m)) →ₐ[ℝ] Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  CliffordAlgebra.lift (cliffordQuadForm (2 * m))
    ⟨{ toFun := fun v ↦ majoranaVec m (WithLp.toLp 2 v)
       map_add' := fun u v ↦ by
         simp only [majoranaVec_def, Pi.add_apply, Complex.ofReal_add, add_smul,
           Finset.sum_add_distrib]
       map_smul' := fun r v ↦ by
         simp only [majoranaVec_def, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
           RingHom.id_apply, Finset.smul_sum]
         exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul, complex_coe_smul_matrix] },
     fun v ↦ by
       rw [LinearMap.coe_mk, AddHom.coe_mk, majoranaVec_mul_self, Algebra.algebraMap_eq_smul_one]
       have hnorm : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (2 * m)))‖ ^ 2 =
           cliffordQuadForm (2 * m) v := by
         rw [EuclideanSpace.norm_sq_eq, cliffordQuadForm_apply]
         exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
       rw [hnorm, complex_coe_smul_matrix]⟩

/-- Action of `majoranaCliffordAlgHom m` on Clifford vector generators $\iota(v)$. -/
@[simp, grind =]
theorem majoranaCliffordAlgHom_ι (m : ℕ) (v : Fin (2 * m) → ℝ) :
    majoranaCliffordAlgHom m (CliffordAlgebra.ι (cliffordQuadForm (2 * m)) v) =
      majoranaVec m (WithLp.toLp 2 v) := CliffordAlgebra.lift_ι_apply _ _ v

private lemma majoranaCliffordAlgHom_ι_basisFun (m : ℕ) (i : Fin (2 * m)) :
    majoranaCliffordAlgHom m
        (CliffordAlgebra.ι (cliffordQuadForm (2 * m)) (Pi.basisFun ℝ (Fin (2 * m)) i)) =
      majoranaMat m i := by
  rw [majoranaCliffordAlgHom_ι, majoranaVec_def, Finset.sum_eq_single i]
  · simp [Pi.basisFun_apply]
  · intro j _ hji; simp [Pi.basisFun_apply, Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma majoranaCliffordAlgHom_real_smul (m : ℕ) (r : ℝ)
    (x : CliffordAlgebra (cliffordQuadForm (2 * m))) :
    majoranaCliffordAlgHom m (r • x) = (r : ℂ) • majoranaCliffordAlgHom m x := by
  rw [map_smul, complex_coe_smul_matrix]

/-! ### 3. Ordered Majorana Monomials -/

/-- The ordered Majorana monomial matrix $\gamma_S = \prod_{i \in S} \gamma_i \in
\mathrm{M}_{2^m}(\mathbb{C})$ for $S \subseteq \mathrm{Fin}(2m)$, with $\gamma_\emptyset = I$. -/
noncomputable def majoranaSubsetMat (m : ℕ) (S : Finset (Fin (2 * m))) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ := ((S.sort (· ≤ ·)).map (majoranaMat m)).prod

/-- Definitional expansion of `majoranaSubsetMat`. -/
theorem majoranaSubsetMat_def (m : ℕ) (S : Finset (Fin (2 * m))) :
    majoranaSubsetMat m S = ((S.sort (· ≤ ·)).map (majoranaMat m)).prod := by rfl

private lemma majoranaCliffordAlgHom_basis (m : ℕ) (S : Finset (Fin (2 * m))) :
    majoranaCliffordAlgHom m
        (CliffordAlgebra.basis (cliffordQuadForm (2 * m)) (Pi.basisFun ℝ (Fin (2 * m))) S) =
      majoranaSubsetMat m S := by
  rw [CliffordAlgebra.basis_eq_prod_map_sort (isOrtho_cliffordQuadForm_basisFun (2 * m)),
    map_list_prod, List.map_map, List.map_map, majoranaSubsetMat_def]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ majoranaCliffordAlgHom_ι_basisFun m i)

/-- The empty Majorana monomial is the identity matrix: $\gamma_\emptyset = I$. -/
@[simp, grind =]
theorem majoranaSubsetMat_empty (m : ℕ) : majoranaSubsetMat m ∅ = 1 := by
  simp [majoranaSubsetMat_def]

/-- A singleton Majorana monomial equals the generator $\gamma_i$: $\gamma_{\{i\}} = \gamma_i$. -/
@[simp, grind =]
theorem majoranaSubsetMat_singleton (m : ℕ) (i : Fin (2 * m)) :
    majoranaSubsetMat m {i} = majoranaMat m i := by simp [majoranaSubsetMat_def]

/-- Expressing $\gamma_{\{i : a_i = 1\}}$ as the ordered product $\gamma_1^{a_1} \cdots
\gamma_{2m}^{a_{2m}}$. -/
theorem majoranaSubsetMat_filter_eq_ofFn_prod (m : ℕ) (a : Fin (2 * m) → Bool) :
    majoranaSubsetMat m (Finset.univ.filter fun i ↦ a i = true) =
      (List.ofFn fun i : Fin (2 * m) ↦ if a i then majoranaMat m i else 1).prod := by
  rw [majoranaSubsetMat_def, finset_sort_filter_eq_finRange_filter, list_filter_map_prod,
    List.ofFn_eq_map]

/-- Every ordered Majorana monomial $\gamma_S$ is unitary. -/
theorem majoranaSubsetMat_mem_unitaryGroup (m : ℕ) (S : Finset (Fin (2 * m))) :
    majoranaSubsetMat m S ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ := by
  rw [majoranaSubsetMat_def]; refine Submonoid.list_prod_mem _ fun M hM ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hM
  exact ((mem_unitaryGroup_and_sq_eq_one_iff_isHermitian_and_sq_eq_one _).mpr
    ⟨majoranaMat_isHermitian m i, majoranaMat_mul_self m i⟩).1

/-- Left generator product: $\gamma_i \gamma_S = (-1)^{|\{j \in S : j < i\}|}
\gamma_{S \triangle \{i\}}$. -/
theorem majoranaMat_mul_majoranaSubsetMat (m : ℕ) (i : Fin (2 * m)) (S : Finset (Fin (2 * m))) :
    majoranaMat m i * majoranaSubsetMat m S =
      ((-1 : ℂ) ^ (S.filter (· < i)).card) •
        majoranaSubsetMat m (if i ∈ S then S.erase i else insert i S) := by
  rw [← majoranaCliffordAlgHom_ι_basisFun m i, ← majoranaCliffordAlgHom_basis m S, ← map_mul,
    cliffordBasis_ι_mul, majoranaCliffordAlgHom_real_smul, majoranaCliffordAlgHom_basis]
  push_cast; rfl

/-- Right generator product: $\gamma_S \gamma_i = (-1)^{|\{j \in S : i < j\}|}
\gamma_{S \triangle \{i\}}$. -/
theorem majoranaSubsetMat_mul_majoranaMat (m : ℕ) (S : Finset (Fin (2 * m))) (i : Fin (2 * m)) :
    majoranaSubsetMat m S * majoranaMat m i =
      ((-1 : ℂ) ^ (S.filter (i < ·)).card) •
        majoranaSubsetMat m (if i ∈ S then S.erase i else insert i S) := by
  rw [← majoranaCliffordAlgHom_ι_basisFun m i, ← majoranaCliffordAlgHom_basis m S, ← map_mul,
    cliffordBasis_mul_ι, majoranaCliffordAlgHom_real_smul, majoranaCliffordAlgHom_basis]
  push_cast; rfl

/-- Single-generator conjugation $\gamma_i \gamma_S \gamma_i = \mp (-1)^{|S|} \gamma_S$. -/
theorem majoranaMat_mul_majoranaSubsetMat_mul (m : ℕ) (i : Fin (2 * m))
    (S : Finset (Fin (2 * m))) :
    majoranaMat m i * majoranaSubsetMat m S * majoranaMat m i =
      (if i ∈ S then -((-1 : ℂ) ^ S.card) else (-1 : ℂ) ^ S.card) • majoranaSubsetMat m S := by
  rw [mul_assoc, ← majoranaCliffordAlgHom_ι_basisFun m i, ← majoranaCliffordAlgHom_basis m S]
  by_cases hi : i ∈ S
  · have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, hi⟩
    have hpow : ((-1 : ℂ) ^ (S.card - 1)) = -((-1 : ℂ) ^ S.card) := by
      have hcard : S.card = (S.card - 1) + 1 := by omega
      nth_rw 2 [hcard]; rw [pow_succ, mul_neg_one, neg_neg]
    simp only [hi, ↓reduceIte]
    rw [← map_mul (majoranaCliffordAlgHom m),
      CliffordAlgebra.basis_mul_ι_of_mem (isOrtho_cliffordQuadForm_basisFun (2 * m)) hi,
      majoranaCliffordAlgHom_real_smul, map_mul, majoranaCliffordAlgHom_ι_basisFun,
      majoranaCliffordAlgHom_basis, mul_smul_comm, ← mul_assoc, majoranaMat_mul_self, one_mul]
    push_cast; rw [hpow]
  · simp only [hi, ↓reduceIte]
    rw [← map_mul (majoranaCliffordAlgHom m),
      CliffordAlgebra.basis_mul_ι_of_notMem (isOrtho_cliffordQuadForm_basisFun (2 * m)) hi,
      majoranaCliffordAlgHom_real_smul, map_mul, majoranaCliffordAlgHom_ι_basisFun,
      majoranaCliffordAlgHom_basis, mul_smul_comm, ← mul_assoc, majoranaMat_mul_self, one_mul]
    push_cast; rfl

/-- Summed generator conjugation: $\sum_{i=1}^{2m} \gamma_i \gamma_S \gamma_i = (-1)^{|S|}
(2m - 2|S|) \gamma_S$. -/
theorem sum_majoranaMat_mul_majoranaSubsetMat_mul (m : ℕ) (S : Finset (Fin (2 * m))) :
    (∑ i : Fin (2 * m), majoranaMat m i * majoranaSubsetMat m S * majoranaMat m i) =
      ((-1 : ℂ) ^ S.card * ((2 * m : ℂ) - 2 * (S.card : ℂ))) • majoranaSubsetMat m S := by
  simp_rw [majoranaMat_mul_majoranaSubsetMat_mul, ← Finset.sum_smul]; congr 1
  have hterm (i : Fin (2 * m)) :
      (if i ∈ S then -((-1 : ℂ) ^ S.card) else (-1 : ℂ) ^ S.card) =
        (-1 : ℂ) ^ S.card - if i ∈ S then 2 * (-1 : ℂ) ^ S.card else 0 := by split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  push_cast; ring

/-- Every nonempty ordered Majorana monomial has trace zero: $\mathrm{tr}(\gamma_S) = 0$. -/
theorem majoranaSubsetMat_trace_of_nonempty {m : ℕ} {S : Finset (Fin (2 * m))} (hS : S.Nonempty) :
    (majoranaSubsetMat m S).trace = 0 := by
  have hconj (j : Fin (2 * m)) :
      (majoranaMat m j * majoranaSubsetMat m S * majoranaMat m j).trace =
        (majoranaSubsetMat m S).trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, majoranaMat_mul_self, one_mul]
  rcases Nat.even_or_odd S.card with heven | hodd
  · obtain ⟨j, hj⟩ := hS; have h1 := hconj j
    rw [majoranaMat_mul_majoranaSubsetMat_mul] at h1
    simp only [hj, ↓reduceIte, heven.neg_one_pow, neg_one_smul, Matrix.trace_neg] at h1
    linear_combination -h1 / 2
  · have hne : S ≠ Finset.univ := fun huniv ↦ by
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hodd
      exact (Nat.not_odd_iff_even.mpr (even_two_mul m)) hodd
    obtain ⟨j, hj⟩ : ∃ j : Fin (2 * m), j ∉ S := by
      by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
    have h1 := hconj j; rw [majoranaMat_mul_majoranaSubsetMat_mul] at h1
    simp only [hj, ↓reduceIte, hodd.neg_one_pow, neg_one_smul, Matrix.trace_neg] at h1
    linear_combination -h1 / 2

/-- Trace of an ordered Majorana monomial: $\mathrm{tr}(\gamma_S) = 2^m \delta_{S, \emptyset}$. -/
theorem majoranaSubsetMat_trace (m : ℕ) (S : Finset (Fin (2 * m))) :
    (majoranaSubsetMat m S).trace = if S = ∅ then (2 ^ m : ℂ) else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp [Matrix.trace_one, Fintype.card_bool]
  · simp only [hS, ↓reduceIte]
    exact majoranaSubsetMat_trace_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hS)

private lemma majoranaSubsetMat_conjTranspose_eq_or_neg (m : ℕ) (S : Finset (Fin (2 * m))) :
    (majoranaSubsetMat m S)ᴴ = majoranaSubsetMat m S ∨
      (majoranaSubsetMat m S)ᴴ = -majoranaSubsetMat m S := by
  have hunit : (majoranaSubsetMat m S)ᴴ * majoranaSubsetMat m S = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (majoranaSubsetMat_mem_unitaryGroup m S)
  rcases CliffordAlgebra.basis_mul_self_eq_or (isOrtho_cliffordQuadForm_basisFun (2 * m))
      (cliffordQuadForm_basisFun_pm (2 * m)) S with h | h
  · have hm := congrArg (majoranaCliffordAlgHom m) h
    rw [map_mul, majoranaCliffordAlgHom_basis, map_one] at hm
    left; rw [← Matrix.mul_one (majoranaSubsetMat m S)ᴴ, ← hm, ← Matrix.mul_assoc, hunit,
      Matrix.one_mul]
  · have hm := congrArg (majoranaCliffordAlgHom m) h
    rw [map_mul, majoranaCliffordAlgHom_basis, map_neg, map_one] at hm
    right; rw [← Matrix.mul_one (majoranaSubsetMat m S)ᴴ, ← neg_neg (1 : Matrix _ _ ℂ), ← hm,
      Matrix.mul_neg, ← Matrix.mul_assoc, hunit, Matrix.one_mul]

private lemma majoranaSubsetMat_mul_eq_or_neg (m : ℕ) (S T : Finset (Fin (2 * m))) :
    majoranaSubsetMat m S * majoranaSubsetMat m T = majoranaSubsetMat m (S ∆ T) ∨
      majoranaSubsetMat m S * majoranaSubsetMat m T = -majoranaSubsetMat m (S ∆ T) := by
  rcases CliffordAlgebra.basis_mul_basis_eq_or (isOrtho_cliffordQuadForm_basisFun (2 * m))
      (cliffordQuadForm_basisFun_pm (2 * m)) S T with h | h
  · left; have hm := congrArg (majoranaCliffordAlgHom m) h
    rwa [map_mul, majoranaCliffordAlgHom_basis, majoranaCliffordAlgHom_basis,
      majoranaCliffordAlgHom_basis] at hm
  · right; have hm := congrArg (majoranaCliffordAlgHom m) h
    rwa [map_mul, majoranaCliffordAlgHom_basis, majoranaCliffordAlgHom_basis, map_neg,
      majoranaCliffordAlgHom_basis] at hm

/-- Hilbert–Schmidt trace orthogonality $\mathrm{tr}(\gamma_S^\dagger \gamma_T) = 2^m
\delta_{S, T}$. -/
theorem majoranaSubsetMat_conjTranspose_mul_trace (m : ℕ) (S T : Finset (Fin (2 * m))) :
    ((majoranaSubsetMat m S)ᴴ * majoranaSubsetMat m T).trace =
      if S = T then (2 ^ m : ℂ) else 0 := by
  by_cases hST : S = T
  · subst hST
    have hu : (majoranaSubsetMat m S)ᴴ * majoranaSubsetMat m S = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (majoranaSubsetMat_mem_unitaryGroup m S)
    simp [hu, Matrix.trace_one, Fintype.card_bool]
  · simp only [hST, ↓reduceIte]
    have hne : (S ∆ T).Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rw [← Finset.bot_eq_empty]; exact mt symmDiff_eq_bot.mp hST)
    have htr0 := majoranaSubsetMat_trace_of_nonempty hne
    rcases majoranaSubsetMat_conjTranspose_eq_or_neg m S with hS | hS <;>
      rcases majoranaSubsetMat_mul_eq_or_neg m S T with hmul | hmul <;> simp [hS, hmul, htr0]

/-- Linear independence of the ordered Majorana monomials $(\gamma_S)_{S \subseteq
\mathrm{Fin}(2m)}$ over $\mathbb{C}$. -/
theorem linearIndependent_majoranaSubsetMat (m : ℕ) :
    LinearIndependent ℂ (majoranaSubsetMat m) := by
  rw [Fintype.linearIndependent_iff]; intro c hc T
  have htr : ((majoranaSubsetMat m T)ᴴ * ∑ S, c S • majoranaSubsetMat m S).trace = 0 := by
    rw [hc, Matrix.mul_zero, Matrix.trace_zero]
  rw [Matrix.mul_sum, Matrix.trace_sum] at htr
  have hsum : (∑ S : Finset (Fin (2 * m)),
      ((majoranaSubsetMat m T)ᴴ * (c S • majoranaSubsetMat m S)).trace) = c T * (2 ^ m : ℂ) := by
    rw [Finset.sum_eq_single T]
    · rw [Matrix.mul_smul, Matrix.trace_smul, majoranaSubsetMat_conjTranspose_mul_trace]
      simp [smul_eq_mul]
    · intro S _ hST
      rw [Matrix.mul_smul, Matrix.trace_smul, majoranaSubsetMat_conjTranspose_mul_trace]
      simp [hST.symm]
    · intro hT; exact (hT (Finset.mem_univ T)).elim
  rw [hsum] at htr; exact (mul_eq_zero.mp htr).resolve_right (pow_ne_zero m two_ne_zero)

/-- The ordered Majorana monomials $(\gamma_S)_{S \subseteq \mathrm{Fin}(2m)}$ span
$\mathrm{M}_{2^m}(\mathbb{C})$. -/
theorem span_majoranaSubsetMat_eq_top (m : ℕ) :
    Submodule.span ℂ (Set.range (majoranaSubsetMat m)) = ⊤ := by
  refine (linearIndependent_majoranaSubsetMat m).span_eq_top_of_card_eq_finrank ?_
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, two_mul, pow_add]

/-! ### 4. Irreducibility Criterion for Matrix Representations -/

/-- Any matrix group representation $\rho : G \to \mathrm{M}_d(\mathbb{C})$ on a nonempty finite
index type $d$ whose image spans $\mathrm{M}_d(\mathbb{C})$ over $\mathbb{C}$ is irreducible. -/
theorem isIrreducible_matrixRepresentation_of_span_eq_top {G d : Type*} [Group G]
    [Fintype d] [DecidableEq d] [Nonempty d] {ρ : G →* Matrix d d ℂ}
    (hspan : Submodule.span ℂ (Set.range ρ) = ⊤) : (matrixRepresentation ρ).IsIrreducible := by
  have : Nontrivial (Subrepresentation (matrixRepresentation ρ)) := by
    refine ⟨⟨⊥, ⊤, fun hbot ↦ ?_⟩⟩; obtain ⟨i₀⟩ := ‹Nonempty d›
    have hmem : (EuclideanSpace.single i₀ (1 : ℂ)) ∈
        (⊤ : Subrepresentation (matrixRepresentation ρ)).toSubmodule := Submodule.mem_top
    rw [← hbot] at hmem
    have h1 := congrArg (fun u ↦ u.ofLp i₀) ((Submodule.mem_bot ℂ).mp hmem); simp at h1
  refine IsSimpleOrder.mk fun W ↦ ?_
  by_cases hW : W.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hW)
  · right; apply Subrepresentation.toSubmodule_injective
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : d, v.ofLp j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv0 (by ext j; exact hall j)
    let ev : Matrix d d ℂ →ₗ[ℂ] EuclideanSpace ℂ d :=
      { toFun := fun M ↦ Matrix.toEuclideanLin M v
        map_add' := fun M N ↦ by simp [map_add]
        map_smul' := fun c M ↦ by simp [map_smul] }
    have hle : (⊤ : Submodule ℂ (Matrix d d ℂ)) ≤ W.toSubmodule.comap ev := by
      rw [← hspan, Submodule.span_le]; rintro _ ⟨g, rfl⟩; exact W.apply_mem_toSubmodule g hvW
    change W.toSubmodule = ⊤; rw [eq_top_iff]; intro w _
    let M : Matrix d d ℂ := Matrix.of fun i j ↦ if j = j₀ then w.ofLp i * (v.ofLp j₀)⁻¹ else 0
    have hMv : Matrix.toEuclideanLin M v = w := by
      ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact inv_mul_cancel_right₀ hj₀ (w.ofLp i)
    rw [← hMv]; exact hle Submodule.mem_top

/-! ### 5. Finite Clifford Group $C_n$ and Normal Form -/

/-- The finite Clifford group $C_n$ of order $2^{n+1}$ generated by $J = -1$ and $c_1, \dots, c_n$
inside $(\mathrm{Cl}_n(\mathbb{R}))^\times$. -/
def CliffordGroupFin (n : ℕ) : Type :=
  CliffordAlgebra.monomialGroup (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n))

noncomputable instance instGroupCliffordGroupFin (n : ℕ) : Group (CliffordGroupFin n) :=
  inferInstanceAs
    (Group (CliffordAlgebra.monomialGroup (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n))))

/-- Multiplicative isomorphism between `CliffordGroupFin n` and `CliffordAlgebra.monomialGroup`. -/
noncomputable def cliffordGroupFinEquivMonomialGroup (n : ℕ) :
    CliffordGroupFin n ≃*
      CliffordAlgebra.monomialGroup (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n)) := MulEquiv.refl _

/-- The central involution $J = -1$ of `CliffordGroupFin n`. -/
noncomputable def cliffordJ (n : ℕ) : CliffordGroupFin n :=
  CliffordAlgebra.monomialGroupEpsilon (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n))

private noncomputable def cliffordGenUnit (n : ℕ) (i : Fin n) :
    (CliffordAlgebra (cliffordQuadForm n))ˣ where
  val := CliffordAlgebra.ι (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n) i)
  inv := CliffordAlgebra.ι (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n) i)
  val_inv := by rw [CliffordAlgebra.ι_sq_scalar, cliffordQuadForm_basisFun, map_one]
  inv_val := by rw [CliffordAlgebra.ι_sq_scalar, cliffordQuadForm_basisFun, map_one]

/-- The $i$-th canonical generator $c_i$ of `CliffordGroupFin n`. -/
noncomputable def cliffordGen (n : ℕ) (i : Fin n) : CliffordGroupFin n :=
  ⟨cliffordGenUnit n i,
    CliffordAlgebra.mem_monomialGroup_of_val_eq_ι (Pi.basisFun ℝ (Fin n)) rfl⟩

private noncomputable def cliffordGroupValHom (n : ℕ) :
    CliffordGroupFin n →* CliffordAlgebra (cliffordQuadForm n) where
  toFun g := g.val.val
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma cliffordGroupValHom_injective (n : ℕ) : Function.Injective (cliffordGroupValHom n) :=
  fun _ _ h ↦ Subtype.ext (Units.ext h)

@[simp]
private lemma cliffordGroupValHom_cliffordJ (n : ℕ) : cliffordGroupValHom n (cliffordJ n) = -1 := by
  have h1 : cliffordGroupValHom n (cliffordJ n) =
      ((CliffordAlgebra.monomialGroupEpsilon (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n)) :
        (CliffordAlgebra (cliffordQuadForm n))ˣ) : CliffordAlgebra (cliffordQuadForm n)) := rfl
  rw [h1, CliffordAlgebra.coe_monomialGroupEpsilon, Units.val_neg, Units.val_one]

@[simp]
private lemma cliffordGroupValHom_cliffordGen (n : ℕ) (i : Fin n) :
    cliffordGroupValHom n (cliffordGen n i) =
      CliffordAlgebra.ι (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n) i) := by rfl

private def boolEquivIntUnits : Bool ≃ ℤˣ where
  toFun b := if b then -1 else 1
  invFun u := decide (u = -1)
  left_inv b := by cases b <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private def boolFunEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun a := Finset.univ.filter fun i ↦ a i = true
  invFun S i := decide (i ∈ S)
  left_inv a := by ext i; simp
  right_inv S := by ext i; simp

/-- The normal-form bijection $(a_0, a) \mapsto J^{a_0} c_1^{a_1} \cdots c_n^{a_n}$ onto $C_n$. -/
noncomputable def cliffordNormalFormEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ CliffordGroupFin n :=
  ((Equiv.prodComm Bool (Fin n → Bool)).trans
    ((boolFunEquivFinset n).prodCongr boolEquivIntUnits)).trans
    (CliffordAlgebra.monomialGroupEquiv (isOrtho_cliffordQuadForm_basisFun n)
      (cliffordQuadForm_basisFun_pm n))

noncomputable instance instFintypeCliffordGroupFin (n : ℕ) : Fintype (CliffordGroupFin n) :=
  Fintype.ofEquiv (Bool × (Fin n → Bool)) (cliffordNormalFormEquiv n)

noncomputable instance instDecidableEqCliffordGroupFin (n : ℕ) : DecidableEq (CliffordGroupFin n) :=
  Equiv.decidableEq (cliffordNormalFormEquiv n).symm

private lemma cliffordGroupValHom_cliffordNormalFormEquiv (n : ℕ) (a₀ : Bool) (a : Fin n → Bool) :
    cliffordGroupValHom n (cliffordNormalFormEquiv n (a₀, a)) =
      (if a₀ then (-1 : ℝ) else 1) •
        CliffordAlgebra.basis (cliffordQuadForm n) (Pi.basisFun ℝ (Fin n))
          (Finset.univ.filter fun i ↦ a i = true) := by
  have h1 : cliffordGroupValHom n (cliffordNormalFormEquiv n (a₀, a)) =
      ((CliffordAlgebra.monomialGroupEquiv (isOrtho_cliffordQuadForm_basisFun n)
        (cliffordQuadForm_basisFun_pm n)
          (Finset.univ.filter (fun i ↦ a i = true), if a₀ then (-1 : ℤˣ) else 1) :
            (CliffordAlgebra (cliffordQuadForm n))ˣ) : CliffordAlgebra (cliffordQuadForm n)) := rfl
  rw [h1, CliffordAlgebra.coe_monomialGroupEquiv_apply]; cases a₀ <;> simp

/-- The finite Clifford group $C_n$ has cardinality $2^{n+1}$. -/
theorem card_cliffordGroupFin (n : ℕ) : Fintype.card (CliffordGroupFin n) = 2 ^ (n + 1) := by
  rw [Fintype.card_congr (cliffordNormalFormEquiv n).symm, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ']

/-- The central element $J$ of $C_n$ satisfies $J^2 = 1$. -/
@[simp, grind =]
theorem cliffordJ_mul_self (n : ℕ) : cliffordJ n * cliffordJ n = 1 :=
  CliffordAlgebra.monomialGroupEpsilon_mul_self (Pi.basisFun ℝ (Fin n))

/-- The central element $J$ of $C_n$ is distinct from $1$. -/
theorem cliffordJ_ne_one (n : ℕ) : cliffordJ n ≠ 1 := by
  refine CliffordAlgebra.monomialGroupEpsilon_ne_one (Pi.basisFun ℝ (Fin n)) fun h2 ↦ ?_
  have htr : CliffordAlgebra.scalarTrace (cliffordQuadForm n) 2 = 0 := by rw [h2, map_zero]
  have htr2 : CliffordAlgebra.scalarTrace (cliffordQuadForm n) 2 = (2 : ℝ) :=
    CliffordAlgebra.scalarTrace_algebraMap 2
  linarith

/-- The element $J$ commutes with every element of `CliffordGroupFin n`. -/
theorem cliffordGroup_mul_cliffordJ {n : ℕ} (g : CliffordGroupFin n) :
    g * cliffordJ n = cliffordJ n * g :=
  Subgroup.mem_center_iff.mp
    (CliffordAlgebra.monomialGroupEpsilon_mem_center (Pi.basisFun ℝ (Fin n))) g

/-- Every generator $c_i$ of $C_n$ squares to $1$. -/
@[simp, grind =]
theorem cliffordGen_mul_self (n : ℕ) (i : Fin n) : cliffordGen n i * cliffordGen n i = 1 := by
  apply cliffordGroupValHom_injective
  rw [map_mul, map_one, cliffordGroupValHom_cliffordGen, CliffordAlgebra.ι_sq_scalar,
    cliffordQuadForm_basisFun, map_one]

/-- Distinct generators $c_i, c_j$ ($i \neq j$) of $C_n$ satisfy $c_i c_j = J c_j c_i$. -/
theorem cliffordGen_mul_cliffordGen_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cliffordGen n i * cliffordGen n j = cliffordJ n * (cliffordGen n j * cliffordGen n i) := by
  apply cliffordGroupValHom_injective
  simp only [map_mul, cliffordGroupValHom_cliffordGen, cliffordGroupValHom_cliffordJ, neg_one_mul]
  have hortho : (cliffordQuadForm n).IsOrtho (Pi.basisFun ℝ (Fin n) i) (Pi.basisFun ℝ (Fin n) j) :=
    QuadraticMap.associated_isOrtho.mp (isOrtho_cliffordQuadForm_basisFun n hij)
  have hsum := CliffordAlgebra.ι_mul_ι_add_swap (Q := cliffordQuadForm n)
    (Pi.basisFun ℝ (Fin n) i) (Pi.basisFun ℝ (Fin n) j)
  rw [hortho.polar_eq_zero, map_zero] at hsum; exact eq_neg_of_add_eq_zero_left hsum

/-- Normal form of $1 \in C_n$. -/
@[simp, grind =]
theorem cliffordNormalFormEquiv_false_zero (n : ℕ) :
    cliffordNormalFormEquiv n (false, fun _ ↦ false) = 1 := by
  apply cliffordGroupValHom_injective; rw [cliffordGroupValHom_cliffordNormalFormEquiv, map_one]
  simp

/-- Normal form of $J \in C_n$. -/
@[simp, grind =]
theorem cliffordNormalFormEquiv_true_zero (n : ℕ) :
    cliffordNormalFormEquiv n (true, fun _ ↦ false) = cliffordJ n := by
  apply cliffordGroupValHom_injective
  rw [cliffordGroupValHom_cliffordNormalFormEquiv, cliffordGroupValHom_cliffordJ]; simp

/-- Inverse normal form of $1 \in C_n$. -/
@[simp, grind =]
theorem cliffordNormalFormEquiv_symm_one (n : ℕ) :
    (cliffordNormalFormEquiv n).symm 1 = (false, fun _ ↦ false) :=
  (cliffordNormalFormEquiv n).symm_apply_eq.mpr (cliffordNormalFormEquiv_false_zero n).symm

/-- Inverse normal form of $J \in C_n$. -/
@[simp, grind =]
theorem cliffordNormalFormEquiv_symm_cliffordJ (n : ℕ) :
    (cliffordNormalFormEquiv n).symm (cliffordJ n) = (true, fun _ ↦ false) :=
  (cliffordNormalFormEquiv n).symm_apply_eq.mpr (cliffordNormalFormEquiv_true_zero n).symm

/-- Normal form of the $i$-th generator $c_i \in C_n$. -/
theorem cliffordNormalFormEquiv_gen (n : ℕ) (i : Fin n) :
    cliffordNormalFormEquiv n (false, fun j ↦ decide (j = i)) = cliffordGen n i := by
  apply cliffordGroupValHom_injective
  rw [cliffordGroupValHom_cliffordNormalFormEquiv, cliffordGroupValHom_cliffordGen]
  have hfilter : (Finset.univ.filter fun j : Fin n ↦ decide (j = i) = true) = {i} := by ext j; simp
  rw [hfilter, CliffordAlgebra.basis_singleton]; simp

/-- Product decomposition of `cliffordNormalFormEquiv n (a₀, a)` as $J^{a_0} c_1^{a_1} \cdots
c_n^{a_n}$. -/
theorem cliffordNormalFormEquiv_eq_prod (n : ℕ) (a₀ : Bool) (a : Fin n → Bool) :
    cliffordNormalFormEquiv n (a₀, a) =
      (if a₀ then cliffordJ n else 1) *
        (List.ofFn fun i : Fin n ↦ if a i then cliffordGen n i else 1).prod := by
  apply cliffordGroupValHom_injective
  rw [cliffordGroupValHom_cliffordNormalFormEquiv, map_mul, map_list_prod,
    CliffordAlgebra.basis_eq_prod_map_sort (isOrtho_cliffordQuadForm_basisFun n),
    finset_sort_filter_eq_finRange_filter, List.map_map, list_filter_map_prod, List.ofFn_eq_map,
    List.map_map]
  have hprod :
      (List.map ((cliffordGroupValHom n) ∘ fun i : Fin n ↦ if a i then cliffordGen n i else 1)
          (List.finRange n)).prod =
        (List.map (fun x : Fin n ↦ if a x then
          (CliffordAlgebra.ι (cliffordQuadForm n) ∘ Pi.basisFun ℝ (Fin n)) x else 1)
          (List.finRange n)).prod := by
    congr 1; refine List.map_congr_left fun i _ ↦ ?_; cases hai : a i <;> simp [hai]
  rw [hprod]; cases a₀ <;> simp

/-- Multiplying a normal-form element by $J$ flips $a_0$. -/
@[simp, grind =]
theorem cliffordNormalFormEquiv_mul_cliffordJ (n : ℕ) (a₀ : Bool) (a : Fin n → Bool) :
    cliffordNormalFormEquiv n (a₀, a) * cliffordJ n = cliffordNormalFormEquiv n (!a₀, a) := by
  apply cliffordGroupValHom_injective
  rw [map_mul, cliffordGroupValHom_cliffordNormalFormEquiv, cliffordGroupValHom_cliffordJ,
    cliffordGroupValHom_cliffordNormalFormEquiv]; cases a₀ <;> simp

/-- Coordinates in normal form after right-multiplication by $J$. -/
@[simp, grind =]
theorem cliffordNormalFormEquiv_symm_mul_cliffordJ {n : ℕ} (g : CliffordGroupFin n) :
    (cliffordNormalFormEquiv n).symm (g * cliffordJ n) =
      (!((cliffordNormalFormEquiv n).symm g).1, ((cliffordNormalFormEquiv n).symm g).2) := by
  obtain ⟨a₀, a⟩ := (cliffordNormalFormEquiv n).surjective g; subst g
  rw [cliffordNormalFormEquiv_mul_cliffordJ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Normal form of $(J^{a_0} c_1^{a_1} \cdots c_n^{a_n}) c_i$. -/
theorem cliffordNormalFormEquiv_mul_cliffordGen (n : ℕ) (a₀ : Bool) (a : Fin n → Bool)
    (i : Fin n) :
    cliffordNormalFormEquiv n (a₀, a) * cliffordGen n i =
      cliffordNormalFormEquiv n
        (Bool.xor a₀ (decide (Odd (Finset.univ.filter fun j : Fin n ↦ i < j ∧ a j = true).card)),
          Function.update a i (!a i)) := by
  apply cliffordGroupValHom_injective
  rw [map_mul, cliffordGroupValHom_cliffordNormalFormEquiv, cliffordGroupValHom_cliffordGen,
    cliffordGroupValHom_cliffordNormalFormEquiv, smul_mul_assoc, cliffordBasis_mul_ι, smul_smul]
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ a j = true
  have hgt : S.filter (i < ·) = Finset.univ.filter fun j : Fin n ↦ i < j ∧ a j = true := by
    ext j; simp [S, and_comm]
  have hupd : (Finset.univ.filter fun j : Fin n ↦ Function.update a i (!a i) j = true) =
      if i ∈ S then S.erase i else insert i S := by
    ext j; by_cases hji : j = i
    · subst hji; cases hai : a j <;> simp [S, hai]
    · by_cases hiS : i ∈ S <;> simp [S, hji, hiS]
  rw [hgt, hupd]; congr 1
  set k := (Finset.univ.filter fun j : Fin n ↦ i < j ∧ a j = true).card
  rcases Nat.even_or_odd k with heven | hodd
  · rw [heven.neg_one_pow, decide_eq_false (Nat.not_odd_iff_even.mpr heven)]; cases a₀ <;> simp
  · rw [hodd.neg_one_pow, decide_eq_true hodd]; cases a₀ <;> simp

/-! ### 6. Majorana Irreducible Representations $\lambda, \lambda^\star$ and Character -/

/-- The Majorana unitary matrix representation $\lambda : C_{2m} \to \mathrm{M}_{2^m}(\mathbb{C})$.
-/
noncomputable def majoranaCliffordRep (m : ℕ) :
    CliffordGroupFin (2 * m) →* Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  ((CliffordAlgebra.monomialGroupLift (isOrtho_cliffordQuadForm_basisFun (2 * m))
    (cliffordQuadForm_basisFun_pm (2 * m))).symm (majoranaCliffordAlgHom m)).1

/-- The conjugate Majorana representation $\lambda^\star : C_{2m} \to \mathrm{M}_{2^m}(\mathbb{C})$,
$g \mapsto \overline{\lambda(g)}$. -/
noncomputable def majoranaCliffordDualRep (m : ℕ) :
    CliffordGroupFin (2 * m) →* Matrix (Fin m → Bool) (Fin m → Bool) ℂ where
  toFun g := (majoranaCliffordRep m g).map star
  map_one' := by rw [map_one, matrix_map_star_one]
  map_mul' g h := by rw [map_mul, matrix_map_star_mul]

/-- Evaluation of `majoranaCliffordDualRep m` as `(majoranaCliffordRep m g).map star`. -/
@[grind =]
theorem majoranaCliffordDualRep_apply (m : ℕ) (g : CliffordGroupFin (2 * m)) :
    majoranaCliffordDualRep m g = (majoranaCliffordRep m g).map star := by rfl

private lemma majoranaCliffordRep_eq_algHom_val (m : ℕ) (g : CliffordGroupFin (2 * m)) :
    majoranaCliffordRep m g = majoranaCliffordAlgHom m (cliffordGroupValHom (2 * m) g) :=
  CliffordAlgebra.monomialGroupLift_symm_apply_coe (isOrtho_cliffordQuadForm_basisFun (2 * m))
    (cliffordQuadForm_basisFun_pm (2 * m)) (majoranaCliffordAlgHom m) g

/-- Evaluation of `majoranaCliffordRep m` on a normal-form element. -/
theorem majoranaCliffordRep_cliffordNormalFormEquiv (m : ℕ) (a₀ : Bool) (a : Fin (2 * m) → Bool) :
    majoranaCliffordRep m (cliffordNormalFormEquiv (2 * m) (a₀, a)) =
      (if a₀ then (-1 : ℂ) else 1) •
        majoranaSubsetMat m (Finset.univ.filter fun i ↦ a i = true) := by
  rw [majoranaCliffordRep_eq_algHom_val, cliffordGroupValHom_cliffordNormalFormEquiv,
    majoranaCliffordAlgHom_real_smul, majoranaCliffordAlgHom_basis]; cases a₀ <;> simp

/-- Evaluation of `majoranaCliffordDualRep m` on a normal-form element. -/
theorem majoranaCliffordDualRep_cliffordNormalFormEquiv (m : ℕ) (a₀ : Bool)
    (a : Fin (2 * m) → Bool) :
    majoranaCliffordDualRep m (cliffordNormalFormEquiv (2 * m) (a₀, a)) =
      (if a₀ then (-1 : ℂ) else 1) •
        (majoranaSubsetMat m (Finset.univ.filter fun i ↦ a i = true)).map star := by
  rw [majoranaCliffordDualRep_apply, majoranaCliffordRep_cliffordNormalFormEquiv]
  ext x y; cases a₀ <;> simp

/-- `majoranaCliffordRep m` sends $J$ to $-I$. -/
@[simp, grind =]
theorem majoranaCliffordRep_cliffordJ (m : ℕ) :
    majoranaCliffordRep m (cliffordJ (2 * m)) = -1 := by
  rw [majoranaCliffordRep_eq_algHom_val, cliffordGroupValHom_cliffordJ, map_neg, map_one]

/-- `majoranaCliffordDualRep m` sends $J$ to $-I$. -/
@[simp, grind =]
theorem majoranaCliffordDualRep_cliffordJ (m : ℕ) :
    majoranaCliffordDualRep m (cliffordJ (2 * m)) = -1 := by
  rw [majoranaCliffordDualRep_apply, majoranaCliffordRep_cliffordJ, matrix_map_star_neg_one]

/-- `majoranaCliffordRep m` sends $c_i$ to $\gamma_i$. -/
@[simp, grind =]
theorem majoranaCliffordRep_cliffordGen (m : ℕ) (i : Fin (2 * m)) :
    majoranaCliffordRep m (cliffordGen (2 * m) i) = majoranaMat m i := by
  rw [majoranaCliffordRep_eq_algHom_val, cliffordGroupValHom_cliffordGen,
    majoranaCliffordAlgHom_ι_basisFun]

/-- `majoranaCliffordDualRep m` sends $c_i$ to $\overline{\gamma_i}$. -/
@[simp, grind =]
theorem majoranaCliffordDualRep_cliffordGen (m : ℕ) (i : Fin (2 * m)) :
    majoranaCliffordDualRep m (cliffordGen (2 * m) i) = (majoranaMat m i).map star := by
  rw [majoranaCliffordDualRep_apply, majoranaCliffordRep_cliffordGen]

/-- Every matrix in the image of `majoranaCliffordRep m` is unitary. -/
theorem majoranaCliffordRep_mem_unitaryGroup (m : ℕ) (g : CliffordGroupFin (2 * m)) :
    majoranaCliffordRep m g ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ := by
  obtain ⟨⟨a₀, a⟩, rfl⟩ := (cliffordNormalFormEquiv (2 * m)).surjective g
  rw [majoranaCliffordRep_cliffordNormalFormEquiv, Matrix.mem_unitaryGroup_iff]
  have hu := Matrix.mem_unitaryGroup_iff.mp
    (majoranaSubsetMat_mem_unitaryGroup m (Finset.univ.filter fun i ↦ a i = true))
  cases a₀ <;> simpa using hu

/-- Every matrix in the image of `majoranaCliffordDualRep m` is unitary. -/
theorem majoranaCliffordDualRep_mem_unitaryGroup (m : ℕ) (g : CliffordGroupFin (2 * m)) :
    majoranaCliffordDualRep m g ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ := by
  rw [majoranaCliffordDualRep_apply, Matrix.mem_unitaryGroup_iff]
  have hu : majoranaCliffordRep m g * (majoranaCliffordRep m g)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (majoranaCliffordRep_mem_unitaryGroup m g)
  have hconj : ((majoranaCliffordRep m g).map star)ᴴ = ((majoranaCliffordRep m g)ᴴ).map star := by
    ext x y; simp [Matrix.conjTranspose_apply]
  change (majoranaCliffordRep m g).map star * ((majoranaCliffordRep m g).map star)ᴴ = 1
  rw [hconj, matrix_map_star_mul, hu, matrix_map_star_one]

/-- The Majorana representation $\lambda$ of $C_{2m}$ is irreducible. -/
theorem isIrreducible_majoranaCliffordRep (m : ℕ) :
    (matrixRepresentation (majoranaCliffordRep m)).IsIrreducible := by
  refine isIrreducible_matrixRepresentation_of_span_eq_top ?_
  rw [eq_top_iff, ← span_majoranaSubsetMat_eq_top m]; refine Submodule.span_mono ?_
  rintro _ ⟨S, rfl⟩
  refine ⟨cliffordNormalFormEquiv (2 * m) (false, fun i ↦ decide (i ∈ S)), ?_⟩
  rw [majoranaCliffordRep_cliffordNormalFormEquiv]
  have hS : (Finset.univ.filter fun i : Fin (2 * m) ↦ decide (i ∈ S) = true) = S := by ext i; simp
  rw [hS]; simp

/-- The conjugate Majorana representation $\lambda^\star$ of $C_{2m}$ is irreducible. -/
theorem isIrreducible_majoranaCliffordDualRep (m : ℕ) :
    (matrixRepresentation (majoranaCliffordDualRep m)).IsIrreducible := by
  refine isIrreducible_matrixRepresentation_of_span_eq_top ?_; rw [eq_top_iff]; intro M _
  have htop : M.map star ∈ Submodule.span ℂ (Set.range (majoranaSubsetMat m)) := by
    rw [span_majoranaSubsetMat_eq_top]; exact Submodule.mem_top
  have hmem : ∀ X ∈ Submodule.span ℂ (Set.range (majoranaSubsetMat m)),
      X.map star ∈ Submodule.span ℂ (Set.range (majoranaCliffordDualRep m)) := fun X hX ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨S, rfl⟩
      refine Submodule.subset_span
        ⟨cliffordNormalFormEquiv (2 * m) (false, fun i ↦ decide (i ∈ S)), ?_⟩
      rw [majoranaCliffordDualRep_cliffordNormalFormEquiv]
      have hS : (Finset.univ.filter fun i : Fin (2 * m) ↦ decide (i ∈ S) = true) = S := by
        ext i; simp
      rw [hS]; simp
    · have h0 : (0 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ).map star = 0 := by ext; simp
      rw [h0]; exact Submodule.zero_mem _
    · intro A B _ _ hA hB
      have hadd : (A + B).map star = A.map star + B.map star := by ext; simp
      rw [hadd]; exact Submodule.add_mem _ hA hB
    · intro c A _ hA
      have hsmul : (c • A).map star = star c • A.map star := by ext; simp
      rw [hsmul]; exact Submodule.smul_mem _ (star c) hA
  have hinv : (M.map star).map star = M := by ext x y; simp
  rw [← hinv]; exact hmem (M.map star) htop

/-- Exact character formula for $\lambda$: $\chi_\lambda(1) = 2^m$, $\chi_\lambda(J) = -2^m$, and
$\chi_\lambda(g) = 0$ otherwise. -/
theorem majoranaCliffordRep_trace (m : ℕ) (g : CliffordGroupFin (2 * m)) :
    (majoranaCliffordRep m g).trace =
      if g = 1 then (2 ^ m : ℂ) else if g = cliffordJ (2 * m) then -(2 ^ m : ℂ) else 0 := by
  obtain ⟨⟨a₀, a⟩, rfl⟩ := (cliffordNormalFormEquiv (2 * m)).surjective g
  rw [majoranaCliffordRep_cliffordNormalFormEquiv, Matrix.trace_smul, majoranaSubsetMat_trace]
  by_cases hS : (Finset.univ.filter fun i : Fin (2 * m) ↦ a i = true) = ∅
  · have ha : a = fun _ ↦ false := by
      ext i
      have hi : i ∉ Finset.univ.filter (fun j : Fin (2 * m) ↦ a j = true) := by simp [hS]
      simpa using hi
    subst ha; cases a₀
    · simp
    · simp [cliffordJ_ne_one (2 * m)]
  · have hne1 : cliffordNormalFormEquiv (2 * m) (a₀, a) ≠ 1 := fun h1 ↦ by
      have hsymm := congrArg (cliffordNormalFormEquiv (2 * m)).symm h1
      rw [Equiv.symm_apply_apply, cliffordNormalFormEquiv_symm_one] at hsymm
      have ha : a = fun _ ↦ false := (Prod.mk.inj hsymm).2; subst ha; exact hS (by simp)
    have hneJ : cliffordNormalFormEquiv (2 * m) (a₀, a) ≠ cliffordJ (2 * m) := fun hJ ↦ by
      have hsymm := congrArg (cliffordNormalFormEquiv (2 * m)).symm hJ
      rw [Equiv.symm_apply_apply, cliffordNormalFormEquiv_symm_cliffordJ] at hsymm
      have ha : a = fun _ ↦ false := (Prod.mk.inj hsymm).2; subst ha; exact hS (by simp)
    simp [hS, hne1, hneJ]

/-- Exact character formula for $\lambda^\star$: $\chi_{\lambda^\star}(g) = \chi_\lambda(g)$. -/
theorem majoranaCliffordDualRep_trace (m : ℕ) (g : CliffordGroupFin (2 * m)) :
    (majoranaCliffordDualRep m g).trace =
      if g = 1 then (2 ^ m : ℂ) else if g = cliffordJ (2 * m) then -(2 ^ m : ℂ) else 0 := by
  rw [majoranaCliffordDualRep_apply]
  have htr_star : ((majoranaCliffordRep m g).map star).trace =
      star ((majoranaCliffordRep m g).trace) := by simp [Matrix.trace]
  rw [htr_star, majoranaCliffordRep_trace]; split_ifs <;> simp

/-- Character projection identity for `majoranaCliffordRep m` on any $f$ with $f(g J) = -f(g)$. -/
theorem majoranaCliffordRep_char_proj {dH : Type*} (m : ℕ)
    {f : CliffordGroupFin (2 * m) → Matrix dH dH ℂ}
    (hfJ : ∀ g, f (g * cliffordJ (2 * m)) = -f g) (g : CliffordGroupFin (2 * m)) :
    (Fintype.card (Fin m → Bool) : ℂ) •
        ((Fintype.card (CliffordGroupFin (2 * m)) : ℂ)⁻¹ •
          ∑ h : CliffordGroupFin (2 * m), star (majoranaCliffordRep m h).trace • f (g * h)) =
      f g := by
  have hsum : (∑ h : CliffordGroupFin (2 * m), star (majoranaCliffordRep m h).trace • f (g * h)) =
      ((2 : ℂ) * (2 ^ m : ℂ)) • f g := by
    rw [Finset.sum_eq_add_of_mem (1 : CliffordGroupFin (2 * m)) (cliffordJ (2 * m))
      (Finset.mem_univ _) (Finset.mem_univ _) (cliffordJ_ne_one (2 * m)).symm]
    · simp only [majoranaCliffordRep_trace, ↓reduceIte, cliffordJ_ne_one, mul_one, hfJ]
      ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
        star_pow, star_neg, star_ofNat]; ring
    · rintro h _ ⟨hne1, hneJ⟩; simp [majoranaCliffordRep_trace, hne1, hneJ]
  rw [hsum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, card_cliffordGroupFin,
    smul_smul, smul_smul]
  have hscalar :
      (((2 ^ m : ℕ) : ℂ) * ((2 ^ (2 * m + 1) : ℕ) : ℂ)⁻¹) * ((2 : ℂ) * (2 ^ m : ℂ)) = 1 := by
    push_cast
    have hpow : (2 : ℂ) ^ (2 * m + 1) = (2 : ℂ) * (2 ^ m : ℂ) * (2 ^ m : ℂ) := by
      rw [pow_succ, two_mul, pow_add]; ring
    have hne : (2 : ℂ) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    calc ((2 : ℂ) ^ m * ((2 : ℂ) ^ (2 * m + 1))⁻¹) * (2 * 2 ^ m)
        = ((2 : ℂ) * (2 ^ m : ℂ) * (2 ^ m : ℂ)) * ((2 : ℂ) ^ (2 * m + 1))⁻¹ := by ring
      _ = 1 := by rw [← hpow, mul_inv_cancel₀ hne]
  rw [hscalar, one_smul]

/-- Character projection identity for `majoranaCliffordDualRep m` on any $f$ with $f(g J) =
-f(g)$. -/
theorem majoranaCliffordDualRep_char_proj {dH : Type*} (m : ℕ)
    {f : CliffordGroupFin (2 * m) → Matrix dH dH ℂ}
    (hfJ : ∀ g, f (g * cliffordJ (2 * m)) = -f g) (g : CliffordGroupFin (2 * m)) :
    (Fintype.card (Fin m → Bool) : ℂ) •
        ((Fintype.card (CliffordGroupFin (2 * m)) : ℂ)⁻¹ •
          ∑ h : CliffordGroupFin (2 * m), star (majoranaCliffordDualRep m h).trace • f (g * h)) =
      f g := by
  have heq :
      (fun h : CliffordGroupFin (2 * m) ↦ star (majoranaCliffordDualRep m h).trace • f (g * h)) =
        fun h ↦ star (majoranaCliffordRep m h).trace • f (g * h) := by
    ext h; rw [majoranaCliffordDualRep_trace, majoranaCliffordRep_trace]
  simp_rw [heq]; exact majoranaCliffordRep_char_proj m hfJ g

/-! ### 7. Bipartite Tensor Products and Subsystem Regrouping -/

/-- Tensor product vector $|u\rangle \otimes |v\rangle \in \mathbb{C}^{d_1 \times d_2}$ of two
vectors $u \in \mathbb{C}^{d_1}$ and $v \in \mathbb{C}^{d_2}$. -/
def tensorVec {d₁ d₂ : Type*} (u : EuclideanSpace ℂ d₁) (v : EuclideanSpace ℂ d₂) :
    EuclideanSpace ℂ (d₁ × d₂) :=
  WithLp.toLp 2 fun p : d₁ × d₂ ↦ u.ofLp p.1 * v.ofLp p.2

/-- Coordinate evaluation of `tensorVec`. -/
@[simp, grind =]
theorem tensorVec_ofLp {d₁ d₂ : Type*} (u : EuclideanSpace ℂ d₁) (v : EuclideanSpace ℂ d₂)
    (p : d₁ × d₂) :
    (tensorVec u v).ofLp p = u.ofLp p.1 * v.ofLp p.2 := by
  rfl

/-- Complex inner product of two tensor product vectors. -/
@[simp, grind =]
theorem inner_tensorVec {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (u₁ u₂ : EuclideanSpace ℂ d₁) (v₁ v₂ : EuclideanSpace ℂ d₂) :
    ⟪tensorVec u₁ v₁, tensorVec u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, tensorVec_ofLp, Fintype.sum_prod_type,
    map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Euclidean norm of `tensorVec u v` equals `‖u‖ * ‖v‖`. -/
@[simp, grind =]
theorem norm_tensorVec {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (u : EuclideanSpace ℂ d₁) (v : EuclideanSpace ℂ d₂) :
    ‖tensorVec u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖tensorVec u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    have hinner : ((‖tensorVec u v‖ ^ 2 : ℝ) : ℂ) = ((‖u‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      simpa [inner_self_eq_norm_sq_to_K] using inner_tensorVec u u v v
    have hreal : ‖tensorVec u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by exact_mod_cast hinner
    calc
      ‖tensorVec u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := hreal
      _ = (‖u‖ * ‖v‖) ^ 2 := by ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Action of a Kronecker product matrix $A \otimes B$ on `tensorVec u v`. -/
theorem toEuclideanLin_kronecker_tensorVec {d₁ d₂ d₁' d₂' : Type*}
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (A : Matrix d₁' d₁ ℂ) (B : Matrix d₂' d₂ ℂ)
    (u : EuclideanSpace ℂ d₁) (v : EuclideanSpace ℂ d₂) :
    Matrix.toEuclideanLin (A ⊗ₖ B) (tensorVec u v) =
      tensorVec (Matrix.toEuclideanLin A u) (Matrix.toEuclideanLin B v) := by
  ext ⟨i, j⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, tensorVec_ofLp,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Subsystem regrouping equivalence `((A × B) × (C × D)) ≃ ((A × C) × (B × D))`. -/
def regroupBipartiteEquiv (A B C D : Type*) : ((A × B) × (C × D)) ≃ ((A × C) × (B × D)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Linear isometric equivalence regrouping `ℂ^{((A × B) × (C × D))}` into
`ℂ^{((A × C) × (B × D))}` (identifying `(ℋ_A ⊗ ℋ_{A,aux}) ⊗ (ℋ_B ⊗ ℋ_{B,aux})` with
`(ℋ_A ⊗ ℋ_B) ⊗ (ℋ_{A,aux} ⊗ ℋ_{B,aux})`). -/
noncomputable def regroupBipartiteVec {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] :
    EuclideanSpace ℂ ((A × B) × (C × D)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((A × C) × (B × D)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (regroupBipartiteEquiv A B C D)

/-- Coordinate evaluation of `regroupBipartiteVec`. -/
@[simp, grind =]
theorem regroupBipartiteVec_ofLp {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (v : EuclideanSpace ℂ ((A × B) × (C × D))) (a : A) (c : C) (b : B) (d : D) :
    (regroupBipartiteVec v).ofLp ((a, c), (b, d)) = v.ofLp ((a, b), (c, d)) := by
  rfl

/-- Inverse coordinate evaluation of `regroupBipartiteVec.symm`. -/
@[simp, grind =]
theorem regroupBipartiteVec_symm_ofLp {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (w : EuclideanSpace ℂ ((A × C) × (B × D))) (a : A) (b : B) (c : C) (d : D) :
    (regroupBipartiteVec.symm w).ofLp ((a, b), (c, d)) = w.ofLp ((a, c), (b, d)) := by
  rfl

/-- Intertwining property of `regroupBipartiteVec` with bipartite Kronecker products. -/
theorem regroupBipartiteVec_toEuclideanLin_kronecker {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
    [Fintype C₁] [Fintype C₂] [Fintype D₁] [Fintype D₂]
    [DecidableEq A₁] [DecidableEq B₁] [DecidableEq C₁] [DecidableEq D₁]
    (M₁ : Matrix A₂ A₁ ℂ) (N₁ : Matrix B₂ B₁ ℂ)
    (M₂ : Matrix C₂ C₁ ℂ) (N₂ : Matrix D₂ D₁ ℂ)
    (v : EuclideanSpace ℂ ((A₁ × B₁) × (C₁ × D₁))) :
    regroupBipartiteVec (Matrix.toEuclideanLin ((M₁ ⊗ₖ N₁) ⊗ₖ (M₂ ⊗ₖ N₂)) v) =
      Matrix.toEuclideanLin ((M₁ ⊗ₖ M₂) ⊗ₖ (N₁ ⊗ₖ N₂)) (regroupBipartiteVec v) := by
  ext ⟨⟨a, c⟩, ⟨b, d⟩⟩
  simp only [regroupBipartiteVec_ofLp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun b' _ ↦
    Finset.sum_congr rfl fun d' _ ↦ by ring

end Papers.arxiv_2610_06755
