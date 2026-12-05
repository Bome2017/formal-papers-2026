module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Degeneracy graph determinants and higher-dimensional Young diagrams", arXiv:2610.20368 (v1),
   https://arxiv.org/abs/2610.20368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2610_20368.GraphNewton

/-!
# Newton Expansion Among Siblings, Degree Property, and Divided Differences

Formalizes the univariate Newton basis $\pi_{q, d}(\xi)$, monic Newton expansions over commutative
rings, the Newton–Vandermonde matrix $W_q$ with its one-layer degeneracy-graph identification and
Vandermonde determinant, the degree property for Newton coefficients, the divided-difference
inverse $Q_q = W_q^{-1}$, closed-form Lagrange divided differences, low-order formulas, the
consecutive divided-difference recurrence, and sibling specializations on `DegeneracyGraph` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_20368.newtonBasisPoly`, `existsUnique_eq_sum_newtonBasisPoly`,
  `newtonVandermondeMatrix`, `det_newtonVandermondeMatrix`, `newtonEvalMatrix_oneLayerGraph`.
- `Papers.arxiv_2610_20368.newtonCoeffVec`, `existsUnique_newtonCoeffVec`,
  `newtonCoeffVec_congr_of_le`, `newtonCoeffVec_eq_zero_of_lt`, `newtonCoeffVec_eq_coeff`.
- `Papers.arxiv_2610_20368.dividedDiffMatrix`, `inv_newtonVandermondeMatrix`,
  `newtonCoeffVec_eq_sum_div`, `newtonCoeffVec_eq_dividedDiff`, `consecDividedDiff_succ`, and
  `DegeneracyGraph` sibling specializations (`siblingNodes`, `siblingEigenvalues`,
  `siblingNewtonMatrix`, `siblingDividedDiffMatrix`, `siblingNewtonCoeff`).

## Source correspondence

Formalizes `arXiv:2610.20368v1` (`Proof-Geom-ExtendedV6.tex`), Section `sec:newtondet`
(`eq:newtonbasis`, `lem:newton`, `eq:newtoninterp`, `eq:fact2`, `lem:degree`, `eq:fact1`,
`rem:divdiff`, `eq:divdiff`, `eq:divdiff123`, `eq:divdiffrec`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20368

open scoped Matrix

private theorem poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (g : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha _ => simp [Finset.sum_insert ha]

/-! ### One-variable Newton basis and monic Newton polynomial expansion -/

section NewtonBasis

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Univariate Newton basis polynomial $\pi_{q, d}(\xi) = \prod_{m < d} (X - \xi_m)$
(`eq:newtonbasis`, with zero-based $d : \mathrm{Fin}\,n$ corresponding to $1 \le d + 1 \le n$). -/
noncomputable def newtonBasisPoly (ξ : Fin n → R) (d : Fin n) : Polynomial R :=
  ∏ m ∈ Finset.Iio d, (Polynomial.X - Polynomial.C (ξ m))
theorem newtonBasisPoly_def (ξ : Fin n → R) (d : Fin n) :
    newtonBasisPoly ξ d = ∏ m ∈ Finset.Iio d, (Polynomial.X - Polynomial.C (ξ m)) := by rfl

@[simp] theorem newtonBasisPoly_eq_one_of_val_eq_zero (ξ : Fin n → R) {d : Fin n} (hd : d.1 = 0) :
    newtonBasisPoly ξ d = 1 := by
  rw [newtonBasisPoly_def, (by ext m; simp [Fin.lt_def, hd] : Finset.Iio d = ∅), Finset.prod_empty]

/-- Every Newton basis polynomial $\pi_{q, d}$ is monic (`eq:newtonbasis`). -/
theorem monic_newtonBasisPoly (ξ : Fin n → R) (d : Fin n) : (newtonBasisPoly ξ d).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun m _ ↦ Polynomial.monic_X_sub_C (ξ m)

/-- Over a nontrivial commutative ring, $\pi_{q, d}$ has degree $d$ (`eq:newtonbasis`). -/
@[simp] theorem natDegree_newtonBasisPoly [Nontrivial R] (ξ : Fin n → R) (d : Fin n) :
    (newtonBasisPoly ξ d).natDegree = d.1 := by
  rw [newtonBasisPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ (fun m _ ↦ Polynomial.monic_X_sub_C (ξ m))]
  simp [Fin.card_Iio]

/-- The degree-$d$ coefficient of $\pi_{q, d}$ is $1$ (`eq:newtonbasis`). -/
theorem coeff_newtonBasisPoly_self (ξ : Fin n → R) (d : Fin n) :
    (newtonBasisPoly ξ d).coeff d.1 = 1 := by
  nontriviality R; rw [← natDegree_newtonBasisPoly ξ d]
  exact (monic_newtonBasisPoly ξ d).leadingCoeff

/-- All coefficients of $\pi_{q, d}$ strictly above degree $d$ vanish (`eq:newtonbasis`). -/
theorem coeff_newtonBasisPoly_eq_zero_of_lt (ξ : Fin n → R) (d : Fin n) {i : ℕ} (hi : d.1 < i) :
    (newtonBasisPoly ξ d).coeff i = 0 := by
  nontriviality R
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [natDegree_newtonBasisPoly] using hi)

/-- Evaluates $\pi_{q, d}$ at $t \in R$ as $\prod_{m < d} (t - \xi_m)$ (`eq:newtonbasis`). -/
theorem eval_newtonBasisPoly (ξ : Fin n → R) (d : Fin n) (t : R) :
    (newtonBasisPoly ξ d).eval t = ∏ m ∈ Finset.Iio d, (t - ξ m) := by
  rw [newtonBasisPoly_def, Polynomial.eval_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- $\pi_{q, d}(\xi_k) = 0$ for $k < d$ (`eq:newtonbasis`). -/
theorem eval_newtonBasisPoly_of_lt (ξ : Fin n → R) {k d : Fin n} (hkd : k < d) :
    (newtonBasisPoly ξ d).eval (ξ k) = 0 := by
  rw [eval_newtonBasisPoly]; exact Finset.prod_eq_zero (Finset.mem_Iio.mpr hkd) (sub_self _)

/-- Diagonal evaluation $\pi_{q, k}(\xi_k) = \prod_{m < k} (\xi_k - \xi_m)$ (`lem:newton`). -/
theorem eval_newtonBasisPoly_self (ξ : Fin n → R) (k : Fin n) :
    (newtonBasisPoly ξ k).eval (ξ k) = ∏ m ∈ Finset.Iio k, (ξ k - ξ m) :=
  eval_newtonBasisPoly ξ k (ξ k)

private theorem coeff_top_of_eq_sum_newtonBasisPoly {e : ℕ} (he : e < n) (ξ : Fin n → R)
    {h : Polynomial R} {c : Fin (e + 1) → R}
    (hc : h = ∑ d : Fin (e + 1), Polynomial.C (c d) * newtonBasisPoly ξ ⟨d.1, by omega⟩) :
    c (Fin.last e) = h.coeff e := by
  have hcoeff := congrArg (fun p : Polynomial R ↦ p.coeff e) hc
  rw [poly_coeff_sum, Finset.sum_eq_single (Fin.last e)] at hcoeff
  · rw [Polynomial.coeff_C_mul, show (⟨(Fin.last e).1, _⟩ : Fin n) = ⟨e, he⟩ from rfl,
      coeff_newtonBasisPoly_self ξ ⟨e, he⟩, mul_one] at hcoeff
    exact hcoeff.symm
  · intro d _ hd_ne
    have hlt : d.1 < e := lt_of_le_of_ne (Nat.le_of_lt_succ d.isLt) (Fin.val_ne_of_ne hd_ne)
    rw [Polynomial.coeff_C_mul, coeff_newtonBasisPoly_eq_zero_of_lt ξ ⟨d.1, by omega⟩ hlt, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Over any commutative ring $R$, every $h \in R[X]$ with `h.natDegree ≤ e` ($e < n$) admits a
unique Newton basis expansion $h = \sum_{d = 0}^e c_d \pi_{q, d}$ with $c_e = \mathrm{coeff}_e(h)$
(`lem:degree`). -/
theorem existsUnique_eq_sum_newtonBasisPoly (ξ : Fin n → R) :
    ∀ {e : ℕ} (he : e < n) {h : Polynomial R}, h.natDegree ≤ e →
      ∃! c : Fin (e + 1) → R,
        h = ∑ d : Fin (e + 1), Polynomial.C (c d) * newtonBasisPoly ξ ⟨d.1, by omega⟩ ∧
          c ⟨e, Nat.lt_succ_self e⟩ = h.coeff e := by
  intro e; induction e with
  | zero =>
    intro he h hdeg
    have hh := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    refine ⟨fun _ ↦ h.coeff 0, ⟨by rw [Fin.sum_univ_one]; simp [← hh], rfl⟩, fun c' ⟨hc', _⟩ ↦ ?_⟩
    ext i; rw [Subsingleton.elim (α := Fin 1) i (Fin.last 0),
      coeff_top_of_eq_sum_newtonBasisPoly he ξ hc']
  | succ m ih =>
    intro he h hdeg; let top := h.coeff (m + 1)
    let h' : Polynomial R := h - Polynomial.C top * newtonBasisPoly ξ ⟨m + 1, he⟩
    have hh'_deg : h'.natDegree ≤ m := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      dsimp only [h', top]; rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hgt
      · rw [coeff_newtonBasisPoly_self, mul_one, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt),
          coeff_newtonBasisPoly_eq_zero_of_lt ξ ⟨m + 1, he⟩ hgt, mul_zero, sub_zero]
    obtain ⟨c₀, ⟨hc₀_eq, _⟩, hc₀_uniq⟩ := ih (Nat.lt_of_succ_lt he) hh'_deg
    let c : Fin (m + 2) → R := Fin.snoc (α := fun _ ↦ R) c₀ top
    have hc_sum : h = ∑ d : Fin (m + 2), Polynomial.C (c d) * newtonBasisPoly ξ ⟨d.1, by omega⟩ :=
      by rw [Fin.sum_univ_castSucc]; dsimp only [c]; simp_rw [Fin.snoc_castSucc, Fin.snoc_last]
         rw [(Finset.sum_congr rfl fun _ _ ↦ rfl : (∑ i : Fin (m + 1), Polynomial.C (c₀ i) *
           newtonBasisPoly ξ ⟨i.castSucc.1, by omega⟩) = _).trans hc₀_eq.symm]
         exact (sub_add_cancel h _).symm
    have hc_top : c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = top :=
      Fin.snoc_last (α := fun _ ↦ R) top c₀
    refine ⟨c, ⟨hc_sum, hc_top⟩, fun c' ⟨hc'_sum, _⟩ ↦ ?_⟩
    have hc'_last : c' (Fin.last (m + 1)) = top := coeff_top_of_eq_sum_newtonBasisPoly he ξ hc'_sum
    have hc'_init : (fun i : Fin (m + 1) ↦ c' i.castSucc) = c₀ := by
      have hs : h' = ∑ i : Fin (m + 1),
          Polynomial.C (c' i.castSucc) * newtonBasisPoly ξ ⟨i.1, by omega⟩ := by
        rw [Fin.sum_univ_castSucc, hc'_last] at hc'_sum; exact (eq_sub_of_add_eq hc'_sum.symm).symm
      exact hc₀_uniq _ ⟨hs, coeff_top_of_eq_sum_newtonBasisPoly (Nat.lt_of_succ_lt he) ξ hs⟩
    ext d; refine Fin.lastCases (hc'_last.trans (Fin.snoc_last (α := fun _ ↦ R) top c₀).symm)
      (fun i ↦ (congrFun hc'_init i).trans (Fin.snoc_castSucc (α := fun _ ↦ R) top c₀ i).symm) d

/-! ### Newton–Vandermonde matrix, determinant, and one-layer graph -/

/-- One-variable Newton–Vandermonde matrix $W_q$ with $(W_q)_{k, d} = \pi_{q, d}(\xi_k)$
(`lem:newton`). -/
noncomputable def newtonVandermondeMatrix (ξ : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun k d ↦ (newtonBasisPoly ξ d).eval (ξ k)
theorem newtonVandermondeMatrix_def (ξ : Fin n → R) :
    newtonVandermondeMatrix ξ = fun k d ↦ (newtonBasisPoly ξ d).eval (ξ k) := by rfl
@[simp] theorem newtonVandermondeMatrix_apply (ξ : Fin n → R) (k d : Fin n) :
    newtonVandermondeMatrix ξ k d = (newtonBasisPoly ξ d).eval (ξ k) := by rfl

/-- Entries of $W_q$ vanish strictly above the diagonal (`lem:newton`). -/
theorem newtonVandermondeMatrix_eq_zero_of_lt (ξ : Fin n → R) {k d : Fin n} (hkd : k < d) :
    newtonVandermondeMatrix ξ k d = 0 := eval_newtonBasisPoly_of_lt ξ hkd

/-- $W_q$ is lower triangular (`lem:newton`). -/
theorem newtonVandermondeMatrix_isLowerTriangular (ξ : Fin n → R) :
    (newtonVandermondeMatrix ξ).IsLowerTriangular :=
  fun _ _ ↦ newtonVandermondeMatrix_eq_zero_of_lt ξ

/-- Diagonal entries of $W_q$ equal $\prod_{m < k} (\xi_k - \xi_m)$ (`lem:newton`). -/
theorem newtonVandermondeMatrix_diag (ξ : Fin n → R) (k : Fin n) :
    newtonVandermondeMatrix ξ k k = ∏ m ∈ Finset.Iio k, (ξ k - ξ m) := eval_newtonBasisPoly_self ξ k

/-- Determinant formula $\det W_q = \prod_{0 \le k < m < n} (\xi_m - \xi_k)$ (`eq:fact2`). -/
theorem det_newtonVandermondeMatrix (ξ : Fin n → R) :
    (newtonVandermondeMatrix ξ).det = ∏ k : Fin n, ∏ m ∈ Finset.Ioi k, (ξ m - ξ k) := by
  rw [Matrix.det_of_isLowerTriangular _ (newtonVandermondeMatrix_isLowerTriangular ξ)]
  simp_rw [newtonVandermondeMatrix_diag,
    (fun m : Fin n ↦ by ext k; simp : ∀ m : Fin n, Finset.Iio m = Finset.univ.filter (· < m)),
    (fun k : Fin n ↦ by ext m; simp : ∀ k : Fin n, Finset.Ioi k = Finset.univ.filter (k < ·)),
    Finset.prod_filter]
  exact Finset.prod_comm

/-- $\det W_q$ coincides with the Vandermonde determinant $\det V(\xi)$ (`eq:fact2`). -/
theorem det_newtonVandermondeMatrix_eq_det_vandermonde (ξ : Fin n → R) :
    (newtonVandermondeMatrix ξ).det = (Matrix.vandermonde ξ).det := by
  rw [det_newtonVandermondeMatrix, Matrix.det_vandermonde]

/-- $\det W_q$ coincides with `Lagrange.vandermondeProd ξ` (`eq:fact2`). -/
theorem det_newtonVandermondeMatrix_eq_vandermondeProd (ξ : Fin n → R) :
    (newtonVandermondeMatrix ξ).det = Lagrange.vandermondeProd ξ := by
  rw [det_newtonVandermondeMatrix_eq_det_vandermonde, Lagrange.vandermondeProd_eq_det_vandermonde]

end NewtonBasis

/-- Canonical one-layer degeneracy graph with one root in $V_0$ and $n \ge 1$ children in $V_1$
(`lem:newton`). -/
@[expose]
def oneLayerGraph (n : ℕ) (hn : 1 ≤ n) : DegeneracyGraph 1 where
  layerCard i := match i.1 with | 0 => 1 | _ + 1 => n
  layerCard_zero := rfl
  parent i _ := ⟨0, by rcases i with ⟨_ | _, hi⟩; exacts [Nat.one_pos, by omega]⟩
  parent_mono _ _ _ _ := le_rfl
  parent_surjective i u := ⟨⟨0, hn⟩, by
    rcases i with ⟨_ | _, hi⟩; exacts [Subsingleton.elim (α := Fin 1) _ u, by omega]⟩

private theorem earlierAdmissible_one_layer (Γ : DegeneracyGraph 1) (d : Γ.FinalNode) :
    Γ.earlierAdmissible le_rfl d 0 = Finset.Iio d := by
  ext w; have hancD : Γ.ancestor d (0 : Fin 1).succ = d := Γ.ancestor_last d
  rw [DegeneracyGraph.mem_earlierAdmissible_iff, DegeneracyGraph.mem_admissibleChildren_iff,
    DegeneracyGraph.mem_children_iff, hancD, Finset.mem_Iio]
  have hsurv : w ∈ Γ.survivingSet (0 : Fin 1).succ ((Γ.rankDataOfNode le_rfl d).tailFrom 0) := by
    change w ∈ Γ.survivingSet (Fin.last 1) _; rw [Γ.survivingSet_last]; exact Finset.mem_univ w
  exact ⟨fun h ↦ h.2, fun hw ↦ ⟨⟨Subsingleton.elim (α := Γ.Node 0) _ _, hsurv⟩, hw⟩⟩

/-- $W_q$ coincides with the graph Newton evaluation matrix of `oneLayerGraph n hn`
(`lem:newton`). -/
theorem newtonEvalMatrix_oneLayerGraph {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (ξ : Fin n → R) :
    (oneLayerGraph n hn).newtonEvalMatrix (fun _ ↦ ξ) le_rfl = newtonVandermondeMatrix ξ := by
  let Γ₁ := oneLayerGraph n hn; let x : Γ₁.Eigenvalues R := fun _ ↦ ξ
  refine Matrix.ext fun (k : Fin n) (d : Fin n) ↦ ?_
  have h3 : Γ₁.ancestor k (0 : Fin 1).succ = k := Γ₁.ancestor_last k
  have h4 : Γ₁.earlierAdmissible le_rfl d 0 = Finset.Iio d := earlierAdmissible_one_layer Γ₁ d
  have h1 := (Γ₁.newtonEvalMatrix_apply x le_rfl k d).trans
    (Γ₁.evalAtNode_graphNewtonPoly x le_rfl k d)
  rw [h1, Fin.prod_univ_one, h4, h3, newtonVandermondeMatrix_apply, eval_newtonBasisPoly]; rfl

/-! ### Newton coefficients, prefix locality, and degree property -/

/-- Over a field $F$, an injective tuple $\xi$ has unit pairwise differences. -/
theorem isUnit_sub_of_injective {F : Type*} [Field F] {n : ℕ} {ξ : Fin n → F}
    (hξ : Function.Injective ξ) ⦃k m : Fin n⦄ (hkm : k < m) : IsUnit (ξ m - ξ k) :=
  (sub_ne_zero.mpr (hξ.ne hkm.ne')).isUnit

section NewtonSystem

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Lower-triangular row evaluation: $(W_q c)_k = \sum_{d \le k} (W_q)_{k, d} c_d$. -/
theorem newtonVandermondeMatrix_mulVec_apply (ξ : Fin n → R) (c : Fin n → R) (k : Fin n) :
    (newtonVandermondeMatrix ξ *ᵥ c) k =
      ∑ d ∈ Finset.Iic k, newtonVandermondeMatrix ξ k d * c d := by
  rw [Matrix.mulVec, dotProduct]; symm
  refine Finset.sum_subset (Finset.subset_univ (Finset.Iic k)) fun d _ hd ↦ ?_
  rw [newtonVandermondeMatrix_eq_zero_of_lt ξ (not_le.mp (Finset.mem_Iic.not.mp hd)), zero_mul]

/-- When pairwise differences $\xi_m - \xi_k$ ($k < m$) are units in $R$, $\det W_q$ is a unit. -/
theorem isUnit_det_newtonVandermondeMatrix {ξ : Fin n → R}
    (hξ : ∀ ⦃k m : Fin n⦄, k < m → IsUnit (ξ m - ξ k)) :
    IsUnit (newtonVandermondeMatrix ξ).det := by
  rw [det_newtonVandermondeMatrix]
  exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun _ _ ↦
    Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun _ hm ↦
      hξ (Finset.mem_Ioi.mp hm)

/-- When pairwise differences $\xi_m - \xi_k$ ($k < m$) are units in $R$, $W_q$ is invertible. -/
theorem isUnit_newtonVandermondeMatrix {ξ : Fin n → R}
    (hξ : ∀ ⦃k m : Fin n⦄, k < m → IsUnit (ξ m - ξ k)) : IsUnit (newtonVandermondeMatrix ξ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_newtonVandermondeMatrix hξ)

/-- Newton coefficient vector $\Delta_{q, d} f$ solving $W_q c = f$ (`lem:newton`,
`eq:newtoninterp`). -/
noncomputable def newtonCoeffVec (ξ : Fin n → R)
    (_hξ : ∀ ⦃k m : Fin n⦄, k < m → IsUnit (ξ m - ξ k)) (f : Fin n → R) : Fin n → R :=
  (newtonVandermondeMatrix ξ)⁻¹ *ᵥ f

section WithNodes

variable (ξ : Fin n → R) (hξ : ∀ ⦃k m : Fin n⦄, k < m → IsUnit (ξ m - ξ k))

theorem newtonCoeffVec_def (f : Fin n → R) :
    newtonCoeffVec ξ hξ f = (newtonVandermondeMatrix ξ)⁻¹ *ᵥ f := by rfl
@[simp] theorem newtonVandermondeMatrix_mulVec_newtonCoeffVec (f : Fin n → R) :
    newtonVandermondeMatrix ξ *ᵥ newtonCoeffVec ξ hξ f = f := by
  rw [newtonCoeffVec_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_newtonVandermondeMatrix hξ), Matrix.one_mulVec]
@[simp] theorem newtonCoeffVec_mulVec (c : Fin n → R) :
    newtonCoeffVec ξ hξ (newtonVandermondeMatrix ξ *ᵥ c) = c := by
  rw [newtonCoeffVec_def, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_newtonVandermondeMatrix hξ), Matrix.one_mulVec]

/-- Newton expansion identity $f(\xi_k) = \sum_{d \le k} \pi_{q, d}(\xi_k) \Delta_{q, d} f$
(`eq:newtoninterp`). -/
theorem sum_Iic_newtonVandermondeMatrix_mul_newtonCoeffVec (f : Fin n → R) (k : Fin n) :
    ∑ d ∈ Finset.Iic k, newtonVandermondeMatrix ξ k d * newtonCoeffVec ξ hξ f d = f k := by
  rw [← newtonVandermondeMatrix_mulVec_apply]
  exact congrFun (newtonVandermondeMatrix_mulVec_newtonCoeffVec ξ hξ f) k

include hξ in
/-- Existence and uniqueness of the Newton coefficients $\Delta_{q, 1} f, \dots, \Delta_{q, n} f$
(`lem:newton`, `eq:newtoninterp`). -/
theorem existsUnique_newtonCoeffVec (f : Fin n → R) :
    ∃! c : Fin n → R,
      ∀ k : Fin n, f k = ∑ d ∈ Finset.Iic k, newtonVandermondeMatrix ξ k d * c d := by
  refine ⟨newtonCoeffVec ξ hξ f,
    fun k ↦ (sum_Iic_newtonVandermondeMatrix_mul_newtonCoeffVec ξ hξ f k).symm, fun c hc ↦ ?_⟩
  have hmul : newtonVandermondeMatrix ξ *ᵥ c = f := by
    ext k; rw [newtonVandermondeMatrix_mulVec_apply, ← hc k]
  rw [← hmul, newtonCoeffVec_mulVec]

/-- Prefix locality: $\Delta_{q, d} f$ depends only on $f(\xi_k)$ for $k \le d$ (`lem:newton`). -/
theorem newtonCoeffVec_congr_of_le {f₁ f₂ : Fin n → R} {d : Fin n}
    (hf : ∀ k : Fin n, k ≤ d → f₁ k = f₂ k) :
    newtonCoeffVec ξ hξ f₁ d = newtonCoeffVec ξ hξ f₂ d := by
  suffices ∀ r : ℕ, (hr : r ≤ d.1) →
      newtonCoeffVec ξ hξ f₁ ⟨r, hr.trans_lt d.isLt⟩ =
        newtonCoeffVec ξ hξ f₂ ⟨r, hr.trans_lt d.isLt⟩ from this d.1 le_rfl
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr; let m : Fin n := ⟨r, hr.trans_lt d.isLt⟩
    have h1 := sum_Iic_newtonVandermondeMatrix_mul_newtonCoeffVec ξ hξ f₁ m
    have h2 := sum_Iic_newtonVandermondeMatrix_mul_newtonCoeffVec ξ hξ f₂ m
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Iic.mpr le_rfl)] at h1 h2
    have herase : ∑ j ∈ (Finset.Iic m).erase m,
          newtonVandermondeMatrix ξ m j * newtonCoeffVec ξ hξ f₁ j =
        ∑ j ∈ (Finset.Iic m).erase m,
          newtonVandermondeMatrix ξ m j * newtonCoeffVec ξ hξ f₂ j :=
      Finset.sum_congr rfl fun j hj ↦ by
        obtain ⟨hjne, hjle⟩ := Finset.mem_erase.mp hj
        have hjlt : j.1 < r := lt_of_le_of_ne (Fin.le_def.mp (Finset.mem_Iic.mp hjle))
          (Fin.val_ne_of_ne hjne)
        rw [ih j.1 hjlt (hjlt.le.trans hr)]
    have hdiag : IsUnit (newtonVandermondeMatrix ξ m m) := by
      rw [newtonVandermondeMatrix_diag]
      exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun _ hj ↦
        hξ (Finset.mem_Iio.mp hj)
    have hEq := h1.trans ((hf m hr).trans h2.symm)
    rw [herase, add_right_cancel_iff] at hEq; exact hdiag.mul_left_cancel hEq

/-- Initial Newton coefficient $\Delta_{q, 1} f = f(\xi_1)$ (`lem:newton`, `eq:divdiff123`). -/
@[simp] theorem newtonCoeffVec_zero {hn : 1 ≤ n} (f : Fin n → R) :
    newtonCoeffVec ξ hξ f ⟨0, hn⟩ = f ⟨0, hn⟩ := by
  have h0 := sum_Iic_newtonVandermondeMatrix_mul_newtonCoeffVec ξ hξ f ⟨0, hn⟩
  have hIic : Finset.Iic (⟨0, hn⟩ : Fin n) = {⟨0, hn⟩} := by
    ext ⟨k, _⟩; simp only [Finset.mem_Iic, Fin.le_def, Finset.mem_singleton, Fin.ext_iff]; omega
  rwa [hIic, Finset.sum_singleton, newtonVandermondeMatrix_apply,
    newtonBasisPoly_eq_one_of_val_eq_zero ξ rfl, Polynomial.eval_one, one_mul] at h0

private theorem newtonCoeffVec_eq_of_eval_polynomial {f : Fin n → R} {d : Fin n} {e : ℕ}
    (he : e ≤ d.1) {h : Polynomial R} (hdeg : ∀ i > e, h.coeff i = 0)
    (hf : ∀ k : Fin n, k ≤ d → f k = h.eval (ξ k)) :
    ∃ c : Fin (e + 1) → R, c ⟨e, Nat.lt_succ_self e⟩ = h.coeff e ∧
      newtonCoeffVec ξ hξ f d = if hd : d.1 < e + 1 then c ⟨d.1, hd⟩ else 0 := by
  have he_lt : e < n := he.trans_lt d.isLt
  obtain ⟨c, ⟨hc_eq, hc_top⟩, _⟩ := existsUnique_eq_sum_newtonBasisPoly ξ he_lt
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hdeg)
  let a : Fin n → R := fun r ↦ if hr : r.1 < e + 1 then c ⟨r.1, hr⟩ else 0
  have heval : ∀ k : Fin n, h.eval (ξ k) = (newtonVandermondeMatrix ξ *ᵥ a) k := fun k ↦ by
    rw [hc_eq, ← Polynomial.coe_evalRingHom, map_sum, Matrix.mulVec, dotProduct]
    have hsub : (∑ j : Fin (e + 1),
          (Polynomial.evalRingHom (ξ k)) (Polynomial.C (c j) * newtonBasisPoly ξ ⟨j.1, by omega⟩)) =
        ∑ r ∈ Finset.Iic (⟨e, he_lt⟩ : Fin n), newtonVandermondeMatrix ξ k r * a r :=
      Finset.sum_bij (fun (j : Fin (e + 1)) _ ↦ (⟨j.1, by omega⟩ : Fin n))
        (fun j _ ↦ Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.le_of_lt_succ j.isLt)))
        (fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq))
        (fun r hr ↦ ⟨⟨r.1, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hr))⟩,
          Finset.mem_univ _, rfl⟩)
        fun j _ ↦ by simp only [Polynomial.coe_evalRingHom, a, j.isLt, ↓reduceDIte,
          Polynomial.eval_mul, Polynomial.eval_C, newtonVandermondeMatrix_apply, mul_comm]
    rw [hsub]
    refine Finset.sum_subset (Finset.subset_univ (Finset.Iic (⟨e, he_lt⟩ : Fin n))) fun r _ hr ↦ ?_
    have hr_gt : e < r.1 := not_le.mp (Fin.le_def.not.mp (Finset.mem_Iic.not.mp hr))
    have hr_nlt : ¬ r.1 < e + 1 := by omega
    simp only [a, hr_nlt, ↓reduceDIte, mul_zero]
  refine ⟨c, hc_top, ?_⟩
  rw [newtonCoeffVec_congr_of_le ξ hξ fun k hk ↦ (hf k hk).trans (heval k), newtonCoeffVec_mulVec]

/-- Vanishing branch of the degree property (`lem:degree`, `eq:fact1`): if $f(\xi_k) = h(\xi_k)$
for $k \le d$ with $\deg h \le e < d$, then $\Delta_{q, d} f = 0$. -/
theorem newtonCoeffVec_eq_zero_of_lt {f : Fin n → R} {d : Fin n} {e : ℕ} (hed : e < d.1)
    {h : Polynomial R} (hdeg : ∀ i > e, h.coeff i = 0)
    (hf : ∀ k : Fin n, k ≤ d → f k = h.eval (ξ k)) : newtonCoeffVec ξ hξ f d = 0 := by
  obtain ⟨c, _, hEq⟩ := newtonCoeffVec_eq_of_eval_polynomial ξ hξ hed.le hdeg hf
  have hnlt : ¬ d.1 < e + 1 := by omega
  simp only [hnlt, ↓reduceDIte] at hEq; exact hEq

/-- Top-degree branch of the degree property (`lem:degree`, `eq:fact1`): if $f(\xi_k) = h(\xi_k)$
for $k \le d$ with $\deg h \le e = d$, then $\Delta_{q, d} f = \mathrm{coeff}_e(h)$. -/
theorem newtonCoeffVec_eq_coeff {f : Fin n → R} {d : Fin n} {e : ℕ} (hed : d.1 = e)
    {h : Polynomial R} (hdeg : ∀ i > e, h.coeff i = 0)
    (hf : ∀ k : Fin n, k ≤ d → f k = h.eval (ξ k)) : newtonCoeffVec ξ hξ f d = h.coeff e := by
  obtain ⟨c, htop, hEq⟩ := newtonCoeffVec_eq_of_eval_polynomial ξ hξ hed.ge hdeg hf
  have hlt : d.1 < e + 1 := by omega
  have hidx : (⟨d.1, hlt⟩ : Fin (e + 1)) = ⟨e, Nat.lt_succ_self e⟩ := Fin.ext hed
  simp only [hlt, ↓reduceDIte, hidx, htop] at hEq; exact hEq

end WithNodes

end NewtonSystem

/-! ### Divided-difference inverse, closed form, and recurrence -/

section DividedDifferences

variable {F : Type*} [Field F] {n : ℕ}

/-- Field specialization of Newton coefficient existence and uniqueness (`lem:newton`). -/
theorem existsUnique_newtonCoeffVec_of_injective {ξ : Fin n → F} (hξ : Function.Injective ξ)
    (f : Fin n → F) : ∃! c : Fin n → F,
      ∀ k : Fin n, f k = ∑ d ∈ Finset.Iic k, newtonVandermondeMatrix ξ k d * c d :=
  existsUnique_newtonCoeffVec ξ (isUnit_sub_of_injective hξ) f

/-- Field specialization of the vanishing degree property (`lem:degree`). -/
theorem newtonCoeffVec_eq_zero_of_lt_of_injective {ξ : Fin n → F} (hξ : Function.Injective ξ)
    {f : Fin n → F} {d : Fin n} {e : ℕ} (hed : e < d.1) {h : Polynomial F}
    (hdeg : ∀ i > e, h.coeff i = 0) (hf : ∀ k : Fin n, k ≤ d → f k = h.eval (ξ k)) :
    newtonCoeffVec ξ (isUnit_sub_of_injective hξ) f d = 0 :=
  newtonCoeffVec_eq_zero_of_lt ξ (isUnit_sub_of_injective hξ) hed hdeg hf

/-- Field specialization of the top-degree property (`lem:degree`). -/
theorem newtonCoeffVec_eq_coeff_of_injective {ξ : Fin n → F} (hξ : Function.Injective ξ)
    {f : Fin n → F} {d : Fin n} {e : ℕ} (hed : d.1 = e) {h : Polynomial F}
    (hdeg : ∀ i > e, h.coeff i = 0) (hf : ∀ k : Fin n, k ≤ d → f k = h.eval (ξ k)) :
    newtonCoeffVec ξ (isUnit_sub_of_injective hξ) f d = h.coeff e :=
  newtonCoeffVec_eq_coeff ξ (isUnit_sub_of_injective hξ) hed hdeg hf

/-- Lower-triangular divided-difference matrix $Q_q$ (`rem:divdiff`). -/
noncomputable def dividedDiffMatrix (ξ : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  fun d k ↦ if k ≤ d then (∏ m ∈ (Finset.Iic d).erase k, (ξ k - ξ m))⁻¹ else 0
theorem dividedDiffMatrix_def (ξ : Fin n → F) : dividedDiffMatrix ξ =
    fun d k ↦ if k ≤ d then (∏ m ∈ (Finset.Iic d).erase k, (ξ k - ξ m))⁻¹ else 0 := by rfl
@[simp] theorem dividedDiffMatrix_apply (ξ : Fin n → F) (d k : Fin n) : dividedDiffMatrix ξ d k =
    if k ≤ d then (∏ m ∈ (Finset.Iic d).erase k, (ξ k - ξ m))⁻¹ else 0 := by rfl

/-- $Q_q$ is lower triangular (`rem:divdiff`). -/
theorem dividedDiffMatrix_isLowerTriangular (ξ : Fin n → F) :
    (dividedDiffMatrix ξ).IsLowerTriangular := fun _ _ hlt ↦
  ite_eq_right (not_le_of_gt (show _ < _ from hlt))

/-- Left-inverse identity $Q_q W_q = I$ (`rem:divdiff`). -/
theorem dividedDiffMatrix_mul_newtonVandermondeMatrix {ξ : Fin n → F} (hξ : Function.Injective ξ) :
    dividedDiffMatrix ξ * newtonVandermondeMatrix ξ = 1 := by
  ext d b; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ k : Fin n, dividedDiffMatrix ξ d k * newtonVandermondeMatrix ξ k b) =
      ∑ k ∈ Finset.Iic d,
        (newtonBasisPoly ξ b).eval (ξ k) / ∏ m ∈ (Finset.Iic d).erase k, (ξ k - ξ m) :=
    (Finset.sum_subset (Finset.subset_univ (Finset.Iic d)) fun k _ hk ↦ by
      simp [Finset.mem_Iic.not.mp hk]).symm.trans (Finset.sum_congr rfl fun k hk ↦ by
      rw [dividedDiffMatrix_apply, ite_eq_left (Finset.mem_Iic.mp hk),
        newtonVandermondeMatrix_apply, div_eq_mul_inv, mul_comm])
  rw [hsum]; rcases lt_or_ge d b with hlt | hge
  · rw [ite_eq_right hlt.ne]; exact Finset.sum_eq_zero fun k hk ↦ by
      rw [eval_newtonBasisPoly_of_lt ξ ((Finset.mem_Iic.mp hk).trans_lt hlt), zero_div]
  · have hdeg_lt : (newtonBasisPoly ξ b).degree < ↑((Finset.Iic d).card) := by
      refine Polynomial.degree_le_natDegree.trans_lt ?_
      rw [natDegree_newtonBasisPoly, Fin.card_Iic]
      exact_mod_cast Nat.lt_succ_of_le (Fin.le_def.mp hge)
    have hcoeff := Lagrange.coeff_eq_sum (s := Finset.Iic d) hξ.injOn hdeg_lt
    rw [Fin.card_Iic, Nat.add_sub_cancel] at hcoeff; rw [← hcoeff]
    rcases eq_or_lt_of_le hge with rfl | hgt
    · simp [coeff_newtonBasisPoly_self]
    · rw [ite_eq_right hgt.ne']; exact coeff_newtonBasisPoly_eq_zero_of_lt ξ b hgt

/-- Matrix inverse identity $W_q^{-1} = Q_q$ (`rem:divdiff`). -/
theorem inv_newtonVandermondeMatrix {ξ : Fin n → F} (hξ : Function.Injective ξ) :
    (newtonVandermondeMatrix ξ)⁻¹ = dividedDiffMatrix ξ :=
  Matrix.inv_eq_left_inv (dividedDiffMatrix_mul_newtonVandermondeMatrix hξ)

/-- Right-inverse identity $W_q Q_q = I$ (`rem:divdiff`). -/
theorem newtonVandermondeMatrix_mul_dividedDiffMatrix {ξ : Fin n → F} (hξ : Function.Injective ξ) :
    newtonVandermondeMatrix ξ * dividedDiffMatrix ξ = 1 := by
  rw [← inv_newtonVandermondeMatrix hξ]
  exact Matrix.mul_nonsing_inv _ (isUnit_det_newtonVandermondeMatrix (isUnit_sub_of_injective hξ))

/-- Closed-form divided-difference formula
$\Delta_{q, d} f = \sum_{k \le d} f(\xi_k) / \prod_{m \le d,\, m \ne k} (\xi_k - \xi_m)$
(`eq:divdiff`). -/
theorem newtonCoeffVec_eq_sum_div {ξ : Fin n → F} (hξ : Function.Injective ξ) (f : Fin n → F)
    (d : Fin n) :
    newtonCoeffVec ξ (isUnit_sub_of_injective hξ) f d =
      ∑ k ∈ Finset.Iic d, f k / ∏ m ∈ (Finset.Iic d).erase k, (ξ k - ξ m) := by
  rw [newtonCoeffVec_def, inv_newtonVandermondeMatrix hξ, Matrix.mulVec, dotProduct]
  exact (Finset.sum_subset (Finset.subset_univ (Finset.Iic d)) fun k _ hk ↦ by
    simp [Finset.mem_Iic.not.mp hk]).symm.trans (Finset.sum_congr rfl fun k hk ↦ by
    rw [dividedDiffMatrix_apply, ite_eq_left (Finset.mem_Iic.mp hk), div_eq_mul_inv, mul_comm])

/-- Identification of $\Delta_{q, d} f$ with `Lagrange.dividedDiff` (`rem:divdiff`,
`eq:divdiff`). -/
theorem newtonCoeffVec_eq_dividedDiff {ξ : Fin n → F} (hξ : Function.Injective ξ) (f : Fin n → F)
    (d : Fin n) (g : F → F) (hg : ∀ k : Fin n, k ≤ d → g (ξ k) = f k) :
    newtonCoeffVec ξ (isUnit_sub_of_injective hξ) f d =
      Lagrange.dividedDiff (fun r : Fin (d.1 + 1) ↦ ξ ⟨r.1, by omega⟩) g := by
  let emb : Fin (d.1 + 1) ↪ Fin n := (Fin.castLEOrderEmb (by omega)).toEmbedding
  have hmap : Finset.map emb Finset.univ = Finset.Iic d := by
    ext ⟨m, _⟩; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def,
      emb, RelEmbedding.coe_toEmbedding, Fin.castLEOrderEmb_apply, Fin.castLE, Fin.mk.injEq]
    exact ⟨fun ⟨r, _⟩ ↦ by have := r.isLt; omega, fun hle ↦ ⟨⟨m, by omega⟩, rfl⟩⟩
  rw [newtonCoeffVec_eq_sum_div hξ f d, ← hmap, Finset.sum_map, Lagrange.dividedDiff_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have herase : (Finset.map emb Finset.univ).erase (emb r) = Finset.map emb (Finset.univ.erase r) :=
    by ext m; simp [Finset.mem_erase]
  rw [herase, Finset.prod_map, div_eq_mul_inv, Finset.prod_inv_distrib,
    ← hg (emb r) (Fin.le_def.mpr (Nat.le_of_lt_succ r.isLt))]
  rfl

/-- Consecutive divided difference $f[\xi_j, \dots, \xi_{j + \mathrm{len}}]$ over
$\mathrm{len} + 1$ consecutive nodes starting at index $j$ (`rem:divdiff`, `eq:divdiffrec`). -/
noncomputable def consecDividedDiff (ξ : Fin n → F) (f : Fin n → F) (j len : ℕ)
    (hj : j + len < n) : F :=
  ∑ k ∈ Finset.Icc (⟨j, by omega⟩ : Fin n) ⟨j + len, hj⟩,
    f k / ∏ m ∈ (Finset.Icc (⟨j, by omega⟩ : Fin n) ⟨j + len, hj⟩).erase k, (ξ k - ξ m)
theorem consecDividedDiff_def (ξ : Fin n → F) (f : Fin n → F) (j len : ℕ) (hj : j + len < n) :
    consecDividedDiff ξ f j len hj = ∑ k ∈ Finset.Icc (⟨j, by omega⟩ : Fin n) ⟨j + len, hj⟩,
      f k / ∏ m ∈ (Finset.Icc (⟨j, by omega⟩ : Fin n) ⟨j + len, hj⟩).erase k, (ξ k - ξ m) := by rfl

/-- Base case $f[\xi_j] = f(\xi_j)$ (`rem:divdiff`). -/
@[simp] theorem consecDividedDiff_zero (ξ : Fin n → F) (f : Fin n → F) (j : ℕ) (hj : j + 0 < n) :
    consecDividedDiff ξ f j 0 hj = f ⟨j, by omega⟩ := by
  rw [consecDividedDiff_def, (by ext; simp : (⟨j + 0, hj⟩ : Fin n) = ⟨j, by omega⟩),
    Finset.Icc_self, Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, div_one]

/-- $\Delta_{q, d} f = f[\xi_1, \dots, \xi_d]$ (`rem:divdiff`). -/
theorem newtonCoeffVec_eq_consecDividedDiff {ξ : Fin n → F} (hξ : Function.Injective ξ)
    (f : Fin n → F) (d : Fin n) :
    newtonCoeffVec ξ (isUnit_sub_of_injective hξ) f d =
      consecDividedDiff ξ f 0 d.1 (by have := d.isLt; omega) := by
  rw [newtonCoeffVec_eq_sum_div hξ f d, consecDividedDiff_def,
    (by ext ⟨k, _⟩; simp [Fin.le_def] : Finset.Icc (⟨0, by have := d.isLt; omega⟩ : Fin n)
      ⟨0 + d.1, by have := d.isLt; omega⟩ = Finset.Iic d)]

private theorem sum_erase_div_prod {ξ : Fin n → F} (hξ : Function.Injective ξ) (f : Fin n → F)
    (s : Finset (Fin n)) {x : Fin n} (hx : x ∈ s) :
    (∑ k ∈ s.erase x, f k / ∏ m ∈ (s.erase x).erase k, (ξ k - ξ m)) =
      ∑ k ∈ s, (ξ k - ξ x) * (f k / ∏ m ∈ s.erase k, (ξ k - ξ m)) := by
  conv_rhs => rw [← Finset.add_sum_erase _ _ hx]
  rw [sub_self, zero_mul, zero_add]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkx : k ≠ x := (Finset.mem_erase.mp hk).1
  rw [← Finset.mul_prod_erase (s.erase k) _ (Finset.mem_erase.mpr ⟨hkx.symm, hx⟩),
    Finset.erase_right_comm, ← mul_div_assoc, mul_div_mul_left _ _ (sub_ne_zero.mpr (hξ.ne hkx))]

/-- Consecutive divided-difference recurrence (`eq:divdiffrec`). -/
theorem consecDividedDiff_succ {ξ : Fin n → F} (hξ : Function.Injective ξ) (f : Fin n → F)
    (j len : ℕ) (hj : j + (len + 1) < n) :
    consecDividedDiff ξ f j (len + 1) hj =
      (consecDividedDiff ξ f (j + 1) len (by omega) - consecDividedDiff ξ f j len (by omega)) /
        (ξ ⟨j + (len + 1), hj⟩ - ξ ⟨j, by omega⟩) := by
  let a : Fin n := ⟨j, by omega⟩; let b : Fin n := ⟨j + (len + 1), hj⟩; let s := Finset.Icc a b
  have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
  have ha : a ∈ s := Finset.left_mem_Icc.mpr (Fin.le_def.mpr (by dsimp [a, b]; omega))
  have hb : b ∈ s := Finset.right_mem_Icc.mpr (Fin.le_def.mpr (by dsimp [a, b]; omega))
  have hs_a : s.erase a = Finset.Icc (⟨j + 1, by omega⟩ : Fin n) ⟨(j + 1) + len, by omega⟩ := by
    ext ⟨k, _⟩; simp only [s, a, b, Finset.mem_erase, Finset.mem_Icc, Fin.le_def, ne_eq,
      Fin.mk.injEq]; omega
  have hs_b : s.erase b = Finset.Icc (⟨j, by omega⟩ : Fin n) ⟨j + len, by omega⟩ := by
    ext ⟨k, _⟩; simp only [s, a, b, Finset.mem_erase, Finset.mem_Icc, Fin.le_def, ne_eq,
      Fin.mk.injEq]; omega
  rw [eq_div_iff (sub_ne_zero.mpr (hξ.ne hab.symm)), mul_comm]
  simp only [consecDividedDiff_def, ← hs_a, ← hs_b]
  rw [sum_erase_div_prod hξ f s ha, sum_erase_div_prod hξ f s hb, ← Finset.sum_sub_distrib,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Second Newton coefficient $\Delta_{q, 2} f = (f(\xi_2) - f(\xi_1)) / (\xi_2 - \xi_1)$
(`eq:divdiff123`). -/
theorem newtonCoeffVec_one (hn : 2 ≤ n) {ξ : Fin n → F} (hξ : Function.Injective ξ)
    (f : Fin n → F) : newtonCoeffVec ξ (isUnit_sub_of_injective hξ) f ⟨1, hn⟩ =
      (f ⟨1, hn⟩ - f ⟨0, by omega⟩) / (ξ ⟨1, hn⟩ - ξ ⟨0, by omega⟩) := by
  rw [newtonCoeffVec_eq_consecDividedDiff hξ f ⟨1, hn⟩,
    consecDividedDiff_succ hξ f 0 0 (by omega), consecDividedDiff_zero, consecDividedDiff_zero]

/-- Third Newton coefficient $\Delta_{q, 3} f$ (`eq:divdiff123`). -/
theorem newtonCoeffVec_two (hn : 3 ≤ n) {ξ : Fin n → F} (hξ : Function.Injective ξ)
    (f : Fin n → F) : newtonCoeffVec ξ (isUnit_sub_of_injective hξ) f ⟨2, hn⟩ =
      f ⟨0, by omega⟩ / ((ξ ⟨0, by omega⟩ - ξ ⟨1, by omega⟩) * (ξ ⟨0, by omega⟩ - ξ ⟨2, hn⟩)) +
        f ⟨1, by omega⟩ / ((ξ ⟨1, by omega⟩ - ξ ⟨0, by omega⟩) * (ξ ⟨1, by omega⟩ - ξ ⟨2, hn⟩)) +
        f ⟨2, hn⟩ / ((ξ ⟨2, hn⟩ - ξ ⟨0, by omega⟩) * (ξ ⟨2, hn⟩ - ξ ⟨1, by omega⟩)) := by
  let emb : Fin 3 ↪ Fin n := (Fin.castLEOrderEmb hn).toEmbedding
  have hmap : Finset.map emb Finset.univ = Finset.Iic (⟨2, hn⟩ : Fin n) := by
    ext ⟨m, _⟩; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def,
      emb, RelEmbedding.coe_toEmbedding, Fin.castLEOrderEmb_apply, Fin.castLE, Fin.mk.injEq]
    exact ⟨fun ⟨r, _⟩ ↦ by have := r.isLt; omega, fun hle ↦ ⟨⟨m, by omega⟩, rfl⟩⟩
  have herase : ∀ r : Fin 3,
      (Finset.map emb Finset.univ).erase (emb r) = Finset.map emb (Finset.univ.erase r) :=
    fun r ↦ by ext m; simp [Finset.mem_erase]
  rw [newtonCoeffVec_eq_sum_div hξ f ⟨2, hn⟩, ← hmap, Finset.sum_map]
  simp_rw [herase, Finset.prod_map]; rw [Fin.sum_univ_three,
    (by decide : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2}),
    (by decide : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2}),
    (by decide : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1}),
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]; rfl
end DividedDifferences

/-! ### Sibling-level specialization on `DegeneracyGraph L` -/

namespace DegeneracyGraph
section SiblingSpecialization
variable {L : ℕ} (Γ : DegeneracyGraph L)

/-- Index $L - 1 : \mathrm{Fin}\,L$ of the final transition $V_{L-1} \to V_L$ ($L \ge 1$). -/
def lastLayerIdx (hL : 1 ≤ L) : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
@[simp] theorem val_lastLayerIdx (hL : 1 ≤ L) : (lastLayerIdx hL).1 = L - 1 := by rfl

/-- `(lastLayerIdx hL).succ` is `Fin.last L`. -/
theorem lastLayerIdx_succ (hL : 1 ≤ L) : (lastLayerIdx hL).succ = Fin.last L :=
  Fin.ext (Nat.sub_add_cancel hL)

/-- Number of children $|\mathrm{Ch}_L(q)|$ of $q \in V_{L-1}$ (`lem:newton`). -/
abbrev siblingCard (hL : 1 ≤ L) (q : Γ.Node (lastLayerIdx hL).castSucc) : ℕ :=
  (Γ.children (lastLayerIdx hL) q).card

/-- Order-preserving enumeration of $\mathrm{Ch}_L(q) \subseteq V_L$ for $q \in V_{L-1}$. -/
noncomputable def siblingNodes (hL : 1 ≤ L) (q : Γ.Node (lastLayerIdx hL).castSucc) :
    Fin (Γ.siblingCard hL q) ↪o Γ.FinalNode :=
  ((Γ.children (lastLayerIdx hL) q).orderEmbOfFin rfl).trans
    (Fin.castOrderIso (congrArg Γ.layerCard (lastLayerIdx_succ hL))).toOrderEmbedding

@[simp] theorem ancestor_siblingNodes_succ (hL : 1 ≤ L) (q : Γ.Node (lastLayerIdx hL).castSucc)
    (k : Fin (Γ.siblingCard hL q)) : Γ.ancestor (Γ.siblingNodes hL q k) (lastLayerIdx hL).succ =
      (Γ.children (lastLayerIdx hL) q).orderEmbOfFin rfl k := by
  cases L with | zero => omega | succ m => exact Γ.ancestor_last _

/-- Every enumerated sibling in `siblingNodes hL q` has penultimate ancestor $q$. -/
theorem ancestor_siblingNodes_castSucc (hL : 1 ≤ L) (q : Γ.Node (lastLayerIdx hL).castSucc)
    (k : Fin (Γ.siblingCard hL q)) :
    Γ.ancestor (Γ.siblingNodes hL q k) (lastLayerIdx hL).castSucc = q := by
  rw [Γ.ancestor_castSucc, Γ.ancestor_siblingNodes_succ]
  exact Γ.mem_children_iff.mp (Finset.orderEmbOfFin_mem _ rfl k)

/-- Bijection $V_L \simeq \sum_{q \in V_{L-1}} \mathrm{Fin}\,|\mathrm{Ch}_L(q)|$. -/
noncomputable def finalNodeEquivSigmaSibling (hL : 1 ≤ L) :
    Γ.FinalNode ≃ Σ q : Γ.Node (lastLayerIdx hL).castSucc, Fin (Γ.siblingCard hL q) where
  toFun T := ⟨Γ.ancestor T (lastLayerIdx hL).castSucc,
    ⟨ordRank (Γ.children (lastLayerIdx hL) (Γ.ancestor T (lastLayerIdx hL).castSucc))
      (Γ.ancestor T (lastLayerIdx hL).succ),
      ordRank_lt_card (Γ.ancestor_succ_mem_children T (lastLayerIdx hL))⟩⟩
  invFun p := Γ.siblingNodes hL p.1 p.2
  left_inv T := by
    dsimp only [siblingNodes, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
      Fin.castOrderIso_apply]
    rw [orderEmbOfFin_ordRank (Γ.ancestor_succ_mem_children T (lastLayerIdx hL))]
    cases L with | zero => omega | succ m => exact Γ.ancestor_last T
  right_inv := fun ⟨q, k⟩ ↦ by
    have hS : ∀ q' (k' : Fin (Γ.siblingCard hL q')), q' = q → k'.1 = k.1 →
        (⟨q', k'⟩ : Σ u, Fin (Γ.siblingCard hL u)) = ⟨q, k⟩ := by
      rintro q' k' rfl hk; exact congrArg _ (Fin.ext hk)
    refine hS _ _ (Γ.ancestor_siblingNodes_castSucc hL q k) ?_; dsimp only
    rw [Γ.ancestor_siblingNodes_castSucc, Γ.ancestor_siblingNodes_succ, ordRank_orderEmbOfFin]
@[simp] theorem finalNodeEquivSigmaSibling_symm_apply (hL : 1 ≤ L)
    (q : Γ.Node (lastLayerIdx hL).castSucc) (k : Fin (Γ.siblingCard hL q)) :
    (Γ.finalNodeEquivSigmaSibling hL).symm ⟨q, k⟩ = Γ.siblingNodes hL q k := by rfl

/-- Eigenvalue tuple $\xi_1, \dots, \xi_n$ of $C_L$ on $\mathrm{Ch}_L(q)$ (`lem:newton`). -/
noncomputable def siblingEigenvalues {R : Type*} (hL : 1 ≤ L) (x : Γ.Eigenvalues R)
    (q : Γ.Node (lastLayerIdx hL).castSucc) : Fin (Γ.siblingCard hL q) → R :=
  fun k ↦ x (lastLayerIdx hL) ((Γ.children (lastLayerIdx hL) q).orderEmbOfFin rfl k)
@[simp] theorem siblingEigenvalues_apply {R : Type*} (hL : 1 ≤ L) (x : Γ.Eigenvalues R)
    (q : Γ.Node (lastLayerIdx hL).castSucc) (k : Fin (Γ.siblingCard hL q)) :
    Γ.siblingEigenvalues hL x q k =
      x (lastLayerIdx hL) ((Γ.children (lastLayerIdx hL) q).orderEmbOfFin rfl k) := by rfl

/-- `siblingEigenvalues` agrees with the final coordinate of `evalPoint` at the $k$-th child. -/
theorem siblingEigenvalues_eq_evalPoint {R : Type*} (hL : 1 ≤ L) (x : Γ.Eigenvalues R)
    (q : Γ.Node (lastLayerIdx hL).castSucc) (k : Fin (Γ.siblingCard hL q)) :
    Γ.siblingEigenvalues hL x q k = Γ.evalPoint x (Γ.siblingNodes hL q k) (lastLayerIdx hL) := by
  rw [evalPoint_apply, ancestor_siblingNodes_succ, siblingEigenvalues_apply]

/-- Distinct sibling eigenvalues on $\mathrm{Ch}_L(q)$ yield injective `siblingEigenvalues`. -/
theorem injective_siblingEigenvalues {R : Type*} (hL : 1 ≤ L) (x : Γ.Eigenvalues R)
    (q : Γ.Node (lastLayerIdx hL).castSucc)
    (hInj : Set.InjOn (x (lastLayerIdx hL)) (Γ.children (lastLayerIdx hL) q)) :
    Function.Injective (Γ.siblingEigenvalues hL x q) := fun k₁ k₂ hEq ↦
  ((Γ.children (lastLayerIdx hL) q).orderEmbOfFin rfl).injective
    (hInj (Finset.orderEmbOfFin_mem _ rfl k₁) (Finset.orderEmbOfFin_mem _ rfl k₂) hEq)

section SiblingCommRing

variable {R : Type*} [CommRing R] (hL : 1 ≤ L) (x : Γ.Eigenvalues R)
  (q : Γ.Node (lastLayerIdx hL).castSucc)

/-- Sibling Newton–Vandermonde matrix $W_q$ on $\mathrm{Ch}_L(q)$ (`lem:newton`). -/
noncomputable def siblingNewtonMatrix :
    Matrix (Fin (Γ.siblingCard hL q)) (Fin (Γ.siblingCard hL q)) R :=
  newtonVandermondeMatrix (Γ.siblingEigenvalues hL x q)
theorem siblingNewtonMatrix_def :
    Γ.siblingNewtonMatrix hL x q = newtonVandermondeMatrix (Γ.siblingEigenvalues hL x q) := by rfl
@[simp] theorem siblingNewtonMatrix_apply (k d : Fin (Γ.siblingCard hL q)) :
    Γ.siblingNewtonMatrix hL x q k d = (newtonBasisPoly (Γ.siblingEigenvalues hL x q) d).eval
      (Γ.siblingEigenvalues hL x q k) := by rfl

/-- Determinant of $W_q$ over ordered sibling pairs in $\mathrm{Ch}_L(q)$ (`eq:fact2`). -/
theorem det_siblingNewtonMatrix :
    (Γ.siblingNewtonMatrix hL x q).det = ∏ b ∈ Γ.children (lastLayerIdx hL) q,
      ∏ b' ∈ (Γ.children (lastLayerIdx hL) q).filter (b < ·),
        (x (lastLayerIdx hL) b' - x (lastLayerIdx hL) b) := by
  let s := Γ.children (lastLayerIdx hL) q; let emb := s.orderEmbOfFin rfl
  rw [siblingNewtonMatrix_def, det_newtonVandermondeMatrix]
  refine Finset.prod_bij (fun k _ ↦ emb k) (fun k _ ↦ Finset.orderEmbOfFin_mem s rfl k)
    (fun _ _ _ _ h ↦ emb.injective h) (fun b hb ↦ ⟨(s.orderIsoOfFin rfl).symm ⟨b, hb⟩,
      Finset.mem_univ _, congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨b, hb⟩)⟩)
    fun k _ ↦ Finset.prod_bij (fun m _ ↦ emb m) (fun m hm ↦ Finset.mem_filter.mpr
      ⟨Finset.orderEmbOfFin_mem s rfl m, emb.lt_iff_lt.mpr (Finset.mem_Ioi.mp hm)⟩)
      (fun _ _ _ _ h ↦ emb.injective h) (fun b' hb' ↦ by
        obtain ⟨hb's, hlt⟩ := Finset.mem_filter.mp hb'
        let m := (s.orderIsoOfFin rfl).symm ⟨b', hb's⟩
        have hm : emb m = b' := congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply _)
        exact ⟨m, Finset.mem_Ioi.mpr (emb.lt_iff_lt.mp (hm.symm ▸ hlt)), hm⟩) fun _ _ ↦ rfl

/-- Sibling Newton coefficients $\Delta_{q, d} f$ of $f : V_L \to R$ on $\mathrm{Ch}_L(q)$
(`lem:newton`, `eq:newtoninterp`). -/
noncomputable def siblingNewtonCoeff
    (hξ : ∀ ⦃k m : Fin (Γ.siblingCard hL q)⦄,
      k < m → IsUnit (Γ.siblingEigenvalues hL x q m - Γ.siblingEigenvalues hL x q k))
    (f : Γ.FinalNode → R) : Fin (Γ.siblingCard hL q) → R :=
  newtonCoeffVec (Γ.siblingEigenvalues hL x q) hξ (f ∘ Γ.siblingNodes hL q)

section WithSiblingUnits
variable (hξ : ∀ ⦃k m : Fin (Γ.siblingCard hL q)⦄,
  k < m → IsUnit (Γ.siblingEigenvalues hL x q m - Γ.siblingEigenvalues hL x q k))

@[simp] theorem siblingNewtonCoeff_apply (f : Γ.FinalNode → R) (d : Fin (Γ.siblingCard hL q)) :
    Γ.siblingNewtonCoeff hL x q hξ f d =
      newtonCoeffVec (Γ.siblingEigenvalues hL x q) hξ (f ∘ Γ.siblingNodes hL q) d := by rfl

/-- Sibling Newton expansion $f(\mathrm{child}_k(q)) = \sum_{d \le k} (W_q)_{k, d} \Delta_{q, d} f$
(`eq:newtoninterp`). -/
theorem sum_Iic_siblingNewtonMatrix_mul_siblingNewtonCoeff
    (f : Γ.FinalNode → R) (k : Fin (Γ.siblingCard hL q)) :
    ∑ d ∈ Finset.Iic k, Γ.siblingNewtonMatrix hL x q k d * Γ.siblingNewtonCoeff hL x q hξ f d =
      f (Γ.siblingNodes hL q k) :=
  sum_Iic_newtonVandermondeMatrix_mul_newtonCoeffVec
    (Γ.siblingEigenvalues hL x q) hξ (f ∘ Γ.siblingNodes hL q) k

/-- Sibling Newton coefficients of `Pi.single T 1` vanish when $T \notin \mathrm{Ch}_L(q)$
(`sec:inverse-evaluation`). -/
theorem siblingNewtonCoeff_single_of_ancestor_ne {T : Γ.FinalNode}
    (hne : Γ.ancestor T (lastLayerIdx hL).castSucc ≠ q) (d : Fin (Γ.siblingCard hL q)) :
    Γ.siblingNewtonCoeff hL x q hξ (Pi.single T 1) d = 0 := by
  have hc : (Pi.single T (1 : R)) ∘ Γ.siblingNodes hL q = 0 := funext fun k ↦
    Pi.single_eq_of_ne (by rintro rfl; exact hne (Γ.ancestor_siblingNodes_castSucc hL q k)) 1
  rw [siblingNewtonCoeff_apply, hc, newtonCoeffVec_def, Matrix.mulVec_zero, Pi.zero_apply]
end WithSiblingUnits
end SiblingCommRing

section SiblingField
variable {F : Type*} [Field F] (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
  (q : Γ.Node (lastLayerIdx hL).castSucc)

/-- Sibling divided-difference matrix $Q_q = W_q^{-1}$ on $\mathrm{Ch}_L(q)$ (`rem:divdiff`). -/
noncomputable def siblingDividedDiffMatrix :
    Matrix (Fin (Γ.siblingCard hL q)) (Fin (Γ.siblingCard hL q)) F :=
  dividedDiffMatrix (Γ.siblingEigenvalues hL x q)
theorem siblingDividedDiffMatrix_def :
    Γ.siblingDividedDiffMatrix hL x q = dividedDiffMatrix (Γ.siblingEigenvalues hL x q) := by rfl
@[simp] theorem siblingDividedDiffMatrix_apply (d k : Fin (Γ.siblingCard hL q)) :
    Γ.siblingDividedDiffMatrix hL x q d k =
      dividedDiffMatrix (Γ.siblingEigenvalues hL x q) d k := by rfl

/-- Over a field $F$, $W_q^{-1} = Q_q$ when sibling eigenvalues on $\mathrm{Ch}_L(q)$ are distinct
(`rem:divdiff`). -/
theorem inv_siblingNewtonMatrix
    (hInj : Set.InjOn (x (lastLayerIdx hL)) (Γ.children (lastLayerIdx hL) q)) :
    (Γ.siblingNewtonMatrix hL x q)⁻¹ = Γ.siblingDividedDiffMatrix hL x q :=
  inv_newtonVandermondeMatrix (Γ.injective_siblingEigenvalues hL x q hInj)

/-- Over a field $F$, $\Delta_{q, d}(e_{\mathrm{child}_k(q)}) = (Q_q)_{d, k}$
(`sec:inverse-evaluation`). -/
theorem siblingNewtonCoeff_single_siblingNodes
    (hInj : Set.InjOn (x (lastLayerIdx hL)) (Γ.children (lastLayerIdx hL) q))
    (k d : Fin (Γ.siblingCard hL q)) :
    Γ.siblingNewtonCoeff hL x q
        (isUnit_sub_of_injective (Γ.injective_siblingEigenvalues hL x q hInj))
        (Pi.single (Γ.siblingNodes hL q k) 1) d =
      Γ.siblingDividedDiffMatrix hL x q d k := by
  have hc : (Pi.single (Γ.siblingNodes hL q k) (1 : F)) ∘ Γ.siblingNodes hL q = Pi.single k 1 := by
    ext r; simp [Pi.single_apply]
  rw [siblingNewtonCoeff_apply, hc, newtonCoeffVec_def,
    inv_newtonVandermondeMatrix (Γ.injective_siblingEigenvalues hL x q hInj),
    Matrix.mulVec_single_one]; rfl
end SiblingField
end SiblingSpecialization
end DegeneracyGraph
end Papers.arxiv_2610_20368
