module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Macias Marques, Chris McDaniel,
   Alexandra Seceleanu, "Corrigendum to "Higher Lorentzian polynomials,...in codimension two"
   [International Mathematics Research Notices, Volume 2025, Issue 13, July 2025,
   arXiv:2208.05653]", arXiv:2602.09976 (v1), https://arxiv.org/abs/2602.09976. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.GesselViennot
public import Mathlib.Algebra.Polynomial.RingDivision
public import Papers.arxiv_2602_09976.Basic

import Mathlib.Tactic

/-!
# Mixed Hessian Determinants and Weighted NE Lattice Paths

Formalization of Section 4 of `arXiv:2602.09976v1`, establishing
the matrix factorization formula for permuted mixed Hessians, the acyclic NE lattice path
model and Lindström–Gessel–Viennot interpretation of weighted path minors, the Plücker
expansion, cone positivity properties, the univariate specialization determining the
$\alpha^i$-statistic via order of vanishing at $t = 0$, and the worked table of Example 4.2.

## Main declarations

* `Papers.arxiv_2602_09976.elemBivar`, `linearProd_eq_sum_elemBivar`, `weightedPathMat`,
  `weightedPathMatFin`: bivariate elementary weighted sums and weighted NE lattice path matrix
  $W_{d - 2r}(\underline{x}, \underline{y})$
* `Papers.arxiv_2602_09976.NEVert`, `NEArrow`, `neLattice_isAcyclic`, `neSource`, `neTarget`,
  `neWeight`, `totalPathWeight_neLattice_eq`, `neLattice_nonIntersecting_eq_one`,
  `minor_weightedPathMat_eq_sum_nonIntersecting`, `minor_weightedPathMat_eq_zero_of_lt`:
  finite acyclic NE lattice network and Lindström–Gessel–Viennot expansion
* `Papers.arxiv_2602_09976.constantCoeff_diffOp_monomial_bivar`,
  `permutedMixedHessian_eq_factor_entry`, `permutedMixedHessian_eq_factor`,
  `exchangeMatrix_mul_derivHessian_eq_contiguousSubmatrix`,
  `det_permutedMixedHessian_eq_sum_maxMinor`: matrix factorization (`\eqref{eq:factor}`) and
  Plücker expansion (`\label{lem:Plucker}`, `\eqref{eq:detMixed}`)
* `Papers.arxiv_2602_09976.greedyPathTuple`, `greedyPathTuple_isNonIntersecting`,
  `minor_weightedPathMat_nonneg_of_nonneg`, `minor_weightedPathMat_pos_of_pos`,
  `exists_minor_weightedPathMat_pos_of_closedCone`: greedy East-then-North path system and
  cone positivity for weighted path minors
* `Papers.arxiv_2602_09976.specWeightedPathMinor`, `eval_specWeightedPathMinor`,
  `specWeightedPathMinor_eq_X_pow_mul`, `specWeightedPathMinor_ne_zero`,
  `rootMultiplicity_zero_specWeightedPathMinor`: univariate specialization
* `Papers.arxiv_2602_09976.example_4_2`, `example_4_2_row9_printed_counterexample`:
  verification of all ten entries of Example 4.2 and counterexample to
  the misprinted degree-5 second monomial in row $K = \{1, 3, 4\}$

## Source correspondence

* `arXiv:2602.09976v1` (`20260205LorentzianErratav12.tex`, Section 4, pp. 13–15):
  - Equation `\eqref{eq:factor}` (`[MMS, Lemma 4.19]`): `permutedMixedHessian_eq_factor_entry`,
    `permutedMixedHessian_eq_factor`
  - Lemma 4.1 (`\label{lem:Plucker}`, Equations `\eqref{eq:detMixed}`, `\eqref{eq:Pathsystem}`):
    `det_permutedMixedHessian_eq_sum_maxMinor`, `minor_weightedPathMat_eq_sum_nonIntersecting`,
    `minor_weightedPathMat_eq_zero_of_lt`
  - Example 4.2: `example_4_2`
  - Lemma 4.3: `specWeightedPathMinor_eq_X_pow_mul`,
    `specWeightedPathMinor_ne_zero`, `rootMultiplicity_zero_specWeightedPathMinor`

## Formalization Notes

* In Example 4.2 (`arXiv:2602.09976v1`, `20260205LorentzianErratav12.tex`, line 724), the
  row $K = \{1, 3, 4\}$ ($K + r = \{3, 5, 6\}$) prints
  $X_1^3 X_2^2 Y_2 + X_1^2 X_2^2 Y_1$, where the second term has total degree $5$ instead of
  $6$; the true minor is $X_1^3 X_2^2 Y_2 + X_1^2 X_2^3 Y_1$ (proved in `example_4_2` and
  witnessed by `example_4_2_row9_printed_counterexample`).
-/

public section

namespace Papers.arxiv_2602_09976

open MvPolynomial Finset Matrix TauCeti

/-! ### 1. Bivariate Elementary Weighted Sums and Weighted NE Lattice Path Matrix -/

/-- Bivariate elementary weighted sum
$e_e(\underline{x}, \underline{y}) = \sum_{|S| = e} (\prod_{s \in S} x_s)(\prod_{s \notin S} y_s)$
recording the total weight of NE lattice paths of length $m$ taking exactly $e$ East steps. -/
def elemBivar {R : Type*} [CommRing R] {m : ℕ} (x y : Fin m → R) (e : ℕ) : R :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard e,
    (∏ s ∈ S, x s) * (∏ s ∈ Finset.univ \ S, y s)

theorem elemBivar_def {R : Type*} [CommRing R] {m : ℕ} (x y : Fin m → R) (e : ℕ) :
    elemBivar x y e =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard e,
        (∏ s ∈ S, x s) * (∏ s ∈ Finset.univ \ S, y s) := by rfl

theorem elemBivar_of_gt {R : Type*} [CommRing R] {m e : ℕ} (x y : Fin m → R) (he : m < e) :
    elemBivar x y e = 0 := by
  rw [elemBivar_def, Finset.powersetCard_eq_empty.mpr (by simpa using he), Finset.sum_empty]

theorem elemBivar_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m : ℕ} (x y : Fin m → R) (e : ℕ) :
    f (elemBivar x y e) = elemBivar (f ∘ x) (f ∘ y) e := by
  simp only [elemBivar_def, map_sum, map_mul, map_prod, Function.comp_apply]

/-- Expansion of the product of linear forms $\prod_{s=0}^{m-1} (x_s x + y_s y)$ in the monomial
basis via `elemBivar`. -/
theorem linearProd_eq_sum_elemBivar {m : ℕ} (x y : Fin m → ℝ) :
    linearProd x y =
      ∑ e ∈ Finset.range (m + 1), C (elemBivar x y e) * X 0 ^ e * X 1 ^ (m - e) := by
  rw [linearProd_def, Finset.prod_add]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      (∏ s ∈ S, C (x s) * (X 0 : MvPolynomial (Fin 2) ℝ)) *
        (∏ s ∈ Finset.univ \ S, C (y s) * (X 1 : MvPolynomial (Fin 2) ℝ)) =
      C ((∏ s ∈ S, x s) * (∏ s ∈ Finset.univ \ S, y s)) *
        X 0 ^ S.card * X 1 ^ (m - S.card) := fun S _ ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← map_prod C, ← map_prod C, map_mul C, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_fin]
    ring
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hfib : (Finset.univ : Finset (Fin m)).powerset.filter (fun S ↦ S.card = e) =
      (Finset.univ : Finset (Fin m)).powersetCard e := by ext S; simp [Finset.mem_powersetCard]
  rw [hfib, elemBivar_def, map_sum C, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]

/-- The bi-infinite weighted NE lattice path matrix $W_m(\underline{x}, \underline{y})$ whose
$(k, l)$ entry is `elemBivar x y (k - l)` when $0 \le k - l \le m$ and $0$ otherwise. -/
def weightedPathMat {R : Type*} [CommRing R] {m : ℕ} (x y : Fin m → R) : Matrix ℕ ℕ R :=
  Matrix.of fun k l ↦ if l ≤ k ∧ k - l ≤ m then elemBivar x y (k - l) else 0

theorem weightedPathMat_def {R : Type*} [CommRing R] {m : ℕ} (x y : Fin m → R) :
    weightedPathMat x y =
      Matrix.of fun k l ↦ if l ≤ k ∧ k - l ≤ m then elemBivar x y (k - l) else 0 := by rfl

@[simp]
theorem weightedPathMat_apply {R : Type*} [CommRing R] {m : ℕ} (x y : Fin m → R) (k l : ℕ) :
    weightedPathMat x y k l = if l ≤ k ∧ k - l ≤ m then elemBivar x y (k - l) else 0 := by rfl

theorem weightedPathMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m : ℕ} (x y : Fin m → R) :
    (weightedPathMat x y).map f = weightedPathMat (f ∘ x) (f ∘ y) := by
  ext k l
  simp only [Matrix.map_apply, weightedPathMat_apply]
  split_ifs
  · exact elemBivar_map f x y (k - l)
  · exact map_zero f

theorem minor_weightedPathMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m k : ℕ} (x y : Fin m → R) (K J : Fin k → ℕ) :
    f (minor (weightedPathMat x y) K J) = minor (weightedPathMat (f ∘ x) (f ∘ y)) K J := by
  rw [minor_def, minor_def, RingHom.map_det_submatrix, weightedPathMat_map]

/-- The finite $(d - r + 1) \times (r + 1)$ submatrix of $W_{d - 2r}(\underline{x}, \underline{y})$
with rows indexed by $k + r$ ($0 \le k \le d - r$) and columns indexed by $r + q$
($0 \le q \le r$). -/
def weightedPathMatFin {R : Type*} [CommRing R] (d r : ℕ) (x y : Fin (d - 2 * r) → R) :
    Matrix (Fin (d - r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun k q ↦ weightedPathMat x y (k.1 + r) (r + q.1)

theorem weightedPathMatFin_def {R : Type*} [CommRing R] (d r : ℕ) (x y : Fin (d - 2 * r) → R) :
    weightedPathMatFin d r x y =
      Matrix.of fun k q ↦ weightedPathMat x y (k.1 + r) (r + q.1) := by rfl

@[simp]
theorem weightedPathMatFin_apply {R : Type*} [CommRing R] (d r : ℕ) (x y : Fin (d - 2 * r) → R)
    (k : Fin (d - r + 1)) (q : Fin (r + 1)) :
    weightedPathMatFin d r x y k q = weightedPathMat x y (k.1 + r) (r + q.1) := by rfl

/-! ### 2. Acyclic NE Lattice Network and Lindström–Gessel–Viennot (`\eqref{eq:Pathsystem}`) -/

/-- Lattice vertex $(u, v) \in \mathbb{Z}^2$ in the bounded NE lattice strip
$0 \le u + v \le m$, $-N \le u \le 0$, $0 \le v \le m + N$. -/
@[ext]
structure NEVert (m N : ℕ) where
  /-- Horizontal lattice coordinate $u$. -/
  x : ℤ
  /-- Vertical lattice coordinate $v$. -/
  y : ℤ
  sum_nonneg : 0 ≤ x + y
  sum_le : x + y ≤ m
  x_ge : -(N : ℤ) ≤ x
  x_le : x ≤ 0
  y_nonneg : 0 ≤ y
  y_le : y ≤ m + N
  deriving DecidableEq

instance instFiniteNEVert (m N : ℕ) : Finite (NEVert m N) := by
  refine Finite.of_injective
    (fun v : NEVert m N ↦
      ((⟨(-v.x).toNat, by have := v.x_ge; have := v.x_le; omega⟩ : Fin (N + 1)),
       (⟨v.y.toNat, by have := v.y_nonneg; have := v.y_le; omega⟩ : Fin (m + N + 1)))) ?_
  intro u v h
  have hx : (-u.x).toNat = (-v.x).toNat := congrArg (fun p ↦ p.1.1) h
  have hy : u.y.toNat = v.y.toNat := congrArg (fun p ↦ p.2.1) h
  have hu1 := u.x_le; have hv1 := v.x_le; have hu2 := u.y_nonneg; have hv2 := v.y_nonneg
  exact NEVert.ext (by omega) (by omega)

/-- Directed NE lattice step from `u` to `v`: either an East step `(x + 1, y)` or a North step
`(x, y + 1)`. -/
inductive NEArrow (m N : ℕ) (u v : NEVert m N) : Type
  | east (hx : v.x = u.x + 1) (hy : v.y = u.y)
  | north (hx : v.x = u.x) (hy : v.y = u.y + 1)
  deriving DecidableEq

instance instSubsingletonNEArrow (m N : ℕ) (u v : NEVert m N) : Subsingleton (NEArrow m N u v) :=
  ⟨fun a b ↦ by cases a <;> cases b <;> first | rfl | omega⟩

private lemma neArrow_sum {m N : ℕ} {u v : NEVert m N} (e : NEArrow m N u v) :
    v.x + v.y = u.x + u.y + 1 := by
  cases e <;> omega

private lemma neWalk_sum {m N : ℕ} {u v : NEVert m N} (p : ArrowWalk (NEArrow m N) u v) :
    v.x + v.y = u.x + u.y + (@_root_.Quiver.Path.length _ ⟨NEArrow m N⟩ u v p) := by
  let _ : _root_.Quiver (NEVert m N) := ⟨NEArrow m N⟩
  induction p with
  | nil => simp
  | cons p e ih =>
    have hstep := neArrow_sum e
    simp only [_root_.Quiver.Path.length_cons] at ih ⊢
    omega

private lemma neWalk_coords_le {m N : ℕ} {u v : NEVert m N} (p : ArrowWalk (NEArrow m N) u v) :
    u.x ≤ v.x ∧ u.y ≤ v.y := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons _ e ih => cases e <;> exact ⟨by omega, by omega⟩

/-- The bounded NE lattice network `(NEVert m N, NEArrow m N)` is acyclic because every arrow
strictly increases the diagonal sum `x + y`. -/
theorem neLattice_isAcyclic (m N : ℕ) : @TauCeti.Quiver.IsAcyclic (NEVert m N) ⟨NEArrow m N⟩ := by
  let _ : _root_.Quiver (NEVert m N) := ⟨NEArrow m N⟩
  rw [TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero]
  intro a p
  have h := neWalk_sum (m := m) (N := N) p
  omega

/-- Source vertex $A_k = (-k, k)$ on the diagonal $u + v = 0$. -/
def neSource (m N k : ℕ) (hk : k ≤ N) : NEVert m N :=
  ⟨-(k : ℤ), k, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem neSource_def (m N k : ℕ) (hk : k ≤ N) :
    neSource m N k hk =
      ⟨-(k : ℤ), k, by omega, by omega, by omega, by omega, by omega, by omega⟩ := by rfl

@[simp] theorem neSource_x (m N k : ℕ) (hk : k ≤ N) : (neSource m N k hk).x = -(k : ℤ) := by rfl
@[simp] theorem neSource_y (m N k : ℕ) (hk : k ≤ N) : (neSource m N k hk).y = (k : ℤ) := by rfl

/-- Target vertex $B_l = (-l, m + l)$ on the diagonal $u + v = m$. -/
def neTarget (m N l : ℕ) (hl : l ≤ N) : NEVert m N :=
  ⟨-(l : ℤ), m + l, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem neTarget_def (m N l : ℕ) (hl : l ≤ N) :
    neTarget m N l hl =
      ⟨-(l : ℤ), m + l, by omega, by omega, by omega, by omega, by omega, by omega⟩ := by rfl

@[simp] theorem neTarget_x (m N l : ℕ) (hl : l ≤ N) : (neTarget m N l hl).x = -(l : ℤ) := by rfl
@[simp] theorem neTarget_y (m N l : ℕ) (hl : l ≤ N) :
    (neTarget m N l hl).y = (m : ℤ) + l := by rfl

/-- Diagonal edge weighting sending East edges from $u + v = s$ to $x_s$ and North edges from
$u + v = s$ to $y_s$. -/
def neWeight {R : Type*} {m N : ℕ} (x y : Fin m → R) :
    ∀ u v : NEVert m N, NEArrow m N u v → R
  | u, v, .east hx hy =>
      x ⟨(u.x + u.y).toNat, by have := u.sum_nonneg; have := v.sum_le; omega⟩
  | u, v, .north hx hy =>
      y ⟨(u.x + u.y).toNat, by have := u.sum_nonneg; have := v.sum_le; omega⟩

@[simp]
theorem neWeight_east {R : Type*} {m N : ℕ} (x y : Fin m → R)
    {u v : NEVert m N} (hx : v.x = u.x + 1) (hy : v.y = u.y) :
    neWeight x y u v (.east hx hy) =
      x ⟨(u.x + u.y).toNat, by have := u.sum_nonneg; have := v.sum_le; omega⟩ := by rfl

@[simp]
theorem neWeight_north {R : Type*} {m N : ℕ} (x y : Fin m → R)
    {u v : NEVert m N} (hx : v.x = u.x) (hy : v.y = u.y + 1) :
    neWeight x y u v (.north hx hy) =
      y ⟨(u.x + u.y).toNat, by have := u.sum_nonneg; have := v.sum_le; omega⟩ := by rfl

private def eastPrefix (m e : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun s : Fin m ↦ s.1 < e

private lemma eastPrefix_zero (m : ℕ) : eastPrefix m 0 = ∅ := by
  ext s; simp [eastPrefix]

private lemma eastPrefix_full {m e : ℕ} (he : m ≤ e) : eastPrefix m e = Finset.univ := by
  ext s; simp [eastPrefix, lt_of_lt_of_le s.2 he]

private lemma eastPrefix_succ {m t : ℕ} (ht : t < m) :
    eastPrefix m (t + 1) = insert ⟨t, ht⟩ (eastPrefix m t) := by
  ext s; simp only [eastPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]; omega

private lemma card_eastPrefix {m e : ℕ} (he : e ≤ m) : (eastPrefix m e).card = e := by
  induction e with
  | zero => simp [eastPrefix_zero]
  | succ e ih =>
    have hlt : e < m := Nat.lt_of_succ_le he
    rw [eastPrefix_succ hlt, Finset.card_insert_of_notMem (by simp [eastPrefix]), ih hlt.le]

private lemma card_eastPrefix_le (m t : ℕ) : (eastPrefix m t).card ≤ t := by
  rcases le_total t m with h | h
  · exact (card_eastPrefix h).le
  · rw [eastPrefix_full h, Finset.card_fin]; exact h

private def eastSetOfWalk {m N : ℕ} {u v : NEVert m N}
    (p : ArrowWalk (NEArrow m N) u v) : Finset (Fin m) :=
  @_root_.Quiver.Path.rec (NEVert m N) ⟨NEArrow m N⟩ u (fun _ _ ↦ Finset (Fin m))
    ∅
    (fun {w v'} _ e acc ↦
      match e with
      | .east hx hy =>
          insert ⟨(w.x + w.y).toNat, by have := w.sum_nonneg; have := v'.sum_le; omega⟩ acc
      | .north _ _ => acc)
    v p

private lemma eastSetOfWalk_nil {m N : ℕ} (u : NEVert m N) :
    eastSetOfWalk (ArrowWalk.nil u : ArrowWalk (NEArrow m N) u u) = ∅ := rfl

private lemma eastSetOfWalk_cons_east {m N : ℕ} {u w v : NEVert m N}
    (p : ArrowWalk (NEArrow m N) u w) (hx : v.x = w.x + 1) (hy : v.y = w.y) :
    eastSetOfWalk (p.cons (.east hx hy)) =
      insert ⟨(w.x + w.y).toNat, by have := w.sum_nonneg; have := v.sum_le; omega⟩
        (eastSetOfWalk p) := rfl

private lemma eastSetOfWalk_cons_north {m N : ℕ} {u w v : NEVert m N}
    (p : ArrowWalk (NEArrow m N) u w) (hx : v.x = w.x) (hy : v.y = w.y + 1) :
    eastSetOfWalk (p.cons (.north hx hy)) = eastSetOfWalk p := rfl

private lemma eastSetOfWalk_mem_bounds {m N : ℕ} {u v : NEVert m N}
    (p : ArrowWalk (NEArrow m N) u v) {s : Fin m} (hs : s ∈ eastSetOfWalk p) :
    u.x + u.y ≤ (s.1 : ℤ) ∧ (s.1 : ℤ) < v.x + v.y := by
  induction p with
  | nil => rw [eastSetOfWalk_nil] at hs; simp at hs
  | @cons w v' p e ih =>
    cases e with
    | east hx hy =>
      rw [eastSetOfWalk_cons_east, Finset.mem_insert] at hs
      rcases hs with rfl | hs'
      · have := neWalk_sum p; have := w.sum_nonneg; dsimp only; exact ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := ih hs'; exact ⟨h1, by omega⟩
    | north hx hy =>
      rw [eastSetOfWalk_cons_north] at hs
      obtain ⟨h1, h2⟩ := ih hs; exact ⟨h1, by omega⟩

private lemma eastSetOfWalk_card {m N : ℕ} {u v : NEVert m N}
    (p : ArrowWalk (NEArrow m N) u v) :
    (eastSetOfWalk p).card = (v.x - u.x).toNat := by
  induction p with
  | nil => rw [eastSetOfWalk_nil]; simp
  | @cons w v' p e ih =>
    have hle := (neWalk_coords_le p).1
    cases e with
    | east hx hy =>
      have hwn := w.sum_nonneg; have hvl := v'.sum_le
      have hnot : (⟨(w.x + w.y).toNat, by omega⟩ : Fin m) ∉ eastSetOfWalk p := fun hmem ↦ by
        have hlt := (eastSetOfWalk_mem_bounds p hmem).2
        dsimp only at hlt; omega
      rw [eastSetOfWalk_cons_east, Finset.card_insert_of_notMem hnot, ih]; omega
    | north hx hy => rw [eastSetOfWalk_cons_north, ih, hx]

private lemma pathWeight_neWeight_aux {R : Type*} [CommRing R] {m N : ℕ}
    (x y : Fin m → R) {u v : NEVert m N} (hu : u.x + u.y = 0)
    (p : ArrowWalk (NEArrow m N) u v) :
    pathWeight (neWeight x y) p =
      (∏ s ∈ eastSetOfWalk p, x s) *
        (∏ s ∈ eastPrefix m (v.x + v.y).toNat \ eastSetOfWalk p, y s) := by
  induction p with
  | nil => rw [eastSetOfWalk_nil]; simp [hu, eastPrefix_zero]
  | @cons w v' p e ih =>
    have hwn := w.sum_nonneg; have hvl := v'.sum_le; have hsum := neArrow_sum e
    let t : ℕ := (w.x + w.y).toNat
    have htm : t < m := by omega
    have hvt : (v'.x + v'.y).toNat = t + 1 := by omega
    let s₀ : Fin m := ⟨t, htm⟩
    have hs₀_not_E : s₀ ∉ eastSetOfWalk p := fun h ↦ by
      have hlt := (eastSetOfWalk_mem_bounds p h).2
      dsimp only [s₀, t] at hlt; omega
    have hs₀_not_I : s₀ ∉ eastPrefix m t := by simp [eastPrefix, s₀]
    rw [pathWeight_cons, ih, hvt, eastPrefix_succ htm]
    cases e with
    | east hx hy =>
      have hdiff : insert s₀ (eastPrefix m t) \ insert s₀ (eastSetOfWalk p) =
          eastPrefix m t \ eastSetOfWalk p := by
        ext s; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun h ↦ h2 (Or.inl h)), fun h ↦ h2 (Or.inr h)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, fun h ↦ h.elim (fun heq ↦ hs₀_not_I (heq ▸ h1)) h2⟩⟩
      rw [eastSetOfWalk_cons_east]
      change ((∏ s ∈ eastSetOfWalk p, x s) * ∏ s ∈ eastPrefix m t \ eastSetOfWalk p, y s) * x s₀ =
        (∏ s ∈ insert s₀ (eastSetOfWalk p), x s) *
          ∏ s ∈ insert s₀ (eastPrefix m t) \ insert s₀ (eastSetOfWalk p), y s
      rw [hdiff, Finset.prod_insert hs₀_not_E]
      ring
    | north hx hy =>
      have hs₀_not_D : s₀ ∉ eastPrefix m t \ eastSetOfWalk p :=
        fun h ↦ hs₀_not_I (Finset.mem_sdiff.mp h).1
      rw [eastSetOfWalk_cons_north]
      change ((∏ s ∈ eastSetOfWalk p, x s) * ∏ s ∈ eastPrefix m t \ eastSetOfWalk p, y s) * y s₀ =
        (∏ s ∈ eastSetOfWalk p, x s) *
          ∏ s ∈ insert s₀ (eastPrefix m t) \ eastSetOfWalk p, y s
      rw [Finset.insert_sdiff_of_notMem _ hs₀_not_E, Finset.prod_insert hs₀_not_D]
      ring

private lemma pathWeight_neWeight_eq {R : Type*} [CommRing R] {m N k l : ℕ}
    (x y : Fin m → R) (hk : k ≤ N) (hl : l ≤ N)
    (p : ArrowWalk (NEArrow m N) (neSource m N k hk) (neTarget m N l hl)) :
    pathWeight (neWeight x y) p =
      (∏ s ∈ eastSetOfWalk p, x s) * (∏ s ∈ Finset.univ \ eastSetOfWalk p, y s) := by
  have h := pathWeight_neWeight_aux x y (by simp) p
  have hsum : ((neTarget m N l hl).x + (neTarget m N l hl).y).toNat = m := by simp
  rwa [hsum, eastPrefix_full le_rfl] at h

private lemma eastSetOfWalk_inj_aux {m N : ℕ} {u v₁ v₂ : NEVert m N}
    (p₁ : ArrowWalk (NEArrow m N) u v₁) (p₂ : ArrowWalk (NEArrow m N) u v₂)
    (hsum : v₁.x + v₁.y = v₂.x + v₂.y) (hset : eastSetOfWalk p₁ = eastSetOfWalk p₂) :
    v₁ = v₂ ∧ HEq p₁ p₂ := by
  induction p₁ generalizing v₂ with
  | nil =>
    cases p₂ with
    | nil => exact ⟨rfl, HEq.rfl⟩
    | cons q₂ e₂ => have := neWalk_sum q₂; have := neArrow_sum e₂; omega
  | @cons w₁ v₁' q₁ e₁ ih =>
    cases p₂ with
    | nil => have := neWalk_sum q₁; have := neArrow_sum e₁; omega
    | cons q₂ e₂ =>
      rename_i w₂
      have hs1 := neArrow_sum e₁; have hs2 := neArrow_sum e₂
      have hwsum : w₁.x + w₁.y = w₂.x + w₂.y := by omega
      have hwn₁ := w₁.sum_nonneg; have hvl₁ := v₁'.sum_le
      have hwn₂ := w₂.sum_nonneg; have hvl₂ := v₂.sum_le
      let s₀ : Fin m := ⟨(w₁.x + w₁.y).toNat, by omega⟩
      have hs₀_not₁ : s₀ ∉ eastSetOfWalk q₁ := fun h ↦ by
        have hlt := (eastSetOfWalk_mem_bounds q₁ h).2; dsimp only [s₀] at hlt; omega
      have hs₀_not₂ : s₀ ∉ eastSetOfWalk q₂ := fun h ↦ by
        have hlt := (eastSetOfWalk_mem_bounds q₂ h).2; dsimp only [s₀] at hlt; omega
      have hs₀_eq : (⟨(w₂.x + w₂.y).toNat, by omega⟩ : Fin m) = s₀ := Fin.ext (by dsimp [s₀]; omega)
      cases e₁ with
      | east hx₁ hy₁ =>
        cases e₂ with
        | east hx₂ hy₂ =>
          rw [eastSetOfWalk_cons_east, eastSetOfWalk_cons_east] at hset
          have hset' : eastSetOfWalk q₁ = eastSetOfWalk q₂ := by
            change insert s₀ (eastSetOfWalk q₁) =
              insert ⟨(w₂.x + w₂.y).toNat, by omega⟩ (eastSetOfWalk q₂) at hset
            rw [hs₀_eq] at hset
            ext s
            by_cases hss : s = s₀
            · subst hss; exact iff_of_false hs₀_not₁ hs₀_not₂
            · simpa [Finset.mem_insert, hss] using congrArg (s ∈ ·) hset
          obtain ⟨rfl, hq⟩ := ih q₂ hwsum hset'
          obtain rfl : q₁ = q₂ := eq_of_heq hq
          have hv : v₁' = v₂ := NEVert.ext (by omega) (by omega)
          subst hv; exact ⟨rfl, HEq.rfl⟩
        | north hx₂ hy₂ =>
          rw [eastSetOfWalk_cons_east, eastSetOfWalk_cons_north] at hset
          exact (hs₀_not₂ (hset ▸ Finset.mem_insert_self s₀ _)).elim
      | north hx₁ hy₁ =>
        cases e₂ with
        | east hx₂ hy₂ =>
          rw [eastSetOfWalk_cons_north, eastSetOfWalk_cons_east] at hset
          exact (hs₀_not₁ (hset.symm ▸ hs₀_eq ▸ Finset.mem_insert_self _ _)).elim
        | north hx₂ hy₂ =>
          rw [eastSetOfWalk_cons_north, eastSetOfWalk_cons_north] at hset
          obtain ⟨rfl, hq⟩ := ih q₂ hwsum hset
          obtain rfl : q₁ = q₂ := eq_of_heq hq
          have hv : v₁' = v₂ := NEVert.ext (by omega) (by omega)
          subst hv; exact ⟨rfl, HEq.rfl⟩

private def prefixCount {m : ℕ} (S : Finset (Fin m)) (t : ℕ) : ℕ :=
  (S ∩ eastPrefix m t).card

private lemma prefixCount_le {m : ℕ} (S : Finset (Fin m)) (t : ℕ) :
    prefixCount S t ≤ S.card ∧ prefixCount S t ≤ t :=
  ⟨Finset.card_le_card Finset.inter_subset_left,
    (Finset.card_le_card Finset.inter_subset_right).trans (card_eastPrefix_le m t)⟩

private lemma prefixCount_succ {m : ℕ} (S : Finset (Fin m)) {t : ℕ} (ht : t < m) :
    prefixCount S (t + 1) = prefixCount S t + if (⟨t, ht⟩ : Fin m) ∈ S then 1 else 0 := by
  simp only [prefixCount, eastPrefix_succ ht]
  by_cases hmem : (⟨t, ht⟩ : Fin m) ∈ S
  · have heq : S ∩ insert ⟨t, ht⟩ (eastPrefix m t) = insert ⟨t, ht⟩ (S ∩ eastPrefix m t) := by
      ext s; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hS, h⟩ ↦ h.elim Or.inl (fun hi ↦ Or.inr ⟨hS, hi⟩),
        fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hmem, Or.inl heq⟩) (fun ⟨hS, hi⟩ ↦ ⟨hS, Or.inr hi⟩)⟩
    rw [heq, Finset.card_insert_of_notMem (by simp [eastPrefix]), ite_eq_left hmem]
  · have heq : S ∩ insert ⟨t, ht⟩ (eastPrefix m t) = S ∩ eastPrefix m t := by
      ext s; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hS, h⟩ ↦ ⟨hS, h.resolve_left (fun heq ↦ hmem (heq ▸ hS))⟩,
        fun ⟨hS, hi⟩ ↦ ⟨hS, Or.inr hi⟩⟩
    rw [heq, ite_eq_right hmem, add_zero]

private def vertAtStep {m N k : ℕ} (hk : k ≤ N) (S : Finset (Fin m)) (hS : S.card ≤ k)
    (t : ℕ) (ht : t ≤ m) : NEVert m N :=
  have ⟨h1, h2⟩ := prefixCount_le S t
  ⟨-(k : ℤ) + prefixCount S t, (k : ℤ) + (t - prefixCount S t),
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private def walkPrefixOfFinset {m N k : ℕ} (hk : k ≤ N) (S : Finset (Fin m)) (hS : S.card ≤ k) :
    ∀ (t : ℕ) (ht : t ≤ m), ArrowWalk (NEArrow m N) (neSource m N k hk) (vertAtStep hk S hS t ht)
  | 0, ht =>
    ArrowWalk.castTarget
      (NEVert.ext (by simp [vertAtStep, prefixCount, eastPrefix_zero])
        (by simp [vertAtStep, prefixCount, eastPrefix_zero]))
      (ArrowWalk.nil (neSource m N k hk))
  | t + 1, ht =>
    let p := walkPrefixOfFinset hk S hS t (Nat.le_of_succ_le ht)
    have hstep := prefixCount_succ S (Nat.lt_of_succ_le ht)
    have hle := prefixCount_le S t
    if hmem : (⟨t, Nat.lt_of_succ_le ht⟩ : Fin m) ∈ S then
      p.cons (.east (by simp [vertAtStep, hstep, hmem]; omega)
        (by simp [vertAtStep, hstep, hmem]))
    else
      p.cons (.north (by simp [vertAtStep, hstep, hmem])
        (by simp [vertAtStep, hstep, hmem]; omega))

private lemma eastSetOfWalk_castTarget {m N : ℕ} {u v₁ v₂ : NEVert m N} (h : v₁ = v₂)
    (p : ArrowWalk (NEArrow m N) u v₁) :
    eastSetOfWalk (ArrowWalk.castTarget h p) = eastSetOfWalk p := by
  cases h; rfl

private lemma eastSetOfWalk_walkPrefixOfFinset {m N k : ℕ} (hk : k ≤ N)
    (S : Finset (Fin m)) (hS : S.card ≤ k) (t : ℕ) (ht : t ≤ m) :
    eastSetOfWalk (walkPrefixOfFinset hk S hS t ht) = S ∩ eastPrefix m t := by
  induction t with
  | zero =>
    rw [walkPrefixOfFinset, eastSetOfWalk_castTarget, eastPrefix_zero, Finset.inter_empty]
    rfl
  | succ t ih =>
    have hlt : t < m := Nat.lt_of_succ_le ht
    have hsum : (vertAtStep hk S hS t hlt.le).x + (vertAtStep hk S hS t hlt.le).y = (t : ℤ) := by
      have := (prefixCount_le S t).2; simp [vertAtStep]; omega
    simp only [walkPrefixOfFinset]
    split_ifs with hmem
    · change insert ⟨((vertAtStep hk S hS t hlt.le).x +
          (vertAtStep hk S hS t hlt.le).y).toNat, by omega⟩
          (eastSetOfWalk (walkPrefixOfFinset hk S hS t hlt.le)) = S ∩ eastPrefix m (t + 1)
      rw [ih hlt.le, eastPrefix_succ hlt]
      have hs₀ : (⟨((vertAtStep hk S hS t hlt.le).x +
          (vertAtStep hk S hS t hlt.le).y).toNat, by omega⟩ : Fin m) = ⟨t, hlt⟩ :=
        Fin.ext (by simp [hsum])
      rw [hs₀]
      ext s; simp only [Finset.mem_insert, Finset.mem_inter]
      exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hmem, Or.inl heq⟩) (fun ⟨hS, hi⟩ ↦ ⟨hS, Or.inr hi⟩),
        fun ⟨hS, h⟩ ↦ h.elim Or.inl (fun hi ↦ Or.inr ⟨hS, hi⟩)⟩
    · change eastSetOfWalk (walkPrefixOfFinset hk S hS t hlt.le) = S ∩ eastPrefix m (t + 1)
      rw [ih hlt.le, eastPrefix_succ hlt]
      ext s; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hS, hi⟩ ↦ ⟨hS, Or.inr hi⟩,
        fun ⟨hS, h⟩ ↦ ⟨hS, h.resolve_left (fun heq ↦ hmem (heq ▸ hS))⟩⟩

private lemma mem_vertices_walkPrefixOfFinset {m N k : ℕ} (hk : k ≤ N)
    (S : Finset (Fin m)) (hS : S.card ≤ k) (t : ℕ) (ht : t ≤ m) {w : NEVert m N}
    (hw : w ∈ (walkPrefixOfFinset hk S hS t ht).vertices) :
    ∃ s : ℕ, ∃ hs : s ≤ t, w = vertAtStep hk S hS s (hs.trans ht) := by
  induction t with
  | zero =>
    simp only [walkPrefixOfFinset, ArrowWalk.vertices_castTarget] at hw
    have hw' : w = neSource m N k hk := List.mem_singleton.mp (show w ∈ [neSource m N k hk] from hw)
    exact ⟨0, le_rfl, hw'.trans (NEVert.ext
      (by simp [vertAtStep, prefixCount, eastPrefix_zero])
      (by simp [vertAtStep, prefixCount, eastPrefix_zero]))⟩
  | succ t ih =>
    simp only [walkPrefixOfFinset] at hw
    split_ifs at hw <;> {
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw' | rfl
      · obtain ⟨s, hs, rfl⟩ := ih (Nat.le_of_succ_le ht) hw'
        exact ⟨s, hs.trans (Nat.le_succ t), rfl⟩
      · exact ⟨t + 1, le_rfl, rfl⟩ }

private def walkOfFinset {m N k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) (hlk : l ≤ k)
    (S : Finset (Fin m)) (hS : S.card = k - l) :
    ArrowWalk (NEArrow m N) (neSource m N k hk) (neTarget m N l hl) :=
  ArrowWalk.castTarget
    (NEVert.ext
      (by simp [vertAtStep, prefixCount, eastPrefix_full le_rfl, hS]; omega)
      (by simp [vertAtStep, prefixCount, eastPrefix_full le_rfl, hS]; omega))
    (walkPrefixOfFinset hk S (by omega) m le_rfl)

private lemma eastSetOfWalk_walkOfFinset {m N k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) (hlk : l ≤ k)
    (S : Finset (Fin m)) (hS : S.card = k - l) :
    eastSetOfWalk (walkOfFinset hk hl hlk S hS) = S := by
  rw [walkOfFinset, eastSetOfWalk_castTarget, eastSetOfWalk_walkPrefixOfFinset,
    eastPrefix_full le_rfl, Finset.inter_univ]

private lemma mem_vertices_walkOfFinset {m N k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) (hlk : l ≤ k)
    (S : Finset (Fin m)) (hS : S.card = k - l) {w : NEVert m N}
    (hw : w ∈ (walkOfFinset hk hl hlk S hS).vertices) :
    ∃ t : ℕ, ∃ ht : t ≤ m, w = vertAtStep hk S (by omega) t ht := by
  rw [walkOfFinset, ArrowWalk.vertices_castTarget] at hw
  exact mem_vertices_walkPrefixOfFinset hk S (by omega) m le_rfl hw

/-- The total path weight from `neSource m N k hk` to `neTarget m N l hl` in the bounded NE
lattice network equals the `(k, l)` entry of `weightedPathMat x y`. -/
theorem totalPathWeight_neLattice_eq {R : Type*} [CommRing R] {m N k l : ℕ}
    (x y : Fin m → R) (hk : k ≤ N) (hl : l ≤ N) :
    TauCeti.totalPathWeight (neLattice_isAcyclic m N) (neWeight x y)
        (neSource m N k hk) (neTarget m N l hl) =
      weightedPathMat x y k l := by
  rw [weightedPathMat_apply]
  by_cases hrange : l ≤ k ∧ k - l ≤ m
  · rw [ite_eq_left hrange, TauCeti.totalPathWeight_def, elemBivar_def]
    refine Finset.sum_bij (fun p _ ↦ eastSetOfWalk p) ?_ ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [eastSetOfWalk_card]; simp; omega⟩
    · intro p₁ _ p₂ _ hset
      exact eq_of_heq (eastSetOfWalk_inj_aux p₁ p₂ rfl hset).2
    · intro S hS
      have hcard : S.card = k - l := (Finset.mem_powersetCard.mp hS).2
      exact ⟨walkOfFinset hk hl hrange.1 S hcard, TauCeti.mem_arrowWalkFinset _ _,
        eastSetOfWalk_walkOfFinset hk hl hrange.1 S hcard⟩
    · intro p _
      exact pathWeight_neWeight_eq x y hk hl p
  · rw [ite_eq_right hrange]
    refine TauCeti.totalPathWeight_eq_zero_of_isEmpty _ _ ⟨fun p ↦ ?_⟩
    have ⟨hx, hy⟩ := neWalk_coords_le p
    simp only [neSource_x, neSource_y, neTarget_x, neTarget_y] at hx hy
    exact hrange ⟨by omega, by omega⟩

private lemma neWalk_vertices_props {m N : ℕ} {u v : NEVert m N}
    (p : @_root_.Quiver.Path (NEVert m N) ⟨NEArrow m N⟩ u v) :
    let _ : _root_.Quiver (NEVert m N) := ⟨NEArrow m N⟩
    (∀ (s : ℕ) (hs : s < p.vertices.length),
      (p.vertices[s]'hs).x + (p.vertices[s]'hs).y = u.x + u.y + s) ∧
    (∀ (s : ℕ) (hs : s + 1 < p.vertices.length),
      (p.vertices[s + 1]'hs).y = (p.vertices[s]'(Nat.lt_of_succ_lt hs)).y ∨
      (p.vertices[s + 1]'hs).y = (p.vertices[s]'(Nat.lt_of_succ_lt hs)).y + 1) ∧
    (∀ h0 : 0 < p.vertices.length, p.vertices[0]'h0 = u) ∧
    (∀ hl : p.length < p.vertices.length, p.vertices[p.length]'hl = v) := by
  let _ : _root_.Quiver (NEVert m N) := ⟨NEArrow m N⟩
  induction p with
  | nil =>
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · simp only [_root_.Quiver.Path.vertices_nil, List.length_singleton] at hs
      have hs0 : s = 0 := by omega
      subst hs0; simp
    · simp only [_root_.Quiver.Path.vertices_nil, List.length_singleton] at hs; omega
  | @cons w v' q e ih =>
    obtain ⟨ih_sum, ih_step, ih_zero, ih_last⟩ := ih
    have hqlen : q.vertices.length = q.length + 1 := _root_.Quiver.Path.vertices_length q
    have hcv : (q.cons e).vertices = q.vertices ++ [v'] := by
      rw [_root_.Quiver.Path.vertices_cons, List.concat_eq_append]
    have hclen : (q.cons e).vertices.length = q.length + 2 := by
      rw [hcv, List.length_append, hqlen]; simp
    have hlt_get : ∀ (s : ℕ) (hs : s < q.vertices.length) (hs' : s < (q.cons e).vertices.length),
        (q.cons e).vertices[s]'hs' = q.vertices[s]'hs := fun s hs _ ↦ by
      simp only [hcv]; exact List.getElem_append_left hs
    have hend_get : ∀ (hs' : q.length + 1 < (q.cons e).vertices.length),
        (q.cons e).vertices[q.length + 1]'hs' = v' := fun _ ↦ by
      simp only [hcv]; rw [List.getElem_append_right (by omega)]; simp [hqlen]
    refine ⟨?_, ?_, fun h0 ↦ by rw [hlt_get 0 (by omega) h0]; exact ih_zero (by omega),
      fun hl ↦ hend_get hl⟩
    · intro s hs
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : s < q.length + 2)) with hlt | rfl
      · rw [hlt_get s (by omega) hs]; exact ih_sum s (by omega)
      · rw [hend_get hs]; have := neWalk_sum q; have := neArrow_sum e; omega
    · intro s hs
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : s + 1 < q.length + 2)) with h | he
      · rw [hlt_get (s + 1) (by omega) hs, hlt_get s (by omega) (Nat.lt_of_succ_lt hs)]
        exact ih_step s (by omega)
      · have hsq : s = q.length := by omega
        subst hsq
        rw [hend_get hs, hlt_get q.length (by omega) (Nat.lt_of_succ_lt hs), ih_last (by omega)]
        cases e <;> [exact Or.inl (by omega); exact Or.inr (by omega)]

private lemma exists_inversion_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ a b : Fin n, a < b ∧ σ b < σ a := by
  by_contra hno; push Not at hno
  have hmono : StrictMono σ := fun a b hab ↦
    lt_of_le_of_ne (hno a b hab) (fun h ↦ hab.ne (σ.injective h))
  have hmono_symm : StrictMono σ.symm := fun a b hab ↦ by
    by_contra hge; exact not_lt_of_ge (hmono.monotone (not_lt.mp hge)) (by simpa using hab)
  have hle_id : ∀ (f : Fin n → Fin n), StrictMono f → ∀ i : Fin n, i.1 ≤ (f i).1 := by
    intro f hf ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have h1 : k ≤ (f ⟨k, hk'⟩).1 := ih hk'
      have hlt : (f ⟨k, hk'⟩).1 < (f ⟨k + 1, hk⟩).1 :=
        hf (show (⟨k, hk'⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      change k + 1 ≤ (f ⟨k + 1, hk⟩).1; omega
  apply hσ; ext i
  have h1 := hle_id σ hmono i
  have h2 := hle_id σ.symm hmono_symm (σ i)
  simp only [Equiv.symm_apply_apply] at h2
  change (σ i).1 = i.1; omega

private lemma discrete_ivt_int {m : ℕ} (g : ℕ → ℤ) (h0 : 0 < g 0) (hm : g m < 0)
    (hstep : ∀ s < m, g s - 1 ≤ g (s + 1)) :
    ∃ s ≤ m, g s = 0 := by
  classical
  have hex : ∃ s, s ≤ m ∧ g s ≤ 0 := ⟨m, le_rfl, hm.le⟩
  let s₀ := Nat.find hex
  have hs₀ : s₀ ≤ m ∧ g s₀ ≤ 0 := Nat.find_spec hex
  have hs₀_pos : 0 < s₀ :=
    (Nat.eq_zero_or_pos s₀).resolve_left fun h ↦ by rw [h] at hs₀; omega
  have hprev_gt : 0 < g (s₀ - 1) := by
    by_contra hle
    exact Nat.find_min hex (Nat.sub_lt hs₀_pos Nat.one_pos) ⟨by omega, not_lt.mp hle⟩
  have hst := hstep (s₀ - 1) (by omega)
  rw [Nat.sub_add_cancel hs₀_pos] at hst
  exact ⟨s₀, hs₀.1, by omega⟩

/-- Discrete-IVT non-crossing lemma on the NE lattice network: for strictly increasing source
and target index tuples `K, J`, no non-identity permutation `σ ≠ 1` admits a non-intersecting
path tuple from `neSource ∘ K` to `neTarget ∘ J ∘ σ`. -/
theorem neLattice_nonIntersecting_eq_one {m N r : ℕ} {K J : Fin (r + 1) → ℕ}
    (hK : StrictMono K) (hJ : StrictMono J) (hKN : ∀ q, K q ≤ N) (hJN : ∀ q, J q ≤ N)
    (σ : Equiv.Perm (Fin (r + 1))) (hσ : σ ≠ 1)
    (P : TauCeti.PathTuple (NEArrow m N)
      (fun q ↦ neSource m N (K q) (hKN q))
      (fun q ↦ neTarget m N (J q) (hJN q)) σ) :
    ¬ TauCeti.IsNonIntersecting P := by
  let _ : _root_.Quiver (NEVert m N) := ⟨NEArrow m N⟩
  obtain ⟨a, b, hab, hσba⟩ := exists_inversion_of_ne_one hσ
  let pa : _root_.Quiver.Path (neSource m N (K a) (hKN a))
      (neTarget m N (J (σ a)) (hJN (σ a))) := P a
  let pb : _root_.Quiver.Path (neSource m N (K b) (hKN b))
      (neTarget m N (J (σ b)) (hJN (σ b))) := P b
  have hlen_a : pa.length = m := by have := neWalk_sum pa; simp at this; omega
  have hlen_b : pb.length = m := by have := neWalk_sum pb; simp at this; omega
  have hvlen_a : pa.vertices.length = m + 1 := by rw [_root_.Quiver.Path.vertices_length, hlen_a]
  have hvlen_b : pb.vertices.length = m + 1 := by rw [_root_.Quiver.Path.vertices_length, hlen_b]
  obtain ⟨ha_sum, ha_step, ha_zero, ha_last⟩ := neWalk_vertices_props pa
  obtain ⟨hb_sum, hb_step, hb_zero, hb_last⟩ := neWalk_vertices_props pb
  let g : ℕ → ℤ := fun s ↦
    if hs : s ≤ m then
      (pb.vertices[s]'(by omega)).y - (pa.vertices[s]'(by omega)).y
    else 0
  have hg0 : 0 < g 0 := by
    simp only [g, Nat.zero_le, ↓reduceDIte, hb_zero (by omega), ha_zero (by omega), neSource_y]
    have := hK hab; omega
  have hgm : g m < 0 := by
    simp only [g, le_rfl, ↓reduceDIte]
    have hma : pa.vertices[m]'(by omega) = neTarget m N (J (σ a)) (hJN (σ a)) := by
      simpa [hlen_a] using ha_last (by omega)
    have hmb : pb.vertices[m]'(by omega) = neTarget m N (J (σ b)) (hJN (σ b)) := by
      simpa [hlen_b] using hb_last (by omega)
    rw [hma, hmb, neTarget_y, neTarget_y]
    have := hJ hσba; omega
  have hgstep : ∀ s < m, g s - 1 ≤ g (s + 1) := fun s hs ↦ by
    simp only [g, hs.le, Nat.succ_le_of_lt hs, ↓reduceDIte]
    have := hb_step s (by omega); have := ha_step s (by omega); omega
  obtain ⟨s, hsm, hgs⟩ := discrete_ivt_int g hg0 hgm hgstep
  simp only [g, hsm, ↓reduceDIte] at hgs
  have hvy : (pb.vertices[s]'(by omega)).y = (pa.vertices[s]'(by omega)).y := by omega
  have hs_a := ha_sum s (by omega); have hs_b := hb_sum s (by omega)
  simp only [neSource_x, neSource_y, neg_add_cancel, zero_add] at hs_a hs_b
  have hveq : pb.vertices[s]'(by omega) = pa.vertices[s]'(by omega) := NEVert.ext (by omega) hvy
  have hma_mem : pa.vertices[s]'(by omega) ∈ (P a).vertices :=
    List.getElem_mem (l := pa.vertices) (n := s) (by omega)
  have hmb_mem : pa.vertices[s]'(by omega) ∈ (P b).vertices :=
    hveq ▸ List.getElem_mem (l := pb.vertices) (n := s) (by omega)
  intro hnon
  exact (TauCeti.areVertexDisjoint_iff.mp ((TauCeti.isNonIntersecting_iff.mp hnon) hab.ne))
    (pa.vertices[s]'(by omega)) hma_mem hmb_mem

/-- Lindström–Gessel–Viennot expansion (`\eqref{eq:Pathsystem}`): for strictly increasing
`K, J : Fin (r + 1) → ℕ` bounded by `N`, the `(K, J)`-minor of `weightedPathMat x y` equals
the unsigned sum of path-tuple weights over all vertex-disjoint NE lattice path tuples from
`neSource ∘ K` to `neTarget ∘ J`. -/
theorem minor_weightedPathMat_eq_sum_nonIntersecting {R : Type*} [CommRing R] {m N r : ℕ}
    (x y : Fin m → R) {K J : Fin (r + 1) → ℕ}
    (hK : StrictMono K) (hJ : StrictMono J) (hKN : ∀ q, K q ≤ N) (hJN : ∀ q, J q ≤ N) :
    minor (weightedPathMat x y) K J =
      ∑ P ∈ TauCeti.nonIntersectingFinset (neLattice_isAcyclic m N)
          (fun q ↦ neSource m N (K q) (hKN q))
          (fun q ↦ neTarget m N (J q) (hJN q)) 1,
        TauCeti.pathTupleWeight (neWeight x y) P := by
  have hmat : (weightedPathMat x y).submatrix K J =
      Matrix.of fun i j : Fin (r + 1) ↦
        TauCeti.totalPathWeight (neLattice_isAcyclic m N) (neWeight x y)
          (neSource m N (K i) (hKN i)) (neTarget m N (J j) (hJN j)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    exact (totalPathWeight_neLattice_eq x y (hKN i) (hJN j)).symm
  rw [minor_def, hmat]
  exact TauCeti.det_totalPathWeight_eq_sum_nonIntersecting_id (neLattice_isAcyclic m N)
    (neWeight x y) (fun q ↦ neSource m N (K q) (hKN q)) (fun q ↦ neTarget m N (J q) (hJN q))
    (fun σ hσ P ↦ neLattice_nonIntersecting_eq_one hK hJ hKN hJN σ hσ P)

/-- Vanishing of out-of-range weighted path minors (`[MMS, Lemma 4.18]`): when $K_0 < r$ or
$K_r > d$ (for $2r \le d$), the corresponding minor of $W_{d - 2r}(\underline{x}, \underline{y})$
with columns $J = \{r, \dots, 2r\}$ vanishes. -/
theorem minor_weightedPathMat_eq_zero_of_lt {R : Type*} [CommRing R] {d r : ℕ}
    (hr : 2 * r ≤ d) (x y : Fin (d - 2 * r) → R) {K : Fin (r + 1) → ℕ}
    (h : K 0 < r ∨ d < K (Fin.last r)) :
    minor (weightedPathMat x y) K (fun q ↦ r + q.1) = 0 := by
  rw [minor_def]
  rcases h with hlt | hgt
  · refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (r + 1)) fun q ↦ ?_
    simp only [Matrix.submatrix_apply, weightedPathMat_apply]
    exact ite_eq_right (by omega)
  · refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last r) fun q ↦ ?_
    simp only [Matrix.submatrix_apply, weightedPathMat_apply]
    exact ite_eq_right (by omega)

/-! ### 3. Factorization Formula (`\eqref{eq:factor}`) and Plücker Expansion -/

private lemma multiFactorial_bivarDeg (d k : ℕ) :
    MvPolynomial.multiFactorial (bivarDeg d k) = k.factorial * (d - k).factorial := by
  rw [MvPolynomial.multiFactorial_def, Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero),
    Fin.prod_univ_two, bivarDeg_apply_zero, bivarDeg_apply_one]

/-- Evaluating the differential operator $(x^k y^{d - k}) \circ F$ at $0$ recovers
$d! \cdot c_k(F)$ for $k \le d$. -/
theorem constantCoeff_diffOp_monomial_bivar {d k : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hk : k ≤ d) :
    constantCoeff (diffOp (X 0 ^ k * X 1 ^ (d - k)) F) =
      (d.factorial : ℝ) * normCoeffNat d F k := by
  have hmon : (X 0 ^ k * X 1 ^ (d - k) : MvPolynomial (Fin 2) ℝ) = monomial (bivarDeg d k) 1 := by
    rw [bivarDeg_def, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rw [hmon, MvPolynomial.constantCoeff_diffOp_eq_fischerBilin, MvPolynomial.fischerBilin_def,
    MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.sum_singleton, coeff_monomial,
    ite_eq_left rfl, mul_one, multiFactorial_bivarDeg, ← choose_mul_normCoeffNat F hk]
  have hfac :
      (k.factorial : ℝ) * ((d - k).factorial : ℝ) * (d.choose k : ℝ) = (d.factorial : ℝ) := by
    have hcast : ((d.choose k * k.factorial * (d - k).factorial : ℕ) : ℝ) = (d.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    push_cast at hcast; linarith
  push_cast
  linear_combination normCoeffNat d F k * hfac

/-- Entrywise bi-infinite matrix factorization formula (`[MMS, Lemma 4.19]`,
`\eqref{eq:factor}`). -/
theorem permutedMixedHessian_eq_factor_entry {d r : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hr : 2 * r ≤ d) (x y : Fin (d - 2 * r) → ℝ) (p q : Fin (r + 1)) :
    permutedMixedHessian d r F x y p q =
      (d.factorial : ℝ) *
        ∑ k ∈ Finset.range (d + 1),
          biInfToeplitz d F p.1 k * weightedPathMat x y k (r + q.1) := by
  rw [permutedMixedHessian_apply, linearProd_eq_sum_elemBivar, monomBasis_def, monomBasis_def]
  have hrev : p.rev.1 = r - p.1 := by simp [Fin.val_rev]
  rw [Finset.sum_mul, Finset.sum_mul, map_sum diffOp, LinearMap.sum_apply, map_sum constantCoeff]
  have hterm : ∀ e ∈ Finset.range (d - 2 * r + 1),
      constantCoeff (diffOp (C (elemBivar x y e) * X 0 ^ e * X 1 ^ (d - 2 * r - e) *
        (X 0 ^ p.rev.1 * X 1 ^ (r - p.rev.1)) * (X 0 ^ q.1 * X 1 ^ (r - q.1))) F) =
      (d.factorial : ℝ) * (normCoeffNat d F (e + r + q.1 - p.1) * elemBivar x y e) := by
    intro e he
    have he' : e ≤ d - 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    have hpoly : C (elemBivar x y e) * (X 0 : MvPolynomial (Fin 2) ℝ) ^ e * X 1 ^ (d - 2 * r - e) *
        (X 0 ^ p.rev.1 * X 1 ^ (r - p.rev.1)) * (X 0 ^ q.1 * X 1 ^ (r - q.1)) =
        C (elemBivar x y e) * (X 0 ^ (e + r + q.1 - p.1) * X 1 ^ (d - (e + r + q.1 - p.1))) := by
      have hexp0 : e + p.rev.1 + q.1 = e + r + q.1 - p.1 := by omega
      have hexp1 : (d - 2 * r - e) + (r - p.rev.1) + (r - q.1) = d - (e + r + q.1 - p.1) := by
        omega
      calc C (elemBivar x y e) * (X 0 : MvPolynomial (Fin 2) ℝ) ^ e * X 1 ^ (d - 2 * r - e) *
              (X 0 ^ p.rev.1 * X 1 ^ (r - p.rev.1)) * (X 0 ^ q.1 * X 1 ^ (r - q.1))
          = C (elemBivar x y e) * ((X 0 ^ e * X 0 ^ p.rev.1 * X 0 ^ q.1) *
              (X 1 ^ (d - 2 * r - e) * X 1 ^ (r - p.rev.1) * X 1 ^ (r - q.1))) := by ring
        _ = C (elemBivar x y e) * (X 0 ^ (e + p.rev.1 + q.1) *
              X 1 ^ ((d - 2 * r - e) + (r - p.rev.1) + (r - q.1))) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        _ = _ := by rw [hexp0, hexp1]
    rw [hpoly, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_C_mul, map_mul,
      constantCoeff_C, constantCoeff_diffOp_monomial_bivar F (by omega)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1; symm
  rw [← Finset.sum_subset (s₁ := (Finset.range (d - 2 * r + 1)).image (fun e ↦ e + r + q.1))
    (fun k hk ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
      exact Finset.mem_range.mpr (by omega))
    (fun k _ hnot ↦ by
      rw [weightedPathMat_apply]
      have hcond : ¬ (r + q.1 ≤ k ∧ k - (r + q.1) ≤ d - 2 * r) := fun ⟨h1, h2⟩ ↦
        hnot (Finset.mem_image.mpr ⟨k - (r + q.1), Finset.mem_range.mpr (by omega), by omega⟩)
      rw [ite_eq_right hcond, mul_zero])]
  rw [Finset.sum_image (fun _ _ _ _ hab ↦ by omega)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he' := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  simp only [biInfToeplitz_apply, weightedPathMat_apply]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  have hsub : e + r + q.1 - (r + q.1) = e := by omega
  rw [hsub]

/-- Finite matrix factorization formula (`[MMS, Lemma 4.19]`, `\eqref{eq:factor}`):
$P_r \cdot \mathrm{MHess}_r(F, \mathcal{E})|_{(\underline{x}, \underline{y})} =
d! \cdot (\phi^r_d(F) \cdot W^{\mathrm{fin}}_{d - 2r}(\underline{x}, \underline{y}))$. -/
theorem permutedMixedHessian_eq_factor {d r : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hr : 2 * r ≤ d) (x y : Fin (d - 2 * r) → ℝ) :
    permutedMixedHessian d r F x y =
      (d.factorial : ℝ) • (toeplitzMat d r F * weightedPathMatFin d r x y) := by
  ext p q
  rw [permutedMixedHessian_eq_factor_entry F hr x y p q, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  congr 1
  rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin (d - r + 1))).image (fun j ↦ j.1 + r))
    (fun k hk ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by omega))
    (fun k hk hnot ↦ by
      have hk_lt : k < r := by
        by_contra hge
        have hkr : k - r < d - r + 1 := by have := Finset.mem_range.mp hk; omega
        exact hnot (Finset.mem_image.mpr ⟨⟨k - r, hkr⟩, Finset.mem_univ _, by simp; omega⟩)
      simp only [weightedPathMat_apply]
      rw [ite_eq_right (by omega), mul_zero])]
  rw [Finset.sum_image (fun _ _ _ _ hab ↦ Fin.ext (by omega))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [toeplitzMat_eq_biInfToeplitz, weightedPathMatFin_apply]

/-- Relation between the permuted derivative Hessian and the $(j + 1) \times (j + 1)$ contiguous
submatrix of $\phi^j_d(F)$ starting at column $a$ (used for `[MMS, Proposition 4.8]`). -/
theorem exchangeMatrix_mul_derivHessian_eq_contiguousSubmatrix {d j a : ℕ}
    (F : MvPolynomial (Fin 2) ℝ) (hj : 2 * j ≤ d) (ha : a ≤ d - 2 * j) :
    Matrix.exchangeMatrix (j + 1) ℝ * derivHessian d j a F =
      (d.factorial : ℝ) •
        (toeplitzMat d j F).contiguousSubmatrix (j + 1) (i₀ := 0) (j₀ := a)
          (by omega) (by omega) := by
  ext p q
  rw [Matrix.exchangeMatrix_mul, Matrix.submatrix_apply, id_eq, derivHessian_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.contiguousSubmatrix_apply, toeplitzMat_apply,
    monomBasis_def, monomBasis_def]
  have hrev : p.rev.1 = j - p.1 := by simp [Fin.val_rev]
  have hpoly : (X 0 : MvPolynomial (Fin 2) ℝ) ^ a * X 1 ^ (d - 2 * j - a) *
      (X 0 ^ p.rev.1 * X 1 ^ (j - p.rev.1)) * (X 0 ^ q.1 * X 1 ^ (j - q.1)) =
      X 0 ^ (j + (a + q.1) - (0 + p.1)) * X 1 ^ (d - (j + (a + q.1) - (0 + p.1))) := by
    have hexp0 : a + p.rev.1 + q.1 = j + (a + q.1) - (0 + p.1) := by omega
    have hexp1 : (d - 2 * j - a) + (j - p.rev.1) + (j - q.1) =
        d - (j + (a + q.1) - (0 + p.1)) := by omega
    calc (X 0 : MvPolynomial (Fin 2) ℝ) ^ a * X 1 ^ (d - 2 * j - a) *
            (X 0 ^ p.rev.1 * X 1 ^ (j - p.rev.1)) * (X 0 ^ q.1 * X 1 ^ (j - q.1))
        = (X 0 ^ a * X 0 ^ p.rev.1 * X 0 ^ q.1) *
            (X 1 ^ (d - 2 * j - a) * X 1 ^ (j - p.rev.1) * X 1 ^ (j - q.1)) := by ring
      _ = X 0 ^ (a + p.rev.1 + q.1) *
            X 1 ^ ((d - 2 * j - a) + (j - p.rev.1) + (j - q.1)) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ = _ := by rw [hexp0, hexp1]
  rw [hpoly]
  exact constantCoeff_diffOp_monomial_bivar F (by omega)

/-- Shift identity $\Delta_{I, K + r}(\phi_d(F)) = \Delta_K(\phi^r_d(F))$ for the bi-infinite
and finite Toeplitz matrices in the proof of Lemma 4.1. -/
theorem minor_biInfToeplitz_eq_maxMinor_toeplitzMat {d r : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (K : Fin (r + 1) → Fin (d - r + 1)) :
    minor (biInfToeplitz d F) Fin.val (fun q ↦ (K q).1 + r) = maxMinor (toeplitzMat d r F) K := by
  rw [minor_def, maxMinor_def]
  congr 1; ext p q
  simp only [Matrix.submatrix_apply, id_eq]
  exact (toeplitzMat_eq_biInfToeplitz d r F p (K q)).symm

/-- **Lemma 4.1** (`\label{lem:Plucker}`, `\eqref{eq:detMixed}`): Plücker expansion of the
permuted $r$-th mixed Hessian determinant as a sum over $(r + 1)$-element column subsets
$K \subseteq \{0, \dots, d - r\}$ of maximal minors of $\phi^r_d(F)$ weighted by minors of
$W_{d - 2r}(\underline{x}, \underline{y})$. -/
theorem det_permutedMixedHessian_eq_sum_maxMinor {d r : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hr : 2 * r ≤ d) (x y : Fin (d - 2 * r) → ℝ) :
    (permutedMixedHessian d r F x y).det =
      (d.factorial : ℝ) ^ (r + 1) *
        ∑ K : {s : Finset (Fin (d - r + 1)) // s.card = r + 1},
          maxMinor (toeplitzMat d r F) (K.1.orderEmbOfFin K.2) *
            minor (weightedPathMat x y)
              (fun q ↦ (K.1.orderEmbOfFin K.2 q).1 + r) (fun q ↦ r + q.1) := by
  rw [permutedMixedHessian_eq_factor F hr x y, Matrix.det_smul, Fintype.card_fin]
  congr 1
  rw [← Matrix.submatrix_id_id (toeplitzMat d r F * weightedPathMatFin d r x y),
    Matrix.det_submatrix_mul_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [maxMinor_def, minor_def]
  congr 2

/-! ### 4. Greedy East-Then-North Path System, Cone Positivity, and Specialization -/

private lemma strictMono_fin_step_le {a b : ℕ} {f : Fin a → Fin b} (hf : StrictMono f)
    {i j : Fin a} (hij : i ≤ j) : (f i).1 + (j.1 - i.1) ≤ (f j).1 := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction t generalizing j with
  | zero => have heq : i = j := Fin.ext (by omega); subst heq; simp
  | succ t ih =>
    let j' : Fin a := ⟨i.1 + t, by omega⟩
    have h1 := ih (j := j') (by change i.1 ≤ i.1 + t; omega) rfl
    have h2 : (f j').1 < (f j).1 := hf (by change i.1 + t < j.1; omega)
    change (f i).1 + (i.1 + t - i.1) ≤ (f j').1 at h1
    omega

private lemma strictMono_K_bounds {d r : ℕ} {K : Fin (r + 1) → Fin (d - r + 1)}
    (hK : StrictMono K) (q : Fin (r + 1)) :
    q.1 ≤ (K q).1 ∧ (K q).1 - q.1 ≤ d - 2 * r := by
  have h1 := strictMono_fin_step_le hK (Fin.zero_le q)
  have h2 := strictMono_fin_step_le hK (Fin.le_last q)
  have hlast : (K (Fin.last r)).1 ≤ d - r := Nat.lt_succ_iff.mp (K (Fin.last r)).2
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_last] at h1 h2
  exact ⟨by omega, by omega⟩

private lemma prefixCount_eastPrefix {m e t : ℕ} (he : e ≤ m) :
    prefixCount (eastPrefix m e) t = min e t := by
  have hinter : eastPrefix m e ∩ eastPrefix m t = eastPrefix m (min e t) := by
    ext s; simp [eastPrefix, lt_min_iff]
  rw [prefixCount, hinter, card_eastPrefix (le_trans (min_le_left e t) he)]

/-- The explicit greedy East-then-North path tuple from $A_{K_q + r}$ to $B_{r + q}$, taking all
$K_q - q$ East steps first and all remaining North steps last. -/
def greedyPathTuple {d r N : ℕ} (hr : 2 * r ≤ d) (hdN : d ≤ N)
    {K : Fin (r + 1) → Fin (d - r + 1)} (hK : StrictMono K) :
    TauCeti.PathTuple (NEArrow (d - 2 * r) N)
      (fun q ↦ neSource (d - 2 * r) N ((K q).1 + r) (by have := (K q).2; omega))
      (fun q ↦ neTarget (d - 2 * r) N (r + q.1) (by omega)) 1 := fun q ↦
  let hKb := strictMono_K_bounds hK q
  walkOfFinset
    (hk := by have := (K q).2; omega)
    (hl := by simp; omega)
    (hlk := by simp; omega)
    (eastPrefix (d - 2 * r) ((K q).1 - q.1))
    (by rw [card_eastPrefix hKb.2]; simp; omega)

private lemma eastSetOfWalk_greedyPathTuple {d r N : ℕ} (hr : 2 * r ≤ d) (hdN : d ≤ N)
    {K : Fin (r + 1) → Fin (d - r + 1)} (hK : StrictMono K) (q : Fin (r + 1)) :
    eastSetOfWalk (greedyPathTuple hr hdN hK q) =
      eastPrefix (d - 2 * r) ((K q).1 - q.1) := by
  dsimp only [greedyPathTuple]
  exact eastSetOfWalk_walkOfFinset _ _ _ _ _

/-- The greedy East-then-North path tuple `greedyPathTuple` is vertex-disjoint. -/
theorem greedyPathTuple_isNonIntersecting {d r N : ℕ} (hr : 2 * r ≤ d) (hdN : d ≤ N)
    {K : Fin (r + 1) → Fin (d - r + 1)} (hK : StrictMono K) :
    TauCeti.IsNonIntersecting (greedyPathTuple hr hdN hK) := by
  rw [TauCeti.isNonIntersecting_iff_forall_lt]
  intro q₁ q₂ hq
  rw [TauCeti.areVertexDisjoint_iff]
  intro w hw₁ hw₂
  dsimp only [greedyPathTuple] at hw₁ hw₂
  obtain ⟨t₁, _, hw₁_eq⟩ := mem_vertices_walkOfFinset _ _ _ _ _ hw₁
  obtain ⟨t₂, _, hw₂_eq⟩ := mem_vertices_walkOfFinset _ _ _ _ _ hw₂
  have hweq := hw₁_eq.symm.trans hw₂_eq
  have h1 := strictMono_K_bounds hK q₁; have h2 := strictMono_K_bounds hK q₂
  have hpc₁ := prefixCount_eastPrefix (t := t₁) h1.2
  have hpc₂ := prefixCount_eastPrefix (t := t₂) h2.2
  have hx := congrArg NEVert.x hweq; have hy := congrArg NEVert.y hweq
  simp only [vertAtStep, hpc₁, hpc₂] at hx hy
  have hKlt : (K q₁).1 < (K q₂).1 := hK hq
  have hqlt : q₁.1 < q₂.1 := hq
  rcases le_total ((K q₁).1 - q₁.1) t₁ with hle₁ | hle₁
  · rw [min_eq_left hle₁] at hx
    have hmin₂ : min ((K q₂).1 - q₂.1) t₂ ≤ (K q₂).1 - q₂.1 := min_le_left _ _
    omega
  · rw [min_eq_right hle₁] at hy
    have hmin₂ : min ((K q₂).1 - q₂.1) t₂ ≤ t₂ := min_le_right _ _
    omega

private lemma pathWeight_neWeight_nonneg {m N : ℕ} {x y : Fin m → ℝ}
    (hxy : ∀ s, 0 ≤ x s ∧ 0 ≤ y s) {u v : NEVert m N} (p : ArrowWalk (NEArrow m N) u v) :
    0 ≤ pathWeight (neWeight x y) p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [pathWeight_cons]; refine mul_nonneg ih ?_
    cases e <;> [exact (hxy _).1; exact (hxy _).2]

private lemma pathWeight_neWeight_pos {m N : ℕ} {x y : Fin m → ℝ}
    (hxy : ∀ s, 0 < x s ∧ 0 < y s) {u v : NEVert m N} (p : ArrowWalk (NEArrow m N) u v) :
    0 < pathWeight (neWeight x y) p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [pathWeight_cons]; refine mul_pos ih ?_
    cases e <;> [exact (hxy _).1; exact (hxy _).2]

/-- Cone nonnegativity: when all weights $x_s, y_s \ge 0$, every minor
$\Delta_{(K + r) J}(W_{d - 2r}(\underline{x}, \underline{y}))$ with strictly increasing $K$ is
nonnegative. -/
theorem minor_weightedPathMat_nonneg_of_nonneg {d r : ℕ} (hr : 2 * r ≤ d)
    {x y : Fin (d - 2 * r) → ℝ} (hxy : ∀ s, 0 ≤ x s ∧ 0 ≤ y s)
    {K : Fin (r + 1) → Fin (d - r + 1)} (hK : StrictMono K) :
    0 ≤ minor (weightedPathMat x y) (fun q ↦ (K q).1 + r) (fun q ↦ r + q.1) := by
  rw [minor_weightedPathMat_eq_sum_nonIntersecting (N := d) x y
    (fun _ _ hab ↦ by have := hK hab; omega) (fun _ _ hab ↦ by change _ < _ at hab; omega)
    (fun q ↦ by have := (K q).2; omega) (fun q ↦ by omega)]
  exact Finset.sum_nonneg fun P _ ↦
    Finset.prod_nonneg fun q _ ↦ pathWeight_neWeight_nonneg hxy (P q)

/-- Open-cone strict positivity: when all weights $x_s, y_s > 0$, every minor
$\Delta_{(K + r) J}(W_{d - 2r}(\underline{x}, \underline{y}))$ with strictly increasing $K$ is
strictly positive. -/
theorem minor_weightedPathMat_pos_of_pos {d r : ℕ} (hr : 2 * r ≤ d)
    {x y : Fin (d - 2 * r) → ℝ} (hxy : ∀ s, 0 < x s ∧ 0 < y s)
    {K : Fin (r + 1) → Fin (d - r + 1)} (hK : StrictMono K) :
    0 < minor (weightedPathMat x y) (fun q ↦ (K q).1 + r) (fun q ↦ r + q.1) := by
  rw [minor_weightedPathMat_eq_sum_nonIntersecting (N := d) x y
    (fun _ _ hab ↦ by have := hK hab; omega) (fun _ _ hab ↦ by change _ < _ at hab; omega)
    (fun q ↦ by have := (K q).2; omega) (fun q ↦ by omega)]
  have hmem : greedyPathTuple hr le_rfl hK ∈
      TauCeti.nonIntersectingFinset (neLattice_isAcyclic (d - 2 * r) d)
        (fun q ↦ neSource (d - 2 * r) d ((K q).1 + r) (by have := (K q).2; omega))
        (fun q ↦ neTarget (d - 2 * r) d (r + q.1) (by omega)) 1 :=
    (TauCeti.mem_nonIntersectingFinset _).mpr (greedyPathTuple_isNonIntersecting hr le_rfl hK)
  have hpos : 0 < TauCeti.pathTupleWeight (neWeight x y) (greedyPathTuple hr le_rfl hK) :=
    Finset.prod_pos fun q _ ↦ pathWeight_neWeight_pos hxy _
  exact lt_of_lt_of_le hpos <|
    Finset.single_le_sum (fun P _ ↦ Finset.prod_nonneg fun q _ ↦
      pathWeight_neWeight_nonneg (fun s ↦ ⟨(hxy s).1.le, (hxy s).2.le⟩) (P q)) hmem

/-- Closed-cone positivity: for any tuple in the nonzero closed positive cone
($x_s \ge 0$, $y_s \ge 0$, $(x_s, y_s) \neq (0, 0)$), there exists a strictly increasing
$(r + 1)$-subset $K \subseteq \{0, \dots, d - r\}$ with
$\Delta_{(K + r) J}(W_{d - 2r}(\underline{x}, \underline{y})) > 0$. -/
theorem exists_minor_weightedPathMat_pos_of_closedCone {d r : ℕ} (hr : 2 * r ≤ d)
    {x y : Fin (d - 2 * r) → ℝ} (hxy : ∀ s, 0 ≤ x s ∧ 0 ≤ y s ∧ (x s ≠ 0 ∨ y s ≠ 0)) :
    ∃ K : Fin (r + 1) → Fin (d - r + 1), StrictMono K ∧
      0 < minor (weightedPathMat x y) (fun q ↦ (K q).1 + r) (fun q ↦ r + q.1) := by
  let S : Finset (Fin (d - 2 * r)) := Finset.univ.filter fun s ↦ 0 < x s
  have hScard : S.card ≤ d - 2 * r := by simpa [Finset.card_fin] using Finset.card_le_univ S
  let K : Fin (r + 1) → Fin (d - r + 1) := fun q ↦ ⟨S.card + q.1, by omega⟩
  have hK : StrictMono K := fun a b hab ↦ Nat.add_lt_add_left hab S.card
  refine ⟨K, hK, ?_⟩
  rw [minor_weightedPathMat_eq_sum_nonIntersecting (N := d) x y
    (fun _ _ hab ↦ by have := hK hab; omega) (fun _ _ hab ↦ by change _ < _ at hab; omega)
    (fun q ↦ by have := (K q).2; omega) (fun q ↦ by omega)]
  let P₀ : TauCeti.PathTuple (NEArrow (d - 2 * r) d)
      (fun q ↦ neSource (d - 2 * r) d ((K q).1 + r) (by have := (K q).2; omega))
      (fun q ↦ neTarget (d - 2 * r) d (r + q.1) (by omega)) 1 := fun q ↦
    walkOfFinset (hk := by have := (K q).2; omega) (hl := by simp; omega)
      (hlk := by simp [K]; omega) S (by simp [K]; omega)
  have hP₀_non : TauCeti.IsNonIntersecting P₀ := by
    rw [TauCeti.isNonIntersecting_iff_forall_lt]
    intro q₁ q₂ hq; rw [TauCeti.areVertexDisjoint_iff]; intro w hw₁ hw₂
    obtain ⟨t₁, _, hw₁_eq⟩ := mem_vertices_walkOfFinset _ _ _ _ _ hw₁
    obtain ⟨t₂, _, hw₂_eq⟩ := mem_vertices_walkOfFinset _ _ _ _ _ hw₂
    have hweq := hw₁_eq.symm.trans hw₂_eq
    have hx := congrArg NEVert.x hweq; have hy := congrArg NEVert.y hweq
    simp only [vertAtStep, K] at hx hy
    have ht : t₁ = t₂ := by
      have := (prefixCount_le S t₁).2; have := (prefixCount_le S t₂).2; omega
    subst ht
    have hqlt : q₁.1 < q₂.1 := hq; omega
  have hmem : P₀ ∈ TauCeti.nonIntersectingFinset (neLattice_isAcyclic (d - 2 * r) d)
      (fun q ↦ neSource (d - 2 * r) d ((K q).1 + r) (by have := (K q).2; omega))
      (fun q ↦ neTarget (d - 2 * r) d (r + q.1) (by omega)) 1 :=
    (TauCeti.mem_nonIntersectingFinset _).mpr hP₀_non
  have hP₀_pos : 0 < TauCeti.pathTupleWeight (neWeight x y) P₀ := by
    refine Finset.prod_pos fun q _ ↦ ?_
    rw [pathWeight_neWeight_eq, eastSetOfWalk_walkOfFinset]
    refine mul_pos (Finset.prod_pos fun s hs ↦ (Finset.mem_filter.mp hs).2)
      (Finset.prod_pos fun s hs ↦ ?_)
    have hnx : ¬ 0 < x s := fun h ↦
      (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
    obtain ⟨hx0, hy0, hne⟩ := hxy s
    exact lt_of_le_of_ne hy0 (hne.resolve_left (not_not.mpr (le_antisymm (not_lt.mp hnx) hx0))).symm
  exact lt_of_lt_of_le hP₀_pos <|
    Finset.single_le_sum (fun P _ ↦ Finset.prod_nonneg fun q _ ↦
      pathWeight_neWeight_nonneg (fun s ↦ ⟨(hxy s).1, (hxy s).2.1⟩) (P q)) hmem

/-- The univariate polynomial specialization $\Delta^i_{(K + r) J}(t)$ obtained from
$\Delta_{(K + r) J}(W_{d - 2r}(\underline{X}, \underline{Y}))$ by setting
$Y_1 = \dots = Y_{i - r} = t$ and all remaining variables to $1$. -/
noncomputable def specWeightedPathMinor (d i r : ℕ)
    (K : Fin (r + 1) → Fin (d - r + 1)) : Polynomial ℝ :=
  minor
    (weightedPathMat (m := d - 2 * r)
      (fun _ ↦ (1 : Polynomial ℝ))
      (fun s ↦ if s.1 < i - r then Polynomial.X else 1))
    (fun q ↦ (K q).1 + r) (fun q ↦ r + q.1)

theorem specWeightedPathMinor_def (d i r : ℕ) (K : Fin (r + 1) → Fin (d - r + 1)) :
    specWeightedPathMinor d i r K =
      minor
        (weightedPathMat (m := d - 2 * r)
          (fun _ ↦ (1 : Polynomial ℝ))
          (fun s ↦ if s.1 < i - r then Polynomial.X else 1))
        (fun q ↦ (K q).1 + r) (fun q ↦ r + q.1) := by rfl

/-- Evaluation of `specWeightedPathMinor d i r K` at `t : ℝ` matches the real specialization of
`weightedPathMat`. -/
theorem eval_specWeightedPathMinor (d i r : ℕ) (K : Fin (r + 1) → Fin (d - r + 1)) (t : ℝ) :
    (specWeightedPathMinor d i r K).eval t =
      minor
        (weightedPathMat (m := d - 2 * r)
          (fun _ ↦ (1 : ℝ))
          (fun s ↦ if s.1 < i - r then t else 1))
        (fun q ↦ (K q).1 + r) (fun q ↦ r + q.1) := by
  rw [specWeightedPathMinor_def, ← Polynomial.coe_evalRingHom, minor_weightedPathMat_map]
  congr 2
  · funext s; simp
  · funext s; by_cases h : s.1 < i - r <;> simp [h]

private lemma pathWeight_spec_eq_X_pow {d i r : ℕ} {K : Fin (r + 1) → Fin (d - r + 1)}
    (hr : 2 * r ≤ d) (q : Fin (r + 1))
    (p : ArrowWalk (NEArrow (d - 2 * r) d)
      (neSource (d - 2 * r) d ((K q).1 + r) (by have := (K q).2; omega))
      (neTarget (d - 2 * r) d (r + q.1) (by omega))) :
    pathWeight
        (neWeight (fun _ : Fin (d - 2 * r) ↦ (1 : Polynomial ℝ))
          (fun s ↦ if s.1 < i - r then Polynomial.X else 1)) p =
      Polynomial.X ^ (eastPrefix (d - 2 * r) (i - r) \ eastSetOfWalk p).card := by
  rw [pathWeight_neWeight_eq, Finset.prod_const_one, one_mul, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 2; ext s; simp [eastPrefix, Finset.mem_filter, Finset.mem_sdiff, and_comm]

/-- **Lemma 4.3 (factorization form)**: for $r \le i \le d / 2$
and strictly increasing $K$, $\Delta^i_{(K + r) J}(t) = t^{\alpha^i(K)} Q(t)$ with $Q(0) \ge 1$. -/
theorem specWeightedPathMinor_eq_X_pow_mul {d i r : ℕ} {K : Fin (r + 1) → Fin (d - r + 1)}
    (hri : r ≤ i) (hid : i ≤ d / 2) (hK : StrictMono K) :
    ∃ Q : Polynomial ℝ,
      specWeightedPathMinor d i r K =
        Polynomial.X ^ (alphaStat i r (fun q ↦ (K q).1)) * Q ∧
      1 ≤ Q.eval 0 := by
  have hr : 2 * r ≤ d := by omega
  have hir : i - r ≤ d - 2 * r := by omega
  let xP : Fin (d - 2 * r) → Polynomial ℝ := fun _ ↦ 1
  let yP : Fin (d - 2 * r) → Polynomial ℝ := fun s ↦ if s.1 < i - r then Polynomial.X else 1
  let A : Fin (r + 1) → NEVert (d - 2 * r) d :=
    fun q ↦ neSource (d - 2 * r) d ((K q).1 + r) (by have := (K q).2; omega)
  let B : Fin (r + 1) → NEVert (d - 2 * r) d :=
    fun q ↦ neTarget (d - 2 * r) d (r + q.1) (by omega)
  let degP : TauCeti.PathTuple (NEArrow (d - 2 * r) d) A B 1 → ℕ :=
    fun P ↦ ∑ q : Fin (r + 1), (eastPrefix (d - 2 * r) (i - r) \ eastSetOfWalk (P q)).card
  have hdeg_ge : ∀ P : TauCeti.PathTuple (NEArrow (d - 2 * r) d) A B 1,
      alphaStat i r (fun q ↦ (K q).1) ≤ degP P := fun P ↦ by
    rw [alphaStat_def]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hKb := strictMono_K_bounds hK q
    have hcard_E : (eastSetOfWalk (P q)).card = (K q).1 - q.1 := by
      rw [eastSetOfWalk_card]; simp [A, B]; omega
    have hle := Finset.le_card_sdiff (eastSetOfWalk (P q)) (eastPrefix (d - 2 * r) (i - r))
    rw [card_eastPrefix hir, hcard_E] at hle
    omega
  let Q : Polynomial ℝ :=
    ∑ P ∈ TauCeti.nonIntersectingFinset (neLattice_isAcyclic (d - 2 * r) d) A B 1,
      Polynomial.X ^ (degP P - alphaStat i r (fun q ↦ (K q).1))
  refine ⟨Q, ?_, ?_⟩
  · rw [specWeightedPathMinor_def,
      minor_weightedPathMat_eq_sum_nonIntersecting (N := d) xP yP
        (fun _ _ hab ↦ by have := hK hab; omega) (fun _ _ hab ↦ by change _ < _ at hab; omega)
        (fun q ↦ by have := (K q).2; omega) (fun q ↦ by omega),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [TauCeti.pathTupleWeight_def]
    have hprod : ∏ q : Fin (r + 1), pathWeight (neWeight xP yP) (P q) = Polynomial.X ^ degP P := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun q _ ↦ pathWeight_spec_eq_X_pow hr q (P q)
    rw [hprod, ← pow_add, Nat.add_sub_of_le (hdeg_ge P)]
  · rw [← Polynomial.coe_evalRingHom, map_sum]
    have hmem : greedyPathTuple hr le_rfl hK ∈
        TauCeti.nonIntersectingFinset (neLattice_isAcyclic (d - 2 * r) d) A B 1 :=
      (TauCeti.mem_nonIntersectingFinset _).mpr (greedyPathTuple_isNonIntersecting hr le_rfl hK)
    have hdeg_greedy : degP (greedyPathTuple hr le_rfl hK) = alphaStat i r (fun q ↦ (K q).1) := by
      rw [alphaStat_def]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hKb := strictMono_K_bounds hK q
      rw [eastSetOfWalk_greedyPathTuple hr le_rfl hK q]
      rcases le_total ((K q).1 - q.1) (i - r) with hle | hle
      · have hsub : eastPrefix (d - 2 * r) ((K q).1 - q.1) ⊆ eastPrefix (d - 2 * r) (i - r) :=
          fun s hs ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ s, lt_of_lt_of_le (Finset.mem_filter.mp hs).2 hle⟩
        rw [Finset.card_sdiff_of_subset hsub, card_eastPrefix hir, card_eastPrefix hKb.2]; omega
      · have hemp : eastPrefix (d - 2 * r) (i - r) \ eastPrefix (d - 2 * r) ((K q).1 - q.1) = ∅ :=
          Finset.sdiff_eq_empty_iff_subset.mpr fun s hs ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ s, lt_of_lt_of_le (Finset.mem_filter.mp hs).2 hle⟩
        rw [hemp, Finset.card_empty]; omega
    have hterm_one :
        Polynomial.evalRingHom (0 : ℝ) (Polynomial.X ^ (degP (greedyPathTuple hr le_rfl hK) -
          alphaStat i r (fun q ↦ (K q).1))) = 1 := by
      rw [hdeg_greedy, Nat.sub_self, pow_zero, map_one]
    rw [← hterm_one]
    refine Finset.single_le_sum
      (f := fun P ↦ Polynomial.evalRingHom (0 : ℝ)
        (Polynomial.X ^ (degP P - alphaStat i r (fun q ↦ (K q).1)))) ?_ hmem
    intro P _
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X]
    exact pow_nonneg le_rfl _

/-- Nonvanishing of the univariate specialization $\Delta^i_{(K + r) J}(t)$ for $r \le i \le d / 2$
and strictly increasing $K$. -/
theorem specWeightedPathMinor_ne_zero {d i r : ℕ} {K : Fin (r + 1) → Fin (d - r + 1)}
    (hri : r ≤ i) (hid : i ≤ d / 2) (hK : StrictMono K) :
    specWeightedPathMinor d i r K ≠ 0 := by
  obtain ⟨Q, hQ, hQ0⟩ := specWeightedPathMinor_eq_X_pow_mul hri hid hK
  rw [hQ]
  have hQne : Q ≠ 0 := fun h ↦ by simp [h] at hQ0; linarith
  exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hQne

/-- **Lemma 4.3**: for $r \le i \le d / 2$ and strictly increasing
$K : \mathrm{Fin}\,(r + 1) \to \mathrm{Fin}\,(d - r + 1)$, the order of vanishing of
$\Delta^i_{(K + r) J}(t)$ at $t = 0$ equals the $\alpha^i$-statistic $\alpha^i(K)$. -/
theorem rootMultiplicity_zero_specWeightedPathMinor {d i r : ℕ}
    {K : Fin (r + 1) → Fin (d - r + 1)}
    (hri : r ≤ i) (hid : i ≤ d / 2) (hK : StrictMono K) :
    (specWeightedPathMinor d i r K).rootMultiplicity 0 =
      alphaStat i r (fun q ↦ (K q).1) := by
  obtain ⟨Q, hQ, hQ0⟩ := specWeightedPathMinor_eq_X_pow_mul hri hid hK
  have hQne : Q ≠ 0 := fun h ↦ by simp [h] at hQ0; linarith
  have hnotroot : ¬ Polynomial.IsRoot Q 0 := fun h ↦ by rw [Polynomial.IsRoot.def] at h; linarith
  have hrew : Polynomial.X ^ (alphaStat i r (fun q ↦ (K q).1)) * Q =
      Q * (Polynomial.X - Polynomial.C (0 : ℝ)) ^ (alphaStat i r (fun q ↦ (K q).1)) := by
    simp [mul_comm]
  rw [hQ, hrew, Polynomial.rootMultiplicity_mul_X_sub_C_pow hQne,
    Polynomial.rootMultiplicity_eq_zero hnotroot, zero_add]

/-! ### 5. Example 4.2 -/

private lemma elemBivar_fin2_zero {R : Type*} [CommRing R] (x y : Fin 2 → R) :
    elemBivar x y 0 = y 0 * y 1 := by
  rw [elemBivar_def, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, one_mul,
    Finset.sdiff_empty, Fin.prod_univ_two]

private lemma elemBivar_fin2_one {R : Type*} [CommRing R] (x y : Fin 2 → R) :
    elemBivar x y 1 = x 0 * y 1 + x 1 * y 0 := by
  rw [elemBivar_def]
  have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  rw [hpc, Finset.sum_pair (by decide),
    show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide,
    show (Finset.univ : Finset (Fin 2)) \ {1} = {0} by decide]
  simp

private lemma elemBivar_fin2_two {R : Type*} [CommRing R] (x y : Fin 2 → R) :
    elemBivar x y 2 = x 0 * x 1 := by
  rw [elemBivar_def]
  have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
  rw [hpc, Finset.sum_singleton, Finset.sdiff_self, Finset.prod_empty, mul_one, Fin.prod_univ_two]

/-- **Example 4.2**: for $d = 6$, $r = 2$, $i = 3$, and $J = \{2, 3, 4\}$,
verification of all ten $3 \times 3$ weighted path determinants
$\Delta_{(K + 2) J}(W_2(X_1, X_2, Y_1, Y_2))$ and their $\alpha^3$-statistics. The ninth row
($K = \{1, 3, 4\}$) records the corrected homogeneous degree-$6$ formula
$X_1^3 X_2^2 Y_2 + X_1^2 X_2^3 Y_1$. -/
theorem example_4_2 {R : Type*} [CommRing R] (x y : Fin 2 → R) :
    let W := weightedPathMat x y
    let J : Fin 3 → ℕ := ![2, 3, 4]
    (minor W (fun q ↦ ![0, 1, 2] q + 2) J = y 0 ^ 3 * y 1 ^ 3 ∧
      alphaStat 3 2 ![0, 1, 2] = 3) ∧
    (minor W (fun q ↦ ![0, 1, 3] q + 2) J = x 0 * y 0 ^ 2 * y 1 ^ 3 + x 1 * y 0 ^ 3 * y 1 ^ 2 ∧
      alphaStat 3 2 ![0, 1, 3] = 2) ∧
    (minor W (fun q ↦ ![0, 1, 4] q + 2) J = x 0 * x 1 * y 0 ^ 2 * y 1 ^ 2 ∧
      alphaStat 3 2 ![0, 1, 4] = 2) ∧
    (minor W (fun q ↦ ![0, 2, 3] q + 2) J =
      x 0 ^ 2 * y 0 * y 1 ^ 3 + x 0 * x 1 * y 0 ^ 2 * y 1 ^ 2 + x 1 ^ 2 * y 0 ^ 3 * y 1 ∧
      alphaStat 3 2 ![0, 2, 3] = 1) ∧
    (minor W (fun q ↦ ![0, 2, 4] q + 2) J =
      x 0 ^ 2 * x 1 * y 0 * y 1 ^ 2 + x 0 * x 1 ^ 2 * y 0 ^ 2 * y 1 ∧
      alphaStat 3 2 ![0, 2, 4] = 1) ∧
    (minor W (fun q ↦ ![0, 3, 4] q + 2) J = x 0 ^ 2 * x 1 ^ 2 * y 0 * y 1 ∧
      alphaStat 3 2 ![0, 3, 4] = 1) ∧
    (minor W (fun q ↦ ![1, 2, 3] q + 2) J =
      x 0 ^ 3 * y 1 ^ 3 + x 0 ^ 2 * x 1 * y 0 * y 1 ^ 2 +
        x 0 * x 1 ^ 2 * y 0 ^ 2 * y 1 + x 1 ^ 3 * y 0 ^ 3 ∧
      alphaStat 3 2 ![1, 2, 3] = 0) ∧
    (minor W (fun q ↦ ![1, 2, 4] q + 2) J =
      x 0 ^ 3 * x 1 * y 1 ^ 2 + x 0 ^ 2 * x 1 ^ 2 * y 0 * y 1 + x 0 * x 1 ^ 3 * y 0 ^ 2 ∧
      alphaStat 3 2 ![1, 2, 4] = 0) ∧
    (minor W (fun q ↦ ![1, 3, 4] q + 2) J =
      x 0 ^ 3 * x 1 ^ 2 * y 1 + x 0 ^ 2 * x 1 ^ 3 * y 0 ∧
      alphaStat 3 2 ![1, 3, 4] = 0) ∧
    (minor W (fun q ↦ ![2, 3, 4] q + 2) J = x 0 ^ 3 * x 1 ^ 3 ∧
      alphaStat 3 2 ![2, 3, 4] = 0) := by
  dsimp only
  have hdet : ∀ K : Fin 3 → ℕ,
      minor (weightedPathMat x y) (fun q ↦ K q + 2) ![2, 3, 4] =
        weightedPathMat x y (K 0 + 2) 2 * weightedPathMat x y (K 1 + 2) 3 *
          weightedPathMat x y (K 2 + 2) 4 -
        weightedPathMat x y (K 0 + 2) 2 * weightedPathMat x y (K 1 + 2) 4 *
          weightedPathMat x y (K 2 + 2) 3 -
        weightedPathMat x y (K 0 + 2) 3 * weightedPathMat x y (K 1 + 2) 2 *
          weightedPathMat x y (K 2 + 2) 4 +
        weightedPathMat x y (K 0 + 2) 3 * weightedPathMat x y (K 1 + 2) 4 *
          weightedPathMat x y (K 2 + 2) 2 +
        weightedPathMat x y (K 0 + 2) 4 * weightedPathMat x y (K 1 + 2) 2 *
          weightedPathMat x y (K 2 + 2) 3 -
        weightedPathMat x y (K 0 + 2) 4 * weightedPathMat x y (K 1 + 2) 3 *
          weightedPathMat x y (K 2 + 2) 2 := fun K ↦ by
    simp [minor_def, Matrix.det_fin_three]
  repeat' constructor
  all_goals first
    | (rw [alphaStat_def]; decide)
    | (rw [hdet]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        weightedPathMat_apply]; norm_num [elemBivar_fin2_zero, elemBivar_fin2_one,
        elemBivar_fin2_two]; ring)

/-- Counterexample to the printed entry for $K = \{1, 3, 4\}$ in Example 4.2 of `arXiv:2602.09976v1`
(`20260205LorentzianErratav12.tex`, line 724), where $X_1^3 X_2^2 Y_2 + X_1^2 X_2^2 Y_1$ is printed
instead of $X_1^3 X_2^2 Y_2 + X_1^2 X_2^3 Y_1$: at $(X_1, X_2) = (1, 2)$ and $(Y_1, Y_2) = (1, 1)$,
the minor evaluates to $12$ whereas the printed expression evaluates to $8$. -/
theorem example_4_2_row9_printed_counterexample :
    let x : Fin 2 → ℝ := ![1, 2]
    let y : Fin 2 → ℝ := ![1, 1]
    minor (weightedPathMat x y) (fun q ↦ ![1, 3, 4] q + 2) ![2, 3, 4] ≠
      x 0 ^ 3 * x 1 ^ 2 * y 1 + x 0 ^ 2 * x 1 ^ 2 * y 0 := by
  dsimp only
  have h := (example_4_2 (![1, 2] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ)).2.2.2.2.2.2.2.2.1.1
  rw [h]
  norm_num

end Papers.arxiv_2602_09976
