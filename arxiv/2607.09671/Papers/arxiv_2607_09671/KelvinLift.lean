module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Horvat, Alen Orbanić, Iztok Kavkler,
   "Completing the rank identity for Hadamard powers of Euclidean distance matrices",
   arXiv:2607.09671v1, https://arxiv.org/abs/2607.09671v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2607_09671.PolynomialSpace

import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Kelvin Polynomial Lift and the Evaluation Matrix `\Phi_V`

Formalises the Kelvin polynomial lift `q ↦ ∑ k < n, ‖x‖^{2(n-k)} q_k(x)` mapping `\Pk^{n-1}`
into the Kelvin subspace, the direct-sum decomposition `V = \Pk^n \oplus K_n`, the evaluation
operator `\ev_X`, and the evaluation matrix `\Phi_V` together with the equivalence between
`\ker \Phi_V = \bot` and absence of nonzero annihilating polynomials in `V`.

## Main declarations

* **Kelvin lift and direct-sum splitting**:
  `Papers.«arxiv-2607.09671».kelvinPolyLift`,
  `Papers.«arxiv-2607.09671».mem_kelvinSubspace_iff_exists`,
  `Papers.«arxiv-2607.09671».mem_spaceV_iff_exists_pair`,
  `Papers.«arxiv-2607.09671».disjoint_restrictTotalDegree_kelvinSubspace`,
  `Papers.«arxiv-2607.09671».pair_add_kelvinPolyLift_eq_zero_iff`,
  `Papers.«arxiv-2607.09671».eval_kelvinPolyLift_of_ne_zero`,
  `Papers.«arxiv-2607.09671».eval_kelvinPolyLift_eq_ite`.
* **Evaluation vectors and matrix `\Phi_V`**:
  `Papers.«arxiv-2607.09671».evalVec`, `Papers.«arxiv-2607.09671».evalVecLin`,
  `Papers.«arxiv-2607.09671».evalMatrix`,
  `Papers.«arxiv-2607.09671».evalMatrix_mulVec_eq_evalVec`,
  `Papers.«arxiv-2607.09671».ker_evalMatrix_eq_bot_iff`,
  `Papers.«arxiv-2607.09671».exists_annihilating_iff_ker_evalMatrix_ne_bot`.

## Source correspondence

* `paper.tex`:
  - Section 2 (`\label{sec:prelim}`): `Papers.«arxiv-2607.09671».evalVec`,
    `Papers.«arxiv-2607.09671».evalVecLin`.
  - Section 3.1 (`\label{sec:basis}`): `Papers.«arxiv-2607.09671».evalMatrix`.
  - Theorem `\label{thm:main}` (annihilating-polynomial equivalence):
    `Papers.«arxiv-2607.09671».kelvinPolyLift`,
    `Papers.«arxiv-2607.09671».pair_add_kelvinPolyLift_eq_zero_iff`,
    `Papers.«arxiv-2607.09671».eval_kelvinPolyLift_eq_ite`,
    `Papers.«arxiv-2607.09671».ker_evalMatrix_eq_bot_iff`,
    `Papers.«arxiv-2607.09671».exists_annihilating_iff_ker_evalMatrix_ne_bot`.
-/

public section

namespace Papers.arxiv_2607_09671

open scoped Matrix

section KelvinLift

/-- The Kelvin polynomial lift `q ↦ ∑ k < n, normSqPoly d ^ (n - k) * homogeneousComponent k q`. -/
noncomputable def kelvinPolyLift (d n : ℕ) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  ∑ k ∈ Finset.range n,
    (LinearMap.mul ℝ (MvPolynomial (Fin d) ℝ) (normSqPoly d ^ (n - k))).comp
      (MvPolynomial.homogeneousComponent k)

theorem kelvinPolyLift_def (d n : ℕ) :
    kelvinPolyLift d n =
      ∑ k ∈ Finset.range n,
        (LinearMap.mul ℝ (MvPolynomial (Fin d) ℝ) (normSqPoly d ^ (n - k))).comp
          (MvPolynomial.homogeneousComponent k) :=
  (rfl)

theorem kelvinPolyLift_apply (d n : ℕ) (q : MvPolynomial (Fin d) ℝ) :
    kelvinPolyLift d n q =
      ∑ k ∈ Finset.range n, normSqPoly d ^ (n - k) * MvPolynomial.homogeneousComponent k q := by
  simp [kelvinPolyLift_def]

/-- Every value of `kelvinPolyLift d n` belongs to `kelvinSubspace d n`. -/
theorem kelvinPolyLift_mem_kelvinSubspace (d n : ℕ) (q : MvPolynomial (Fin d) ℝ) :
    kelvinPolyLift d n q ∈ kelvinSubspace d n := by
  rw [kelvinPolyLift_apply, kelvinSubspace_def]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  refine Submodule.mem_iSup_of_mem ⟨k, hk⟩ ?_
  refine ⟨MvPolynomial.homogeneousComponent k q, ?_, rfl⟩
  exact MvPolynomial.homogeneousComponent_mem k q

/-- Every value of `kelvinPolyLift d n` belongs to `spaceV d n`. -/
theorem kelvinPolyLift_mem_spaceV (d n : ℕ) (q : MvPolynomial (Fin d) ℝ) :
    kelvinPolyLift d n q ∈ spaceV d n := by
  rw [spaceV_eq_restrictTotalDegree_sup]
  exact Submodule.mem_sup_right (kelvinPolyLift_mem_kelvinSubspace d n q)

/-- Elements of `kelvinSubspace d n` are exactly Kelvin lifts of polynomials of degree `≤ n - 1`. -/
theorem mem_kelvinSubspace_iff_exists (d n : ℕ) (f : MvPolynomial (Fin d) ℝ) :
    f ∈ kelvinSubspace d n ↔
      ∃ q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (n - 1), f = kelvinPolyLift d n q := by
  constructor
  · intro hf
    rw [kelvinSubspace_def] at hf
    refine Submodule.iSup_induction
      (motive := fun x ↦ ∃ q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (n - 1),
        x = kelvinPolyLift d n q)
      _ hf (fun l x hx ↦ ?_) ?_ fun x y hx hy ↦ ?_
    · obtain ⟨g, hg, rfl⟩ := hx
      have hdeg : g ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (n - 1) :=
        MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree (Fin d) ℝ
          (Nat.le_pred_of_lt l.isLt) hg
      refine ⟨g, hdeg, ?_⟩
      rw [kelvinPolyLift_apply, Finset.sum_eq_single l.1]
      · simp [MvPolynomial.homogeneousComponent_of_mem hg]
      · intro k hk hne
        simp [MvPolynomial.homogeneousComponent_of_mem hg, hne]
      · intro hmem
        exact absurd (Finset.mem_range.mpr l.isLt) hmem
    · exact ⟨0, Submodule.zero_mem _, by simp⟩
    · obtain ⟨qx, hqx, rfl⟩ := hx
      obtain ⟨qy, hqy, rfl⟩ := hy
      exact ⟨qx + qy, Submodule.add_mem _ hqx hqy, (map_add _ _ _).symm⟩
  · rintro ⟨q, _, rfl⟩
    exact kelvinPolyLift_mem_kelvinSubspace d n q

/-- Elements of `spaceV d n` decompose as `p + kelvinPolyLift d n q` with `deg p ≤ n` and
`deg q ≤ n - 1`. -/
theorem mem_spaceV_iff_exists_pair (d n : ℕ) (f : MvPolynomial (Fin d) ℝ) :
    f ∈ spaceV d n ↔
      ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n,
      ∃ q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (n - 1),
        f = p + kelvinPolyLift d n q := by
  rw [spaceV_eq_restrictTotalDegree_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp, g, hg, rfl⟩
    obtain ⟨q, hq, rfl⟩ := (mem_kelvinSubspace_iff_exists d n g).mp hg
    exact ⟨p, hp, q, hq, rfl⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, kelvinPolyLift d n q, kelvinPolyLift_mem_kelvinSubspace d n q, rfl⟩

/-- Every monomial in the support of an element of `kelvinSubspace d n` has degree strictly above
`n`. -/
private theorem degree_gt_of_mem_kelvinSubspace {d n : ℕ} {g : MvPolynomial (Fin d) ℝ}
    (hg : g ∈ kelvinSubspace d n) : ∀ s ∈ g.support, n < s.degree := by
  rw [kelvinSubspace_def] at hg
  refine Submodule.iSup_induction
    (motive := fun x ↦ ∀ s ∈ x.support, n < s.degree)
    _ hg (fun l x hx s hs ↦ ?_) (fun s hs ↦ by simp at hs) (fun x y hx hy s hs ↦ ?_)
  · obtain ⟨p, hp, rfl⟩ := hx
    have hhom : (normSqPoly d ^ (n - l.1) * p).IsHomogeneous (2 * (n - l.1) + l.1) :=
      ((isHomogeneous_normSqPoly d).pow (n - l.1)).mul hp
    have hdeg := hhom (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    have hl : l.1 < n := l.isLt
    omega
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
    · exact hx s h
    · exact hy s h

/-- The polynomial space `P^n` and the Kelvin subspace `kelvinSubspace d n` are disjoint. -/
theorem disjoint_restrictTotalDegree_kelvinSubspace (d n : ℕ) :
    Disjoint (MvPolynomial.restrictTotalDegree (Fin d) ℝ n) (kelvinSubspace d n) := by
  rw [Submodule.disjoint_def]
  intro f hfp hfk
  by_contra hne
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hne
  have hle : s.degree ≤ n := by
    have h1 := (MvPolynomial.mem_restrictTotalDegree (Fin d) n f).mp hfp
    have h2 := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum, ← Finsupp.degree_apply] at h2
    exact h2.trans h1
  have hgt : n < s.degree := degree_gt_of_mem_kelvinSubspace hfk s hs
  omega

/-- For `d > 0` and `n > 0`, `kelvinPolyLift d n` is injective on `P^{n-1}`. -/
theorem kelvinPolyLift_injOn_restrictTotalDegree (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    Set.InjOn (kelvinPolyLift d n) (MvPolynomial.restrictTotalDegree (Fin d) ℝ (n - 1)) := by
  intro q₁ hq₁ q₂ hq₂ h
  have hsub : kelvinPolyLift d n (q₁ - q₂) = 0 := by rw [map_sub, h, sub_self]
  have hq : q₁ - q₂ ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (n - 1) :=
    Submodule.sub_mem _ hq₁ hq₂
  have hcomp_zero : ∀ k < n, MvPolynomial.homogeneousComponent k (q₁ - q₂) = 0 := by
    intro k hk
    have hproj := congrArg (MvPolynomial.homogeneousComponent (2 * n - k)) hsub
    rw [map_zero, kelvinPolyLift_apply, map_sum] at hproj
    have hterm : ∀ j ∈ Finset.range n,
        MvPolynomial.homogeneousComponent (2 * n - k)
          (normSqPoly d ^ (n - j) * MvPolynomial.homogeneousComponent j (q₁ - q₂)) =
        if j = k then normSqPoly d ^ (n - k) * MvPolynomial.homogeneousComponent k (q₁ - q₂)
        else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hhom : (normSqPoly d ^ (n - j) *
          MvPolynomial.homogeneousComponent j (q₁ - q₂)).IsHomogeneous (2 * n - j) := by
        have h1 : (normSqPoly d ^ (n - j) *
            MvPolynomial.homogeneousComponent j (q₁ - q₂)).IsHomogeneous (2 * (n - j) + j) :=
          ((isHomogeneous_normSqPoly d).pow (n - j)).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous j _)
        have heq : 2 * (n - j) + j = 2 * n - j := by omega
        rwa [heq] at h1
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hhom)]
      by_cases hjk : j = k
      · subst hjk
        simp
      · have hne : 2 * n - k ≠ 2 * n - j := by omega
        simp [hjk, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hproj
    simp only [Finset.mem_range, hk, ↓reduceIte] at hproj
    exact eq_zero_of_ne_zero_of_mul_left_eq_zero (pow_ne_zero _ (normSqPoly_ne_zero d hd)) hproj
  have hdiff : q₁ - q₂ = 0 := by
    rw [← MvPolynomial.sum_homogeneousComponent (q₁ - q₂)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hdeg : (q₁ - q₂).totalDegree ≤ n - 1 :=
      (MvPolynomial.mem_restrictTotalDegree (Fin d) (n - 1) (q₁ - q₂)).mp hq
    exact hcomp_zero k (by omega)
  exact sub_eq_zero.mp hdiff

/-- Direct-sum uniqueness for `p + kelvinPolyLift d n q = 0` when `d > 0` and `n > 0`. -/
theorem pair_add_kelvinPolyLift_eq_zero_iff (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {p q : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n)
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (n - 1)) :
    p + kelvinPolyLift d n q = 0 ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro h
    have hp_eq : p = -(kelvinPolyLift d n q) := eq_neg_of_add_eq_zero_left h
    have hp_kelvin : p ∈ kelvinSubspace d n := by
      rw [hp_eq]
      exact Submodule.neg_mem _ (kelvinPolyLift_mem_kelvinSubspace d n q)
    have hp0 : p = 0 :=
      (Submodule.disjoint_def.mp (disjoint_restrictTotalDegree_kelvinSubspace d n)) p hp hp_kelvin
    rw [hp0, zero_add] at h
    have hq0 : q = 0 :=
      kelvinPolyLift_injOn_restrictTotalDegree d n hd hn hq (Submodule.zero_mem _)
        (by rw [h, map_zero])
    exact ⟨hp0, hq0⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- For `n > 0`, `q ∈ P^{n-1}`, and `x ≠ 0`, `kelvinPolyLift d n q` evaluates at `x` to
`‖x‖ ^ (2 * n) * q (x / ‖x‖ ^ 2)`. -/
theorem eval_kelvinPolyLift_of_ne_zero {d n : ℕ} (hn : 0 < n) {q : MvPolynomial (Fin d) ℝ}
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (n - 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    MvPolynomial.eval (WithLp.ofLp x) (kelvinPolyLift d n q) =
      ‖x‖ ^ (2 * n) * MvPolynomial.eval ((‖x‖ ^ 2)⁻¹ • WithLp.ofLp x) q := by
  have hxnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [kelvinPolyLift_apply, map_sum]
  have hterm : ∀ k ∈ Finset.range n,
      MvPolynomial.eval (WithLp.ofLp x)
        (normSqPoly d ^ (n - k) * MvPolynomial.homogeneousComponent k q) =
      ‖x‖ ^ (2 * n) * MvPolynomial.eval ((‖x‖ ^ 2)⁻¹ • WithLp.ofLp x)
        (MvPolynomial.homogeneousComponent k q) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [map_mul, map_pow, eval_normSqPoly_coe,
      (MvPolynomial.homogeneousComponent_isHomogeneous k q).eval_smul]
    have hpow : (‖x‖ ^ 2) ^ (n - k) = ‖x‖ ^ (2 * n) * ((‖x‖ ^ 2)⁻¹ ^ k) := by
      rw [pow_mul, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero k hxnorm), ← pow_add,
        Nat.sub_add_cancel hk.le]
    rw [hpow, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum]
  have hsum : ∑ k ∈ Finset.range n, MvPolynomial.homogeneousComponent k q = q := by
    have hdeg : q.totalDegree ≤ n - 1 :=
      (MvPolynomial.mem_restrictTotalDegree (Fin d) (n - 1) q).mp hq
    have hsub : Finset.range (q.totalDegree + 1) ⊆ Finset.range n :=
      Finset.range_subset_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · exact MvPolynomial.sum_homogeneousComponent q
    · intro k hk hnot
      simp only [Finset.mem_range, not_lt] at hk hnot
      exact MvPolynomial.homogeneousComponent_eq_zero k q (by omega)
  rw [hsum]

/-- For `n > 0`, every `kelvinPolyLift d n q` vanishes at `0`. -/
theorem eval_kelvinPolyLift_zero {d n : ℕ} (hn : 0 < n) (q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.eval (0 : Fin d → ℝ) (kelvinPolyLift d n q) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [kelvinPolyLift_apply, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [map_mul, map_pow]
  have hev : MvPolynomial.eval (0 : Fin d → ℝ) (normSqPoly d) = 0 := by
    rw [normSqPoly_def, map_sum]
    simp
  rw [hev, zero_pow (Nat.sub_ne_zero_of_lt hk), zero_mul]

/-- Piecewise evaluation of `kelvinPolyLift d n q` for `n > 0` and `q ∈ P^{n-1}`. -/
theorem eval_kelvinPolyLift_eq_ite {d n : ℕ} (hn : 0 < n) {q : MvPolynomial (Fin d) ℝ}
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (n - 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval (WithLp.ofLp x) (kelvinPolyLift d n q) =
      if x = 0 then 0 else
        ‖x‖ ^ (2 * n) * MvPolynomial.eval ((‖x‖ ^ 2)⁻¹ • WithLp.ofLp x) q := by
  by_cases hx : x = 0
  · subst hx
    rw [WithLp.ofLp_zero, eval_kelvinPolyLift_zero hn q]
    simp
  · simp [hx, eval_kelvinPolyLift_of_ne_zero hn hq hx]

end KelvinLift

section EvalMatrix

/-- The evaluation vector `[p(X 0), ..., p(X (m - 1))]` in `Fin m → ℝ`. -/
def evalVec {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) : Fin m → ℝ :=
  fun i ↦ MvPolynomial.eval (WithLp.ofLp (X i)) p

theorem evalVec_def {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) :
    evalVec X p = fun i ↦ MvPolynomial.eval (WithLp.ofLp (X i)) p :=
  (rfl)

@[simp]
theorem evalVec_apply {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) (i : Fin m) :
    evalVec X p i = MvPolynomial.eval (WithLp.ofLp (X i)) p :=
  (rfl)

/-- Evaluation on `X` as an `ℝ`-linear map `MvPolynomial (Fin d) ℝ →ₗ[ℝ] (Fin m → ℝ)`. -/
def evalVecLin {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] (Fin m → ℝ) where
  toFun := evalVec X
  map_add' p q := by ext i; simp
  map_smul' r p := by ext i; simp

@[simp]
theorem evalVecLin_apply {m d : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) :
    evalVecLin X p = evalVec X p :=
  (rfl)

/-- The `m × R_d^n` evaluation matrix `\Phi_V` of `basisFun d n` at the points `X`. -/
noncomputable def evalMatrix {m : ℕ} (d n : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (BasisIdx d n) ℝ :=
  Matrix.of fun i j ↦ MvPolynomial.eval (WithLp.ofLp (X i)) (basisFun d n j)

theorem evalMatrix_def {m : ℕ} (d n : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    evalMatrix d n X =
      Matrix.of fun i j ↦ MvPolynomial.eval (WithLp.ofLp (X i)) (basisFun d n j) :=
  (rfl)

@[simp]
theorem evalMatrix_apply {m : ℕ} (d n : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin m) (j : BasisIdx d n) :
    evalMatrix d n X i j = MvPolynomial.eval (WithLp.ofLp (X i)) (basisFun d n j) :=
  (rfl)

/-- Multiplying `\Phi_V` by a coefficient vector `c` evaluates the corresponding linear combination
of basis polynomials at `X`. -/
theorem evalMatrix_mulVec_eq_evalVec {m : ℕ} (d n : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin d))
    (c : BasisIdx d n → ℝ) :
    (evalMatrix d n X) *ᵥ c = evalVec X (∑ j : BasisIdx d n, c j • basisFun d n j) := by
  ext i
  rw [Matrix.mulVec, dotProduct, evalVec_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalMatrix_apply, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mul_comm]

/-- `ker (\Phi_V) = ⊥` iff no nonzero polynomial in `spaceV d n` vanishes on all `X i`. -/
theorem ker_evalMatrix_eq_bot_iff {m d n : ℕ} (hd : 0 < d)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) = ⊥ ↔
      ∀ f ∈ spaceV d n, (∀ i : Fin m, MvPolynomial.eval (WithLp.ofLp (X i)) f = 0) → f = 0 := by
  set b := basisSpaceV d n hd
  constructor
  · intro hker f hf hvan
    have hf_repr : f = ∑ j : BasisIdx d n, b.repr ⟨f, hf⟩ j • basisFun d n j := by
      have h1 := b.sum_repr ⟨f, hf⟩
      have h2 := congrArg (Subtype.val : spaceV d n → MvPolynomial (Fin d) ℝ) h1
      simp only [Submodule.coe_sum, SetLike.val_smul, b, coe_basisSpaceV_apply] at h2
      exact h2.symm
    have hmul : (evalMatrix d n X) *ᵥ (fun j ↦ b.repr ⟨f, hf⟩ j) = 0 := by
      rw [evalMatrix_mulVec_eq_evalVec, ← hf_repr]
      ext i
      exact hvan i
    have hmem : (fun j ↦ b.repr ⟨f, hf⟩ j) ∈ LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) :=
      hmul
    rw [hker, Submodule.mem_bot] at hmem
    have hzero : b.repr ⟨f, hf⟩ = 0 := Finsupp.ext fun j ↦ congrFun hmem j
    have h0 : (⟨f, hf⟩ : spaceV d n) = 0 := b.repr.injective (by simp [hzero])
    exact congrArg Subtype.val h0
  · intro hno
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, evalMatrix_mulVec_eq_evalVec] at hc
    set f : MvPolynomial (Fin d) ℝ := ∑ j : BasisIdx d n, c j • basisFun d n j
    have hf : f ∈ spaceV d n := by
      rw [← span_basisFun]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hf0 : f = 0 := hno f hf fun i ↦ congrFun hc i
    have hlin := linearIndependent_basisFun d n hd
    rw [Fintype.linearIndependent_iff] at hlin
    exact funext (hlin c hf0)

/-- Existence of a nonzero annihilating polynomial in `spaceV d n` is equivalent to
`ker (\Phi_V) ≠ ⊥`. -/
theorem exists_annihilating_iff_ker_evalMatrix_ne_bot {m d n : ℕ} (hd : 0 < d)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) :
    (∃ f ∈ spaceV d n, f ≠ 0 ∧ ∀ i : Fin m, MvPolynomial.eval (WithLp.ofLp (X i)) f = 0) ↔
      LinearMap.ker (Matrix.mulVecLin (evalMatrix d n X)) ≠ ⊥ := by
  rw [ne_eq, ker_evalMatrix_eq_bot_iff hd X]
  push Not
  constructor
  · rintro ⟨f, hf, hne, hvan⟩
    exact ⟨f, hf, hvan, hne⟩
  · rintro ⟨f, hf, hvan, hne⟩
    exact ⟨f, hf, hne, hvan⟩

end EvalMatrix

end Papers.arxiv_2607_09671
