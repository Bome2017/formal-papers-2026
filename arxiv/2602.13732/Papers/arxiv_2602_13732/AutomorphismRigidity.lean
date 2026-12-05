module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chika Hayashida, Joe Kamimoto, "Unbounded
   Reinhardt domains with finite-dimensional Bergman spaces in $\C^n$", arXiv:2602.13732,
   https://arxiv.org/abs/2602.13732, DOI: https://doi.org/10.1007/s12220-025-02297-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13732.BergmanDimension
public import Papers.arxiv_2602_13732.OriginRigidity

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Holomorphic Automorphism Rigidity of Unbounded Reinhardt Domains

This module formalizes under standard Lean axioms the Bergman invariant computations, origin
rigidity, and linearity of holomorphic automorphisms and biholomorphisms for the unbounded
Reinhardt domains $D(a) \subset \mathbb{C}^n$ (and their smooth-boundary counterparts $\Omega(a)$)
in the parameter regime $\frac{2}{n - 1} < a \le \frac{3}{n - 1}$ ($n \ge 2$), following Hayashida
and Kamimoto.

1. From the affine-diagonal Bergman kernel formula
   $K_{D(a)}(z, w) = c_0 + \sum_{k=1}^n c_k z_k \overline{w_k}$, we compute the first and mixed
   second Wirtinger derivatives of $K_{D(a)}$, the explicit entries of `bergmanTMatrix`
   $T_{D(a)}(z, w)$ and $T_{D(a)}(z, z)$, the positive-definiteness of $T_{D(a)}(z, z)$, and the
   exact determinant formula
   $\mathrm{det}\, T_{D(a)}(z, z) = (c_0 \prod_{k=1}^n c_k) / K_{D(a)}(z, z)^{n + 1}$ via the
   rank-one matrix determinant identity.
2. We derive the closed-form formula for the biholomorphic scalar invariant
   $B_{D(a)}(z) = (c_0 \prod_{j=1}^n c_j) / (c_0 + \sum_{j=1}^n c_j |z_j|^2)^{n + 2}$ and prove
   that $B_{D(a)}$ attains a strict global maximum on $D(a)$ uniquely at the origin $z = 0$.
3. Combining biholomorphic invariance of $B$ with its strict maximum at $0$, we show that every
   biholomorphism $F : D(a_1) \to D(a_2)$ fixes the origin ($F(0) = 0$) and hence, by Reinhardt
   origin linearity, coincides on $D(a_1)$ with a continuous $\mathbb{C}$-linear isomorphism
   $L : \mathbb{C}^n \simeq_{\mathbb{C}} \mathbb{C}^n$. In particular, every holomorphic
   automorphism of $D(a)$ is linear, and $D(a_1)$ is biholomorphically equivalent to $D(a_2)$ if
   and only if they are linearly equivalent. Analogous results are established for the
   $C^\infty$-smooth-boundary Reinhardt domains $\Omega(a)$.
4. We construct explicit polytorus automorphisms and non-vacuity benchmark witnesses, including a
   joint benchmark at $n = 2$, $a = 3$.

## Main declarations

* `Papers.arxiv_2602_13732.wirtingerDeriv_bergmanKernel_reinhardtDomain`,
  `Papers.arxiv_2602_13732.conjWirtingerDeriv_bergmanKernel_reinhardtDomain`,
  `Papers.arxiv_2602_13732.conjWirtingerDeriv_wirtingerDeriv_bergmanKernel_reinhardtDomain`,
  `Papers.arxiv_2602_13732.bergmanTMatrix_reinhardtDomain_apply`,
  `Papers.arxiv_2602_13732.bergmanTMatrix_reinhardtDomain_self_apply`,
  `Papers.arxiv_2602_13732.det_bergmanTMatrix_reinhardtDomain_self`,
  `Papers.arxiv_2602_13732.re_det_bergmanTMatrix_reinhardtDomain_self`,
  `Papers.arxiv_2602_13732.posDef_bergmanTMatrix_reinhardtDomain_self`:
  explicit Wirtinger derivatives, Bergman $T$-matrix entries, determinant, and positive
  definiteness on $D(a)$.
* `Papers.arxiv_2602_13732.bergmanInvariantB_reinhardtDomain_eq`,
  `Papers.arxiv_2602_13732.bergmanInvariantB_reinhardtDomain_eq_explicit`,
  `Papers.arxiv_2602_13732.bergmanInvariantB_reinhardtDomain_zero`,
  `Papers.arxiv_2602_13732.bergmanInvariantB_reinhardtDomain_pos`,
  `Papers.arxiv_2602_13732.bergmanInvariantB_reinhardtDomain_lt_zero`,
  `Papers.arxiv_2602_13732.bergmanInvariantB_reinhardtDomain_le_zero`,
  `Papers.arxiv_2602_13732.bergmanInvariantB_reinhardtDomain_eq_zero_iff`:
  closed-form expressions for $B_{D(a)}(z)$ and strict global maximum at the origin.
* `Papers.arxiv_2602_13732.map_zero_of_isBiholomorphicOn_reinhardtDomain`,
  `Papers.arxiv_2602_13732.map_zero_of_automorphism_reinhardtDomain`,
  `Papers.arxiv_2602_13732.reinhardtDomain_bergman_origin_conditions`,
  `Papers.arxiv_2602_13732.eq_fderiv_zero_of_automorphism_reinhardtDomain`,
  `Papers.arxiv_2602_13732.exists_continuousLinearEquiv_of_automorphism_reinhardtDomain`,
  `Papers.arxiv_2602_13732.eq_fderiv_zero_of_isBiholomorphicOn_reinhardtDomain`,
  `exists_continuousLinearEquiv_of_isBiholomorphicOn_reinhardtDomain`,
  `exists_isBiholomorphicOn_reinhardtDomain_iff_exists_continuousLinearEquiv`,
  `isBiholomorphicEquiv_reinhardtDomain_iff_exists_continuousLinearEquiv`:
  origin preservation and linearity of automorphisms and biholomorphisms of $D(a)$.
* `Papers.arxiv_2602_13732.map_zero_of_isBiholomorphicOn_smoothReinhardtDomain`,
  `exists_continuousLinearEquiv_of_automorphism_smoothReinhardtDomain`,
  `exists_continuousLinearEquiv_of_isBiholomorphicOn_smoothReinhardtDomain`:
  smooth-boundary $\Omega(a)$ origin rigidity and automorphism linearity counterparts.
* `Papers.arxiv_2602_13732.image_polytorusRot_reinhardtDomain`,
  `Papers.arxiv_2602_13732.isBiholomorphicOn_polytorusRot_reinhardtDomain`,
  `Papers.arxiv_2602_13732.exists_nonidentity_automorphism_reinhardtDomain`,
  `Papers.arxiv_2602_13732.not_isBiholomorphicOn_add_const_reinhardtDomain`,
  `Papers.arxiv_2602_13732.reinhardtDomain_two_three_benchmark`:
  polytorus automorphisms, translation non-tautology, and joint benchmark at $n = 2$, $a = 3$.

## Source correspondence

In `hsc251010.tex` (`arXiv:2602.13732`):

* Section 4, `\label{eqn:4.3}` (lines 801--807) and `\label{eqn:4.4}` (lines 810--813):
  `bergmanTMatrix_reinhardtDomain_apply`, `bergmanTMatrix_reinhardtDomain_self_apply`,
  `det_bergmanTMatrix_reinhardtDomain_self`, `re_det_bergmanTMatrix_reinhardtDomain_self`,
  `bergmanInvariantB_reinhardtDomain_eq`, `bergmanInvariantB_reinhardtDomain_eq_explicit`,
  `bergmanInvariantB_reinhardtDomain_zero`, `bergmanInvariantB_reinhardtDomain_lt_zero`.
* Section 4, Theorem 4.3 (lines 774--824): `map_zero_of_automorphism_reinhardtDomain`,
  `eq_fderiv_zero_of_automorphism_reinhardtDomain`,
  `exists_continuousLinearEquiv_of_automorphism_reinhardtDomain`.
* Section 4, Theorem 4.4 (lines 827--845): `map_zero_of_isBiholomorphicOn_reinhardtDomain`,
  `eq_fderiv_zero_of_isBiholomorphicOn_reinhardtDomain`,
  `exists_continuousLinearEquiv_of_isBiholomorphicOn_reinhardtDomain`,
  `exists_isBiholomorphicOn_reinhardtDomain_iff_exists_continuousLinearEquiv`,
  `isBiholomorphicEquiv_reinhardtDomain_iff_exists_continuousLinearEquiv`.
* Section 1 (lines 226--231) and Section 2, Remark (i) (lines 479--505):
  `map_zero_of_isBiholomorphicOn_smoothReinhardtDomain`,
  `exists_continuousLinearEquiv_of_automorphism_smoothReinhardtDomain`,
  `exists_continuousLinearEquiv_of_isBiholomorphicOn_smoothReinhardtDomain`.

## Formalization Notes

None.
-/

public section

open Bornology Filter Function Matrix MeasureTheory Metric Set
open scoped ComplexConjugate ComplexOrder ENNReal Matrix Topology

namespace Papers.arxiv_2602_13732

/-! ### Part 1: Affine-Diagonal Bergman Kernel Calculus and Explicit `T`-Matrix on $D(a)$ -/

private lemma sum_mul_sq_le_sq_mul_sq_fin {n : ℕ} (a b : Fin n → ℝ) :
    (∑ j : Fin n, a j * b j) ^ 2 ≤ (∑ j : Fin n, a j ^ 2) * (∑ j : Fin n, b j ^ 2) := by
  let S : ℝ := ∑ j : Fin n, a j * b j
  let A : ℝ := ∑ j : Fin n, a j ^ 2
  let B : ℝ := ∑ j : Fin n, b j ^ 2
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ sq_nonneg (b j)
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hb0 : ∀ j : Fin n, b j = 0 := fun j ↦ by
      have hsq0 : b j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (b i)).mp hB0.symm j
          (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hsq0
    have hS0 : S = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hb0 j]
    change S ^ 2 ≤ A * B
    rw [hS0, ← hB0]
    norm_num
  · have hquad : 0 ≤ ∑ j : Fin n, (B * a j - S * b j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hexp : (∑ j : Fin n, (B * a j - S * b j) ^ 2) = B * (A * B - S ^ 2) := by
      have hterm : ∀ j : Fin n, (B * a j - S * b j) ^ 2 =
          B ^ 2 * a j ^ 2 - 2 * B * S * (a j * b j) + S ^ 2 * b j ^ 2 := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [S, A, B]
      ring
    rw [hexp] at hquad
    have hsub_nn : 0 ≤ A * B - S ^ 2 := nonneg_of_mul_nonneg_right hquad hB_pos
    change S ^ 2 ≤ A * B
    linarith

private lemma affine_re_bergmanKernel_self_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} {c₀ : ℝ} {c : Fin n → ℝ}
    (hK_eq : ∀ ⦃z w : EuclideanSpace ℂ (Fin n)⦄, z ∈ Ω → w ∈ Ω →
      Complex.bergmanKernel (complexVolume n) Ω z w =
        (c₀ : ℂ) + ∑ k : Fin n, (c k : ℂ) * z k * conj (w k))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    (Complex.bergmanKernel (complexVolume n) Ω z z).re =
      c₀ + ∑ k : Fin n, c k * ‖z k‖ ^ 2 := by
  have hself : Complex.bergmanKernel (complexVolume n) Ω z z =
      ((c₀ + ∑ k : Fin n, c k * ‖z k‖ ^ 2 : ℝ) : ℂ) := by
    rw [hK_eq hz hz]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hself, Complex.ofReal_re]

private lemma affine_wirtingerDeriv_bergmanKernel {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) {c₀ : ℝ} {c : Fin n → ℝ}
    (hK_eq : ∀ ⦃z w : EuclideanSpace ℂ (Fin n)⦄, z ∈ Ω → w ∈ Ω →
      Complex.bergmanKernel (complexVolume n) Ω z w =
        (c₀ : ℂ) + ∑ m : Fin n, (c m : ℂ) * z m * conj (w m))
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) (hw : w ∈ Ω) (k : Fin n) :
    TauCeti.wirtingerDeriv
        (fun z' ↦ Complex.bergmanKernel (complexVolume n) Ω z' w) z
        (EuclideanSpace.single k 1) =
      (c k : ℂ) * conj (w k) := by
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
    ∑ m : Fin n, ((c m : ℂ) * conj (w m)) •
      (EuclideanSpace.proj m : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ)
  have hev : (fun z' ↦ Complex.bergmanKernel (complexVolume n) Ω z' w) =ᶠ[𝓝 z]
      fun z' ↦ (c₀ : ℂ) + L z' := by
    filter_upwards [hΩ.mem_nhds hz] with z' hz'
    rw [hK_eq hz' hw]
    simp only [L, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hfd : HasFDerivAt (fun z' : EuclideanSpace ℂ (Fin n) ↦ (c₀ : ℂ) + L z') L z :=
    L.hasFDerivAt.const_add (c₀ : ℂ)
  rw [hev.wirtingerDeriv_eq, hfd.differentiableAt.wirtingerDeriv_eq_fderiv, hfd.fderiv]
  simp only [L, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hmk
    simp [hmk]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

private lemma affine_conjWirtingerDeriv_bergmanKernel {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) {c₀ : ℝ} {c : Fin n → ℝ}
    (hK_eq : ∀ ⦃z w : EuclideanSpace ℂ (Fin n)⦄, z ∈ Ω → w ∈ Ω →
      Complex.bergmanKernel (complexVolume n) Ω z w =
        (c₀ : ℂ) + ∑ m : Fin n, (c m : ℂ) * z m * conj (w m))
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) (hw : w ∈ Ω) (j : Fin n) :
    TauCeti.conjWirtingerDeriv
        (fun w' ↦ Complex.bergmanKernel (complexVolume n) Ω z w') w
        (EuclideanSpace.single j 1) =
      (c j : ℂ) * z j := by
  have hsymm : (fun w' ↦ Complex.bergmanKernel (complexVolume n) Ω z w') =
      fun w' ↦ conj (Complex.bergmanKernel (complexVolume n) Ω w' z) := by
    ext w'
    exact Complex.bergmanKernel_conj_symm (complexVolume n) Ω w' z
  have hd : DifferentiableAt ℂ (fun w' ↦ Complex.bergmanKernel (complexVolume n) Ω w' z) w :=
    (Complex.differentiableOn_bergmanKernel_left hΩ hz).differentiableAt (hΩ.mem_nhds hw)
  rw [hsymm, conjWirtingerDeriv_conj_of_differentiableAt hd, ← hd.wirtingerDeriv_eq_fderiv,
    affine_wirtingerDeriv_bergmanKernel hΩ hK_eq hw hz j, map_mul, Complex.conj_ofReal,
    Complex.conj_conj]

private lemma affine_conjWirtingerDeriv_wirtingerDeriv_bergmanKernel {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) {c₀ : ℝ} {c : Fin n → ℝ}
    (hK_eq : ∀ ⦃z w : EuclideanSpace ℂ (Fin n)⦄, z ∈ Ω → w ∈ Ω →
      Complex.bergmanKernel (complexVolume n) Ω z w =
        (c₀ : ℂ) + ∑ m : Fin n, (c m : ℂ) * z m * conj (w m))
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) (hw : w ∈ Ω) (j k : Fin n) :
    TauCeti.conjWirtingerDeriv
        (fun w' ↦ TauCeti.wirtingerDeriv
          (fun z' ↦ Complex.bergmanKernel (complexVolume n) Ω z' w') z
            (EuclideanSpace.single k 1))
        w (EuclideanSpace.single j 1) =
      if j = k then (c j : ℂ) else 0 := by
  let Lk : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
    (c k : ℂ) • (EuclideanSpace.proj k : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ)
  have hev : (fun w' ↦ TauCeti.wirtingerDeriv
        (fun z' ↦ Complex.bergmanKernel (complexVolume n) Ω z' w') z
          (EuclideanSpace.single k 1)) =ᶠ[𝓝 w]
      fun w' ↦ conj (Lk w') := by
    filter_upwards [hΩ.mem_nhds hw] with w' hw'
    rw [affine_wirtingerDeriv_bergmanKernel hΩ hK_eq hz hw' k]
    simp [Lk]
  rw [hev.conjWirtingerDeriv_eq,
    conjWirtingerDeriv_conj_of_differentiableAt Lk.differentiableAt (EuclideanSpace.single j 1),
    Lk.fderiv]
  simp only [Lk, smul_apply, PiLp.proj_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  by_cases hjk : j = k
  · subst hjk
    simp
  · simp [hjk, Ne.symm hjk]

private lemma affine_bergmanTMatrix_apply {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) {c₀ : ℝ} {c : Fin n → ℝ}
    (hK_eq : ∀ ⦃z w : EuclideanSpace ℂ (Fin n)⦄, z ∈ Ω → w ∈ Ω →
      Complex.bergmanKernel (complexVolume n) Ω z w =
        (c₀ : ℂ) + ∑ m : Fin n, (c m : ℂ) * z m * conj (w m))
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) (hw : w ∈ Ω)
    (hK : Complex.bergmanKernel (complexVolume n) Ω z w ≠ 0) (j k : Fin n) :
    bergmanTMatrix (complexVolume n) Ω z w j k =
      (Complex.bergmanKernel (complexVolume n) Ω z w)⁻¹ *
        (if j = k then (c j : ℂ) else 0) -
      ((Complex.bergmanKernel (complexVolume n) Ω z w) ^ 2)⁻¹ *
        (((c j : ℂ) * z j) * ((c k : ℂ) * conj (w k))) := by
  rw [bergmanTMatrix_apply_eq_quotient (complexVolume n) hΩ hz hw hK j k,
    affine_conjWirtingerDeriv_wirtingerDeriv_bergmanKernel hΩ hK_eq hz hw j k,
    affine_conjWirtingerDeriv_bergmanKernel hΩ hK_eq hz hw j,
    affine_wirtingerDeriv_bergmanKernel hΩ hK_eq hz hw k]

private lemma affine_det_bergmanTMatrix_self {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) {c₀ : ℝ} {c : Fin n → ℝ}
    (hc₀ : 0 < c₀) (hc : ∀ k : Fin n, 0 < c k)
    (hK_eq : ∀ ⦃z w : EuclideanSpace ℂ (Fin n)⦄, z ∈ Ω → w ∈ Ω →
      Complex.bergmanKernel (complexVolume n) Ω z w =
        (c₀ : ℂ) + ∑ m : Fin n, (c m : ℂ) * z m * conj (w m))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    (bergmanTMatrix (complexVolume n) Ω z z).det =
      (((c₀ * ∏ k : Fin n, c k) /
        ((Complex.bergmanKernel (complexVolume n) Ω z z).re) ^ (n + 1) : ℝ) : ℂ) := by
  let K : ℝ := (Complex.bergmanKernel (complexVolume n) Ω z z).re
  have hK_re : K = c₀ + ∑ k : Fin n, c k * ‖z k‖ ^ 2 :=
    affine_re_bergmanKernel_self_eq hK_eq hz
  have hK_pos : 0 < K := by
    rw [hK_re]
    have hsum : 0 ≤ ∑ k : Fin n, c k * ‖z k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k).le (sq_nonneg ‖z k‖)
    linarith
  have hK_complex : Complex.bergmanKernel (complexVolume n) Ω z z = (K : ℂ) := by
    apply Complex.ext <;> simp [K]
  have hK_ne : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK_pos.ne'
  have hKzz_ne : Complex.bergmanKernel (complexVolume n) Ω z z ≠ 0 := hK_complex ▸ hK_ne
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j : Fin n ↦ (c j : ℂ) / (K : ℂ)
  let u : Fin n → ℂ := fun j ↦ z j
  let v : Fin n → ℂ := fun k ↦ -(((c k : ℂ) / (K : ℂ)) * conj (z k))
  have hT_fac : bergmanTMatrix (complexVolume n) Ω z z =
      D * (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext j k
    rw [affine_bergmanTMatrix_apply hΩ hK_eq hz hz hKzz_ne j k, hK_complex,
      Matrix.diagonal_mul]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Fintype.univ_punit,
      Finset.sum_singleton, Matrix.replicateCol_apply, Matrix.replicateRow_apply, u, v]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      field_simp [hK_ne]
      ring
    · simp only [hjk, ↓reduceIte]
      field_simp [hK_ne]
      ring
  have hdot : 1 + v ⬝ᵥ u = (c₀ : ℂ) / (K : ℂ) := by
    change 1 + ∑ k : Fin n, v k * u k = (c₀ : ℂ) / (K : ℂ)
    have hsum_direct : (∑ k : Fin n, v k * u k) =
        -((K : ℂ)⁻¹ * ((∑ k : Fin n, c k * ‖z k‖ ^ 2 : ℝ) : ℂ)) := by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [u, v]
      have hconj_z : conj (z k) * z k = (‖z k‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      calc -((c k : ℂ) / (K : ℂ) * conj (z k)) * z k
          = -(K : ℂ)⁻¹ * (c k : ℂ) * (conj (z k) * z k) := by
              rw [div_eq_mul_inv]
              ring
        _ = -((K : ℂ)⁻¹ * ((c k : ℂ) * (‖z k‖ : ℂ) ^ 2)) := by
              rw [hconj_z]
              ring
    rw [hsum_direct]
    have hK_split : (K : ℂ) = (c₀ : ℂ) + ((∑ k : Fin n, c k * ‖z k‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hK_re
    field_simp [hK_ne]
    linear_combination hK_split
  rw [hT_fac, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_one_add_replicateCol_mul_replicateRow, hdot, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  change ((∏ x : Fin n, (c x : ℂ)) / (K : ℂ) ^ n) * ((c₀ : ℂ) / (K : ℂ)) =
    ((c₀ : ℂ) * ∏ x : Fin n, (c x : ℂ)) / (K : ℂ) ^ (n + 1)
  rw [div_mul_div_comm, mul_comm (∏ x : Fin n, (c x : ℂ)) (c₀ : ℂ), pow_succ]

private lemma affine_posDef_bergmanTMatrix_self {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) {c₀ : ℝ} {c : Fin n → ℝ}
    (hc₀ : 0 < c₀) (hc : ∀ k : Fin n, 0 < c k)
    (hK_eq : ∀ ⦃z w : EuclideanSpace ℂ (Fin n)⦄, z ∈ Ω → w ∈ Ω →
      Complex.bergmanKernel (complexVolume n) Ω z w =
        (c₀ : ℂ) + ∑ m : Fin n, (c m : ℂ) * z m * conj (w m))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    (bergmanTMatrix (complexVolume n) Ω z z).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_bergmanTMatrix_self (complexVolume n) Ω z) fun x hx ↦ ?_
  let K : ℝ := (Complex.bergmanKernel (complexVolume n) Ω z z).re
  have hK_re : K = c₀ + ∑ k : Fin n, c k * ‖z k‖ ^ 2 :=
    affine_re_bergmanKernel_self_eq hK_eq hz
  have hK_pos : 0 < K := by
    rw [hK_re]
    have hsum : 0 ≤ ∑ k : Fin n, c k * ‖z k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k).le (sq_nonneg ‖z k‖)
    linarith
  have hK_complex : Complex.bergmanKernel (complexVolume n) Ω z z = (K : ℂ) := by
    apply Complex.ext <;> simp [K]
  have hK_ne : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK_pos.ne'
  have hKzz_ne : Complex.bergmanKernel (complexVolume n) Ω z z ≠ 0 := hK_complex ▸ hK_ne
  let S : ℂ := ∑ j : Fin n, (c j : ℂ) * conj (x j) * z j
  have hquad_eq : star x ⬝ᵥ (bergmanTMatrix (complexVolume n) Ω z z *ᵥ x) =
      ((((K ^ 2)⁻¹ * (K * (∑ j : Fin n, c j * ‖x j‖ ^ 2) - ‖S‖ ^ 2)) : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def]
    have hrow : ∀ j : Fin n,
        conj (x j) * (∑ k : Fin n, bergmanTMatrix (complexVolume n) Ω z z j k * x k) =
          (K : ℂ)⁻¹ * ((c j : ℂ) * (conj (x j) * x j)) -
            ((K : ℂ) ^ 2)⁻¹ *
              (((c j : ℂ) * conj (x j) * z j) *
                (∑ k : Fin n, (c k : ℂ) * conj (z k) * x k)) := by
      intro j
      simp_rw [affine_bergmanTMatrix_apply hΩ hK_eq hz hz hKzz_ne j _, hK_complex, sub_mul,
        Finset.sum_sub_distrib, mul_sub]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          ring
        · intro k _ hkj
          simp [Ne.symm hkj]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      · simp_rw [mul_assoc, ← Finset.mul_sum]
        ring
    simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hS_conj : (∑ k : Fin n, (c k : ℂ) * conj (z k) * x k) = conj S := by
      dsimp [S]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      ring
    have hxx : (∑ j : Fin n, (c j : ℂ) * (conj (x j) * x j)) =
        ((∑ j : Fin n, c j * ‖x j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (conj (x j)) (x j), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    have hSS : S * conj S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change (K : ℂ)⁻¹ * (∑ j : Fin n, (c j : ℂ) * (conj (x j) * x j)) -
        ((K : ℂ) ^ 2)⁻¹ * (S * ∑ k : Fin n, (c k : ℂ) * conj (z k) * x k) = _
    rw [hxx, hS_conj, hSS]
    push_cast
    field_simp [hK_ne]
  have hS_bound : ‖S‖ ^ 2 ≤
      (∑ j : Fin n, c j * ‖x j‖ ^ 2) * (∑ j : Fin n, c j * ‖z j‖ ^ 2) := by
    have hnorm_le : ‖S‖ ≤ ∑ j : Fin n, (Real.sqrt (c j) * ‖x j‖) * (Real.sqrt (c j) * ‖z j‖) := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc j).le, RCLike.norm_conj]
      calc c j * ‖x j‖ * ‖z j‖
          = (Real.sqrt (c j) * Real.sqrt (c j)) * ‖x j‖ * ‖z j‖ := by
              rw [Real.mul_self_sqrt (hc j).le]
        _ = (Real.sqrt (c j) * ‖x j‖) * (Real.sqrt (c j) * ‖z j‖) := by ring
    have hsq_le : ‖S‖ ^ 2 ≤
        (∑ j : Fin n, (Real.sqrt (c j) * ‖x j‖) * (Real.sqrt (c j) * ‖z j‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg S) hnorm_le 2
    have hcs := sum_mul_sq_le_sq_mul_sq_fin
      (fun j : Fin n ↦ Real.sqrt (c j) * ‖x j‖)
      (fun j : Fin n ↦ Real.sqrt (c j) * ‖z j‖)
    have hsq_x : (∑ j : Fin n, (Real.sqrt (c j) * ‖x j‖) ^ 2) =
        ∑ j : Fin n, c j * ‖x j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hc j).le]
    have hsq_z : (∑ j : Fin n, (Real.sqrt (c j) * ‖z j‖) ^ 2) =
        ∑ j : Fin n, c j * ‖z j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hc j).le]
    rw [hsq_x, hsq_z] at hcs
    exact hsq_le.trans hcs
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  have hxj_pos : 0 < c j₀ * ‖x j₀‖ ^ 2 :=
    mul_pos (hc j₀) (pow_pos (norm_pos_iff.mpr hj₀) 2)
  have hx_sum_pos : 0 < ∑ j : Fin n, c j * ‖x j‖ ^ 2 :=
    hxj_pos.trans_le (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hc j).le (sq_nonneg ‖x j‖)) (Finset.mem_univ j₀))
  have hdiff_pos : 0 < K * (∑ j : Fin n, c j * ‖x j‖ ^ 2) - ‖S‖ ^ 2 := by
    have h1 : c₀ * (∑ j : Fin n, c j * ‖x j‖ ^ 2) ≤
        K * (∑ j : Fin n, c j * ‖x j‖ ^ 2) - ‖S‖ ^ 2 := by
      rw [hK_re, add_mul]
      linarith
    exact (mul_pos hc₀ hx_sum_pos).trans_le h1
  rw [hquad_eq, Complex.lt_def]
  exact ⟨mul_pos (inv_pos.mpr (pow_pos hK_pos 2)) hdiff_pos, rfl⟩

/-- Holomorphic Wirtinger derivative $\partial_{z_k} K_{D(a)}(z, w) = c_k \overline{w_k}$ on
`reinhardtDomain n a` when `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem wirtingerDeriv_bergmanKernel_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a)
    (hw : w ∈ reinhardtDomain n a) (k : Fin n) :
    TauCeti.wirtingerDeriv
        (fun z' ↦ Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z' w) z
        (EuclideanSpace.single k 1) =
      (bergmanCoordCoeff n a k : ℂ) * conj (w k) :=
  affine_wirtingerDeriv_bergmanKernel (isOpen_reinhardtDomain n a)
    (fun _ _ hz' hw' ↦ bergmanKernel_reinhardtDomain_eq hn ha_low ha_high hz' hw') hz hw k

/-- Conjugate Wirtinger derivative $\bar{\partial}_{w_j} K_{D(a)}(z, w) = c_j z_j$ on
`reinhardtDomain n a` when `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem conjWirtingerDeriv_bergmanKernel_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a)
    (hw : w ∈ reinhardtDomain n a) (j : Fin n) :
    TauCeti.conjWirtingerDeriv
        (fun w' ↦ Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z w') w
        (EuclideanSpace.single j 1) =
      (bergmanCoordCoeff n a j : ℂ) * z j :=
  affine_conjWirtingerDeriv_bergmanKernel (isOpen_reinhardtDomain n a)
    (fun _ _ hz' hw' ↦ bergmanKernel_reinhardtDomain_eq hn ha_low ha_high hz' hw') hz hw j

/-- Mixed second Wirtinger derivative
$\bar{\partial}_{w_j} \partial_{z_k} K_{D(a)}(z, w) = \delta_{j, k} c_j$ on `reinhardtDomain n a`
when `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem conjWirtingerDeriv_wirtingerDeriv_bergmanKernel_reinhardtDomain {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a)
    (hw : w ∈ reinhardtDomain n a) (j k : Fin n) :
    TauCeti.conjWirtingerDeriv
        (fun w' ↦ TauCeti.wirtingerDeriv
          (fun z' ↦ Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z' w') z
            (EuclideanSpace.single k 1))
        w (EuclideanSpace.single j 1) =
      if j = k then (bergmanCoordCoeff n a j : ℂ) else 0 :=
  affine_conjWirtingerDeriv_wirtingerDeriv_bergmanKernel (isOpen_reinhardtDomain n a)
    (fun _ _ hz' hw' ↦ bergmanKernel_reinhardtDomain_eq hn ha_low ha_high hz' hw') hz hw j k

/-- Off-diagonal entry formula for `bergmanTMatrix` on `reinhardtDomain n a` at any
`(z, w) ∈ D(a) ×ˢ D(a)` with `K_{D(a)}(z, w) ≠ 0` when `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem bergmanTMatrix_reinhardtDomain_apply {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a)
    (hw : w ∈ reinhardtDomain n a)
    (hK : Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z w ≠ 0)
    (j k : Fin n) :
    bergmanTMatrix (complexVolume n) (reinhardtDomain n a) z w j k =
      (Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z w)⁻¹ *
        (if j = k then (bergmanCoordCoeff n a j : ℂ) else 0) -
      ((Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z w) ^ 2)⁻¹ *
        (((bergmanCoordCoeff n a j : ℂ) * z j) *
          ((bergmanCoordCoeff n a k : ℂ) * conj (w k))) :=
  affine_bergmanTMatrix_apply (isOpen_reinhardtDomain n a)
    (fun _ _ hz' hw' ↦ bergmanKernel_reinhardtDomain_eq hn ha_low ha_high hz' hw') hz hw hK j k

/-- Diagonal entry formula for `bergmanTMatrix` at `(z, z)` on `reinhardtDomain n a` when `2 ≤ n`
and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem bergmanTMatrix_reinhardtDomain_self_apply {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) (j k : Fin n) :
    bergmanTMatrix (complexVolume n) (reinhardtDomain n a) z z j k =
      (Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z z)⁻¹ *
        (if j = k then (bergmanCoordCoeff n a j : ℂ) else 0) -
      ((Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z z) ^ 2)⁻¹ *
        (((bergmanCoordCoeff n a j : ℂ) * z j) *
          ((bergmanCoordCoeff n a k : ℂ) * conj (z k))) := by
  have hK_pos := re_bergmanKernel_reinhardtDomain_self_pos hn ha_low ha_high hz
  have hK_ne : Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z z ≠ 0 :=
    fun h0 ↦ hK_pos.ne' (by simp [h0])
  exact bergmanTMatrix_reinhardtDomain_apply hn ha_low ha_high hz hz hK_ne j k

/-- Closed-form determinant of `bergmanTMatrix` on the diagonal of `reinhardtDomain n a` when
`2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`:
$\mathrm{det}\, T_{D(a)}(z, z) = (c_0 \prod_{k=1}^n c_k) / (\mathrm{Re}\, K_{D(a)}(z, z))^{n + 1}$.
-/
theorem det_bergmanTMatrix_reinhardtDomain_self {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) :
    (bergmanTMatrix (complexVolume n) (reinhardtDomain n a) z z).det =
      (((bergmanConstCoeff n a * ∏ k : Fin n, bergmanCoordCoeff n a k) /
        ((Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z z).re) ^ (n + 1) :
          ℝ) : ℂ) :=
  affine_det_bergmanTMatrix_self (isOpen_reinhardtDomain n a)
    (bergmanConstCoeff_pos hn ha_low) (bergmanCoordCoeff_pos hn ha_low)
    (fun _ _ hz' hw' ↦ bergmanKernel_reinhardtDomain_eq hn ha_low ha_high hz' hw') hz

/-- Real part of the determinant of `bergmanTMatrix` on the diagonal of `reinhardtDomain n a` when
`2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem re_det_bergmanTMatrix_reinhardtDomain_self {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) :
    (bergmanTMatrix (complexVolume n) (reinhardtDomain n a) z z).det.re =
      (bergmanConstCoeff n a * ∏ k : Fin n, bergmanCoordCoeff n a k) /
        ((Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z z).re) ^ (n + 1) := by
  rw [det_bergmanTMatrix_reinhardtDomain_self hn ha_low ha_high hz, Complex.ofReal_re]

/-- At every point `z ∈ reinhardtDomain n a` (`2 ≤ n`, `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`),
the diagonal Bergman matrix `T_{D(a)}(z, z)` is positive definite. -/
theorem posDef_bergmanTMatrix_reinhardtDomain_self {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) :
    (bergmanTMatrix (complexVolume n) (reinhardtDomain n a) z z).PosDef :=
  affine_posDef_bergmanTMatrix_self (isOpen_reinhardtDomain n a)
    (bergmanConstCoeff_pos hn ha_low) (bergmanCoordCoeff_pos hn ha_low)
    (fun _ _ hz' hw' ↦ bergmanKernel_reinhardtDomain_eq hn ha_low ha_high hz' hw') hz

/-! ### Part 2: Closed-Form Formula and Strict Origin Maximum of `bergmanInvariantB` on $D(a)$ -/

private lemma affine_bergmanInvariantB_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) {c₀ : ℝ} {c : Fin n → ℝ}
    (hc₀ : 0 < c₀) (hc : ∀ k : Fin n, 0 < c k)
    (hK_eq : ∀ ⦃z w : EuclideanSpace ℂ (Fin n)⦄, z ∈ Ω → w ∈ Ω →
      Complex.bergmanKernel (complexVolume n) Ω z w =
        (c₀ : ℂ) + ∑ m : Fin n, (c m : ℂ) * z m * conj (w m))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    bergmanInvariantB (complexVolume n) Ω z =
      (c₀ * ∏ j : Fin n, c j) /
        ((Complex.bergmanKernel (complexVolume n) Ω z z).re) ^ (n + 2) := by
  have hdet := congrArg Complex.re (affine_det_bergmanTMatrix_self hΩ hc₀ hc hK_eq hz)
  rw [Complex.ofReal_re] at hdet
  rw [bergmanInvariantB_def, hdet, div_div, ← pow_succ]

private lemma affine_bergmanInvariantB_lt_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) {c₀ : ℝ} {c : Fin n → ℝ}
    (hc₀ : 0 < c₀) (hc : ∀ k : Fin n, 0 < c k)
    (hK_eq : ∀ ⦃z w : EuclideanSpace ℂ (Fin n)⦄, z ∈ Ω → w ∈ Ω →
      Complex.bergmanKernel (complexVolume n) Ω z w =
        (c₀ : ℂ) + ∑ m : Fin n, (c m : ℂ) * z m * conj (w m))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) (hz0 : z ≠ 0) :
    bergmanInvariantB (complexVolume n) Ω z < bergmanInvariantB (complexVolume n) Ω 0 := by
  rw [affine_bergmanInvariantB_eq hΩ hc₀ hc hK_eq hz,
    affine_bergmanInvariantB_eq hΩ hc₀ hc hK_eq h0,
    affine_re_bergmanKernel_self_eq hK_eq hz,
    affine_re_bergmanKernel_self_eq hK_eq h0]
  have h0_sum : (∑ k : Fin n, c k * ‖(0 : EuclideanSpace ℂ (Fin n)) k‖ ^ 2) = 0 := by
    simp
  rw [h0_sum, add_zero]
  have hex : ∃ j₀ : Fin n, z j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz0
    ext j
    exact hall j
  obtain ⟨j₀, hj₀⟩ := hex
  have hterm_pos : 0 < c j₀ * ‖z j₀‖ ^ 2 :=
    mul_pos (hc j₀) (pow_pos (norm_pos_iff.mpr hj₀) 2)
  have hsum_pos : 0 < ∑ k : Fin n, c k * ‖z k‖ ^ 2 :=
    hterm_pos.trans_le (Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (hc k).le (sq_nonneg ‖z k‖)) (Finset.mem_univ j₀))
  have hpow_lt : c₀ ^ (n + 2) < (c₀ + ∑ k : Fin n, c k * ‖z k‖ ^ 2) ^ (n + 2) :=
    pow_lt_pow_left₀ (by linarith) hc₀.le (by positivity)
  have hnum_pos : 0 < c₀ * ∏ j : Fin n, c j :=
    mul_pos hc₀ (Finset.prod_pos fun j _ ↦ hc j)
  exact div_lt_div_of_pos_left hnum_pos (pow_pos hc₀ (n + 2)) hpow_lt

/-- Closed-form expression for `bergmanInvariantB` on `reinhardtDomain n a` in terms of the
diagonal Bergman kernel when `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`:
$B_{D(a)}(z) = (c_0 \prod_{j=1}^n c_j) / (\mathrm{Re}\, K_{D(a)}(z, z))^{n + 2}$. -/
theorem bergmanInvariantB_reinhardtDomain_eq {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) :
    bergmanInvariantB (complexVolume n) (reinhardtDomain n a) z =
      (bergmanConstCoeff n a * ∏ j : Fin n, bergmanCoordCoeff n a j) /
        ((Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z z).re) ^ (n + 2) :=
  affine_bergmanInvariantB_eq (isOpen_reinhardtDomain n a)
    (bergmanConstCoeff_pos hn ha_low) (bergmanCoordCoeff_pos hn ha_low)
    (fun _ _ hz' hw' ↦ bergmanKernel_reinhardtDomain_eq hn ha_low ha_high hz' hw') hz

/-- Explicit coordinate formula for `bergmanInvariantB` on `reinhardtDomain n a` when `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`:
$B_{D(a)}(z) = (c_0 \prod_{j=1}^n c_j) / (c_0 + \sum_{j=1}^n c_j |z_j|^2)^{n + 2}$. -/
theorem bergmanInvariantB_reinhardtDomain_eq_explicit {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) :
    bergmanInvariantB (complexVolume n) (reinhardtDomain n a) z =
      (bergmanConstCoeff n a * ∏ j : Fin n, bergmanCoordCoeff n a j) /
        (bergmanConstCoeff n a + ∑ j : Fin n, bergmanCoordCoeff n a j * ‖z j‖ ^ 2) ^ (n + 2) := by
  rw [bergmanInvariantB_reinhardtDomain_eq hn ha_low ha_high hz,
    re_bergmanKernel_reinhardtDomain_self_eq hn ha_low ha_high hz]

/-- Value of `bergmanInvariantB` at the origin of `reinhardtDomain n a` when `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`:
$B_{D(a)}(0) = (\prod_{j=1}^n c_j) / c_0^{n + 1}$. -/
theorem bergmanInvariantB_reinhardtDomain_zero {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    bergmanInvariantB (complexVolume n) (reinhardtDomain n a) 0 =
      (∏ j : Fin n, bergmanCoordCoeff n a j) / (bergmanConstCoeff n a) ^ (n + 1) := by
  rw [bergmanInvariantB_reinhardtDomain_eq_explicit hn ha_low ha_high
    (zero_mem_reinhardtDomain n a)]
  have h0_sum : (∑ j : Fin n,
      bergmanCoordCoeff n a j * ‖(0 : EuclideanSpace ℂ (Fin n)) j‖ ^ 2) = 0 := by simp
  have hc₀ : bergmanConstCoeff n a ≠ 0 := (bergmanConstCoeff_pos hn ha_low).ne'
  rw [h0_sum, add_zero, pow_succ', mul_div_mul_left _ _ hc₀]

/-- Strict positivity `0 < bergmanInvariantB (complexVolume n) (reinhardtDomain n a) z` for every
`z ∈ reinhardtDomain n a` when `2 ≤ n` and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem bergmanInvariantB_reinhardtDomain_pos {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) :
    0 < bergmanInvariantB (complexVolume n) (reinhardtDomain n a) z := by
  rw [bergmanInvariantB_reinhardtDomain_eq hn ha_low ha_high hz]
  have hc₀ := bergmanConstCoeff_pos hn ha_low
  have hprod : 0 < ∏ j : Fin n, bergmanCoordCoeff n a j :=
    Finset.prod_pos fun j _ ↦ bergmanCoordCoeff_pos hn ha_low j
  have hK := re_bergmanKernel_reinhardtDomain_self_pos hn ha_low ha_high hz
  exact div_pos (mul_pos hc₀ hprod) (pow_pos hK (n + 2))

/-- **Strict global maximum of $B_{D(a)}$ at the origin**: for `2 ≤ n`,
`2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`, and `z ∈ reinhardtDomain n a` with `z ≠ 0`,
`B_{D(a)}(z) < B_{D(a)}(0)`. -/
theorem bergmanInvariantB_reinhardtDomain_lt_zero {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) (hz0 : z ≠ 0) :
    bergmanInvariantB (complexVolume n) (reinhardtDomain n a) z <
      bergmanInvariantB (complexVolume n) (reinhardtDomain n a) 0 :=
  affine_bergmanInvariantB_lt_zero (isOpen_reinhardtDomain n a) (zero_mem_reinhardtDomain n a)
    (bergmanConstCoeff_pos hn ha_low) (bergmanCoordCoeff_pos hn ha_low)
    (fun _ _ hz' hw' ↦ bergmanKernel_reinhardtDomain_eq hn ha_low ha_high hz' hw') hz hz0

/-- Global upper bound `B_{D(a)}(z) ≤ B_{D(a)}(0)` for all `z ∈ reinhardtDomain n a` when `2 ≤ n`
and `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`. -/
theorem bergmanInvariantB_reinhardtDomain_le_zero {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) :
    bergmanInvariantB (complexVolume n) (reinhardtDomain n a) z ≤
      bergmanInvariantB (complexVolume n) (reinhardtDomain n a) 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · exact le_rfl
  · exact (bergmanInvariantB_reinhardtDomain_lt_zero hn ha_low ha_high hz hz0).le

/-- On `reinhardtDomain n a` (`2 ≤ n`, `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`),
`B_{D(a)}(z) = B_{D(a)}(0)` holds if and only if `z = 0`. -/
theorem bergmanInvariantB_reinhardtDomain_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ reinhardtDomain n a) :
    bergmanInvariantB (complexVolume n) (reinhardtDomain n a) z =
      bergmanInvariantB (complexVolume n) (reinhardtDomain n a) 0 ↔ z = 0 := by
  constructor
  · intro heq
    by_contra hz0
    exact (bergmanInvariantB_reinhardtDomain_lt_zero hn ha_low ha_high hz hz0).ne heq
  · rintro rfl
    rfl

/-! ### Part 3: Origin Rigidity and Linearity of Automorphisms and Biholomorphisms -/

private lemma map_zero_of_isBiholomorphicOn_strictMax {n : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (h0₁ : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω₁) (h0₂ : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω₂)
    (hmax₁ : ∀ z ∈ Ω₁, z ≠ 0 →
      bergmanInvariantB (complexVolume n) Ω₁ z < bergmanInvariantB (complexVolume n) Ω₁ 0)
    (hmax₂ : ∀ w ∈ Ω₂, w ≠ 0 →
      bergmanInvariantB (complexVolume n) Ω₂ w < bergmanInvariantB (complexVolume n) Ω₂ 0)
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F Ω₁ Ω₂) :
    F 0 = 0 := by
  obtain ⟨G, hG, -, hright⟩ := hF.exists_symm
  obtain ⟨-, hFbij, -, -, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hF
  obtain ⟨-, hGbij, -, -, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hG
  let w₀ : EuclideanSpace ℂ (Fin n) := G 0
  have hw₀ : w₀ ∈ Ω₁ := hGbij.mapsTo h0₂
  have hFw₀ : F w₀ = 0 := hright h0₂
  have hF0_mem : F 0 ∈ Ω₂ := hFbij.mapsTo h0₁
  by_contra hF0
  have hw₀_ne : w₀ ≠ 0 := fun hw₀_eq ↦ hF0 (hw₀_eq ▸ hFw₀)
  have hB0 : bergmanInvariantB (complexVolume n) Ω₁ 0 =
      bergmanInvariantB (complexVolume n) Ω₂ (F 0) :=
    bergmanInvariantB_of_isBiholomorphicOn hΩ₁ hΩ₂ hF h0₁
  have hBw₀ : bergmanInvariantB (complexVolume n) Ω₁ w₀ =
      bergmanInvariantB (complexVolume n) Ω₂ 0 := by
    have h := bergmanInvariantB_of_isBiholomorphicOn (μ := complexVolume n) hΩ₁ hΩ₂ hF hw₀
    rwa [hFw₀] at h
  have hlt₁ := hmax₁ w₀ hw₀ hw₀_ne
  have hlt₂ := hmax₂ (F 0) hF0_mem hF0
  linarith

/-- **Origin-fixing of biholomorphisms between $D(a_1)$ and $D(a_2)$**: for `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a₁, a₂ ≤ 3 / ((n : ℝ) - 1)`, every biholomorphism
`F : reinhardtDomain n a₁ → reinhardtDomain n a₂` satisfies `F 0 = 0`. -/
theorem map_zero_of_isBiholomorphicOn_reinhardtDomain {n : ℕ} (hn : 2 ≤ n)
    {a₁ a₂ : ℝ} (ha₁_low : 2 / ((n : ℝ) - 1) < a₁) (ha₁_high : a₁ ≤ 3 / ((n : ℝ) - 1))
    (ha₂_low : 2 / ((n : ℝ) - 1) < a₂) (ha₂_high : a₂ ≤ 3 / ((n : ℝ) - 1))
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F (reinhardtDomain n a₁) (reinhardtDomain n a₂)) :
    F 0 = 0 :=
  map_zero_of_isBiholomorphicOn_strictMax
    (isOpen_reinhardtDomain n a₁) (isOpen_reinhardtDomain n a₂)
    (zero_mem_reinhardtDomain n a₁) (zero_mem_reinhardtDomain n a₂)
    (fun _ hz hz0 ↦ bergmanInvariantB_reinhardtDomain_lt_zero hn ha₁_low ha₁_high hz hz0)
    (fun _ hw hw0 ↦ bergmanInvariantB_reinhardtDomain_lt_zero hn ha₂_low ha₂_high hw hw0)
    hF

/-- Every holomorphic automorphism `φ` of `reinhardtDomain n a` (`2 ≤ n`,
`2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`) fixes the origin: `φ 0 = 0`. -/
theorem map_zero_of_automorphism_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : Complex.IsBiholomorphicOn φ (reinhardtDomain n a) (reinhardtDomain n a)) :
    φ 0 = 0 :=
  map_zero_of_isBiholomorphicOn_reinhardtDomain hn ha_low ha_high ha_low ha_high hφ

private lemma one_div_lt_of_two_div_lt_aux {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 2 / ((n : ℝ) - 1) < a) :
    1 / ((n : ℝ) - 1) < a := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  exact (div_lt_div_of_pos_right one_lt_two hn1).trans ha

/-- Verification of both origin Bergman constancy and positive-definiteness conditions on
`reinhardtDomain n a` whenever `2 ≤ n` and `2 / ((n : ℝ) - 1) < a`. -/
theorem reinhardtDomain_bergman_origin_conditions {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) :
    0 < (Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) 0 0).re ∧
      (∀ z ∈ reinhardtDomain n a,
        Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) z 0 =
          Complex.bergmanKernel (complexVolume n) (reinhardtDomain n a) 0 0) ∧
      (bergmanTMatrix (complexVolume n) (reinhardtDomain n a) 0 0).PosDef ∧
      (∀ z ∈ reinhardtDomain n a,
        bergmanTMatrix (complexVolume n) (reinhardtDomain n a) z 0 =
          bergmanTMatrix (complexVolume n) (reinhardtDomain n a) 0 0) :=
  reinhardt_bergman_origin_conditions
    (isOpen_reinhardtDomain n a)
    (isConnected_reinhardtDomain n a)
    (zero_mem_reinhardtDomain n a)
    (isReinhardt_preimage_reinhardtDomain n a)
    (memLp_const_reinhardtDomain hn (one_div_lt_of_two_div_lt_aux hn ha_low) 1)
    (memLp_coord_reinhardtDomain hn ha_low)

/-- **Linearity of biholomorphisms between $D(a_1)$ and $D(a_2)$ (Fréchet derivative form)**: for
`2 ≤ n` and `2 / ((n : ℝ) - 1) < a₁, a₂ ≤ 3 / ((n : ℝ) - 1)`, every biholomorphism
`F : reinhardtDomain n a₁ → reinhardtDomain n a₂` satisfies `F z = fderiv ℂ F 0 z` for all
`z ∈ reinhardtDomain n a₁`. -/
theorem eq_fderiv_zero_of_isBiholomorphicOn_reinhardtDomain {n : ℕ} (hn : 2 ≤ n)
    {a₁ a₂ : ℝ} (ha₁_low : 2 / ((n : ℝ) - 1) < a₁) (ha₁_high : a₁ ≤ 3 / ((n : ℝ) - 1))
    (ha₂_low : 2 / ((n : ℝ) - 1) < a₂) (ha₂_high : a₂ ≤ 3 / ((n : ℝ) - 1))
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F (reinhardtDomain n a₁) (reinhardtDomain n a₂)) :
    ∀ z ∈ reinhardtDomain n a₁, F z = fderiv ℂ F 0 z :=
  eq_fderiv_zero_of_isBiholomorphicOn_reinhardt_origin
    (isOpen_reinhardtDomain n a₁)
    (isConnected_reinhardtDomain n a₁)
    (zero_mem_reinhardtDomain n a₁)
    (isReinhardt_preimage_reinhardtDomain n a₁)
    (memLp_const_reinhardtDomain hn (one_div_lt_of_two_div_lt_aux hn ha₁_low) 1)
    (memLp_coord_reinhardtDomain hn ha₁_low)
    (isOpen_reinhardtDomain n a₂)
    (isReinhardt_preimage_reinhardtDomain n a₂)
    (memLp_const_reinhardtDomain hn (one_div_lt_of_two_div_lt_aux hn ha₂_low) 1)
    (memLp_coord_reinhardtDomain hn ha₂_low)
    hF
    (map_zero_of_isBiholomorphicOn_reinhardtDomain hn ha₁_low ha₁_high ha₂_low ha₂_high hF)

/-- **Linearity of biholomorphisms between $D(a_1)$ and $D(a_2)$ (continuous linear equivalence
form)**: for `2 ≤ n` and `2 / ((n : ℝ) - 1) < a₁, a₂ ≤ 3 / ((n : ℝ) - 1)`, every biholomorphism
`F : reinhardtDomain n a₁ → reinhardtDomain n a₂` agrees on `reinhardtDomain n a₁` with a
continuous `ℂ`-linear isomorphism `L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)`
mapping `reinhardtDomain n a₁` onto `reinhardtDomain n a₂`. -/
theorem exists_continuousLinearEquiv_of_isBiholomorphicOn_reinhardtDomain {n : ℕ} (hn : 2 ≤ n)
    {a₁ a₂ : ℝ} (ha₁_low : 2 / ((n : ℝ) - 1) < a₁) (ha₁_high : a₁ ≤ 3 / ((n : ℝ) - 1))
    (ha₂_low : 2 / ((n : ℝ) - 1) < a₂) (ha₂_high : a₂ ≤ 3 / ((n : ℝ) - 1))
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F (reinhardtDomain n a₁) (reinhardtDomain n a₂)) :
    ∃ L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
      EqOn F L (reinhardtDomain n a₁) ∧ L '' reinhardtDomain n a₁ = reinhardtDomain n a₂ :=
  exists_continuousLinearEquiv_of_isBiholomorphicOn_reinhardt_origin
    (isOpen_reinhardtDomain n a₁)
    (isConnected_reinhardtDomain n a₁)
    (zero_mem_reinhardtDomain n a₁)
    (isReinhardt_preimage_reinhardtDomain n a₁)
    (memLp_const_reinhardtDomain hn (one_div_lt_of_two_div_lt_aux hn ha₁_low) 1)
    (memLp_coord_reinhardtDomain hn ha₁_low)
    (isOpen_reinhardtDomain n a₂)
    (isReinhardt_preimage_reinhardtDomain n a₂)
    (memLp_const_reinhardtDomain hn (one_div_lt_of_two_div_lt_aux hn ha₂_low) 1)
    (memLp_coord_reinhardtDomain hn ha₂_low)
    hF
    (map_zero_of_isBiholomorphicOn_reinhardtDomain hn ha₁_low ha₁_high ha₂_low ha₂_high hF)

/-- **Automorphism linearity on $D(a)$ (Fréchet derivative form)**: for `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`, every holomorphic automorphism `φ` of
`reinhardtDomain n a` satisfies `φ z = fderiv ℂ φ 0 z` for all `z ∈ reinhardtDomain n a`. -/
theorem eq_fderiv_zero_of_automorphism_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : Complex.IsBiholomorphicOn φ (reinhardtDomain n a) (reinhardtDomain n a)) :
    ∀ z ∈ reinhardtDomain n a, φ z = fderiv ℂ φ 0 z :=
  eq_fderiv_zero_of_isBiholomorphicOn_reinhardtDomain hn ha_low ha_high ha_low ha_high hφ

/-- **Automorphism linearity on $D(a)$ (continuous linear equivalence form)**: for `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`, every holomorphic automorphism `φ` of
`reinhardtDomain n a` agrees on `reinhardtDomain n a` with a continuous `ℂ`-linear automorphism
`L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)` preserving `reinhardtDomain n a`. -/
theorem exists_continuousLinearEquiv_of_automorphism_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : Complex.IsBiholomorphicOn φ (reinhardtDomain n a) (reinhardtDomain n a)) :
    ∃ L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
      EqOn φ L (reinhardtDomain n a) ∧ L '' reinhardtDomain n a = reinhardtDomain n a :=
  exists_continuousLinearEquiv_of_isBiholomorphicOn_reinhardtDomain hn ha_low ha_high ha_low
    ha_high hφ

/-- **Biholomorphic equivalence iff linear equivalence for $D(a_1)$ and $D(a_2)$**: for `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a₁, a₂ ≤ 3 / ((n : ℝ) - 1)`, there exists a biholomorphism from
`reinhardtDomain n a₁` onto `reinhardtDomain n a₂` if and only if there exists a continuous
`ℂ`-linear isomorphism `L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)` satisfying
`L '' reinhardtDomain n a₁ = reinhardtDomain n a₂`. -/
theorem exists_isBiholomorphicOn_reinhardtDomain_iff_exists_continuousLinearEquiv
    {n : ℕ} (hn : 2 ≤ n) {a₁ a₂ : ℝ}
    (ha₁_low : 2 / ((n : ℝ) - 1) < a₁) (ha₁_high : a₁ ≤ 3 / ((n : ℝ) - 1))
    (ha₂_low : 2 / ((n : ℝ) - 1) < a₂) (ha₂_high : a₂ ≤ 3 / ((n : ℝ) - 1)) :
    (∃ F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
      Complex.IsBiholomorphicOn F (reinhardtDomain n a₁) (reinhardtDomain n a₂)) ↔
      ∃ L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
        L '' reinhardtDomain n a₁ = reinhardtDomain n a₂ := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨L, -, hL_img⟩ := exists_continuousLinearEquiv_of_isBiholomorphicOn_reinhardtDomain hn
      ha₁_low ha₁_high ha₂_low ha₂_high hF
    exact ⟨L, hL_img⟩
  · rintro ⟨L, hL_img⟩
    exact ⟨L, hL_img ▸ L.isBiholomorphicOn (reinhardtDomain n a₁)⟩

/-- Formulation of `exists_isBiholomorphicOn_reinhardtDomain_iff_exists_continuousLinearEquiv`
using `Complex.IsBiholomorphicEquiv`. -/
theorem isBiholomorphicEquiv_reinhardtDomain_iff_exists_continuousLinearEquiv
    {n : ℕ} (hn : 2 ≤ n) {a₁ a₂ : ℝ}
    (ha₁_low : 2 / ((n : ℝ) - 1) < a₁) (ha₁_high : a₁ ≤ 3 / ((n : ℝ) - 1))
    (ha₂_low : 2 / ((n : ℝ) - 1) < a₂) (ha₂_high : a₂ ≤ 3 / ((n : ℝ) - 1)) :
    Complex.IsBiholomorphicEquiv (reinhardtDomain n a₁) (reinhardtDomain n a₂) ↔
      ∃ L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
        L '' reinhardtDomain n a₁ = reinhardtDomain n a₂ :=
  Complex.isBiholomorphicEquiv_iff.trans
    (exists_isBiholomorphicOn_reinhardtDomain_iff_exists_continuousLinearEquiv hn ha₁_low ha₁_high
      ha₂_low ha₂_high)

/-! ### Smooth-Boundary Counterparts on $\Omega(a)$ -/

private lemma memLp_monomialFn_smoothReinhardtDomain_iff_le_one {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) (p : Fin n → ℕ) :
    MemLp (monomialFn p) 2 ((complexVolume n).restrict (smoothReinhardtDomain n a)) ↔
      multiIndexNorm p ≤ 1 := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have ha0 : 0 < a := (by positivity : 0 < 2 / ((n : ℝ) - 1)).trans ha_low
  exact (memLp_monomialFn_smoothReinhardtDomain_iff hn ha0 p).trans
    ((memLp_monomialFn_reinhardtDomain_iff hn ha0 p).symm.trans
      (memLp_monomialFn_reinhardtDomain_iff_le_one hn ha_low ha_high p))

private lemma smoothReinhardtDomain_bergman_data {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1)) :
    (∀ z ∈ smoothReinhardtDomain n a, z ≠ 0 →
      bergmanInvariantB (complexVolume n) (smoothReinhardtDomain n a) z <
        bergmanInvariantB (complexVolume n) (smoothReinhardtDomain n a) 0) ∧
      MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2
        ((complexVolume n).restrict (smoothReinhardtDomain n a)) ∧
      (∀ i : Fin n, MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) 2
        ((complexVolume n).restrict (smoothReinhardtDomain n a))) := by
  let Ω := smoothReinhardtDomain n a
  have hS1 := memLp_monomialFn_smoothReinhardtDomain_iff_le_one hn ha_low ha_high
  have h1 : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2
      ((complexVolume n).restrict Ω) := by
    have hm0 : MemLp (monomialFn 0) 2 ((complexVolume n).restrict Ω) := (hS1 0).mpr (by simp)
    exact hm0.ae_eq (Eventually.of_forall fun z ↦ monomialFn_zero z)
  have hcoord : ∀ i : Fin n,
      MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) 2 ((complexVolume n).restrict Ω) := by
    intro i
    have hmi : MemLp (monomialFn (Pi.single i 1)) 2 ((complexVolume n).restrict Ω) :=
      (hS1 (Pi.single i 1)).mpr (by simp)
    exact hmi.ae_eq (Eventually.of_forall fun z ↦ by rw [monomialFn_single, pow_one])
  let c₀ : ℝ := ((complexVolume n).real Ω)⁻¹
  let c : Fin n → ℝ := fun k ↦ (∫ x in Ω, ‖x k‖ ^ 2 ∂(complexVolume n))⁻¹
  have hc₀_pos : 0 < c₀ :=
    inv_pos.mpr (measureReal_smoothReinhardtDomain_pos hn
      (one_div_lt_of_two_div_lt_aux hn ha_low))
  have hc_pos : ∀ k : Fin n, 0 < c k := fun k ↦ by
    dsimp [c]
    rw [inv_pos]
    have hm : MemLp (monomialFn (Pi.single k 1)) 2 ((complexVolume n).restrict Ω) :=
      (hS1 (Pi.single k 1)).mpr (by simp)
    have hpos := integral_norm_monomialFn_sq_pos (isOpen_smoothReinhardtDomain n a)
      ⟨0, zero_mem_smoothReinhardtDomain n a⟩ hm
    have heq : (fun x : EuclideanSpace ℂ (Fin n) ↦ ‖monomialFn (Pi.single k 1) x‖ ^ 2) =
        fun x ↦ ‖x k‖ ^ 2 := by
      ext x
      rw [monomialFn_single, pow_one]
    rwa [heq] at hpos
  have hK_eq : ∀ ⦃z w : EuclideanSpace ℂ (Fin n)⦄, z ∈ Ω → w ∈ Ω →
      Complex.bergmanKernel (complexVolume n) Ω z w =
        (c₀ : ℂ) + ∑ k : Fin n, (c k : ℂ) * z k * conj (w k) := by
    intro z w hz hw
    simp_rw [c₀, c, Complex.ofReal_inv]
    exact bergmanKernel_of_memLp_iff_le_one (isOpen_smoothReinhardtDomain n a)
      (isConnected_smoothReinhardtDomain n a) (zero_mem_smoothReinhardtDomain n a)
      (isReinhardt_preimage_smoothReinhardtDomain n a) hS1 hz hw
  exact ⟨fun _ hz hz0 ↦ affine_bergmanInvariantB_lt_zero (isOpen_smoothReinhardtDomain n a)
    (zero_mem_smoothReinhardtDomain n a) hc₀_pos hc_pos hK_eq hz hz0, h1, hcoord⟩

/-- Every biholomorphism `F : smoothReinhardtDomain n a₁ → smoothReinhardtDomain n a₂` (`2 ≤ n`,
`2 / ((n : ℝ) - 1) < a₁, a₂ ≤ 3 / ((n : ℝ) - 1)`) fixes the origin: `F 0 = 0`. -/
theorem map_zero_of_isBiholomorphicOn_smoothReinhardtDomain {n : ℕ} (hn : 2 ≤ n)
    {a₁ a₂ : ℝ} (ha₁_low : 2 / ((n : ℝ) - 1) < a₁) (ha₁_high : a₁ ≤ 3 / ((n : ℝ) - 1))
    (ha₂_low : 2 / ((n : ℝ) - 1) < a₂) (ha₂_high : a₂ ≤ 3 / ((n : ℝ) - 1))
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F (smoothReinhardtDomain n a₁)
      (smoothReinhardtDomain n a₂)) :
    F 0 = 0 :=
  map_zero_of_isBiholomorphicOn_strictMax
    (isOpen_smoothReinhardtDomain n a₁) (isOpen_smoothReinhardtDomain n a₂)
    (zero_mem_smoothReinhardtDomain n a₁) (zero_mem_smoothReinhardtDomain n a₂)
    (smoothReinhardtDomain_bergman_data hn ha₁_low ha₁_high).1
    (smoothReinhardtDomain_bergman_data hn ha₂_low ha₂_high).1
    hF

/-- Every biholomorphism between the smooth-boundary Reinhardt domains
`smoothReinhardtDomain n a₁` and `smoothReinhardtDomain n a₂` (`2 ≤ n`,
`2 / ((n : ℝ) - 1) < a₁, a₂ ≤ 3 / ((n : ℝ) - 1)`) is the restriction of a continuous `ℂ`-linear
isomorphism. -/
theorem exists_continuousLinearEquiv_of_isBiholomorphicOn_smoothReinhardtDomain {n : ℕ}
    (hn : 2 ≤ n) {a₁ a₂ : ℝ}
    (ha₁_low : 2 / ((n : ℝ) - 1) < a₁) (ha₁_high : a₁ ≤ 3 / ((n : ℝ) - 1))
    (ha₂_low : 2 / ((n : ℝ) - 1) < a₂) (ha₂_high : a₂ ≤ 3 / ((n : ℝ) - 1))
    {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hF : Complex.IsBiholomorphicOn F (smoothReinhardtDomain n a₁)
      (smoothReinhardtDomain n a₂)) :
    ∃ L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
      EqOn F L (smoothReinhardtDomain n a₁) ∧
        L '' smoothReinhardtDomain n a₁ = smoothReinhardtDomain n a₂ := by
  obtain ⟨-, h1₁, hc₁⟩ := smoothReinhardtDomain_bergman_data hn ha₁_low ha₁_high
  obtain ⟨-, h1₂, hc₂⟩ := smoothReinhardtDomain_bergman_data hn ha₂_low ha₂_high
  exact exists_continuousLinearEquiv_of_isBiholomorphicOn_reinhardt_origin
    (isOpen_smoothReinhardtDomain n a₁) (isConnected_smoothReinhardtDomain n a₁)
    (zero_mem_smoothReinhardtDomain n a₁) (isReinhardt_preimage_smoothReinhardtDomain n a₁)
    h1₁ hc₁ (isOpen_smoothReinhardtDomain n a₂)
    (isReinhardt_preimage_smoothReinhardtDomain n a₂) h1₂ hc₂ hF
    (map_zero_of_isBiholomorphicOn_smoothReinhardtDomain hn ha₁_low ha₁_high ha₂_low ha₂_high hF)

/-- Every holomorphic automorphism of the smooth-boundary Reinhardt domain
`smoothReinhardtDomain n a` (`2 ≤ n`, `2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`) agrees on
`smoothReinhardtDomain n a` with a continuous `ℂ`-linear automorphism. -/
theorem exists_continuousLinearEquiv_of_automorphism_smoothReinhardtDomain {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : Complex.IsBiholomorphicOn φ (smoothReinhardtDomain n a) (smoothReinhardtDomain n a)) :
    ∃ L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
      EqOn φ L (smoothReinhardtDomain n a) ∧
        L '' smoothReinhardtDomain n a = smoothReinhardtDomain n a :=
  exists_continuousLinearEquiv_of_isBiholomorphicOn_smoothReinhardtDomain hn ha_low ha_high
    ha_low ha_high hφ

/-! ### Part 4: Polytorus Automorphisms and Intended-Domain Non-Vacuity Benchmarks -/

/-- Every polytorus rotation `polytorusRot θ` maps `reinhardtDomain n a` onto itself. -/
@[simp]
theorem image_polytorusRot_reinhardtDomain (n : ℕ) (a : ℝ) (θ : Fin n → ℝ) :
    polytorusRot θ '' reinhardtDomain n a = reinhardtDomain n a := by
  have hmem : ∀ (ϑ : Fin n → ℝ) ⦃z : EuclideanSpace ℂ (Fin n)⦄,
      z ∈ reinhardtDomain n a → polytorusRot ϑ z ∈ reinhardtDomain n a := fun ϑ z hz ↦
    Complex.isReinhardt_iff.mp (isReinhardt_preimage_reinhardtDomain n a) hz fun i ↦ by simp
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hmem θ hz
  · intro hw
    refine ⟨polytorusRot (-θ) w, hmem (-θ) hw, ?_⟩
    rw [polytorusRot_neg]
    exact (polytorusRot θ).apply_symm_apply w

/-- For every `n : ℕ`, `a : ℝ`, and angle vector `θ : Fin n → ℝ`, `polytorusRot θ` restricts to a
biholomorphic automorphism of `reinhardtDomain n a`. -/
theorem isBiholomorphicOn_polytorusRot_reinhardtDomain (n : ℕ) (a : ℝ) (θ : Fin n → ℝ) :
    Complex.IsBiholomorphicOn (polytorusRot θ) (reinhardtDomain n a) (reinhardtDomain n a) := by
  have h := (polytorusRot θ).isBiholomorphicOn (reinhardtDomain n a)
  rwa [image_polytorusRot_reinhardtDomain] at h

/-- Non-vacuity witness for the holomorphic automorphism group of `reinhardtDomain n a` (`2 ≤ n`):
there exists a non-identity biholomorphic automorphism of `reinhardtDomain n a` (for instance,
sign flip of the first coordinate while fixing the second coordinate on `diagVec n 1`). -/
theorem exists_nonidentity_automorphism_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    ∃ φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
      Complex.IsBiholomorphicOn φ (reinhardtDomain n a) (reinhardtDomain n a) ∧
        ∃ z ∈ reinhardtDomain n a, φ z ≠ z := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let θ : Fin n → ℝ := Pi.single i₀ Real.pi
  refine ⟨polytorusRot θ, isBiholomorphicOn_polytorusRot_reinhardtDomain n a θ,
    diagVec n 1, diagVec_mem_reinhardtDomain n a 1, fun heq ↦ ?_⟩
  have h0 : polytorusRot θ (diagVec n 1) i₀ = diagVec n 1 i₀ := congrArg (fun v ↦ v i₀) heq
  simp only [polytorusRot_apply, θ, Pi.single_eq_same, Complex.exp_pi_mul_I, diagVec_apply,
    mul_one] at h0
  exact (by norm_num : (-1 : ℂ) ≠ 1) h0

/-- Non-tautology witness on `reinhardtDomain n a`: in the regime `2 ≤ n` and
`2 / ((n : ℝ) - 1) < a ≤ 3 / ((n : ℝ) - 1)`, no nonzero translation `z ↦ z + v` (`v ≠ 0`) can be a
biholomorphic automorphism of `reinhardtDomain n a`. -/
theorem not_isBiholomorphicOn_add_const_reinhardtDomain {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha_low : 2 / ((n : ℝ) - 1) < a) (ha_high : a ≤ 3 / ((n : ℝ) - 1))
    {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0) :
    ¬ Complex.IsBiholomorphicOn (fun z ↦ z + v) (reinhardtDomain n a) (reinhardtDomain n a) := by
  intro hF
  have h0 := map_zero_of_automorphism_reinhardtDomain hn ha_low ha_high hF
  rw [zero_add] at h0
  exact hv h0

/-- **Intended-domain joint benchmark at $n = 2$, $a = 3$**: the domain
$D(3) \subset \mathbb{C}^2$ (lying at the upper endpoint of the regime
$\frac{2}{2 - 1} = 2 < a \le 3 = \frac{3}{2 - 1}$) simultaneously satisfies:
1. $D(3)$ is open, connected, unbounded, and not pseudoconvex;
2. its Bergman space $A^2(D(3))$ has exact complex dimension $3$;
3. $\mathrm{Aut}(D(3))$ contains a non-identity holomorphic automorphism; and
4. every holomorphic automorphism of $D(3)$ is the restriction of a continuous $\mathbb{C}$-linear
   automorphism of $\mathbb{C}^2$. -/
theorem reinhardtDomain_two_three_benchmark :
    IsOpen (reinhardtDomain 2 3) ∧
      IsConnected (reinhardtDomain 2 3) ∧
      ¬ IsBounded (reinhardtDomain 2 3) ∧
      ¬ Complex.IsPseudoconvex (reinhardtDomain 2 3) ∧
      Module.finrank ℂ (Complex.bergmanSpace (complexVolume 2) (reinhardtDomain 2 3)) = 3 ∧
      (∃ φ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
        Complex.IsBiholomorphicOn φ (reinhardtDomain 2 3) (reinhardtDomain 2 3) ∧
          ∃ z ∈ reinhardtDomain 2 3, φ z ≠ z) ∧
      (∀ φ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
        Complex.IsBiholomorphicOn φ (reinhardtDomain 2 3) (reinhardtDomain 2 3) →
          ∃ L : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2),
            EqOn φ L (reinhardtDomain 2 3) ∧ L '' reinhardtDomain 2 3 = reinhardtDomain 2 3) := by
  have hn2 : 2 ≤ (2 : ℕ) := le_rfl
  have ha_low : 2 / (((2 : ℕ) : ℝ) - 1) < (3 : ℝ) := by norm_num
  have ha_high : (3 : ℝ) ≤ 3 / (((2 : ℕ) : ℝ) - 1) := by norm_num
  exact ⟨isOpen_reinhardtDomain 2 3,
    isConnected_reinhardtDomain 2 3,
    not_isBounded_reinhardtDomain (by decide) 3,
    not_isPseudoconvex_reinhardtDomain hn2 (by norm_num),
    finrank_bergmanSpace_reinhardtDomain_eq_succ hn2 ha_low ha_high,
    exists_nonidentity_automorphism_reinhardtDomain hn2 3,
    fun _ hφ ↦ exists_continuousLinearEquiv_of_automorphism_reinhardtDomain hn2 ha_low ha_high hφ⟩

end Papers.arxiv_2602_13732
