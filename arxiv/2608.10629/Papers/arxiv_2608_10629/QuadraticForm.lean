module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitesh Kumar, Kamal Lochan Patra, "Spectral
   gap of the normalized distance Laplacian", arXiv:2608.10629,
   https://arxiv.org/abs/2608.10629. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.NormalizedLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Quadratic Form Analysis and Distance Matrix Inequality

This module formalizes the quadratic form kernel characterization, positivity of the spectral gap
of the normalized distance Laplacian, positive/negative vector decompositions and supports, the
fundamental transmission-versus-distance quadratic inequality for zero-sum vectors, and its
equality characterization yielding balanced complete bipartite graphs, all under standard Lean
axioms.

## Main declarations

- **Quadratic form kernel & spectral gap positivity**:
  `dotProduct_distLapMatrix_mulVec_eq_zero_iff_const`, `normDistLapMatrix_mulVec_eq_zero_iff`,
  `normDistLapEigenvalue_one_pos`.
- **Vector decomposition & supports**: `posPart`, `negPart`, `absVec` (with `_def` and `@[simp]`
  `_apply` API), `posSupport`, `negSupport`, `mem_posSupport`, `mem_negSupport`,
  `disjoint_posSupport_negSupport`.
- **Quadratic form inequality**: `quad_decomposition`,
  `two_mul_dotProduct_distanceMatrix_sub_self_ge`, `claim_T_D_inequality`.
- **Equality characterization**: `eq_of_two_mul_dotProduct_distanceMatrix_sub_self_eq`,
  `completeBipartite_of_claim_T_D_equality`.
-/

public section

namespace Papers.arxiv_2608_10629

open SimpleGraph Matrix

/-! ### 1. Quadratic Form Kernel and Positivity of the Spectral Gap -/

section QuadraticKernel

variable {V : Type*} [Fintype V]

/-- The distance Laplacian quadratic form vanishes on a connected graph if and only if the
vector is constant. -/
theorem dotProduct_distLapMatrix_mulVec_eq_zero_iff_const [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (y : V → ℝ) :
    dotProduct y (G.distLapMatrix ℝ *ᵥ y) = 0 ↔ ∃ c : ℝ, ∀ u : V, y u = c := by
  constructor
  · intro hzero
    rw [G.dotProduct_distLapMatrix_mulVec_eq_half_sum, mul_eq_zero] at hzero
    have hsum0 := hzero.resolve_left (by norm_num)
    have hterm0 : ∀ u v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 = 0 := fun u v ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by positivity).mp hsum0 u (Finset.mem_univ u))
        v (Finset.mem_univ v)
    let v₀ : V := hG.nonempty.some
    refine ⟨y v₀, fun u ↦ ?_⟩
    by_cases huv : u = v₀
    · rw [huv]
    · have hd : (G.dist u v₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hG.pos_dist_of_ne huv)).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm0 u v₀)).resolve_left hd))
  · rintro ⟨c, hc⟩
    rw [G.dotProduct_distLapMatrix_mulVec_eq_half_sum]
    have hsum : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hc u, hc v]
    rw [hsum, mul_zero]

/-- On a connected graph with at least two vertices, the kernel of the normalized distance
Laplacian is spanned by the square-root transmission vector. -/
theorem normDistLapMatrix_mulVec_eq_zero_iff [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (x : V → ℝ) :
    G.normDistLapMatrix *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • fun u ↦ Real.sqrt (G.transmission u) := by
  constructor
  · intro hx
    let y : V → ℝ := G.invSqrtTransmissionMatrix *ᵥ x
    have ht_pos : ∀ u : V, 0 < Real.sqrt (G.transmission u) := fun u ↦
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hG.transmission_pos u))
    have hxy : G.sqrtTransmissionMatrix *ᵥ y = x := by
      ext u
      simp only [y]
      rw [G.sqrtTransmissionMatrix_mulVec_apply, G.invSqrtTransmissionMatrix_mulVec_apply,
        mul_inv_cancel_left₀ (ht_pos u).ne']
    have hquad : dotProduct y (G.distLapMatrix ℝ *ᵥ y) = 0 := by
      rw [← G.dotProduct_normDistLapMatrix_mulVec_sqrtTransmission y, hxy, hx, dotProduct_zero]
    obtain ⟨c, hc⟩ := (dotProduct_distLapMatrix_mulVec_eq_zero_iff_const hG y).mp hquad
    refine ⟨c, funext fun u ↦ ?_⟩
    have hu := congrFun hxy u
    rw [G.sqrtTransmissionMatrix_mulVec_apply, hc u] at hu
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, G.normDistLapMatrix_mulVec_sqrtTransmission_eq_zero, smul_zero]

/-- The second smallest eigenvalue of the normalized distance Laplacian of a connected graph on
at least two vertices is strictly positive. -/
theorem normDistLapEigenvalue_one_pos {G : SimpleGraph V} (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    0 < G.normDistLapEigenvalue ⟨1, hn⟩ := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  refine lt_of_le_of_ne (G.normDistLapEigenvalue_nonneg _) ?_
  intro h0
  obtain ⟨y, hy_ne, heig, _, hsum⟩ :=
    hG.exists_harmonicEigenvector_normDistLapEigenvalue ⟨1, hn⟩ Nat.zero_lt_one
  rw [← h0, zero_smul] at heig
  have hquad : dotProduct y (G.distLapMatrix ℝ *ᵥ y) = 0 := by
    rw [← G.dotProduct_normDistLapMatrix_mulVec_sqrtTransmission y, heig, dotProduct_zero]
  obtain ⟨c, hc⟩ := (dotProduct_distLapMatrix_mulVec_eq_zero_iff_const hG y).mp hquad
  have hsum_c : c * ∑ v : V, (G.transmission v : ℝ) = 0 := by
    rw [Finset.mul_sum]
    simpa only [hc] using hsum
  have htr_pos : 0 < ∑ v : V, (G.transmission v : ℝ) := by
    let v₀ : V := hG.nonempty.some
    exact lt_of_lt_of_le (Nat.cast_pos.mpr (hG.transmission_pos v₀)) <|
      Finset.single_le_sum (f := fun v ↦ (G.transmission v : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ v₀)
  have hc0 : c = 0 := (mul_eq_zero.mp hsum_c).resolve_right htr_pos.ne'
  exact hy_ne (funext fun u ↦ by rw [hc u, hc0, Pi.zero_apply])

end QuadraticKernel

/-! ### 2. Vector Decomposition and Supports -/

section VectorDecomposition

variable {V : Type*}

/-- Positive part of a real-valued vector on `V`. -/
def posPart (y : V → ℝ) : V → ℝ := fun u ↦ max (y u) 0

/-- Unapplied defining equation for `posPart`. -/
theorem posPart_def (y : V → ℝ) : posPart y = fun u ↦ max (y u) 0 := by rfl

/-- Pointwise evaluation of `posPart`. -/
@[simp] theorem posPart_apply (y : V → ℝ) (u : V) : posPart y u = max (y u) 0 := by rfl

/-- Negative part of a real-valued vector on `V`. -/
def negPart (y : V → ℝ) : V → ℝ := fun u ↦ max (-y u) 0

/-- Unapplied defining equation for `negPart`. -/
theorem negPart_def (y : V → ℝ) : negPart y = fun u ↦ max (-y u) 0 := by rfl

/-- Pointwise evaluation of `negPart`. -/
@[simp] theorem negPart_apply (y : V → ℝ) (u : V) : negPart y u = max (-y u) 0 := by rfl

/-- Coordinatewise absolute value of a real-valued vector on `V`. -/
def absVec (y : V → ℝ) : V → ℝ := fun u ↦ |y u|

/-- Unapplied defining equation for `absVec`. -/
theorem absVec_def (y : V → ℝ) : absVec y = fun u ↦ |y u| := by rfl

/-- Pointwise evaluation of `absVec`. -/
@[simp] theorem absVec_apply (y : V → ℝ) (u : V) : absVec y u = |y u| := by rfl

/-- Positive support of a vector on a finite vertex set. -/
noncomputable def posSupport [Fintype V] (y : V → ℝ) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ 0 < y u

/-- Negative support of a vector on a finite vertex set. -/
noncomputable def negSupport [Fintype V] (y : V → ℝ) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ y u < 0

/-- Membership characterization for `posSupport`. -/
@[simp] theorem mem_posSupport [Fintype V] (y : V → ℝ) (u : V) :
    u ∈ posSupport y ↔ 0 < y u := by
  classical simp [posSupport]

/-- Membership characterization for `negSupport`. -/
@[simp] theorem mem_negSupport [Fintype V] (y : V → ℝ) (u : V) :
    u ∈ negSupport y ↔ y u < 0 := by
  classical simp [negSupport]

/-- The positive and negative supports of any vector are disjoint. -/
theorem disjoint_posSupport_negSupport [Fintype V] (y : V → ℝ) :
    Disjoint (posSupport y) (negSupport y) := by
  rw [Finset.disjoint_left]
  intro u hu hv
  rw [mem_posSupport] at hu
  rw [mem_negSupport] at hv
  linarith

private lemma posPart_nonneg (y : V → ℝ) (u : V) : 0 ≤ posPart y u := le_max_right _ _

private lemma negPart_nonneg (y : V → ℝ) (u : V) : 0 ≤ negPart y u := le_max_right _ _

private lemma posPart_sub_negPart (y : V → ℝ) : posPart y - negPart y = y := by
  funext u
  simp only [Pi.sub_apply, posPart_apply, negPart_apply]
  rcases le_total (y u) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

private lemma posPart_add_negPart (y : V → ℝ) : posPart y + negPart y = absVec y := by
  funext u
  simp only [Pi.add_apply, posPart_apply, negPart_apply, absVec_apply]
  rcases le_total (y u) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring

private lemma posPart_mul_negPart (y : V → ℝ) (u : V) : posPart y u * negPart y u = 0 := by
  simp only [posPart_apply, negPart_apply]
  rcases le_total (y u) 0 with h | h
  · rw [max_eq_right h, zero_mul]
  · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]

private lemma dotProduct_posPart_add_negPart [Fintype V] (y : V → ℝ) :
    dotProduct (posPart y) (posPart y) + dotProduct (negPart y) (negPart y) = dotProduct y y := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsub : posPart y u - negPart y u = y u := congrFun (posPart_sub_negPart y) u
  have hmul : posPart y u * negPart y u = 0 := posPart_mul_negPart y u
  rw [← hsub]
  linear_combination 2 * hmul

end VectorDecomposition

/-! ### 3. Quadratic Form Decomposition and Distance Matrix Inequality -/

section QuadraticInequality

variable {V : Type*} [Fintype V]

private lemma dotProduct_distanceMatrix_comm (G : SimpleGraph V) (f g : V → ℝ) :
    dotProduct g (G.distanceMatrix ℝ *ᵥ f) = dotProduct f (G.distanceMatrix ℝ *ᵥ g) := by
  calc dotProduct g (G.distanceMatrix ℝ *ᵥ f)
      = dotProduct (g ᵥ* G.distanceMatrix ℝ) f := Matrix.dotProduct_mulVec g _ f
    _ = dotProduct (G.distanceMatrix ℝ *ᵥ g) f := by
        rw [← Matrix.mulVec_transpose, (G.isSymm_distanceMatrix ℝ).eq]
    _ = dotProduct f (G.distanceMatrix ℝ *ᵥ g) := dotProduct_comm _ _

/-- Algebraic decomposition of the transmission-minus-three-times-distance quadratic form in terms
of the distance Laplacian on `absVec y` and the positive/negative parts of `y`. -/
theorem quad_decomposition [DecidableEq V] (G : SimpleGraph V) (y : V → ℝ) :
    dotProduct y (G.transmissionMatrix ℝ *ᵥ y) - 3 * dotProduct y (G.distanceMatrix ℝ *ᵥ y) =
      dotProduct (absVec y) (G.distLapMatrix ℝ *ᵥ absVec y) +
        2 * (2 * dotProduct (posPart y) (G.distanceMatrix ℝ *ᵥ negPart y) -
          dotProduct (posPart y) (G.distanceMatrix ℝ *ᵥ posPart y)) +
        2 * (2 * dotProduct (posPart y) (G.distanceMatrix ℝ *ᵥ negPart y) -
          dotProduct (negPart y) (G.distanceMatrix ℝ *ᵥ negPart y)) := by
  set p := posPart y
  set q := negPart y
  have hy : y = p - q := (posPart_sub_negPart y).symm
  have habs : absVec y = p + q := (posPart_add_negPart y).symm
  have hcomm : dotProduct q (G.distanceMatrix ℝ *ᵥ p) = dotProduct p (G.distanceMatrix ℝ *ᵥ q) :=
    dotProduct_distanceMatrix_comm G p q
  have hyD : dotProduct y (G.distanceMatrix ℝ *ᵥ y) =
      dotProduct p (G.distanceMatrix ℝ *ᵥ p) + dotProduct q (G.distanceMatrix ℝ *ᵥ q) -
        2 * dotProduct p (G.distanceMatrix ℝ *ᵥ q) := by
    rw [hy, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcomm]
    ring
  have habsD : dotProduct (absVec y) (G.distanceMatrix ℝ *ᵥ absVec y) =
      dotProduct p (G.distanceMatrix ℝ *ᵥ p) + dotProduct q (G.distanceMatrix ℝ *ᵥ q) +
        2 * dotProduct p (G.distanceMatrix ℝ *ᵥ q) := by
    rw [habs, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcomm]
    ring
  have hyT : dotProduct y (G.transmissionMatrix ℝ *ᵥ y) =
      dotProduct (absVec y) (G.transmissionMatrix ℝ *ᵥ absVec y) := by
    simp only [dotProduct, transmissionMatrix_def, Matrix.mulVec_diagonal, absVec_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsq : |y u| * |y u| = y u * y u := by rw [← sq, sq_abs, sq]
    linear_combination (G.transmission u : ℝ) * (-hsq)
  have habsL : dotProduct (absVec y) (G.distLapMatrix ℝ *ᵥ absVec y) =
      dotProduct (absVec y) (G.transmissionMatrix ℝ *ᵥ absVec y) -
        dotProduct (absVec y) (G.distanceMatrix ℝ *ᵥ absVec y) := by
    rw [distLapMatrix_def, Matrix.sub_mulVec, dotProduct_sub]
  linarith

private lemma dotProduct_distanceMatrix_eq_sum (G : SimpleGraph V) (f g : V → ℝ) :
    dotProduct f (G.distanceMatrix ℝ *ᵥ g) =
      ∑ u : V, ∑ v : V, f u * ((G.dist u v : ℝ) * g v) := by
  simp only [dotProduct, Matrix.mulVec, distanceMatrix_apply, Finset.mul_sum]

private lemma scaled_distance_excess_eq [DecidableEq V] (G : SimpleGraph V)
    {f g : V → ℝ} {s : ℝ} (hfs : ∑ u : V, f u = s) (hgs : ∑ v : V, g v = s) :
    s * (2 * dotProduct f (G.distanceMatrix ℝ *ᵥ g) - dotProduct f (G.distanceMatrix ℝ *ᵥ f) -
        2 * dotProduct f f) =
      2 * ∑ u : V, ∑ v : V, f u ^ 2 * g v * ((G.dist u v : ℝ) - 1) +
        ∑ u : V, ∑ w ∈ Finset.univ.erase u, ∑ v : V,
          f u * f w * g v * ((G.dist u v : ℝ) + (G.dist v w : ℝ) - (G.dist u w : ℝ)) := by
  have h1 : s * dotProduct f (G.distanceMatrix ℝ *ᵥ g) =
      ∑ u : V, ∑ w : V, ∑ v : V, f u * f w * g v * (G.dist u v : ℝ) := by
    rw [← hfs, dotProduct_distanceMatrix_eq_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦
      Finset.sum_congr rfl fun v _ ↦ by ring
  have h2 : s * dotProduct f (G.distanceMatrix ℝ *ᵥ g) =
      ∑ u : V, ∑ w : V, ∑ v : V, f u * f w * g v * (G.dist v w : ℝ) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦
      Finset.sum_congr rfl fun v _ ↦ by rw [G.dist_comm]; ring
  have h3 : s * dotProduct f (G.distanceMatrix ℝ *ᵥ f) =
      ∑ u : V, ∑ w : V, ∑ v : V, f u * f w * g v * (G.dist u w : ℝ) := by
    rw [← hgs, dotProduct_distanceMatrix_eq_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have htriple : s * (2 * dotProduct f (G.distanceMatrix ℝ *ᵥ g) -
        dotProduct f (G.distanceMatrix ℝ *ᵥ f)) =
      ∑ u : V, ∑ w : V, ∑ v : V,
        f u * f w * g v * ((G.dist u v : ℝ) + (G.dist v w : ℝ) - (G.dist u w : ℝ)) := by
    have hsplit : s * (2 * dotProduct f (G.distanceMatrix ℝ *ᵥ g) -
          dotProduct f (G.distanceMatrix ℝ *ᵥ f)) =
        s * dotProduct f (G.distanceMatrix ℝ *ᵥ g) +
          s * dotProduct f (G.distanceMatrix ℝ *ᵥ g) -
          s * dotProduct f (G.distanceMatrix ℝ *ᵥ f) := by ring
    rw [hsplit]
    conv_lhs =>
      arg 1; arg 1; rw [h1]
    conv_lhs =>
      arg 1; arg 2; rw [h2]
    rw [h3]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦
      Finset.sum_congr rfl fun v _ ↦ by ring
  have hdiag : ∑ u : V, ∑ w : V, ∑ v : V,
        f u * f w * g v * ((G.dist u v : ℝ) + (G.dist v w : ℝ) - (G.dist u w : ℝ)) =
      2 * ∑ u : V, ∑ v : V, f u ^ 2 * g v * (G.dist u v : ℝ) +
        ∑ u : V, ∑ w ∈ Finset.univ.erase u, ∑ v : V,
          f u * f w * g v * ((G.dist u v : ℝ) + (G.dist v w : ℝ) - (G.dist u w : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [G.dist_self, G.dist_comm (u := v) (v := u), Nat.cast_zero]
    ring
  have hnorm : s * (2 * dotProduct f f) = 2 * ∑ u : V, ∑ v : V, f u ^ 2 * g v := by
    rw [← hgs, dotProduct]
    calc (∑ v : V, g v) * (2 * ∑ u : V, f u * f u)
        = 2 * ∑ u : V, (f u * f u) * ∑ v : V, g v := by
          rw [← mul_assoc, mul_comm (∑ v, g v) 2, mul_assoc, mul_comm (∑ v, g v), Finset.sum_mul]
      _ = 2 * ∑ u : V, ∑ v : V, f u ^ 2 * g v := by
          congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hsub : 2 * ∑ u : V, ∑ v : V, f u ^ 2 * g v * (G.dist u v : ℝ) -
        2 * ∑ u : V, ∑ v : V, f u ^ 2 * g v =
      2 * ∑ u : V, ∑ v : V, f u ^ 2 * g v * ((G.dist u v : ℝ) - 1) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  calc s * (2 * dotProduct f (G.distanceMatrix ℝ *ᵥ g) - dotProduct f (G.distanceMatrix ℝ *ᵥ f) -
          2 * dotProduct f f)
      = s * (2 * dotProduct f (G.distanceMatrix ℝ *ᵥ g) - dotProduct f (G.distanceMatrix ℝ *ᵥ f)) -
          s * (2 * dotProduct f f) := by ring
    _ = (2 * ∑ u : V, ∑ v : V, f u ^ 2 * g v * (G.dist u v : ℝ) +
          ∑ u : V, ∑ w ∈ Finset.univ.erase u, ∑ v : V,
            f u * f w * g v * ((G.dist u v : ℝ) + (G.dist v w : ℝ) - (G.dist u w : ℝ))) -
          2 * ∑ u : V, ∑ v : V, f u ^ 2 * g v := by rw [htriple, hdiag, hnorm]
    _ = 2 * ∑ u : V, ∑ v : V, f u ^ 2 * g v * ((G.dist u v : ℝ) - 1) +
          ∑ u : V, ∑ w ∈ Finset.univ.erase u, ∑ v : V,
            f u * f w * g v * ((G.dist u v : ℝ) + (G.dist v w : ℝ) - (G.dist u w : ℝ)) := by
          linarith

omit [Fintype V] in
private lemma diag_term_nonneg {G : SimpleGraph V} (hG : G.Connected)
    {f g : V → ℝ} (hg : ∀ v, 0 ≤ g v) (hfg : ∀ u, f u * g u = 0) (u v : V) :
    0 ≤ f u ^ 2 * g v * ((G.dist u v : ℝ) - 1) := by
  by_cases huv : u = v
  · subst huv
    have h0 : f u ^ 2 * g u = 0 := by rw [sq, mul_assoc, hfg u, mul_zero]
    rw [h0, zero_mul]
  · have hd : (1 : ℝ) ≤ G.dist u v := by exact_mod_cast hG.pos_dist_of_ne huv
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hg v)) (sub_nonneg.mpr hd)

omit [Fintype V] in
private lemma offdiag_term_nonneg {G : SimpleGraph V} (hG : G.Connected)
    {f g : V → ℝ} (hf : ∀ u, 0 ≤ f u) (hg : ∀ v, 0 ≤ g v) (u w v : V) :
    0 ≤ f u * f w * g v * ((G.dist u v : ℝ) + (G.dist v w : ℝ) - (G.dist u w : ℝ)) := by
  have htri : (G.dist u w : ℝ) ≤ (G.dist u v : ℝ) + (G.dist v w : ℝ) := by
    exact_mod_cast hG.dist_triangle
  exact mul_nonneg (mul_nonneg (mul_nonneg (hf u) (hf w)) (hg v)) (sub_nonneg.mpr htri)

/-- Distance-matrix lower bound for a pair of nonnegative, disjointly supported vectors with
equal positive coordinate sum on a connected graph. -/
theorem two_mul_dotProduct_distanceMatrix_sub_self_ge {G : SimpleGraph V} (hG : G.Connected)
    {f g : V → ℝ} {s : ℝ} (hf : ∀ u, 0 ≤ f u) (hg : ∀ v, 0 ≤ g v) (hfg : ∀ u, f u * g u = 0)
    (hs : 0 < s) (hfs : ∑ u : V, f u = s) (hgs : ∑ v : V, g v = s) :
    2 * dotProduct f f ≤
      2 * dotProduct f (G.distanceMatrix ℝ *ᵥ g) - dotProduct f (G.distanceMatrix ℝ *ᵥ f) := by
  classical
  have hexcess : 0 ≤ s * (2 * dotProduct f (G.distanceMatrix ℝ *ᵥ g) -
      dotProduct f (G.distanceMatrix ℝ *ᵥ f) - 2 * dotProduct f f) := by
    rw [scaled_distance_excess_eq G hfs hgs]
    refine add_nonneg ?_ ?_
    · exact mul_nonneg (by norm_num) <|
        Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ diag_term_nonneg hG hg hfg u v
    · exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦
        Finset.sum_nonneg fun v _ ↦ offdiag_term_nonneg hG hf hg u w v
  have hdiff : 0 ≤ 2 * dotProduct f (G.distanceMatrix ℝ *ᵥ g) -
      dotProduct f (G.distanceMatrix ℝ *ᵥ f) - 2 * dotProduct f f :=
    nonneg_of_mul_nonneg_right hexcess hs
  linarith

private lemma sum_posPart_eq_negPart_and_pos {y : V → ℝ} (hy0 : y ≠ 0) (hy : ∑ u : V, y u = 0) :
    ∑ u : V, negPart y u = ∑ u : V, posPart y u ∧ 0 < ∑ u : V, posPart y u := by
  have hdiff : ∑ u : V, posPart y u - ∑ u : V, negPart y u = 0 := by
    have hsub : ∑ u : V, (posPart y u - negPart y u) = ∑ u : V, y u :=
      Finset.sum_congr rfl fun u _ ↦ congrFun (posPart_sub_negPart y) u
    rw [← Finset.sum_sub_distrib, hsub, hy]
  have heq : ∑ u : V, negPart y u = ∑ u : V, posPart y u := by linarith
  have hpos_sum : 0 < ∑ u : V, (posPart y u + negPart y u) := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy0
    have hu₀_pos : 0 < posPart y u₀ + negPart y u₀ := by
      have hadd := congrFun (posPart_add_negPart y) u₀
      simp only [Pi.add_apply, absVec_apply] at hadd
      rw [hadd]
      exact abs_pos.mpr hu₀
    exact lt_of_lt_of_le hu₀_pos <|
      Finset.single_le_sum (f := fun u ↦ posPart y u + negPart y u)
        (fun u _ ↦ add_nonneg (posPart_nonneg y u) (negPart_nonneg y u)) (Finset.mem_univ u₀)
  rw [Finset.sum_add_distrib, heq] at hpos_sum
  exact ⟨heq, by linarith⟩

/-- Fundamental quadratic inequality relating the transmission and distance matrices for any
nonzero zero-sum vector on a connected graph. -/
theorem claim_T_D_inequality [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) {y : V → ℝ}
    (hy0 : y ≠ 0) (hy : ∑ u : V, y u = 0) :
    4 * dotProduct y y ≤
      dotProduct y (G.transmissionMatrix ℝ *ᵥ y) - 3 * dotProduct y (G.distanceMatrix ℝ *ᵥ y) := by
  set p := posPart y
  set q := negPart y
  set s := ∑ u : V, p u
  obtain ⟨hqs, hs⟩ := sum_posPart_eq_negPart_and_pos hy0 hy
  have habs_nn : 0 ≤ dotProduct (absVec y) (G.distLapMatrix ℝ *ᵥ absVec y) := by
    rw [G.dotProduct_distLapMatrix_mulVec_eq_half_sum]
    positivity
  have hp_ge : 2 * dotProduct p p ≤
      2 * dotProduct p (G.distanceMatrix ℝ *ᵥ q) - dotProduct p (G.distanceMatrix ℝ *ᵥ p) :=
    two_mul_dotProduct_distanceMatrix_sub_self_ge hG (posPart_nonneg y) (negPart_nonneg y)
      (posPart_mul_negPart y) hs rfl hqs
  have hq_ge : 2 * dotProduct q q ≤
      2 * dotProduct p (G.distanceMatrix ℝ *ᵥ q) - dotProduct q (G.distanceMatrix ℝ *ᵥ q) := by
    rw [← dotProduct_distanceMatrix_comm G p q]
    exact two_mul_dotProduct_distanceMatrix_sub_self_ge hG (negPart_nonneg y) (posPart_nonneg y)
      (fun u ↦ by rw [mul_comm]; exact posPart_mul_negPart y u) hs hqs rfl
  have hdecomp := quad_decomposition G y
  have hnorm := dotProduct_posPart_add_negPart y
  linarith

end QuadraticInequality

/-! ### 4. Equality Characterization -/

section EqualityCharacterization

variable {V : Type*} [Fintype V]

/-- Equality in the distance-matrix lower bound forces unit cross-support distances and
distance two between distinct vertices in the same support. -/
theorem eq_of_two_mul_dotProduct_distanceMatrix_sub_self_eq {G : SimpleGraph V} (hG : G.Connected)
    {f g : V → ℝ} {s : ℝ} (hf : ∀ u, 0 ≤ f u) (hg : ∀ v, 0 ≤ g v) (hfg : ∀ u, f u * g u = 0)
    (hfs : ∑ u : V, f u = s) (hgs : ∑ v : V, g v = s)
    (heq : 2 * dotProduct f (G.distanceMatrix ℝ *ᵥ g) - dotProduct f (G.distanceMatrix ℝ *ᵥ f) =
      2 * dotProduct f f) :
    (∀ u v : V, 0 < f u → 0 < g v → G.dist u v = 1) ∧
    (∀ u w v : V, 0 < f u → 0 < f w → u ≠ w → 0 < g v → G.dist u w = 2) := by
  classical
  have hzero : 2 * ∑ u : V, ∑ v : V, f u ^ 2 * g v * ((G.dist u v : ℝ) - 1) +
      ∑ u : V, ∑ w ∈ Finset.univ.erase u, ∑ v : V,
        f u * f w * g v * ((G.dist u v : ℝ) + (G.dist v w : ℝ) - (G.dist u w : ℝ)) = 0 := by
    rw [← scaled_distance_excess_eq G hfs hgs, heq, sub_self, mul_zero]
  have hsum1_nn : 0 ≤ 2 * ∑ u : V, ∑ v : V, f u ^ 2 * g v * ((G.dist u v : ℝ) - 1) :=
    mul_nonneg (by norm_num) <|
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ diag_term_nonneg hG hg hfg u v
  have hsum2_nn : 0 ≤ ∑ u : V, ∑ w ∈ Finset.univ.erase u, ∑ v : V,
      f u * f w * g v * ((G.dist u v : ℝ) + (G.dist v w : ℝ) - (G.dist u w : ℝ)) :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦
      Finset.sum_nonneg fun v _ ↦ offdiag_term_nonneg hG hf hg u w v
  have hsum1 : ∑ u : V, ∑ v : V, f u ^ 2 * g v * ((G.dist u v : ℝ) - 1) = 0 := by linarith
  have hsum2 : ∑ u : V, ∑ w ∈ Finset.univ.erase u, ∑ v : V,
      f u * f w * g v * ((G.dist u v : ℝ) + (G.dist v w : ℝ) - (G.dist u w : ℝ)) = 0 := by
    linarith
  have hdist1 : ∀ u v : V, 0 < f u → 0 < g v → G.dist u v = 1 := by
    intro u v hfu hgv
    have hterm : f u ^ 2 * g v * ((G.dist u v : ℝ) - 1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ diag_term_nonneg hG hg hfg u _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ diag_term_nonneg hG hg hfg _ _).mp
            hsum1 u (Finset.mem_univ u))
        v (Finset.mem_univ v)
    have hcoeff : f u ^ 2 * g v ≠ 0 := (mul_pos (sq_pos_of_pos hfu) hgv).ne'
    have hr : (G.dist u v : ℝ) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hcoeff)
    exact_mod_cast hr
  refine ⟨hdist1, fun u w v hfu hfw huw hgv ↦ ?_⟩
  have hwu : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
  have hterm : f u * f w * g v * ((G.dist u v : ℝ) + (G.dist v w : ℝ) - (G.dist u w : ℝ)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ offdiag_term_nonneg hG hf hg u w _).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ offdiag_term_nonneg hG hf hg u _ _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ offdiag_term_nonneg hG hf hg _ _ _).mp
          hsum2 u (Finset.mem_univ u))
        w hwu)
      v (Finset.mem_univ v)
  have hcoeff : f u * f w * g v ≠ 0 := (mul_pos (mul_pos hfu hfw) hgv).ne'
  have hr : (G.dist u w : ℝ) = (G.dist u v : ℝ) + (G.dist v w : ℝ) :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hcoeff)).symm
  have huv : G.dist u v = 1 := hdist1 u v hfu hgv
  have hvw : G.dist v w = 1 := by rw [G.dist_comm]; exact hdist1 w v hfw hgv
  rw [huv, hvw] at hr
  norm_num at hr
  exact_mod_cast hr

/-- Equality in the transmission-versus-distance quadratic inequality forces the underlying
connected graph to be isomorphic to a balanced complete bipartite graph `K_{m,m}` with `m ≥ 1`. -/
theorem completeBipartite_of_claim_T_D_equality [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {y : V → ℝ} (hy0 : y ≠ 0) (hy : ∑ u : V, y u = 0)
    (heq : dotProduct y (G.transmissionMatrix ℝ *ᵥ y) - 3 * dotProduct y (G.distanceMatrix ℝ *ᵥ y) =
      4 * dotProduct y y) :
    ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin m) (Fin m)) := by
  set p := posPart y
  set q := negPart y
  set s := ∑ u : V, p u
  obtain ⟨hqs, hs⟩ := sum_posPart_eq_negPart_and_pos hy0 hy
  have habs_nn : 0 ≤ dotProduct (absVec y) (G.distLapMatrix ℝ *ᵥ absVec y) := by
    rw [G.dotProduct_distLapMatrix_mulVec_eq_half_sum]
    positivity
  have hp_ge : 2 * dotProduct p p ≤
      2 * dotProduct p (G.distanceMatrix ℝ *ᵥ q) - dotProduct p (G.distanceMatrix ℝ *ᵥ p) :=
    two_mul_dotProduct_distanceMatrix_sub_self_ge hG (posPart_nonneg y) (negPart_nonneg y)
      (posPart_mul_negPart y) hs rfl hqs
  have hq_ge : 2 * dotProduct q q ≤
      2 * dotProduct p (G.distanceMatrix ℝ *ᵥ q) - dotProduct q (G.distanceMatrix ℝ *ᵥ q) := by
    rw [← dotProduct_distanceMatrix_comm G p q]
    exact two_mul_dotProduct_distanceMatrix_sub_self_ge hG (negPart_nonneg y) (posPart_nonneg y)
      (fun u ↦ by rw [mul_comm]; exact posPart_mul_negPart y u) hs hqs rfl
  have hdecomp := quad_decomposition G y
  have hnorm := dotProduct_posPart_add_negPart y
  have habs0 : dotProduct (absVec y) (G.distLapMatrix ℝ *ᵥ absVec y) = 0 := by linarith
  have hp_eq : 2 * dotProduct p (G.distanceMatrix ℝ *ᵥ q) -
      dotProduct p (G.distanceMatrix ℝ *ᵥ p) = 2 * dotProduct p p := by linarith
  have hq_eq : 2 * dotProduct q (G.distanceMatrix ℝ *ᵥ p) -
      dotProduct q (G.distanceMatrix ℝ *ᵥ q) = 2 * dotProduct q q := by
    rw [dotProduct_distanceMatrix_comm G p q]; linarith
  obtain ⟨c, hc⟩ := (dotProduct_distLapMatrix_mulVec_eq_zero_iff_const hG (absVec y)).mp habs0
  have hc_pos : 0 < c := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy0
    have h := hc u₀
    simp only [absVec_apply] at h
    rw [← h]
    exact abs_pos.mpr hu₀
  have hy_cases : ∀ u : V, y u = c ∨ y u = -c := fun u ↦ by
    have h : |y u| = c := by simpa only [absVec_apply] using hc u
    exact abs_eq hc_pos.le |>.mp h
  have hpos_iff : ∀ u : V, u ∈ posSupport y ↔ y u = c := fun u ↦ by
    rw [mem_posSupport]
    rcases hy_cases u with h | h <;> constructor <;> intro h' <;> linarith
  have hneg_iff : ∀ u : V, u ∈ negSupport y ↔ y u = -c := fun u ↦ by
    rw [mem_negSupport]
    rcases hy_cases u with h | h <;> constructor <;> intro h' <;> linarith
  have hnot_pos_iff : ∀ u : V, u ∉ posSupport y ↔ u ∈ negSupport y := fun u ↦ by
    rw [hpos_iff, hneg_iff]
    rcases hy_cases u with h | h
    · exact ⟨fun h' ↦ (h' h).elim, fun h' ↦ by linarith⟩
    · exact ⟨fun _ ↦ h, fun _ h' ↦ by linarith⟩
  have hp_pos_iff : ∀ u : V, 0 < p u ↔ u ∈ posSupport y := fun u ↦ by
    simp only [p, posPart_apply, mem_posSupport, lt_max_iff, lt_self_iff_false, or_false]
  have hq_pos_iff : ∀ u : V, 0 < q u ↔ u ∈ negSupport y := fun u ↦ by
    simp only [q, negPart_apply, mem_negSupport, lt_max_iff, lt_self_iff_false, or_false,
      Left.neg_pos_iff]
  have hunion : posSupport y ∪ negSupport y = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hu : u ∈ posSupport y
    · exact Or.inl hu
    · exact Or.inr ((hnot_pos_iff u).mp hu)
  have hcard_eq : (posSupport y).card = (negSupport y).card := by
    have hsplit : ∑ u : V, y u = ∑ u ∈ posSupport y, y u + ∑ u ∈ negSupport y, y u := by
      rw [← Finset.sum_union (disjoint_posSupport_negSupport y), hunion]
    have hsp : ∑ u ∈ posSupport y, y u = ((posSupport y).card : ℝ) * c := by
      rw [Finset.sum_congr rfl fun u hu ↦ (hpos_iff u).mp hu, Finset.sum_const, nsmul_eq_mul]
    have hsn : ∑ u ∈ negSupport y, y u = ((negSupport y).card : ℝ) * (-c) := by
      rw [Finset.sum_congr rfl fun u hu ↦ (hneg_iff u).mp hu, Finset.sum_const, nsmul_eq_mul]
    rw [hsp, hsn] at hsplit
    have hsub : (((posSupport y).card : ℝ) - ((negSupport y).card : ℝ)) * c = 0 := by linarith
    have hr : ((posSupport y).card : ℝ) = ((negSupport y).card : ℝ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hc_pos.ne')
    exact_mod_cast hr
  let m : ℕ := (posSupport y).card
  have hP_nonempty : (posSupport y).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hp0 : ∀ u : V, p u = 0 := fun u ↦ by
      have hnot : ¬ 0 < p u := fun h ↦ by
        have hmem := (hp_pos_iff u).mp h
        rw [hemp] at hmem
        exact Finset.notMem_empty u hmem
      exact le_antisymm (not_lt.mp hnot) (posPart_nonneg y u)
    have hs0 : s = 0 := Finset.sum_eq_zero fun u _ ↦ hp0 u
    linarith
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr hP_nonempty
  have hN_nonempty : (negSupport y).Nonempty := Finset.card_pos.mp (hcard_eq ▸ hm_pos)
  obtain ⟨u₀, hu₀⟩ := hP_nonempty
  obtain ⟨v₀, hv₀⟩ := hN_nonempty
  obtain ⟨hdist1, hp_dist2⟩ :=
    eq_of_two_mul_dotProduct_distanceMatrix_sub_self_eq hG (posPart_nonneg y) (negPart_nonneg y)
      (posPart_mul_negPart y) rfl hqs hp_eq
  obtain ⟨_, hq_dist2⟩ :=
    eq_of_two_mul_dotProduct_distanceMatrix_sub_self_eq hG (negPart_nonneg y) (posPart_nonneg y)
      (fun u ↦ by rw [mul_comm]; exact posPart_mul_negPart y u) hqs rfl hq_eq
  have hadj_cross : ∀ u v : V, u ∈ posSupport y → v ∈ negSupport y → G.Adj u v := fun u v hu hv ↦
    G.dist_eq_one_iff_adj.mp (hdist1 u v ((hp_pos_iff u).mpr hu) ((hq_pos_iff v).mpr hv))
  have hnot_adj_pos : ∀ u w : V, u ∈ posSupport y → w ∈ posSupport y → ¬ G.Adj u w := by
    intro u w hu hw hadj
    have hne : u ≠ w := hadj.ne
    have h2 : G.dist u w = 2 :=
      hp_dist2 u w v₀ ((hp_pos_iff u).mpr hu) ((hp_pos_iff w).mpr hw) hne ((hq_pos_iff v₀).mpr hv₀)
    have h1 : G.dist u w = 1 := G.dist_eq_one_iff_adj.mpr hadj
    omega
  have hnot_adj_neg : ∀ u w : V, u ∈ negSupport y → w ∈ negSupport y → ¬ G.Adj u w := by
    intro u w hu hw hadj
    have hne : u ≠ w := hadj.ne
    have h2 : G.dist u w = 2 :=
      hq_dist2 u w u₀ ((hq_pos_iff u).mpr hu) ((hq_pos_iff w).mpr hw) hne ((hp_pos_iff u₀).mpr hu₀)
    have h1 : G.dist u w = 1 := G.dist_eq_one_iff_adj.mpr hadj
    omega
  let eP : {u : V // u ∈ posSupport y} ≃ Fin m :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (posSupport y))
  let eN : {u : V // u ∈ negSupport y} ≃ Fin m :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe (negSupport y)).trans hcard_eq.symm)
  let eEquiv : V ≃ Fin m ⊕ Fin m :=
    { toFun := fun u ↦
        if hu : u ∈ posSupport y then Sum.inl (eP ⟨u, hu⟩)
        else Sum.inr (eN ⟨u, (hnot_pos_iff u).mp hu⟩)
      invFun := fun x ↦ match x with
        | Sum.inl i => (eP.symm i).1
        | Sum.inr j => (eN.symm j).1
      left_inv := fun u ↦ by
        by_cases hu : u ∈ posSupport y <;> simp [hu]
      right_inv := fun x ↦ by
        cases x with
        | inl i =>
          have hi : (eP.symm i).1 ∈ posSupport y := (eP.symm i).2
          simp [hi]
        | inr j =>
          have hj : (eN.symm j).1 ∉ posSupport y := (hnot_pos_iff _).mpr (eN.symm j).2
          simp [hj] }
  refine ⟨m, hm_pos, ⟨⟨eEquiv, ?_⟩⟩⟩
  intro a b
  by_cases ha : a ∈ posSupport y <;> by_cases hb : b ∈ posSupport y
  · simp only [eEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, completeBipartiteGraph_adj,
      Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true, and_false, false_and, or_self,
      false_iff]
    exact hnot_adj_pos a b ha hb
  · have hb' : b ∈ negSupport y := (hnot_pos_iff b).mp hb
    simp only [eEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, completeBipartiteGraph_adj,
      Sum.isLeft_inl, Sum.isRight_inr, and_self, true_or, true_iff]
    exact hadj_cross a b ha hb'
  · have ha' : a ∈ negSupport y := (hnot_pos_iff a).mp ha
    simp only [eEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, completeBipartiteGraph_adj,
      Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr, Sum.isLeft_inl, and_self, or_true,
      true_iff]
    exact (hadj_cross b a hb ha').symm
  · have ha' : a ∈ negSupport y := (hnot_pos_iff a).mp ha
    have hb' : b ∈ negSupport y := (hnot_pos_iff b).mp hb
    simp only [eEquiv, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, completeBipartiteGraph_adj,
      Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true, and_false, false_and, or_self,
      false_iff]
    exact hnot_adj_neg a b ha' hb'

end EqualityCharacterization

end Papers.arxiv_2608_10629
