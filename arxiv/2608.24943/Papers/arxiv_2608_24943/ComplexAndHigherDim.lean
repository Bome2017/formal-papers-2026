module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Brezhnev, "A Note on the Measure of
   Vector and Pythagorean Theorem", arXiv:2608.24943 (v2), https://arxiv.org/abs/2608.24943.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24943.MainTheorem
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Higher Dimensions and Complex Vector Spaces (Quantum Born Rule)

This module formalizes **Corollary 3** of `arXiv:2608.24943v2` (`QMP-arXiv.tex`, lines 1386–1396):

1. **Higher finite dimensions over `ℝ` (`dim V = n < ∞`)**: Extending coordinate additivity and
   pairwise `𝔅`-invariance to an `n`-tuple `(e₁, …, eₙ)` yields linear independence, equal
   gauge normalization `Q (eᵢ) = Q (e₀) = γ > 0`, the Euclidean quadratic representation
   `Q (∑ i, x i • e i) = γ * ∑ i, (x i) ^ 2`, and invariance under `O(n)`.
2. **Complex ("quantum") vector spaces over `ℂ` and the Born rule**: Incorporating complex
   conjugation (`starRingEnd ℂ`) and phase/unitary invariance yields
   `Q (z • v) = Complex.normSq z * Q v` (`= ‖z‖ ^ 2 * Q v`), the Hermitian quadratic form
   `Q (∑ i, z i • e i) = γ * ∑ i, Complex.normSq (z i)` invariant under `U(n)`, and the
   quantum Born rule `pᵢ = Q (zᵢ • eᵢ) / Q ψ = |zᵢ|²` with `∑ i, pᵢ = 1`.

## Main declarations

- `IsCoordinateAdditiveTuple`: coordinate additivity on an `n`-tuple `e : Fin n → V`.
- `IsBInvariantTuple`: pairwise `𝔅`-invariance along `(e i, e j)` (`i ≠ j`).
- `corollary3_higher_dim_real`: **Corollary 3** (real case, `n ≥ 2`).
- `IsComplexQuantMeasure`: complex quantitative measure with phase/conjugation invariance and
  admissible tuple `e : Fin n → V`.
- `complex_ray_action_eq_normSq`: derivation of `Q (z • w) = Complex.normSq z * Q w` from real
  quadratic scaling and `U(1)` phase invariance.
- `corollary3_complex_quadratic_form`: **Corollary 3** (complex case, quadratic norm-squared
  representation and `U(n)` invariance).
- `quantum_born_rule`: emergence of Born probabilities `pᵢ = |zᵢ|²` summing to `1`.

## Source correspondence

- `QMP-arXiv.tex`, lines 1386–1396: Corollary 3 (extension to `ℂ` and finite dimensions
  `dim V < ∞`, complex conjugation `ℂ ↦ ℂ*`, and `a^2 ↦ |a|^2`).
- `QMP-arXiv.tex`, lines 108, 611, 934: quantum Born rule `p = |a|^2`.
-/

namespace Papers.arxiv_2608_24943

section HigherDimReal

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- Coordinate additivity along an `n`-tuple `e : Fin n → V`:
`Q (∑ i, x i • e i) = ∑ i, Q (x i • e i)` for all `x : Fin n → ℝ`. -/
@[expose]
public def IsCoordinateAdditiveTuple {n : ℕ} (Q : QuantitativeMeasure V) (e : Fin n → V) : Prop :=
  ∀ x : Fin n → ℝ, Q (∑ i : Fin n, x i • e i) = ∑ i : Fin n, Q (x i • e i)

/-- Pairwise `𝔅`-invariance along an `n`-tuple `e : Fin n → V`: every distinct pair `(e i, e j)`
(`i ≠ j`) is a `𝔅`-invariant admissible `ℵ`-pair. -/
@[expose]
public def IsBInvariantTuple {n : ℕ} (Q : QuantitativeMeasure V) (e : Fin n → V) : Prop :=
  ∀ i j : Fin n, i ≠ j → IsAdmissibleAlephPair Q (e i) (e j) ∧ IsBInvariantAlephPair Q (e i) (e j)

/-- **Corollary 3 (Higher finite dimensions over `ℝ`, `QMP-arXiv.tex:1386-1390`)**:
For any `n ≥ 2` and `n`-tuple `e : Fin n → V` with `0 < Q (e 0)`, smooth ray profiles,
coordinate additivity, and pairwise `𝔅`-invariance:
1. `e` is linearly independent over `ℝ`.
2. Every basis vector has the same gauge value `Q (e i) = Q (e 0)`.
3. `Q (∑ i, x i • e i) = Q (e 0) * ∑ i, (x i) ^ 2` for all `x : Fin n → ℝ`.
4. `Q` is invariant under every orthogonal transformation `M ∈ Matrix.orthogonalGroup (Fin n) ℝ`. -/
public theorem corollary3_higher_dim_real {n : ℕ} (hn : 2 ≤ n)
    {Q : QuantitativeMeasure V} {e : Fin n → V} (hQe0 : 0 < Q (e ⟨0, by omega⟩))
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hadd : IsCoordinateAdditiveTuple Q e) (hBinv : IsBInvariantTuple Q e) :
    LinearIndependent ℝ e ∧
      (∀ i : Fin n, Q (e i) = Q (e ⟨0, by omega⟩)) ∧
      (∀ x : Fin n → ℝ,
        Q (∑ i : Fin n, x i • e i) = Q (e ⟨0, by omega⟩) * ∑ i : Fin n, (x i) ^ 2) ∧
      (∀ (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
        M ∈ Matrix.orthogonalGroup (Fin n) ℝ →
        Q (∑ j : Fin n, x j • (∑ i : Fin n, M i j • e i)) = Q (∑ i : Fin n, x i • e i)) := by
  have : NeZero n := ⟨by omega⟩
  have h01 : (0 : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hQ_eq : ∀ i : Fin n, Q (e i) = Q (e 0) := by
    intro i
    by_cases hi0 : i = 0
    · rw [hi0]
    · exact (map_fst_eq_snd_of_isAdmissibleAlephPair (hBinv 0 i (Ne.symm hi0)).1).symm
  have hquad_coord : ∀ (i : Fin n) (c : ℝ), Q (c • e i) = Q (e 0) * c ^ 2 := by
    intro i c
    by_cases hi0 : i = 0
    · rw [hi0]
      obtain ⟨hadm01, hB01⟩ := hBinv 0 ⟨1, by omega⟩ h01
      have h1 := (theorem1_pythagorean_representation hadm01 hQe0 hsmooth hB01).2.1 c 0
      simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at h1
      exact h1
    · obtain ⟨hadm0i, hB0i⟩ := hBinv 0 i (Ne.symm hi0)
      have h1 := (theorem1_pythagorean_representation hadm0i hQe0 hsmooth hB0i).2.1 0 c
      simp only [zero_smul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at h1
      exact h1
  have hsum_quad : ∀ x : Fin n → ℝ,
      Q (∑ i : Fin n, x i • e i) = Q (e 0) * ∑ i : Fin n, (x i) ^ 2 := by
    intro x
    rw [hadd x]
    simp_rw [hquad_coord]
    rw [Finset.mul_sum]
  have hQ0 : Q 0 = 0 := map_zero_of_isAdmissibleAlephPair (hBinv 0 ⟨1, by omega⟩ h01).1
  have hlin : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hQg : Q (∑ i : Fin n, g i • e i) = 0 := by rw [hg, hQ0]
    rw [hsum_quad g] at hQg
    have hsum0 : ∑ i : Fin n, (g i) ^ 2 = 0 := (mul_eq_zero.mp hQg).resolve_left hQe0.ne'
    have hsq0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), (g i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (g i))).mp hsum0
    intro i
    exact sq_eq_zero_iff.mp (hsq0 i (Finset.mem_univ i))
  refine ⟨hlin, hQ_eq, hsum_quad, fun M x hM ↦ ?_⟩
  have hcomb : (∑ j : Fin n, x j • (∑ i : Fin n, M i j • e i)) =
      ∑ i : Fin n, (∑ j : Fin n, M i j * x j) • e i := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring_nf
  rw [hcomb, hsum_quad, hsum_quad]
  congr 1
  rw [Matrix.mem_orthogonalGroup_iff'] at hM
  have hquad_orth : ∑ i : Fin n, (∑ j : Fin n, M i j * x j) ^ 2 =
      ∑ j : Fin n, ∑ k : Fin n, x j * x k * (M.transpose * M) j k := by
    calc ∑ i : Fin n, (∑ j : Fin n, M i j * x j) ^ 2
        = ∑ i : Fin n, (∑ j : Fin n, M i j * x j) * (∑ k : Fin n, M i k * x k) := by
          simp_rw [sq]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x j * x k * (M i j * M i k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = ∑ j : Fin n, ∑ k : Fin n, x j * x k * (∑ i : Fin n, M i j * M i k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ k : Fin n, x j * x k * (M.transpose * M) j k := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hquad_orth, hM]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, sq]

end HigherDimReal

section ComplexBornRule

universe u

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- Complex quantitative measure with phase/conjugation symmetry (`QMP-arXiv.tex:1386-1396`):
on a complex vector space `V` (viewed also as a real vector space by scalar restriction), `Q`
satisfies phase invariance `Q ((Complex.exp (θ * Complex.I)) • w) = Q w`, complex conjugation
symmetry `Q ((starRingEnd ℂ z) • w) = Q (z • w)` (included to mirror Corollary 3; it also follows
automatically once `Q (z • w) = Complex.normSq z * Q w` is derived from `phase_invariant` and real
quadratic scaling), complex coordinate additivity along an `n`-tuple `e : Fin n → V`, and real
`𝔅`-invariance along `(e i, e j)` (`i ≠ j`). -/
public structure IsComplexQuantMeasure {n : ℕ} (Q : QuantitativeMeasure V) (e : Fin n → V) :
    Prop where
  /-- Phase-rotation invariance on `ℂ`-rays (`U(1)` gauge invariance). -/
  phase_invariant : ∀ (θ : ℝ) (w : V), Q (Complex.exp ((θ : ℂ) * Complex.I) • w) = Q w
  /-- Complex conjugation symmetry (`QMP-arXiv.tex:1393-1394`). -/
  conj_invariant : ∀ (z : ℂ) (w : V), Q ((starRingEnd ℂ z) • w) = Q (z • w)
  /-- Complex coordinate additivity along `e`. -/
  complex_coord_additive : ∀ z : Fin n → ℂ, Q (∑ i : Fin n, z i • e i) = ∑ i : Fin n, Q (z i • e i)
  /-- Pairwise real `𝔅`-invariance along `(e i, e j)` (`i ≠ j`). -/
  real_B_invariant : IsBInvariantTuple Q e

/-- **Complex modulus-squared scaling (`QMP-arXiv.tex:1391-1395`)**: Combining real quadratic
scaling `Q ((r : ℂ) • w) = r ^ 2 * Q w` with `U(1)` phase invariance yields
`Q (z • w) = Complex.normSq z * Q w` (`= ‖z‖ ^ 2 * Q w`) for all `z ∈ ℂ` and `w ∈ V`. -/
public theorem complex_ray_action_eq_normSq {n : ℕ} {Q : QuantitativeMeasure V} {e : Fin n → V}
    (hcplx : IsComplexQuantMeasure Q e)
    (hreal_sq : ∀ (r : ℝ) (w : V), Q ((r : ℂ) • w) = r ^ 2 * Q w)
    (z : ℂ) (w : V) :
    Q (z • w) = Complex.normSq z * Q w := by
  have hpolar : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  calc Q (z • w) = Q (((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) • w) := by
        conv_lhs => rw [hpolar]
    _ = Q ((‖z‖ : ℂ) • (Complex.exp ((Complex.arg z : ℂ) * Complex.I) • w)) := by
        rw [mul_smul]
    _ = ‖z‖ ^ 2 * Q (Complex.exp ((Complex.arg z : ℂ) * Complex.I) • w) :=
        hreal_sq ‖z‖ _
    _ = ‖z‖ ^ 2 * Q w := by rw [hcplx.phase_invariant (Complex.arg z) w]
    _ = Complex.normSq z * Q w := by rw [Complex.normSq_eq_norm_sq]

/-- **Corollary 3 (Complex case and unitary invariance, `QMP-arXiv.tex:1386-1396`)**:
For any `n ≥ 2` and complex quantitative measure `Q` on an `n`-dimensional complex vector space
`V` (`Module.finrank ℂ V = n`) with admissible `n`-tuple `e : Fin n → V` (`0 < Q (e ⟨0, _⟩)`) and
smooth real ray profiles:
1. `e` is linearly independent over `ℂ`.
2. `Q (z • w) = Complex.normSq z * Q w` for all `z ∈ ℂ` and `w ∈ V`.
3. `Q (∑ i, z i • e i) = Q (e ⟨0, _⟩) * ∑ i, Complex.normSq (z i)` for all `z : Fin n → ℂ`.
4. `Q` is invariant under every unitary transformation `U ∈ Matrix.unitaryGroup (Fin n) ℂ`. -/
public theorem corollary3_complex_quadratic_form [IsScalarTower ℝ ℂ V] {n : ℕ} (hn : 2 ≤ n)
    (hdim : Module.finrank ℂ V = n)
    {Q : QuantitativeMeasure V} {e : Fin n → V} (hQe0 : 0 < Q (e ⟨0, by omega⟩))
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hcplx : IsComplexQuantMeasure Q e) :
    LinearIndependent ℂ e ∧
      (∀ (z : ℂ) (w : V), Q (z • w) = Complex.normSq z * Q w) ∧
      (∀ z : Fin n → ℂ,
        Q (∑ i : Fin n, z i • e i) = Q (e ⟨0, by omega⟩) * ∑ i : Fin n, Complex.normSq (z i)) ∧
      (∀ (U : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ),
        U ∈ Matrix.unitaryGroup (Fin n) ℂ →
        Q (∑ j : Fin n, z j • (∑ i : Fin n, U i j • e i)) = Q (∑ i : Fin n, z i • e i)) := by
  have : NeZero n := ⟨by omega⟩
  have hofReal : ∀ (r : ℝ) (w : V), (r : ℂ) • w = r • w := by
    intro r w
    rw [← Complex.coe_algebraMap, algebraMap_smul]
  have hreal_add : IsCoordinateAdditiveTuple Q e := by
    intro x
    have h := hcplx.complex_coord_additive (fun i ↦ (x i : ℂ))
    simpa only [hofReal] using h
  obtain ⟨_, hQ_eq, hreal_sum_quad, _⟩ :=
    corollary3_higher_dim_real hn hQe0 hsmooth hreal_add hcplx.real_B_invariant
  have h01 : (0 : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hQ0 : Q 0 = 0 :=
    map_zero_of_isAdmissibleAlephPair (hcplx.real_B_invariant 0 ⟨1, by omega⟩ h01).1
  have hreal_coord : ∀ (i : Fin n) (r : ℝ), Q ((r : ℂ) • e i) = Q (e 0) * r ^ 2 := by
    intro i r
    rw [hofReal]
    have h := hreal_sum_quad (Pi.single i r)
    simp only [Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, sq, ite_mul, zero_mul] at h
    have h0 : (0 : Fin n) = ⟨0, by omega⟩ := rfl
    rw [h0]
    simpa only [sq] using h
  have hcoord_normSq : ∀ (i : Fin n) (z : ℂ), Q (z • e i) = Q (e 0) * Complex.normSq z := by
    intro i z
    have hpolar : z = Complex.exp ((Complex.arg z : ℂ) * Complex.I) * (‖z‖ : ℂ) := by
      rw [mul_comm]
      exact (Complex.norm_mul_exp_arg_mul_I z).symm
    calc Q (z • e i)
        = Q ((Complex.exp ((Complex.arg z : ℂ) * Complex.I) * (‖z‖ : ℂ)) • e i) := by
          conv_lhs => rw [hpolar]
      _ = Q (Complex.exp ((Complex.arg z : ℂ) * Complex.I) • ((‖z‖ : ℂ) • e i)) := by
          rw [mul_smul]
      _ = Q ((‖z‖ : ℂ) • e i) := hcplx.phase_invariant (Complex.arg z) _
      _ = Q (e 0) * ‖z‖ ^ 2 := hreal_coord i ‖z‖
      _ = Q (e 0) * Complex.normSq z := by rw [Complex.normSq_eq_norm_sq]
  have hsum_normSq : ∀ z : Fin n → ℂ,
      Q (∑ i : Fin n, z i • e i) = Q (e 0) * ∑ i : Fin n, Complex.normSq (z i) := by
    intro z
    rw [hcplx.complex_coord_additive z]
    simp_rw [hcoord_normSq]
    rw [Finset.mul_sum]
  have hlin_cplx : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hQg : Q (∑ i : Fin n, g i • e i) = 0 := by rw [hg, hQ0]
    rw [hsum_normSq g] at hQg
    have hsum0 : ∑ i : Fin n, Complex.normSq (g i) = 0 :=
      (mul_eq_zero.mp hQg).resolve_left hQe0.ne'
    have hns0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), Complex.normSq (g i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Complex.normSq_nonneg (g i))).mp hsum0
    intro i
    exact Complex.normSq_eq_zero.mp (hns0 i (Finset.mem_univ i))
  have hcard : Fintype.card (Fin n) = Module.finrank ℂ V := by simp [hdim]
  let b : Module.Basis (Fin n) ℂ V := basisOfLinearIndependentOfCardEqFinrank hlin_cplx hcard
  have hb_eq : ∀ i : Fin n, b i = e i :=
    fun i ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin_cplx hcard) i
  have hray_all : ∀ (z : ℂ) (w : V), Q (z • w) = Complex.normSq z * Q w := by
    intro z w
    have hw : w = ∑ i : Fin n, (b.repr w i) • e i := by
      conv_lhs => rw [← b.sum_repr w]
      simp_rw [hb_eq]
    have hzw : z • w = ∑ i : Fin n, (z * b.repr w i) • e i := by
      conv_lhs => rw [hw]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    rw [hzw, hsum_normSq]
    conv_rhs => rw [hw, hsum_normSq]
    simp_rw [Complex.normSq_mul]
    rw [← Finset.mul_sum]
    ring
  refine ⟨hlin_cplx, hray_all, hsum_normSq, fun U z hU ↦ ?_⟩
  have hcomb : (∑ j : Fin n, z j • (∑ i : Fin n, U i j • e i)) =
      ∑ i : Fin n, (∑ j : Fin n, U i j * z j) • e i := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring_nf
  rw [hcomb, hsum_normSq, hsum_normSq]
  congr 1
  rw [Matrix.mem_unitaryGroup_iff'] at hU
  have hre_normSq : ∀ w : ℂ, (starRingEnd ℂ w * w).re = Complex.normSq w := by
    intro w
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hquad_unitary : ∑ i : Fin n, (starRingEnd ℂ (∑ j : Fin n, U i j * z j) *
      (∑ k : Fin n, U i k * z k)) =
      ∑ j : Fin n, ∑ k : Fin n, starRingEnd ℂ (z j) * z k * (star U * U) j k := by
    calc ∑ i : Fin n, (starRingEnd ℂ (∑ j : Fin n, U i j * z j) * (∑ k : Fin n, U i k * z k))
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            starRingEnd ℂ (z j) * z k * (starRingEnd ℂ (U i j) * U i k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = ∑ j : Fin n, ∑ k : Fin n,
            starRingEnd ℂ (z j) * z k * (∑ i : Fin n, starRingEnd ℂ (U i j) * U i k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ k : Fin n, starRingEnd ℂ (z j) * z k * (star U * U) j k := by
          simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def]
  have hsum_re : ∑ i : Fin n, Complex.normSq (∑ j : Fin n, U i j * z j) =
      (∑ i : Fin n, (starRingEnd ℂ (∑ j : Fin n, U i j * z j) *
        (∑ k : Fin n, U i k * z k))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hre_normSq _).symm
  rw [hsum_re, hquad_unitary, hU]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [Complex.re_sum]
  simp_rw [hre_normSq]

/-- **Quantum Born Rule (`QMP-arXiv.tex:108, 611, 934, 1394`)**: For a nonzero state vector
`ψ = ∑ i, z i • e i` under a complex `𝔅`-invariant quantitative measure `Q`, the relative
outcome weights `p i = Q (z i • e i) / Q ψ` are nonnegative, sum to `1`, and satisfy
`p i = Complex.normSq (z i) / ∑ j, Complex.normSq (z j)`
(hence `p i = Complex.normSq (z i) = ‖z i‖ ^ 2` when `∑ j, Complex.normSq (z j) = 1`). -/
public theorem quantum_born_rule [IsScalarTower ℝ ℂ V] {n : ℕ} (hn : 2 ≤ n)
    (hdim : Module.finrank ℂ V = n)
    {Q : QuantitativeMeasure V} {e : Fin n → V} (hQe0 : 0 < Q (e ⟨0, by omega⟩))
    (hsmooth : ∀ w : V, ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • w)))
    (hcplx : IsComplexQuantMeasure Q e) (z : Fin n → ℂ)
    (hnorm1 : ∑ i : Fin n, Complex.normSq (z i) = 1) :
    let ψ := ∑ i : Fin n, z i • e i
    (∀ i : Fin n, 0 ≤ Q (z i • e i) / Q ψ) ∧
      (∑ i : Fin n, Q (z i • e i) / Q ψ = 1) ∧
      (∀ i : Fin n, Q (z i • e i) / Q ψ = Complex.normSq (z i)) := by
  have : NeZero n := ⟨by omega⟩
  intro ψ
  have hQe0' : 0 < Q (e 0) := hQe0
  obtain ⟨_, hray, hsum_normSq, _⟩ :=
    corollary3_complex_quadratic_form hn hdim hQe0 hsmooth hcplx
  have hQψ : Q ψ = Q (e 0) := by
    rw [hsum_normSq z, hnorm1, mul_one]
    rfl
  have hQcomp : ∀ i : Fin n, Q (z i • e i) = Q (e 0) * Complex.normSq (z i) := by
    intro i
    rw [hray (z i) (e i), mul_comm]
    have h01 : (0 : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    by_cases hi0 : i = 0
    · rw [hi0]
    · have hei : Q (e i) = Q (e 0) :=
        (map_fst_eq_snd_of_isAdmissibleAlephPair (hcplx.real_B_invariant 0 i (Ne.symm hi0)).1).symm
      rw [hei]
  refine ⟨fun i ↦ div_nonneg (Q.nonneg _) (Q.nonneg _), ?_, fun i ↦ ?_⟩
  · simp_rw [hQcomp, hQψ, mul_div_cancel_left₀ _ hQe0'.ne']
    exact hnorm1
  · rw [hQcomp i, hQψ, mul_div_cancel_left₀ _ hQe0'.ne']

end ComplexBornRule

end Papers.arxiv_2608_24943
