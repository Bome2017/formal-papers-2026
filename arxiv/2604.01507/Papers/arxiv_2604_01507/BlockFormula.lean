module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "The Quantum Walk
   Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Order",
   arXiv:2604.01507 (v1), https://arxiv.org/abs/2604.01507. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Papers.arxiv_2604_01507.BlockKeyIdentities

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Trace

/-!
# Explicit Characteristic Polynomial Formula and Fourier Coefficient Recovery

Formalizes Lemma 4.4 (`\label{lem:formula}`, together with a `Paley(13)` counterexample to the
source proof's invariant-subspace claim and a complete repaired proof via
`span {|v_+⟩, S^(j)|v_+⟩}`) and Proposition 4.5 of `arXiv:2604.01507v1`
for the Fourier quantum walk blocks `walkBlock p S j` on a prime-order circulant graph over
`ZMod p` under standard Lean axioms, building on `Papers.arxiv_2604_01507.BlockKeyIdentities`:

1. **Normalized Fourier coefficient bounds**: `circulantAdjEig_div_card_ne_neg_one` and
   `circulantAdjEig_div_card_ne_pm_one_iff`, establishing that `A_hat(j) / k ≠ ±1` holds if and
   only if `j ≠ 0` when `p` is prime, `S` is symmetric loopless, and `2 ≤ S.card`.
2. **Explicit block characteristic polynomial formula**:
   - Proves `charpoly_walkBlock` (for `j ≠ 0`), `charpoly_walkBlock_of_ne_pm_one` (under the
     condition `A_hat(j) / k ≠ ±1`), and `charpoly_walkBlock_zero` (at `j = 0`).
   - Refutes the source proof's invariance claim for `span {|φ_j⟩, S^(j)|v_+⟩}` on `Paley(13)`
     (`srg(13, 6, 2, 3)`) at `j = 1` (`counterexample_proof_lem_formula_subspace_paley13`).
3. **Recovery of Fourier coefficients**:
   - Quotient polynomial recovery: `divByMonic_charpoly_walkBlock` and
     `neg_half_coeff_one_divByMonic_charpoly_walkBlock`.
   - Equality recovery: `recovery_fourierCoeff_of_charpoly_eq`.
   - Eigenvalue unit-circle norm, `(z + z⁻¹) / 2`, real-part `z.re`, and existence:
     `norm_eq_one_of_isRoot_charpoly_walkBlock`, `recovery_fourierCoeff_of_root`,
     `re_of_isRoot_charpoly_walkBlock`, `re_eq_of_isRoot_charpoly_walkBlock`, and
     `exists_isRoot_charpoly_walkBlock_ne_pm_one`.

## Main declarations

- `Papers.arxiv_2604_01507.circulantAdjEig_div_card_ne_neg_one`,
  `Papers.arxiv_2604_01507.circulantAdjEig_div_card_ne_pm_one_iff`.
- `Papers.arxiv_2604_01507.charpoly_walkBlock`,
  `Papers.arxiv_2604_01507.charpoly_walkBlock_zero`,
  `Papers.arxiv_2604_01507.charpoly_walkBlock_of_ne_pm_one`,
  `Papers.arxiv_2604_01507.counterexample_proof_lem_formula_subspace_paley13`.
- `Papers.arxiv_2604_01507.divByMonic_charpoly_walkBlock`,
  `Papers.arxiv_2604_01507.neg_half_coeff_one_divByMonic_charpoly_walkBlock`,
  `Papers.arxiv_2604_01507.recovery_fourierCoeff_of_charpoly_eq`,
  `Papers.arxiv_2604_01507.norm_eq_one_of_isRoot_charpoly_walkBlock`,
  `Papers.arxiv_2604_01507.recovery_fourierCoeff_of_root`,
  `Papers.arxiv_2604_01507.re_of_isRoot_charpoly_walkBlock`,
  `Papers.arxiv_2604_01507.re_eq_of_isRoot_charpoly_walkBlock`,
  `Papers.arxiv_2604_01507.exists_isRoot_charpoly_walkBlock_ne_pm_one`.

## Source correspondence

Corresponds to Lemma 4.4 and Proposition 4.5 in
Section 4 of `arXiv:2604.01507v1` (Proposition 4.1 and Lemma 4.3 are in
`Papers/arxiv_2604_01507/BlockKeyIdentities.lean`):
- Lemma 4.4: `circulantAdjEig_div_card_ne_neg_one`,
  `circulantAdjEig_div_card_ne_pm_one_iff`, `charpoly_walkBlock`, `charpoly_walkBlock_zero`,
  `charpoly_walkBlock_of_ne_pm_one`, `counterexample_proof_lem_formula_subspace_paley13`.
- Proposition 4.5: `divByMonic_charpoly_walkBlock`,
  `neg_half_coeff_one_divByMonic_charpoly_walkBlock`, `recovery_fourierCoeff_of_charpoly_eq`,
  `norm_eq_one_of_isRoot_charpoly_walkBlock`, `recovery_fourierCoeff_of_root`,
  `re_of_isRoot_charpoly_walkBlock`, `re_eq_of_isRoot_charpoly_walkBlock`,
  `exists_isRoot_charpoly_walkBlock_ne_pm_one`.

## Formalization Notes

See `README.md#formalization-notes` (item 3 for the invariant subspace used in the proof of
Lemma 4.4).
-/

public section

open Finset Matrix Polynomial
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2604_01507

/-! ### 1. Operator Helpers and Normalized Fourier Coefficient Bounds -/

section WalkBlockHelpers

private lemma starRingEnd_inv_sqrt_nat (n : ℕ) :
    starRingEnd ℂ (((Real.sqrt n : ℝ) : ℂ)⁻¹) = ((Real.sqrt n : ℝ) : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.conj_ofReal]

private lemma inv_sqrt_mul_inv_sqrt (n : ℕ) :
    ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((Real.sqrt n : ℝ) : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
    Complex.ofReal_natCast]

private lemma stdAddChar_pow_eq_one {p : ℕ} [NeZero p] (t : ZMod p) :
    (ZMod.stdAddChar t : ℂ) ^ p = 1 := by
  have hpz : p • t = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hc : (ZMod.toCircle t) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, hpz, AddChar.map_zero_eq_one]
  simpa [ZMod.stdAddChar_apply] using congrArg (fun u : Circle ↦ (u : ℂ)) hc

private lemma stdAddChar_ne_one_of_ne_zero {p : ℕ} [NeZero p] {t : ZMod p} (ht : t ≠ 0) :
    (ZMod.stdAddChar t : ℂ) ≠ 1 := by
  intro h1
  apply ZMod.isPrimitive_stdAddChar p ht
  ext y
  simp only [AddChar.mulShift_apply, one_apply]
  have hy : y * t = y.val • t := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [mul_comm t y, hy, AddChar.map_nsmul_eq_pow, h1, one_pow]

private lemma norm_eq_one_of_inner_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {v : E} (hv : inner ℂ v v = 1) : ‖v‖ = 1 := by
  have h : (‖v‖ : ℂ) ^ 2 = ((1 : ℝ) : ℂ) := by
    simpa [inner_self_eq_norm_sq_to_K] using hv
  have hr : ‖v‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg v]

private lemma toEuclideanLin_groverCoinMatrix_eq {p : ℕ} (S : Finset (ZMod p))
    (x : EuclideanSpace ℂ S) :
    Matrix.toEuclideanLin (groverCoinMatrix p S) x =
      (2 * inner ℂ (ketVPlus p S) x) • ketVPlus p S - x := by
  ext s'
  have hinner : (2 * inner ℂ (ketVPlus p S) x) * ketVPlus p S s' =
      ∑ s : S, (2 / (S.card : ℂ)) * x s := by
    rw [PiLp.inner_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [RCLike.inner_apply, ketVPlus_apply]
    rw [starRingEnd_inv_sqrt_nat]
    calc (2 * (x s * ((Real.sqrt S.card : ℝ) : ℂ)⁻¹)) * ((Real.sqrt S.card : ℝ) : ℂ)⁻¹
        = 2 * (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ((Real.sqrt S.card : ℝ) : ℂ)⁻¹) * x s := by ring
      _ = (2 / (S.card : ℂ)) * x s := by rw [inv_sqrt_mul_inv_sqrt, div_eq_mul_inv]
  change (∑ s : S, groverCoinMatrix p S s' s * x s) =
      (2 * inner ℂ (ketVPlus p S) x) * ketVPlus p S s' - x s'
  have hterm : ∀ s : S, groverCoinMatrix p S s' s * x s =
      (2 / (S.card : ℂ)) * x s - if s' = s then x s else 0 := fun s ↦ by
    rw [groverCoinMatrix_apply, sub_mul]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hinner]

private lemma toEuclideanLin_walkBlock_eq {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (j : ZMod p) (x : EuclideanSpace ℂ S) :
    Matrix.toEuclideanLin (walkBlock p S j) x =
      Matrix.toEuclideanLin (shiftBlock p S j)
        ((2 * inner ℂ (ketVPlus p S) x) • ketVPlus p S - x) := by
  rw [walkBlock_def, Matrix.toLpLin_mul, LinearMap.comp_apply,
    toEuclideanLin_groverCoinMatrix_eq S x]

private lemma toEuclideanLin_shiftBlock_sq {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (j : ZMod p) (x : EuclideanSpace ℂ S) :
    Matrix.toEuclideanLin (shiftBlock p S j)
        (Matrix.toEuclideanLin (shiftBlock p S j) x) = x := by
  ext s
  simp only [toEuclideanLin_shiftBlock_apply hSymm]
  have hsub : (⟨-(-s.1), hSymm (-s.1) (hSymm s.1 s.2)⟩ : S) = s := Subtype.ext (neg_neg s.1)
  rw [hsub, mul_neg, neg_neg, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one, one_mul]

private lemma toEuclideanLin_shiftBlock_isSymmetric {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (j : ZMod p) :
    (Matrix.toEuclideanLin (shiftBlock p S j)).IsSymmetric :=
  (Matrix.isSymmetric_toEuclideanLin_iff (A := shiftBlock p S j)).mpr
    (shiftBlock_conjTranspose hSymm j)

private lemma toEuclideanLin_walkBlock_eq_neg_shiftBlock_of_ortho {p : ℕ} [NeZero p]
    {S : Finset (ZMod p)} (j : ZMod p) {x : EuclideanSpace ℂ S}
    (hx : inner ℂ (ketVPlus p S) x = 0) :
    Matrix.toEuclideanLin (walkBlock p S j) x = -Matrix.toEuclideanLin (shiftBlock p S j) x := by
  rw [toEuclideanLin_walkBlock_eq S j x, hx, mul_zero, zero_smul, zero_sub, map_neg]

private lemma trace_walkBlock_eq {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (j : ZMod p) :
    Matrix.trace (walkBlock p S j) = 2 * circulantAdjEig p S j / (S.card : ℂ) := by
  rw [Matrix.trace]
  have hdiag : ∀ s : S,
      walkBlock p S j s s = (2 / (S.card : ℂ)) * ZMod.stdAddChar (-(j * s.1)) := by
    intro s
    rw [walkBlock_apply]
    let t₀ : S := ⟨-s.1, hS.2 s.1 s.2⟩
    rw [Finset.sum_eq_single t₀
      (fun t _ ht ↦ by
        have hne : s.1 ≠ -t.1 := fun h ↦ ht (Subtype.ext (neg_eq_iff_eq_neg.mpr h).symm)
        rw [shiftBlock_apply, ite_eq_right hne, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have ht₀_ne : t₀ ≠ s := fun h ↦
      neg_ne_self_of_isSymmLoopless hp2 hS s.2 (congrArg Subtype.val h)
    rw [shiftBlock_apply, ite_eq_left (by simp [t₀]), groverCoinMatrix_apply,
      ite_eq_right ht₀_ne, sub_zero, mul_neg, mul_comm]
  simp_rw [Matrix.diag_apply, hdiag, ← Finset.mul_sum,
    Finset.sum_coe_sort S (fun s ↦ (ZMod.stdAddChar (-(j * s)) : ℂ))]
  have hsum : (∑ s ∈ S, (ZMod.stdAddChar (-(j * s)) : ℂ)) = circulantAdjEig p S j := by
    rw [circulantAdjEig_def]
    refine Finset.sum_bij (fun s _ ↦ -s) (fun s hs ↦ hS.2 s hs)
      (fun s₁ _ s₂ _ h ↦ neg_inj.mp h) (fun s hs ↦ ⟨-s, hS.2 s hs, neg_neg s⟩)
      (fun s _ ↦ by rw [mul_neg])
  rw [hsum, div_mul_eq_mul_div]

private lemma abs_real_fourier_lt_one {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {S : Finset (ZMod p)} (hS : IsSymmLoopless p S) (hSne : S.Nonempty)
    {j : ZMod p} (hj : j ≠ 0) {c : ℝ}
    (hc : (c : ℂ) = circulantAdjEig p S j / (S.card : ℂ)) :
    c ^ 2 < 1 := by
  let E := EuclideanSpace ℂ S
  let Slin : E →ₗ[ℂ] E := Matrix.toEuclideanLin (shiftBlock p S j)
  let e₀ : E := ketVPlus p S
  let w : E := Slin e₀
  have he₀_norm : inner ℂ e₀ e₀ = 1 := inner_ketVPlus_self hSne
  have hw_norm : inner ℂ w w = 1 := by
    dsimp only [w]
    rw [(toEuclideanLin_shiftBlock_isSymmetric hS.2 j) e₀ (Slin e₀),
      toEuclideanLin_shiftBlock_sq hS.2 j e₀, he₀_norm]
  have he₀w : inner ℂ e₀ w = (c : ℂ) := by
    dsimp only [e₀, w, Slin]
    rw [inner_ketVPlus_shiftBlock_ketVPlus hS.2 j, hc]
  have hwe₀ : inner ℂ w e₀ = (c : ℂ) := by
    rw [← inner_conj_symm, he₀w, Complex.conj_ofReal]
  have hdiff_self : inner ℂ (w - (c : ℂ) • e₀) (w - (c : ℂ) • e₀) = ((1 - c ^ 2 : ℝ) : ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, hw_norm, he₀w, hwe₀, he₀_norm]
    push_cast
    ring
  have hnonneg : 0 ≤ 1 - c ^ 2 := by
    have h0 : (0 : ℝ) ≤ RCLike.re (inner ℂ (w - (c : ℂ) • e₀) (w - (c : ℂ) • e₀)) :=
      inner_self_nonneg
    rw [hdiff_self] at h0
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using h0
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · exfalso
    have hc2 : c ^ 2 = 1 := by linarith
    have hzero : w - (c : ℂ) • e₀ = 0 := inner_self_eq_zero.mp (by rw [hdiff_self, ← h0]; simp)
    have hw_eq : w = (c : ℂ) • e₀ := sub_eq_zero.mp hzero
    have hcard_pos : 0 < S.card := hSne.card_pos
    obtain ⟨s, hs⟩ := hSne
    have hs_comp := congrArg (fun x : E ↦ x ⟨s, hs⟩) hw_eq
    change w ⟨s, hs⟩ = ((c : ℂ) • e₀) ⟨s, hs⟩ at hs_comp
    rw [PiLp.smul_apply, smul_eq_mul] at hs_comp
    dsimp only [w, Slin, e₀] at hs_comp
    rw [toEuclideanLin_shiftBlock_apply hS.2, ketVPlus_apply, ketVPlus_apply] at hs_comp
    have hsqrt_ne : ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ ≠ 0 := by
      apply inv_ne_zero
      rw [Complex.ofReal_ne_zero]
      exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hcard_pos)).ne'
    have hchar : (ZMod.stdAddChar (-(j * s)) : ℂ) = c := mul_right_cancel₀ hsqrt_ne hs_comp
    have hne0 : (-(j * s) : ZMod p) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hj (fun h0 ↦ hS.1 (h0 ▸ hs)))
    rcases sq_eq_one_iff.mp hc2 with hc1 | hc1
    · exact stdAddChar_ne_one_of_ne_zero hne0 (hchar.trans (by rw [hc1, Complex.ofReal_one]))
    · have hpow := stdAddChar_pow_eq_one (-(j * s))
      rw [hchar, hc1, Complex.ofReal_neg, Complex.ofReal_one, hp_odd.neg_one_pow] at hpow
      norm_num at hpow
  · linarith

/-- For a prime `p` and symmetric loopless `S : Finset (ZMod p)` with `2 ≤ S.card`, the
normalized Fourier coefficient `circulantAdjEig p S j / S.card` never equals `-1`. -/
theorem circulantAdjEig_div_card_ne_neg_one {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) (j : ZMod p) :
    circulantAdjEig p S j / (S.card : ℂ) ≠ -1 := by
  have hp2 : 2 < p := three_le_prime_of_isSymmLoopless hS hk
  have hp_odd : Odd p := Nat.Prime.odd_of_ne_two Fact.out (by omega)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hj : j = 0
  · subst hj
    have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
    rw [circulantAdjEig_zero, div_self hcard_ne]
    norm_num
  · intro hneg1
    have hc : ((-1 : ℝ) : ℂ) = circulantAdjEig p S j / (S.card : ℂ) := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hneg1.symm
    have hlt : (-1 : ℝ) ^ 2 < 1 := abs_real_fourier_lt_one hp_odd hS hSne hj hc
    norm_num at hlt

/-- For a prime `p` and symmetric loopless `S : Finset (ZMod p)` with `2 ≤ S.card`, the
normalized Fourier coefficient `circulantAdjEig p S j / S.card` is distinct from `±1` if and only
if `j ≠ 0`. -/
theorem circulantAdjEig_div_card_ne_pm_one_iff {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) (j : ZMod p) :
    circulantAdjEig p S j / (S.card : ℂ) ≠ 1 ∧ circulantAdjEig p S j / (S.card : ℂ) ≠ -1 ↔
      j ≠ 0 := by
  constructor
  · rintro ⟨hc1, _⟩ rfl
    have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [circulantAdjEig_zero, div_self hcard_ne] at hc1
    exact hc1 rfl
  · intro hj
    refine ⟨?_, circulantAdjEig_div_card_ne_neg_one hS hk j⟩
    intro hc1
    have hp2 : 2 < p := three_le_prime_of_isSymmLoopless hS hk
    have hp_odd : Odd p := Nat.Prime.odd_of_ne_two Fact.out (by omega)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hc : ((1 : ℝ) : ℂ) = circulantAdjEig p S j / (S.card : ℂ) := by
      simpa only [Complex.ofReal_one] using hc1.symm
    have hlt : (1 : ℝ) ^ 2 < 1 := abs_real_fourier_lt_one hp_odd hS hSne hj hc
    norm_num at hlt

end WalkBlockHelpers

/-! ### 2. Explicit Formula for `χ_q(U_G^(j))` -/

section ExplicitFormula

private lemma charpoly_of_orthonormal_eigenbasis {S : Type*} [Fintype S] [DecidableEq S]
    {ι : Type*} [Fintype ι] (M : Matrix S S ℂ)
    {v : ι → EuclideanSpace ℂ S} (hv : Orthonormal ℂ v)
    (hcard : Fintype.card ι = Module.finrank ℂ (EuclideanSpace ℂ S))
    (μ : ι → ℂ) (heig : ∀ i : ι, Matrix.toEuclideanLin M (v i) = μ i • v i) :
    M.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (μ i)) := by
  classical
  let B : OrthonormalBasis ι ℂ (EuclideanSpace ℂ S) :=
    OrthonormalBasis.mk hv
      (Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hv.linearIndependent, hcard])).ge
  have hB : ⇑B = v := OrthonormalBasis.coe_mk hv _
  have hM : M.charpoly = (Matrix.toEuclideanLin M).charpoly := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.charpoly_toLin M (EuclideanSpace.basisFun S ℂ).toBasis]
  rw [hM, ← LinearMap.charpoly_toMatrix (Matrix.toEuclideanLin M) B.toBasis]
  have hdiag : LinearMap.toMatrix B.toBasis B.toBasis (Matrix.toEuclideanLin M) =
      Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hB, heig j, map_smul, ← hB,
      ← OrthonormalBasis.coe_toBasis, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [hdiag, Matrix.charpoly_diagonal]

private lemma trace_of_orthonormal_eigenbasis {S : Type*} [Fintype S] [DecidableEq S]
    {ι : Type*} [Fintype ι] (M : Matrix S S ℂ)
    {v : ι → EuclideanSpace ℂ S} (hv : Orthonormal ℂ v)
    (hcard : Fintype.card ι = Module.finrank ℂ (EuclideanSpace ℂ S))
    (μ : ι → ℂ) (heig : ∀ i : ι, Matrix.toEuclideanLin M (v i) = μ i • v i) :
    Matrix.trace M = ∑ i : ι, μ i := by
  classical
  let B : OrthonormalBasis ι ℂ (EuclideanSpace ℂ S) :=
    OrthonormalBasis.mk hv
      (Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hv.linearIndependent, hcard])).ge
  have hB : ⇑B = v := OrthonormalBasis.coe_mk hv _
  have hM : M.trace = LinearMap.trace ℂ (EuclideanSpace ℂ S) (Matrix.toEuclideanLin M) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.trace_toLin_eq M (EuclideanSpace.basisFun S ℂ).toBasis]
  rw [hM, LinearMap.trace_eq_matrix_trace ℂ B.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hB, heig i,
    map_smul, ← hB, ← OrthonormalBasis.coe_toBasis, Module.Basis.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_eq_same]

private lemma exists_ortho_involution_eigenbasis {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (j : ZMod p)
    (W : Submodule ℂ (EuclideanSpace ℂ S))
    (hvplus : ketVPlus p S ∈ W)
    (hWinv : ∀ x ∈ W, Matrix.toEuclideanLin (shiftBlock p S j) x ∈ W) :
    let nPerp := Module.finrank ℂ Wᗮ
    ∃ (bPerp : OrthonormalBasis (Fin nPerp) ℂ Wᗮ) (ε : Fin nPerp → ℝ),
      (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m, Matrix.toEuclideanLin (walkBlock p S j) (bPerp m : EuclideanSpace ℂ S) =
        (-ε m : ℂ) • (bPerp m : EuclideanSpace ℂ S) := by
  intro nPerp
  let Slin := Matrix.toEuclideanLin (shiftBlock p S j)
  have hSsymm : Slin.IsSymmetric := toEuclideanLin_shiftBlock_isSymmetric hSymm j
  have hWperp_inv : ∀ ⦃x : EuclideanSpace ℂ S⦄, x ∈ Wᗮ → Slin x ∈ Wᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy
    rw [← inner_conj_symm, hSsymm x y, inner_conj_symm]
    exact hx (Slin y) (hWinv y hy)
  let Sperp : Wᗮ →ₗ[ℂ] Wᗮ := Slin.restrict hWperp_inv
  have hSperp_symm : Sperp.IsSymmetric := fun x y ↦ hSsymm (x : EuclideanSpace ℂ S) y
  let bPerp := hSperp_symm.eigenvectorBasis (n := nPerp) rfl
  let ε : Fin nPerp → ℝ := hSperp_symm.eigenvalues (n := nPerp) rfl
  have hS_eig : ∀ m : Fin nPerp,
      Slin (bPerp m : EuclideanSpace ℂ S) = (ε m : ℂ) • (bPerp m : EuclideanSpace ℂ S) :=
    fun m ↦ congrArg Subtype.val (hSperp_symm.apply_eigenvectorBasis (n := nPerp) rfl m)
  have hε : ∀ m : Fin nPerp, ε m = 1 ∨ ε m = -1 := fun m ↦ by
    have hsq : ((ε m : ℂ) * (ε m : ℂ)) • (bPerp m : EuclideanSpace ℂ S) =
        (1 : ℂ) • (bPerp m : EuclideanSpace ℂ S) := by
      calc ((ε m : ℂ) * (ε m : ℂ)) • (bPerp m : EuclideanSpace ℂ S)
          = (ε m : ℂ) • ((ε m : ℂ) • (bPerp m : EuclideanSpace ℂ S)) := by rw [smul_smul]
        _ = (ε m : ℂ) • Slin (bPerp m : EuclideanSpace ℂ S) := by rw [← hS_eig m]
        _ = Slin ((ε m : ℂ) • (bPerp m : EuclideanSpace ℂ S)) :=
              (LinearMap.map_smul Slin _ _).symm
        _ = Slin (Slin (bPerp m : EuclideanSpace ℂ S)) := by rw [← hS_eig m]
        _ = (bPerp m : EuclideanSpace ℂ S) := toEuclideanLin_shiftBlock_sq hSymm j _
        _ = (1 : ℂ) • (bPerp m : EuclideanSpace ℂ S) := (one_smul _ _).symm
    have hne0 : (bPerp m : EuclideanSpace ℂ S) ≠ 0 :=
      fun h0 ↦ (bPerp.orthonormal.ne_zero m) (Subtype.ext h0)
    have hceq : (ε m : ℂ) * (ε m : ℂ) = 1 := smul_left_injective ℂ hne0 hsq
    have hreq : ε m ^ 2 = 1 := by
      rw [sq]
      exact_mod_cast hceq
    exact sq_eq_one_iff.mp hreq
  refine ⟨bPerp, ε, hε, fun m ↦ ?_⟩
  have horth : inner ℂ (ketVPlus p S) (bPerp m : EuclideanSpace ℂ S) = 0 :=
    (bPerp m).2 (ketVPlus p S) hvplus
  rw [toEuclideanLin_walkBlock_eq_neg_shiftBlock_of_ortho j horth]
  change -Slin (bPerp m : EuclideanSpace ℂ S) = _
  rw [hS_eig m, ← neg_smul]

private lemma inv_sqrt_two_mul_self_c :
    starRingEnd ℂ (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
  rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma prod_pm_one_of_sign {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ m, ε m = 1 ∨ ε m = -1) :
    (∏ m : Fin n, (Polynomial.X - Polynomial.C ((-ε m : ℝ) : ℂ))) =
      (Polynomial.X - 1) ^ (Finset.univ.filter fun m : Fin n ↦ -ε m = 1).card *
        (Polynomial.X + 1) ^ (Finset.univ.filter fun m : Fin n ↦ -ε m = -1).card := by
  classical
  let sPos := Finset.univ.filter fun m : Fin n ↦ -ε m = 1
  let sNeg := Finset.univ.filter fun m : Fin n ↦ -ε m = -1
  have hdisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_filter]
    intro m _ h1 h2
    linarith
  have hunion : sPos ∪ sNeg = Finset.univ := by
    ext m
    simp only [sPos, sNeg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases hε m with hm | hm
    · exact Or.inr (by rw [hm])
    · exact Or.inl (by rw [hm, neg_neg])
  have hp1 : (∏ m ∈ sPos, (Polynomial.X - Polynomial.C ((-ε m : ℝ) : ℂ))) =
      (Polynomial.X - 1) ^ sPos.card := by
    rw [Finset.prod_congr rfl fun m hm ↦ ?_, Finset.prod_const]
    have hm1 : (-ε m : ℝ) = 1 := (Finset.mem_filter.mp hm).2
    rw [hm1, Complex.ofReal_one, map_one]
  have hp2 : (∏ m ∈ sNeg, (Polynomial.X - Polynomial.C ((-ε m : ℝ) : ℂ))) =
      (Polynomial.X + 1) ^ sNeg.card := by
    rw [Finset.prod_congr rfl fun m hm ↦ ?_, Finset.prod_const]
    have hm1 : (-ε m : ℝ) = -1 := (Finset.mem_filter.mp hm).2
    rw [hm1, Complex.ofReal_neg, Complex.ofReal_one, map_neg, map_one, sub_neg_eq_add]
  calc (∏ m : Fin n, (Polynomial.X - Polynomial.C ((-ε m : ℝ) : ℂ)))
      = (∏ m ∈ sPos ∪ sNeg, (Polynomial.X - Polynomial.C ((-ε m : ℝ) : ℂ))) := by rw [← hunion]
    _ = (∏ m ∈ sPos, (Polynomial.X - Polynomial.C ((-ε m : ℝ) : ℂ))) *
          (∏ m ∈ sNeg, (Polynomial.X - Polynomial.C ((-ε m : ℝ) : ℂ))) := Finset.prod_union hdisj
    _ = (Polynomial.X - 1) ^ sPos.card * (Polynomial.X + 1) ^ sNeg.card := by rw [hp1, hp2]

private lemma card_sign_filter_eq {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ m, ε m = 1 ∨ ε m = -1) :
    (Finset.univ.filter fun m : Fin n ↦ -ε m = 1).card +
        (Finset.univ.filter fun m : Fin n ↦ -ε m = -1).card = n ∧
      ((Finset.univ.filter fun m : Fin n ↦ -ε m = -1).card : ℝ) -
        ((Finset.univ.filter fun m : Fin n ↦ -ε m = 1).card : ℝ) = ∑ m : Fin n, ε m := by
  classical
  let sPos := Finset.univ.filter fun m : Fin n ↦ -ε m = 1
  let sNeg := Finset.univ.filter fun m : Fin n ↦ -ε m = -1
  have hdisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_filter]
    intro m _ h1 h2
    linarith
  have hunion : sPos ∪ sNeg = Finset.univ := by
    ext m
    simp only [sPos, sNeg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases hε m with hm | hm
    · exact Or.inr (by rw [hm])
    · exact Or.inl (by rw [hm, neg_neg])
  have hcard_sum : sPos.card + sNeg.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have h1 : (∑ m ∈ sPos, ε m) = -(sPos.card : ℝ) := by
    rw [Finset.sum_congr rfl fun m hm ↦ show ε m = -1 by linarith [(Finset.mem_filter.mp hm).2],
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have h2 : (∑ m ∈ sNeg, ε m) = (sNeg.card : ℝ) := by
    rw [Finset.sum_congr rfl fun m hm ↦ show ε m = 1 by linarith [(Finset.mem_filter.mp hm).2],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have htot : (∑ m : Fin n, ε m) = (∑ m ∈ sPos, ε m) + ∑ m ∈ sNeg, ε m := by
    rw [← hunion, Finset.sum_union hdisj]
  exact ⟨hcard_sum, by linarith⟩

private lemma quad_factor_pair_eq (c s : ℝ) (hs2 : s ^ 2 = 1 - c ^ 2) :
    (Polynomial.X - Polynomial.C ((c : ℂ) + Complex.I * s)) *
      (Polynomial.X - Polynomial.C ((c : ℂ) - Complex.I * s)) =
      Polynomial.X ^ 2 - Polynomial.C (2 * (c : ℂ)) * Polynomial.X + 1 := by
  have hs2c : (s : ℂ) ^ 2 = 1 - (c : ℂ) ^ 2 := by exact_mod_cast hs2
  have hprod : ((c : ℂ) + Complex.I * s) * ((c : ℂ) - Complex.I * s) = 1 := by
    calc ((c : ℂ) + Complex.I * s) * ((c : ℂ) - Complex.I * s)
        = (c : ℂ) ^ 2 - Complex.I ^ 2 * (s : ℂ) ^ 2 := by ring
      _ = (c : ℂ) ^ 2 - (-1) * (1 - (c : ℂ) ^ 2) := by rw [Complex.I_sq, hs2c]
      _ = 1 := by ring
  have hsum : ((c : ℂ) + Complex.I * s) + ((c : ℂ) - Complex.I * s) = 2 * (c : ℂ) := by ring
  calc (Polynomial.X - Polynomial.C ((c : ℂ) + Complex.I * s)) *
        (Polynomial.X - Polynomial.C ((c : ℂ) - Complex.I * s))
      = Polynomial.X ^ 2 -
          (Polynomial.C ((c : ℂ) + Complex.I * s) +
            Polynomial.C ((c : ℂ) - Complex.I * s)) * Polynomial.X +
          Polynomial.C ((c : ℂ) + Complex.I * s) *
            Polynomial.C ((c : ℂ) - Complex.I * s) := by ring
    _ = Polynomial.X ^ 2 -
          Polynomial.C (((c : ℂ) + Complex.I * s) + ((c : ℂ) - Complex.I * s)) * Polynomial.X +
          Polynomial.C (((c : ℂ) + Complex.I * s) * ((c : ℂ) - Complex.I * s)) := by
        rw [← map_add, ← map_mul]
    _ = Polynomial.X ^ 2 - Polynomial.C (2 * (c : ℂ)) * Polynomial.X + 1 := by
        rw [hsum, hprod, map_one]

private lemma inner_plane_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e₀ e₁ : E} (h00 : inner ℂ e₀ e₀ = 1) (h01 : inner ℂ e₀ e₁ = 0)
    (h10 : inner ℂ e₁ e₀ = 0) (h11 : inner ℂ e₁ e₁ = 1) (α β : ℂ) :
    inner ℂ (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (e₀ + α • e₁))
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (e₀ + β • e₁)) =
      (1 + starRingEnd ℂ α * β) / 2 := by
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, inv_sqrt_two_mul_self_c,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, h00, h01, h10, h11]
  ring

private lemma exists_invariant_plane_eigenbasis {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) {j : ZMod p} (hj : j ≠ 0)
    {c : ℝ} (hc_coe : (c : ℂ) = circulantAdjEig p S j / (S.card : ℂ)) :
    let E := EuclideanSpace ℂ S
    let s : ℝ := Real.sqrt (1 - c ^ 2)
    ∃ (W : Submodule ℂ E) (vPair : Bool → E),
      ketVPlus p S ∈ W ∧
      (∀ x ∈ W, Matrix.toEuclideanLin (shiftBlock p S j) x ∈ W) ∧
      Module.finrank ℂ W = 2 ∧
      Orthonormal ℂ vPair ∧
      (∀ b, vPair b ∈ W) ∧
      (∀ b, Matrix.toEuclideanLin (walkBlock p S j) (vPair b) =
        (if b then (c : ℂ) + Complex.I * s else (c : ℂ) - Complex.I * s) • vPair b) := by
  intro E s
  have hp2 : 2 < p := three_le_prime_of_isSymmLoopless hS hk
  have hp_odd : Odd p := Nat.Prime.odd_of_ne_two Fact.out (by omega)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let Slin : E →ₗ[ℂ] E := Matrix.toEuclideanLin (shiftBlock p S j)
  let Ulin : E →ₗ[ℂ] E := Matrix.toEuclideanLin (walkBlock p S j)
  let e₀ : E := ketVPlus p S
  let w : E := Slin e₀
  have he₀_norm : inner ℂ e₀ e₀ = 1 := inner_ketVPlus_self hSne
  have he₀w : inner ℂ e₀ w = (c : ℂ) := by
    dsimp only [e₀, w, Slin]
    rw [inner_ketVPlus_shiftBlock_ketVPlus hS.2 j, hc_coe]
  have hwe₀ : inner ℂ w e₀ = (c : ℂ) := by
    rw [← inner_conj_symm, he₀w, Complex.conj_ofReal]
  have hw_norm : inner ℂ w w = 1 := by
    dsimp only [w]
    rw [(toEuclideanLin_shiftBlock_isSymmetric hS.2 j) e₀ (Slin e₀),
      toEuclideanLin_shiftBlock_sq hS.2 j e₀, he₀_norm]
  have hc_sq_lt : c ^ 2 < 1 := abs_real_fourier_lt_one hp_odd hS hSne hj hc_coe
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  let e₁ : E := (s⁻¹ : ℂ) • (w - (c : ℂ) • e₀)
  have he₁_norm : inner ℂ e₁ e₁ = 1 := by
    dsimp only [e₁]
    rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, hw_norm, he₀w, hwe₀, he₀_norm]
    have hs2c : (s : ℂ) * (s : ℂ) = 1 - (c : ℂ) ^ 2 := by
      rw [← sq]
      exact_mod_cast hs_sq
    field_simp [hsne]
    linear_combination -hs2c
  have he₀e₁ : inner ℂ e₀ e₁ = 0 := by
    dsimp only [e₁]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, he₀w, he₀_norm]
    simp
  have he₁e₀ : inner ℂ e₁ e₀ = 0 := by
    rw [← inner_conj_symm, he₀e₁, map_zero]
  have hUe₀ : Ulin e₀ = (c : ℂ) • e₀ + (s : ℂ) • e₁ := by
    dsimp only [Ulin]
    rw [toEuclideanLin_walkBlock_eq S j e₀]
    change Slin ((2 * inner ℂ e₀ e₀) • e₀ - e₀) = _
    rw [he₀_norm, mul_one, two_smul, add_sub_cancel_right]
    change w = (c : ℂ) • e₀ + (s : ℂ) • ((s⁻¹ : ℂ) • (w - (c : ℂ) • e₀))
    rw [smul_smul, mul_inv_cancel₀ hsne, one_smul, add_sub_cancel]
  have hUe₁ : Ulin e₁ = (-s : ℂ) • e₀ + (c : ℂ) • e₁ := by
    dsimp only [Ulin]
    rw [toEuclideanLin_walkBlock_eq_neg_shiftBlock_of_ortho j he₀e₁]
    change -Slin ((s⁻¹ : ℂ) • (w - (c : ℂ) • e₀)) = _
    rw [map_smul, map_sub, map_smul, show Slin w = e₀ from toEuclideanLin_shiftBlock_sq hS.2 j e₀]
    apply smul_right_injective E hsne
    simp only [e₁, smul_add, smul_smul, smul_neg]
    have hinv : (s : ℂ) * (s⁻¹ : ℂ) = 1 := mul_inv_cancel₀ hsne
    have hcomm : (s : ℂ) * ((c : ℂ) * (s⁻¹ : ℂ)) = (c : ℂ) := by
      calc (s : ℂ) * ((c : ℂ) * (s⁻¹ : ℂ)) = (c : ℂ) * ((s : ℂ) * (s⁻¹ : ℂ)) := by ring
        _ = (c : ℂ) := by rw [hinv, mul_one]
    have hs2c : (s : ℂ) ^ 2 = 1 - (c : ℂ) ^ 2 := by exact_mod_cast hs_sq
    rw [hinv, hcomm, one_smul]
    change -(e₀ - (c : ℂ) • w) = ((s : ℂ) * -(s : ℂ)) • e₀ + (c : ℂ) • (w - (c : ℂ) • e₀)
    rw [mul_neg, ← sq, hs2c]
    module
  let W : Submodule ℂ E := Submodule.span ℂ ({e₀, w} : Set E)
  have hvplus_mem : e₀ ∈ W := Submodule.subset_span (Set.mem_insert e₀ {w})
  have hw_mem : w ∈ W := Submodule.subset_span (Set.mem_insert_of_mem e₀ rfl)
  have he₁_mem : e₁ ∈ W := W.smul_mem _ (W.sub_mem hw_mem (W.smul_mem _ hvplus_mem))
  have hWinv : ∀ x ∈ W, Slin x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact hw_mem
      · rw [toEuclideanLin_shiftBlock_sq hS.2 j e₀]; exact hvplus_mem
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact W.smul_mem r ha
  have hliW : LinearIndependent ℂ (fun b : Bool ↦ if b then e₀ else e₁) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf b
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at hf
    cases b
    · have hi := congrArg (fun x : E ↦ inner ℂ e₁ x) hf
      rw [inner_add_right, inner_smul_right, inner_smul_right, he₁e₀, he₁_norm, inner_zero_right,
        mul_zero, zero_add, mul_one] at hi
      exact hi
    · have hi := congrArg (fun x : E ↦ inner ℂ e₀ x) hf
      rw [inner_add_right, inner_smul_right, inner_smul_right, he₀_norm, he₀e₁, inner_zero_right,
        mul_one, mul_zero, add_zero] at hi
      exact hi
  have hW_span : Submodule.span ℂ (Set.range (fun b : Bool ↦ if b then e₀ else e₁)) = W := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le, Set.range_subset_iff]
      intro b; cases b <;> [exact he₁_mem; exact hvplus_mem]
    · rw [Submodule.span_le]
      rintro y (rfl | rfl)
      · exact Submodule.subset_span ⟨true, rfl⟩
      · have hw_eq : w = (c : ℂ) • e₀ + (s : ℂ) • e₁ := by
          dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hsne, one_smul, add_sub_cancel]
        rw [hw_eq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨true, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨false, rfl⟩))
  have hW_dim : Module.finrank ℂ W = 2 := by
    rw [← hW_span, finrank_span_eq_card hliW, Fintype.card_bool]
  let c2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let uPlus : E := c2 • (e₀ - Complex.I • e₁)
  let uMinus : E := c2 • (e₀ + Complex.I • e₁)
  have huPlus_eq : uPlus = c2 • (e₀ + (-Complex.I) • e₁) := by
    dsimp only [uPlus]
    rw [neg_smul, sub_eq_add_neg]
  have huPlus_norm : inner ℂ uPlus uPlus = 1 := by
    rw [huPlus_eq, inner_plane_pair he₀_norm he₀e₁ he₁e₀ he₁_norm (-Complex.I) (-Complex.I),
      map_neg, Complex.conj_I, neg_neg, mul_neg, Complex.I_mul_I]
    norm_num
  have huMinus_norm : inner ℂ uMinus uMinus = 1 := by
    dsimp only [uMinus]
    rw [inner_plane_pair he₀_norm he₀e₁ he₁e₀ he₁_norm Complex.I Complex.I, Complex.conj_I,
      neg_mul, Complex.I_mul_I]
    norm_num
  have huPlus_uMinus : inner ℂ uPlus uMinus = 0 := by
    rw [huPlus_eq]
    dsimp only [uMinus]
    rw [inner_plane_pair he₀_norm he₀e₁ he₁e₀ he₁_norm (-Complex.I) Complex.I,
      map_neg, Complex.conj_I, neg_neg, Complex.I_mul_I]
    norm_num
  have huPlus_eig : Ulin uPlus = ((c : ℂ) + Complex.I * (s : ℂ)) • uPlus := by
    dsimp only [uPlus]
    rw [map_smul, map_sub, map_smul, hUe₀, hUe₁]
    have hL : c2 • (((c : ℂ) • e₀ + (s : ℂ) • e₁) -
          Complex.I • ((-s : ℂ) • e₀ + (c : ℂ) • e₁)) =
        (c2 * ((c : ℂ) + Complex.I * (s : ℂ))) • e₀ +
          (c2 * ((s : ℂ) - Complex.I * (c : ℂ))) • e₁ := by
      module
    have hs_eq : -(((c : ℂ) + Complex.I * (s : ℂ)) * (c2 * Complex.I)) =
        c2 * ((s : ℂ) - Complex.I * (c : ℂ)) := by
      calc -(((c : ℂ) + Complex.I * (s : ℂ)) * (c2 * Complex.I))
          = c2 * (-Complex.I * (c : ℂ) - Complex.I ^ 2 * (s : ℂ)) := by ring
        _ = c2 * ((s : ℂ) - Complex.I * (c : ℂ)) := by rw [Complex.I_sq]; ring
    have hR : ((c : ℂ) + Complex.I * (s : ℂ)) • (c2 • (e₀ - Complex.I • e₁)) =
        (c2 * ((c : ℂ) + Complex.I * (s : ℂ))) • e₀ +
          (c2 * ((s : ℂ) - Complex.I * (c : ℂ))) • e₁ := by
      calc ((c : ℂ) + Complex.I * (s : ℂ)) • (c2 • (e₀ - Complex.I • e₁))
          = (((c : ℂ) + Complex.I * (s : ℂ)) * c2) • e₀ +
              (-(((c : ℂ) + Complex.I * (s : ℂ)) * (c2 * Complex.I))) • e₁ := by module
        _ = (c2 * ((c : ℂ) + Complex.I * (s : ℂ))) • e₀ +
              (c2 * ((s : ℂ) - Complex.I * (c : ℂ))) • e₁ := by
            rw [mul_comm ((c : ℂ) + Complex.I * (s : ℂ)) c2, hs_eq]
    exact hL.trans hR.symm
  have huMinus_eig : Ulin uMinus = ((c : ℂ) - Complex.I * (s : ℂ)) • uMinus := by
    dsimp only [uMinus]
    rw [map_smul, map_add, map_smul, hUe₀, hUe₁]
    have hL : c2 • (((c : ℂ) • e₀ + (s : ℂ) • e₁) +
          Complex.I • ((-s : ℂ) • e₀ + (c : ℂ) • e₁)) =
        (c2 * ((c : ℂ) - Complex.I * (s : ℂ))) • e₀ +
          (c2 * ((s : ℂ) + Complex.I * (c : ℂ))) • e₁ := by
      module
    have hs_eq : ((c : ℂ) - Complex.I * (s : ℂ)) * (c2 * Complex.I) =
        c2 * ((s : ℂ) + Complex.I * (c : ℂ)) := by
      calc ((c : ℂ) - Complex.I * (s : ℂ)) * (c2 * Complex.I)
          = c2 * (Complex.I * (c : ℂ) - Complex.I ^ 2 * (s : ℂ)) := by ring
        _ = c2 * ((s : ℂ) + Complex.I * (c : ℂ)) := by rw [Complex.I_sq]; ring
    have hR : ((c : ℂ) - Complex.I * (s : ℂ)) • (c2 • (e₀ + Complex.I • e₁)) =
        (c2 * ((c : ℂ) - Complex.I * (s : ℂ))) • e₀ +
          (c2 * ((s : ℂ) + Complex.I * (c : ℂ))) • e₁ := by
      calc ((c : ℂ) - Complex.I * (s : ℂ)) • (c2 • (e₀ + Complex.I • e₁))
          = (((c : ℂ) - Complex.I * (s : ℂ)) * c2) • e₀ +
              (((c : ℂ) - Complex.I * (s : ℂ)) * (c2 * Complex.I)) • e₁ := by module
        _ = (c2 * ((c : ℂ) - Complex.I * (s : ℂ))) • e₀ +
              (c2 * ((s : ℂ) + Complex.I * (c : ℂ))) • e₁ := by
            rw [mul_comm ((c : ℂ) - Complex.I * (s : ℂ)) c2, hs_eq]
    exact hL.trans hR.symm
  let vPair : Bool → E := fun b ↦ if b then uPlus else uMinus
  refine ⟨W, vPair, hvplus_mem, hWinv, hW_dim, ⟨fun b ↦ ?_, fun b₁ b₂ hne ↦ ?_⟩, fun b ↦ ?_,
    fun b ↦ ?_⟩
  · cases b <;> [exact norm_eq_one_of_inner_eq_one huMinus_norm;
      exact norm_eq_one_of_inner_eq_one huPlus_norm]
  · cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · simp only [vPair, ↓reduceIte, Bool.false_eq_true]
      rw [← inner_conj_symm, huPlus_uMinus, map_zero]
    · exact huPlus_uMinus
    · exact absurd rfl hne
  · cases b
    · exact W.smul_mem _ (W.add_mem hvplus_mem (W.smul_mem _ he₁_mem))
    · exact W.smul_mem _ (W.sub_mem hvplus_mem (W.smul_mem _ he₁_mem))
  · cases b <;> [exact huMinus_eig; exact huPlus_eig]

/-- For a prime `p`, symmetric loopless `S : Finset (ZMod p)` with `2 ≤ S.card`, and any `j ≠ 0`,
`(walkBlock p S j).charpoly` equals
`(X - 1) ^ ((S.card - 2) / 2) * (X + 1) ^ ((S.card - 2) / 2) *`
`(X ^ 2 - C (2 * circulantAdjEig p S j / S.card) * X + 1)`. -/
theorem charpoly_walkBlock {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) {j : ZMod p} (hj : j ≠ 0) :
    (walkBlock p S j).charpoly =
      (Polynomial.X - 1) ^ ((S.card - 2) / 2) * (Polynomial.X + 1) ^ ((S.card - 2) / 2) *
        (Polynomial.X ^ 2 -
          Polynomial.C (2 * circulantAdjEig p S j / (S.card : ℂ)) * Polynomial.X + 1) := by
  classical
  have hp2 : 2 < p := three_le_prime_of_isSymmLoopless hS hk
  have hp_odd : Odd p := Nat.Prime.odd_of_ne_two Fact.out (by omega)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let E := EuclideanSpace ℂ S
  let Ulin : E →ₗ[ℂ] E := Matrix.toEuclideanLin (walkBlock p S j)
  obtain ⟨rEig, hrEig⟩ := exists_real_circulantAdjEig hS.2 j
  let c : ℝ := rEig / (S.card : ℝ)
  have hc_coe : (c : ℂ) = circulantAdjEig p S j / (S.card : ℂ) := by
    dsimp only [c]
    rw [Complex.ofReal_div, Complex.ofReal_natCast, hrEig]
  have hc_sq_lt : c ^ 2 < 1 := abs_real_fourier_lt_one hp_odd hS hSne hj hc_coe
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  obtain ⟨W, vPair, hvplus_mem, hWinv, hW_dim, hvPair_ortho, hvPair_mem, hvPair_eig⟩ :=
    exists_invariant_plane_eigenbasis hS hk hj hc_coe
  let nPerp := Module.finrank ℂ Wᗮ
  have hnPerp : nPerp = S.card - 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [hW_dim, finrank_euclideanSpace, Fintype.card_coe] at hadd
    omega
  obtain ⟨bPerp, ε, hε, hU_bPerp⟩ := exists_ortho_involution_eigenbasis hS.2 j W hvplus_mem hWinv
  let vPerp : Fin nPerp → E := fun m ↦ (bPerp m : E)
  have hvPerp_ortho : Orthonormal ℂ vPerp :=
    ⟨fun m ↦ bPerp.orthonormal.norm_eq_one m,
     fun m₁ m₂ hm ↦ by
      dsimp only [vPerp]; rw [← Submodule.coe_inner]; exact bPerp.orthonormal.inner_eq_zero hm⟩
  let vAll : Bool ⊕ Fin nPerp → E := Sum.elim vPair vPerp
  have hvAll_ortho : Orthonormal ℂ vAll := by
    refine ⟨fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
    · cases i with
      | inl b => exact hvPair_ortho.norm_eq_one b
      | inr m => exact hvPerp_ortho.norm_eq_one m
    · cases i₁ with
      | inl b₁ => cases i₂ with
        | inl b₂ => exact hvPair_ortho.inner_eq_zero (fun h ↦ hne (congrArg Sum.inl h))
        | inr m₂ => exact (bPerp m₂).2 (vPair b₁) (hvPair_mem b₁)
      | inr m₁ => cases i₂ with
        | inl b₂ =>
          simp only [vAll, Sum.elim_inr, Sum.elim_inl]
          rw [← inner_conj_symm, (bPerp m₁).2 (vPair b₂) (hvPair_mem b₂), map_zero]
        | inr m₂ => exact hvPerp_ortho.inner_eq_zero (fun h ↦ hne (congrArg Sum.inr h))
  have hcardAll : Fintype.card (Bool ⊕ Fin nPerp) = Module.finrank ℂ E := by
    rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, hnPerp, finrank_euclideanSpace,
      Fintype.card_coe]
    omega
  let μAll : Bool ⊕ Fin nPerp → ℂ :=
    Sum.elim (fun b ↦ if b then (c : ℂ) + Complex.I * s else (c : ℂ) - Complex.I * s)
      (fun m ↦ (-ε m : ℂ))
  have heigAll : ∀ i, Ulin (vAll i) = μAll i • vAll i := by
    rintro (b | m)
    · exact hvPair_eig b
    · exact hU_bPerp m
  have htrace_basis : Matrix.trace (walkBlock p S j) = ∑ i, μAll i :=
    trace_of_orthonormal_eigenbasis (walkBlock p S j) hvAll_ortho hcardAll μAll heigAll
  have htrace_std : Matrix.trace (walkBlock p S j) = 2 * (c : ℂ) := by
    rw [trace_walkBlock_eq hp2 hS j, hc_coe]
    ring
  have hsum_eps : ∑ m : Fin nPerp, ε m = 0 := by
    have hsum_c : (∑ i, μAll i) = 2 * (c : ℂ) - ∑ m : Fin nPerp, (ε m : ℂ) := by
      rw [Fintype.sum_sum_type]
      simp only [μAll, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true, Finset.sum_neg_distrib]
      ring
    have hzero : (∑ m : Fin nPerp, (ε m : ℂ)) = 0 := by
      have heq : 2 * (c : ℂ) - ∑ m : Fin nPerp, (ε m : ℂ) = 2 * (c : ℂ) :=
        hsum_c.symm.trans (htrace_basis.symm.trans htrace_std)
      exact sub_eq_zero.mp (by linear_combination -heq)
    exact Complex.ofReal_injective (by simpa using hzero)
  obtain ⟨hcnt_sum, hcnt_diff⟩ := card_sign_filter_eq ε hε
  rw [hsum_eps] at hcnt_diff
  change (Finset.univ.filter fun m ↦ -ε m = 1).card +
      (Finset.univ.filter fun m ↦ -ε m = -1).card = nPerp at hcnt_sum
  rw [hnPerp] at hcnt_sum
  have hceq : (Finset.univ.filter fun m ↦ -ε m = -1).card =
      (Finset.univ.filter fun m ↦ -ε m = 1).card :=
    Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hcnt_diff)
  have hpos_cnt : (Finset.univ.filter fun m ↦ -ε m = 1).card = (S.card - 2) / 2 := by omega
  have hneg_cnt : (Finset.univ.filter fun m ↦ -ε m = -1).card = (S.card - 2) / 2 := by omega
  rw [charpoly_of_orthonormal_eigenbasis (walkBlock p S j) hvAll_ortho hcardAll μAll heigAll,
    Fintype.prod_sum_type]
  simp only [μAll, Sum.elim_inl, Sum.elim_inr, Fintype.prod_bool, ↓reduceIte, Bool.false_eq_true]
  have hprod_perp : (∏ m : Fin nPerp, (Polynomial.X - Polynomial.C (-(ε m : ℂ)))) =
      (Polynomial.X - 1) ^ (Finset.univ.filter fun m ↦ -ε m = 1).card *
        (Polynomial.X + 1) ^ (Finset.univ.filter fun m ↦ -ε m = -1).card := by
    simpa only [Complex.ofReal_neg] using prod_pm_one_of_sign ε hε
  rw [hprod_perp, hpos_cnt, hneg_cnt, quad_factor_pair_eq c s hs_sq, hc_coe,
    show 2 * (circulantAdjEig p S j / (S.card : ℂ)) = 2 * circulantAdjEig p S j / (S.card : ℂ)
      from by ring]
  ring

/-- At `j = 0`, for a prime `p` and symmetric loopless `S : Finset (ZMod p)` with `2 ≤ S.card`,
`(walkBlock p S 0).charpoly` equals `(X - 1) ^ (S.card / 2 + 1) * (X + 1) ^ (S.card / 2 - 1)`. -/
theorem charpoly_walkBlock_zero {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) :
    (walkBlock p S 0).charpoly =
      (Polynomial.X - 1) ^ (S.card / 2 + 1) * (Polynomial.X + 1) ^ (S.card / 2 - 1) := by
  classical
  have hp2 : 2 < p := three_le_prime_of_isSymmLoopless hS hk
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have heven : Even S.card := even_card_of_isSymmLoopless hp2 hS
  let E := EuclideanSpace ℂ S
  let Slin : E →ₗ[ℂ] E := Matrix.toEuclideanLin (shiftBlock p S 0)
  let Ulin : E →ₗ[ℂ] E := Matrix.toEuclideanLin (walkBlock p S 0)
  let e₀ : E := ketVPlus p S
  have he₀_norm : inner ℂ e₀ e₀ = 1 := inner_ketVPlus_self hSne
  have hSe₀ : Slin e₀ = e₀ := by
    ext s
    rw [toEuclideanLin_shiftBlock_apply hS.2, zero_mul, neg_zero, AddChar.map_zero_eq_one,
      one_mul, ketVPlus_apply, ketVPlus_apply]
  have hUe₀ : Ulin e₀ = (1 : ℂ) • e₀ := by
    rw [one_smul]
    dsimp only [Ulin]
    rw [toEuclideanLin_walkBlock_eq S 0 e₀]
    change Slin ((2 * inner ℂ e₀ e₀) • e₀ - e₀) = e₀
    rw [he₀_norm, mul_one, two_smul, add_sub_cancel_right, hSe₀]
  let W : Submodule ℂ E := Submodule.span ℂ ({e₀} : Set E)
  have hvplus_mem : e₀ ∈ W := Submodule.subset_span (Set.mem_singleton e₀)
  have hWinv : ∀ x ∈ W, Slin x ∈ W := by
    intro x hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    rw [map_smul, hSe₀]
    exact W.smul_mem r hvplus_mem
  have hW_dim : Module.finrank ℂ W = 1 :=
    finrank_span_singleton fun h0 ↦ by simp [h0] at he₀_norm
  let nPerp := Module.finrank ℂ Wᗮ
  have hnPerp : nPerp = S.card - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [hW_dim, finrank_euclideanSpace, Fintype.card_coe] at hadd
    omega
  obtain ⟨bPerp, ε, hε, hU_bPerp⟩ := exists_ortho_involution_eigenbasis hS.2 0 W hvplus_mem hWinv
  let vAll : Unit ⊕ Fin nPerp → E := Sum.elim (fun _ ↦ e₀) (fun m ↦ (bPerp m : E))
  have hvAll_ortho : Orthonormal ℂ vAll := by
    refine ⟨fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
    · rcases i with ⟨⟩ | m
      · exact norm_eq_one_of_inner_eq_one he₀_norm
      · exact bPerp.orthonormal.norm_eq_one m
    · rcases i₁ with ⟨⟩ | m₁ <;> rcases i₂ with ⟨⟩ | m₂
      · exact absurd rfl hne
      · exact (bPerp m₂).2 e₀ hvplus_mem
      · simp only [vAll, Sum.elim_inr, Sum.elim_inl]
        rw [← inner_conj_symm, (bPerp m₁).2 e₀ hvplus_mem, map_zero]
      · simp only [vAll, Sum.elim_inr, ← Submodule.coe_inner]
        exact bPerp.orthonormal.inner_eq_zero fun h ↦ hne (congrArg Sum.inr h)
  have hcardAll : Fintype.card (Unit ⊕ Fin nPerp) = Module.finrank ℂ E := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, hnPerp, finrank_euclideanSpace,
      Fintype.card_coe]
    omega
  let μAll : Unit ⊕ Fin nPerp → ℂ := Sum.elim (fun _ ↦ 1) (fun m ↦ (-ε m : ℂ))
  have heigAll : ∀ i, Ulin (vAll i) = μAll i • vAll i := by
    rintro (⟨⟩ | m)
    · exact hUe₀
    · exact hU_bPerp m
  have htrace_basis : Matrix.trace (walkBlock p S 0) = ∑ i, μAll i :=
    trace_of_orthonormal_eigenbasis (walkBlock p S 0) hvAll_ortho hcardAll μAll heigAll
  have hSne_c : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
  have htrace_std : Matrix.trace (walkBlock p S 0) = 2 := by
    rw [trace_walkBlock_eq hp2 hS 0, circulantAdjEig_zero]
    field_simp [hSne_c]
  have hsum_eps : ∑ m : Fin nPerp, ε m = -1 := by
    have hsum_c : (∑ i, μAll i) = 1 - ∑ m : Fin nPerp, (ε m : ℂ) := by
      rw [Fintype.sum_sum_type]
      simp [μAll, sub_eq_add_neg]
    have hneg1 : (∑ m : Fin nPerp, (ε m : ℂ)) = -1 := by
      have heq : 1 - ∑ m : Fin nPerp, (ε m : ℂ) = 2 :=
        hsum_c.symm.trans (htrace_basis.symm.trans htrace_std)
      linear_combination -heq
    exact Complex.ofReal_injective (by simpa using hneg1)
  obtain ⟨hcnt_sum, hcnt_diff⟩ := card_sign_filter_eq ε hε
  rw [hsum_eps] at hcnt_diff
  change (Finset.univ.filter fun m ↦ -ε m = 1).card +
      (Finset.univ.filter fun m ↦ -ε m = -1).card = nPerp at hcnt_sum
  rw [hnPerp] at hcnt_sum
  have hcard_rel : (Finset.univ.filter fun m ↦ -ε m = 1).card =
      (Finset.univ.filter fun m ↦ -ε m = -1).card + 1 := by
    have hsub : ((Finset.univ.filter fun m ↦ -ε m = 1).card : ℝ) =
        ((Finset.univ.filter fun m ↦ -ε m = -1).card : ℝ) + 1 := by linarith
    exact_mod_cast hsub
  obtain ⟨m, hm⟩ := heven
  have hm_pos : 1 ≤ m := by omega
  have hhalf : S.card / 2 = m := by omega
  have hsNeg : (Finset.univ.filter fun k ↦ -ε k = -1).card = m - 1 := by omega
  have hsPos : (Finset.univ.filter fun k ↦ -ε k = 1).card = m := by omega
  rw [charpoly_of_orthonormal_eigenbasis (walkBlock p S 0) hvAll_ortho hcardAll μAll heigAll,
    Fintype.prod_sum_type]
  simp only [μAll, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique, map_one]
  have hprod_perp : (∏ m : Fin nPerp, (Polynomial.X - Polynomial.C (-(ε m : ℂ)))) =
      (Polynomial.X - 1) ^ (Finset.univ.filter fun m ↦ -ε m = 1).card *
        (Polynomial.X + 1) ^ (Finset.univ.filter fun m ↦ -ε m = -1).card := by
    simpa only [Complex.ofReal_neg] using prod_pm_one_of_sign ε hε
  rw [hprod_perp, hhalf, hsPos, hsNeg]
  ring

/-- For a prime `p`, symmetric loopless `S : Finset (ZMod p)` with `2 ≤ S.card`, and any
`j : ZMod p` whose normalized Fourier coefficient satisfies
`circulantAdjEig p S j / S.card ≠ 1 ∧ circulantAdjEig p S j / S.card ≠ -1`,
`(walkBlock p S j).charpoly` satisfies the explicit degree-`2` factored formula. -/
theorem charpoly_walkBlock_of_ne_pm_one {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) {j : ZMod p}
    (hc : circulantAdjEig p S j / (S.card : ℂ) ≠ 1 ∧
      circulantAdjEig p S j / (S.card : ℂ) ≠ -1) :
    (walkBlock p S j).charpoly =
      (Polynomial.X - 1) ^ ((S.card - 2) / 2) * (Polynomial.X + 1) ^ ((S.card - 2) / 2) *
        (Polynomial.X ^ 2 -
          Polynomial.C (2 * circulantAdjEig p S j / (S.card : ℂ)) * Polynomial.X + 1) :=
  charpoly_walkBlock hS hk ((circulantAdjEig_div_card_ne_pm_one_iff hS hk j).mp hc)

/-- On the Paley strongly regular graph `Cay(ZMod 13, paley13Set)` (`srg(13, 6, 2, 3)`) at
frequency `j = 1`, `walkBlock 13 paley13Set 1` does not map `S^(1)|v_+⟩` into the two-dimensional
subspace `span {|φ_1⟩, S^(1)|v_+⟩}`. -/
theorem counterexample_proof_lem_formula_subspace_paley13 :
    Matrix.toEuclideanLin (walkBlock 13 paley13Set 1)
        (Matrix.toEuclideanLin (shiftBlock 13 paley13Set 1) (ketVPlus 13 paley13Set)) ∉
      Submodule.span ℂ
        ({ketPhi 13 paley13Set 1,
          Matrix.toEuclideanLin (shiftBlock 13 paley13Set 1) (ketVPlus 13 paley13Set)} :
          Set (EuclideanSpace ℂ paley13Set)) := by
  let E := EuclideanSpace ℂ paley13Set
  let e₀ : E := ketVPlus 13 paley13Set
  let w : E := Matrix.toEuclideanLin (shiftBlock 13 paley13Set 1) e₀
  let φ : E := ketPhi 13 paley13Set 1
  have hSne : paley13Set.Nonempty := by decide
  have horth : inner ℂ e₀ w = circulantAdjEig 13 paley13Set 1 / (paley13Set.card : ℂ) :=
    inner_ketVPlus_shiftBlock_ketVPlus isSymmLoopless_paley13Set.2 1
  have hUw : Matrix.toEuclideanLin (walkBlock 13 paley13Set 1) w =
      (2 * (circulantAdjEig 13 paley13Set 1 / (paley13Set.card : ℂ))) • w - e₀ := by
    rw [toEuclideanLin_walkBlock_eq paley13Set 1 w]
    change Matrix.toEuclideanLin (shiftBlock 13 paley13Set 1) ((2 * inner ℂ e₀ w) • e₀ - w) = _
    rw [horth, map_sub, map_smul, toEuclideanLin_shiftBlock_sq isSymmLoopless_paley13Set.2 1 e₀]
  intro hmem
  have hv_mem : e₀ ∈ Submodule.span ℂ ({φ, w} : Set E) := by
    have hsub := Submodule.sub_mem _
      (Submodule.smul_mem _ (2 * (circulantAdjEig 13 paley13Set 1 / (paley13Set.card : ℂ)))
        (Submodule.subset_span (Set.mem_insert_of_mem φ rfl)))
      hmem
    rw [hUw, sub_sub_cancel] at hsub
    exact hsub
  rw [Submodule.mem_span_pair] at hv_mem
  obtain ⟨α, β, hcomb⟩ := hv_mem
  have hsqrt_ne : ((Real.sqrt paley13Set.card : ℝ) : ℂ)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hSne.card_pos)).ne'
  have hcoord : ∀ s ∈ paley13Set,
      α * (ZMod.stdAddChar s : ℂ) + β * (ZMod.stdAddChar (-s) : ℂ) = 1 := by
    intro s hs
    have hpt := congrArg (fun x : E ↦ x ⟨s, hs⟩) hcomb
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      ketPhi_apply, one_mul, toEuclideanLin_shiftBlock_apply isSymmLoopless_paley13Set.2,
      one_mul, ketVPlus_apply, ketVPlus_apply] at hpt
    have hmul : ((Real.sqrt paley13Set.card : ℝ) : ℂ)⁻¹ *
        (α * (ZMod.stdAddChar s : ℂ) + β * (ZMod.stdAddChar (-s) : ℂ)) =
        ((Real.sqrt paley13Set.card : ℝ) : ℂ)⁻¹ * 1 := by
      linear_combination hpt
    exact mul_left_cancel₀ hsqrt_ne hmul
  have h1 := hcoord 1 (by decide)
  have h12 : α * (ZMod.stdAddChar (-1 : ZMod 13) : ℂ) +
      β * (ZMod.stdAddChar (1 : ZMod 13) : ℂ) = 1 := by
    simpa [show (12 : ZMod 13) = -1 by decide] using hcoord 12 (by decide)
  have hαβ : (α - β) * ((ZMod.stdAddChar (1 : ZMod 13) : ℂ) - ZMod.stdAddChar (-1 : ZMod 13)) =
      0 := by
    linear_combination h1 - h12
  have hω_ne : (ZMod.stdAddChar (1 : ZMod 13) : ℂ) ≠ ZMod.stdAddChar (-1 : ZMod 13) := by
    intro heq
    have h2 : (ZMod.stdAddChar (2 : ZMod 13) : ℂ) = 1 := by
      calc (ZMod.stdAddChar (2 : ZMod 13) : ℂ)
          = ZMod.stdAddChar ((1 : ZMod 13) + 1) := by congr 1
        _ = ZMod.stdAddChar (1 : ZMod 13) * ZMod.stdAddChar (1 : ZMod 13) :=
              AddChar.map_add_eq_mul _ _ _
        _ = ZMod.stdAddChar (-1 : ZMod 13) * ZMod.stdAddChar (1 : ZMod 13) := by rw [heq]
        _ = 1 := by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    exact stdAddChar_ne_one_of_ne_zero (by decide : (2 : ZMod 13) ≠ 0) h2
  have hα_eq_β : α = β :=
    sub_eq_zero.mp ((mul_eq_zero.mp hαβ).resolve_right (sub_ne_zero.mpr hω_ne))
  subst hα_eq_β
  have h3 := hcoord 3 (by decide)
  have h4 := hcoord 4 (by decide)
  let ω : ℂ := ZMod.stdAddChar (1 : ZMod 13)
  have hpow : ∀ k : ℕ, (ZMod.stdAddChar (k : ZMod 13) : ℂ) = ω ^ k := fun k ↦ by
    have hk' : (k : ZMod 13) = k • (1 : ZMod 13) := by simp
    rw [hk', AddChar.map_nsmul_eq_pow]
  have h1n : (ZMod.stdAddChar (1 : ZMod 13) : ℂ) = ω := rfl
  have h3n : (ZMod.stdAddChar (3 : ZMod 13) : ℂ) = ω ^ 3 := by
    simpa only [Nat.cast_ofNat] using hpow 3
  have h4n : (ZMod.stdAddChar (4 : ZMod 13) : ℂ) = ω ^ 4 := by
    simpa only [Nat.cast_ofNat] using hpow 4
  have h9n : (ZMod.stdAddChar (9 : ZMod 13) : ℂ) = ω ^ 9 := by
    simpa only [Nat.cast_ofNat] using hpow 9
  have h10n : (ZMod.stdAddChar (10 : ZMod 13) : ℂ) = ω ^ 10 := by
    simpa only [Nat.cast_ofNat] using hpow 10
  have h12n : (ZMod.stdAddChar (12 : ZMod 13) : ℂ) = ω ^ 12 := by
    simpa only [Nat.cast_ofNat] using hpow 12
  have hm1n : (ZMod.stdAddChar (-1 : ZMod 13) : ℂ) = ω ^ 12 := by
    rw [show (-1 : ZMod 13) = 12 by decide, h12n]
  have hm3n : (ZMod.stdAddChar (-3 : ZMod 13) : ℂ) = ω ^ 10 := by
    rw [show (-3 : ZMod 13) = 10 by decide, h10n]
  have hm4n : (ZMod.stdAddChar (-4 : ZMod 13) : ℂ) = ω ^ 9 := by
    rw [show (-4 : ZMod 13) = 9 by decide, h9n]
  have hx1 : α * (ω + ω ^ 12) = 1 := by
    rw [h1n, hm1n] at h1
    linear_combination h1
  have hx3 : α * (ω ^ 3 + ω ^ 10) = 1 := by
    rw [h3n, hm3n] at h3
    linear_combination h3
  have hx4 : α * (ω ^ 4 + ω ^ 9) = 1 := by
    rw [h4n, hm4n] at h4
    linear_combination h4
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  let x : ℂ := ω + ω ^ 12
  have hx_3 : ω ^ 3 + ω ^ 10 = x := mul_left_cancel₀ hα_ne (hx3.trans hx1.symm)
  have hx_4 : ω ^ 4 + ω ^ 9 = x := mul_left_cancel₀ hα_ne (hx4.trans hx1.symm)
  have ha_eq : circulantAdjEig 13 paley13Set 1 = 3 * x := by
    have hset : paley13Set = {1, 12, 3, 10, 4, 9} := by decide
    rw [circulantAdjEig_def, hset]
    simp only [one_mul]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [h1n, h12n, h3n, h10n, h4n, h9n]
    calc (ω + (ω ^ 12 + (ω ^ 3 + (ω ^ 10 + (ω ^ 4 + ω ^ 9)))))
        = (ω + ω ^ 12) + (ω ^ 3 + ω ^ 10) + (ω ^ 4 + ω ^ 9) := by ring
      _ = x + x + x := by rw [hx_3, hx_4]
      _ = 3 * x := by ring
  have hω13 : ω ^ 13 = 1 := stdAddChar_pow_eq_one 1
  have hω24 : ω ^ 24 = ω ^ 11 := by
    calc ω ^ 24 = ω ^ 11 * ω ^ 13 := by ring
      _ = ω ^ 11 := by rw [hω13, mul_one]
  have hω22 : ω ^ 22 = ω ^ 9 := by
    calc ω ^ 22 = ω ^ 9 * ω ^ 13 := by ring
      _ = ω ^ 9 := by rw [hω13, mul_one]
  have h2 : ω ^ 2 + ω ^ 11 = x ^ 2 - 2 := by
    dsimp only [x]
    calc ω ^ 2 + ω ^ 11 = ω ^ 2 + 2 * 1 + ω ^ 11 - 2 := by ring
      _ = ω ^ 2 + 2 * ω ^ 13 + ω ^ 24 - 2 := by rw [hω13, hω24]
      _ = (ω + ω ^ 12) ^ 2 - 2 := by ring
  have hx4_poly : x ^ 4 - 4 * x ^ 2 + 2 = x := by
    have h4' : ω ^ 4 + ω ^ 9 = (ω ^ 2 + ω ^ 11) ^ 2 - 2 := by
      calc ω ^ 4 + ω ^ 9 = ω ^ 4 + 2 * 1 + ω ^ 9 - 2 := by ring
        _ = ω ^ 4 + 2 * ω ^ 13 + ω ^ 22 - 2 := by rw [hω13, hω22]
        _ = (ω ^ 2 + ω ^ 11) ^ 2 - 2 := by ring
    have h4x : x = (x ^ 2 - 2) ^ 2 - 2 := by
      calc x = ω ^ 4 + ω ^ 9 := hx_4.symm
        _ = (ω ^ 2 + ω ^ 11) ^ 2 - 2 := h4'
        _ = (x ^ 2 - 2) ^ 2 - 2 := by rw [h2]
    linear_combination -h4x
  have hquad := circulantAdjEig_sq_add_smul isSymmLoopless_paley13Set
    isSRGWith_paley13 (by decide : (1 : ZMod 13) ≠ 0)
  rw [ha_eq] at hquad
  have hx2 : x ^ 2 = (1 - x) / 3 := by linear_combination (1 / 9 : ℂ) * hquad
  have hx4' : x ^ 4 = (1 - 2 * x + x ^ 2) / 9 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = ((1 - x) / 3) ^ 2 := by rw [hx2]
      _ = (1 - 2 * x + x ^ 2) / 9 := by ring
  have hstep : (1 - 2 * x + x ^ 2) / 9 - 4 * ((1 - x) / 3) + 2 = x := by
    rw [← hx4', ← hx2]
    exact hx4_poly
  rw [hx2] at hstep
  have hx_lin : x = -11 := by linear_combination (27 / 2 : ℂ) * hstep
  rw [hx_lin] at hquad
  norm_num at hquad

end ExplicitFormula

/-! ### 3. Recovery of Fourier Coefficients -/

section Recovery

/-- Dividing `(walkBlock p S j).charpoly` by the trivial-eigenvalue factor
`(X - 1) ^ ((S.card - 2) / 2) * (X + 1) ^ ((S.card - 2) / 2)` for `j ≠ 0` yields the quadratic
polynomial `X ^ 2 - C (2 * circulantAdjEig p S j / S.card) * X + 1`. -/
theorem divByMonic_charpoly_walkBlock {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) {j : ZMod p} (hj : j ≠ 0) :
    (walkBlock p S j).charpoly /ₘ
        ((Polynomial.X - 1) ^ ((S.card - 2) / 2) * (Polynomial.X + 1) ^ ((S.card - 2) / 2)) =
      Polynomial.X ^ 2 -
        Polynomial.C (2 * circulantAdjEig p S j / (S.card : ℂ)) * Polynomial.X + 1 := by
  have hmonic :
      ((Polynomial.X - (1 : Polynomial ℂ)) ^ ((S.card - 2) / 2) *
        (Polynomial.X + (1 : Polynomial ℂ)) ^ ((S.card - 2) / 2)).Monic := by
    refine Polynomial.Monic.mul (Polynomial.Monic.pow (Polynomial.monic_X_sub_C 1) _)
      (Polynomial.Monic.pow ?_ _)
    rw [show (Polynomial.X + (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C (-1 : ℂ) by
      simp [sub_neg_eq_add]]
    exact Polynomial.monic_X_sub_C (-1)
  rw [charpoly_walkBlock hS hk hj, Polynomial.mul_divByMonic_cancel_left _ hmonic]

/-- For `j ≠ 0`, `circulantAdjEig p S j / S.card` equals minus one half of the degree-`1`
coefficient of the quotient of `(walkBlock p S j).charpoly` by
`(X - 1) ^ ((S.card - 2) / 2) * (X + 1) ^ ((S.card - 2) / 2)`. -/
theorem neg_half_coeff_one_divByMonic_charpoly_walkBlock {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) {j : ZMod p}
    (hj : j ≠ 0) :
    -(((walkBlock p S j).charpoly /ₘ
        ((Polynomial.X - 1) ^ ((S.card - 2) / 2) *
          (Polynomial.X + 1) ^ ((S.card - 2) / 2))).coeff 1) / 2 =
      circulantAdjEig p S j / (S.card : ℂ) := by
  rw [divByMonic_charpoly_walkBlock hS hk hj]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one, Nat.reduceEqDiff,
    ↓reduceIte]
  ring

/-- When `p` and `p'` are primes, `S` and `S'` are symmetric loopless with `2 ≤ S.card` and
`S'.card = S.card`, and `j ≠ 0`, `j' ≠ 0`, equality of block characteristic polynomials
`(walkBlock p S j).charpoly = (walkBlock p' S' j').charpoly` implies equality of normalized
Fourier coefficients `circulantAdjEig p S j / S.card = circulantAdjEig p' S' j' / S'.card`. -/
theorem recovery_fourierCoeff_of_charpoly_eq {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) {j : ZMod p} (hj : j ≠ 0)
    {p' : ℕ} [Fact p'.Prime] {S' : Finset (ZMod p')} (hS' : IsSymmLoopless p' S')
    (hk' : S'.card = S.card) {j' : ZMod p'} (hj' : j' ≠ 0)
    (hchar : (walkBlock p S j).charpoly = (walkBlock p' S' j').charpoly) :
    circulantAdjEig p S j / (S.card : ℂ) = circulantAdjEig p' S' j' / (S'.card : ℂ) := by
  have hk2 : 2 ≤ S'.card := hk'.symm ▸ hk
  rw [← neg_half_coeff_one_divByMonic_charpoly_walkBlock hS hk hj,
    ← neg_half_coeff_one_divByMonic_charpoly_walkBlock hS' hk2 hj', hchar, hk']

/-- Every root `z : ℂ` of `(walkBlock p S j).charpoly` for a symmetric loopless connection set `S`
lies on the unit circle (`‖z‖ = 1`). -/
theorem norm_eq_one_of_isRoot_charpoly_walkBlock {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) {j : ZMod p} {z : ℂ}
    (hz : Polynomial.IsRoot (walkBlock p S j).charpoly z) :
    ‖z‖ = 1 := by
  classical
  have hdet : (Matrix.scalar S z - walkBlock p S j).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hz
  obtain ⟨v, hv_ne, hv_eq⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  have hSne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    apply hv_ne
    ext s
    exact False.elim (Finset.notMem_empty s.1 (hEmp ▸ s.2))
  have hUv : walkBlock p S j *ᵥ v = z • v := by
    have hsub : z • v - walkBlock p S j *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.diagonal_mulVec_single] using hv_eq
    exact (sub_eq_zero.mp hsub).symm
  let x : EuclideanSpace ℂ S := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)
  have hUx : Matrix.toEuclideanLin (walkBlock p S j) x = z • x := by
    ext s
    simp only [Matrix.toLpLin_apply, PiLp.smul_apply]
    exact congrFun hUv s
  have hunit := (walkBlock_unitary hS hSne j).2
  have hiso : inner ℂ (Matrix.toEuclideanLin (walkBlock p S j) x)
      (Matrix.toEuclideanLin (walkBlock p S j) x) = inner ℂ x x := by
    rw [Matrix.toLpLin_apply, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply]
    calc (∑ s : S, (walkBlock p S j *ᵥ v) s * starRingEnd ℂ ((walkBlock p S j *ᵥ v) s))
        = star v ⬝ᵥ (walkBlock p S j)ᴴ *ᵥ (walkBlock p S j *ᵥ v) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, dotProduct_comm]
            rfl
      _ = star v ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]
      _ = ∑ s : S, v s * starRingEnd ℂ (v s) := by rw [dotProduct_comm]; rfl
  rw [hUx, inner_smul_left, inner_smul_right, ← mul_assoc] at hiso
  have hxx_ne : inner ℂ x x ≠ 0 := inner_self_ne_zero.mpr hx_ne
  have hzz : starRingEnd ℂ z * z = 1 :=
    mul_right_cancel₀ hxx_ne (hiso.trans (one_mul _).symm)
  have hnsq : (‖z‖ : ℂ) ^ 2 = ((1 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hzz
    simpa using hzz
  have hr : ‖z‖ ^ 2 = 1 := by exact_mod_cast hnsq
  nlinarith [norm_nonneg z]

/-- For any root `z : ℂ` of `(walkBlock p S j).charpoly` with `z ≠ 1` and `z ≠ -1` (when `p` is
prime, `S` is symmetric loopless, and `2 ≤ S.card`), `j ≠ 0` and
`(z + z⁻¹) / 2 = circulantAdjEig p S j / S.card`. -/
theorem recovery_fourierCoeff_of_root {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) {j : ZMod p}
    {z : ℂ} (hz : Polynomial.IsRoot (walkBlock p S j).charpoly z) (hz1 : z ≠ 1)
    (hzNeg1 : z ≠ -1) :
    j ≠ 0 ∧ (z + z⁻¹) / 2 = circulantAdjEig p S j / (S.card : ℂ) := by
  have hj : j ≠ 0 := by
    rintro rfl
    have hroot : Polynomial.IsRoot (walkBlock p S 0).charpoly z := hz
    rw [charpoly_walkBlock_zero hS hk, Polynomial.IsRoot.def, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] at hroot
    rcases mul_eq_zero.mp hroot with h | h
    · exact hz1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h))
    · exact hzNeg1 (add_eq_zero_iff_eq_neg.mp (eq_zero_of_pow_eq_zero h))
  refine ⟨hj, ?_⟩
  have hroot : Polynomial.IsRoot (walkBlock p S j).charpoly z := hz
  rw [charpoly_walkBlock hS hk hj, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one] at hroot
  have h1 : (z - 1) ^ ((S.card - 2) / 2) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz1)
  have h2 : (z + 1) ^ ((S.card - 2) / 2) ≠ 0 :=
    pow_ne_zero _ (fun h ↦ hzNeg1 (add_eq_zero_iff_eq_neg.mp h))
  have hquad : z ^ 2 - (2 * circulantAdjEig p S j / (S.card : ℂ)) * z + 1 = 0 := by
    simpa [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] using
      (mul_eq_zero.mp hroot).resolve_left (mul_ne_zero h1 h2)
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hquad
  field_simp [hz0]
  linear_combination hquad

/-- For any root `z : ℂ` of `(walkBlock p S j).charpoly` distinct from `±1` (when `p` is prime,
`S` is symmetric loopless, and `2 ≤ S.card`), `j ≠ 0` and the real part of `z` satisfies
`(z.re : ℂ) = circulantAdjEig p S j / S.card`. -/
theorem re_of_isRoot_charpoly_walkBlock {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) {j : ZMod p}
    {z : ℂ} (hz : Polynomial.IsRoot (walkBlock p S j).charpoly z) (hz1 : z ≠ 1)
    (hzNeg1 : z ≠ -1) :
    j ≠ 0 ∧ (z.re : ℂ) = circulantAdjEig p S j / (S.card : ℂ) := by
  obtain ⟨hj, hsum⟩ := recovery_fourierCoeff_of_root hS hk hz hz1 hzNeg1
  refine ⟨hj, ?_⟩
  have hnorm : ‖z‖ = 1 := norm_eq_one_of_isRoot_charpoly_walkBlock hS hz
  have hnsq : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have hinv : z⁻¹ = starRingEnd ℂ z := by
    rw [Complex.inv_def, hnsq, inv_one, Complex.ofReal_one, mul_one]
  have hre : (z + z⁻¹) / 2 = (z.re : ℂ) := by
    rw [hinv, Complex.add_conj, Complex.ofReal_mul]
    norm_num
  exact hre.symm.trans hsum

/-- Real-valued form of eigenvalue recovery: for any root `z : ℂ` of
`(walkBlock p S j).charpoly` distinct from `±1` (when `p` is prime, `S` is symmetric loopless,
and `2 ≤ S.card`), `z.re = (circulantAdjEig p S j).re / S.card`. -/
theorem re_eq_of_isRoot_charpoly_walkBlock {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) {j : ZMod p}
    {z : ℂ} (hz : Polynomial.IsRoot (walkBlock p S j).charpoly z) (hz1 : z ≠ 1)
    (hzNeg1 : z ≠ -1) :
    z.re = (circulantAdjEig p S j).re / (S.card : ℝ) := by
  have h := congrArg Complex.re (re_of_isRoot_charpoly_walkBlock hS hk hz hz1 hzNeg1).2
  simpa [Complex.div_ofReal_re] using h

/-- For a prime `p`, symmetric loopless `S : Finset (ZMod p)` with `2 ≤ S.card`, and any `j ≠ 0`,
`(walkBlock p S j).charpoly` admits a complex root `z` distinct from `1` and `-1`, whose real
part satisfies `(z.re : ℂ) = circulantAdjEig p S j / S.card`. -/
theorem exists_isRoot_charpoly_walkBlock_ne_pm_one {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) {j : ZMod p} (hj : j ≠ 0) :
    ∃ z : ℂ, Polynomial.IsRoot (walkBlock p S j).charpoly z ∧ z ≠ 1 ∧ z ≠ -1 ∧
      (z.re : ℂ) = circulantAdjEig p S j / (S.card : ℂ) := by
  have hp2 : 2 < p := three_le_prime_of_isSymmLoopless hS hk
  have hp_odd : Odd p := Nat.Prime.odd_of_ne_two Fact.out (by omega)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨rEig, hrEig⟩ := exists_real_circulantAdjEig hS.2 j
  let c : ℝ := rEig / (S.card : ℝ)
  have hc_coe : (c : ℂ) = circulantAdjEig p S j / (S.card : ℂ) := by
    dsimp only [c]
    rw [Complex.ofReal_div, Complex.ofReal_natCast, hrEig]
  have hc_sq_lt : c ^ 2 < 1 := abs_real_fourier_lt_one hp_odd hS hSne hj hc_coe
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  let z : ℂ := (c : ℂ) + Complex.I * (s : ℂ)
  have hzim : z.im = s := by simp [z]
  have hz1 : z ≠ 1 := fun h ↦ hs_pos.ne' (by simpa [h] using hzim.symm)
  have hzNeg1 : z ≠ -1 := fun h ↦ hs_pos.ne' (by simpa [h] using hzim.symm)
  have hz_root : Polynomial.IsRoot (walkBlock p S j).charpoly z := by
    rw [charpoly_walkBlock hS hk hj,
      show 2 * circulantAdjEig p S j / (S.card : ℂ) = 2 * (c : ℂ) by rw [hc_coe]; ring,
      ← quad_factor_pair_eq c s hs_sq, Polynomial.IsRoot.def, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, mul_zero]
  exact ⟨z, hz_root, hz1, hzNeg1, (re_of_isRoot_charpoly_walkBlock hS hk hz_root hz1 hzNeg1).2⟩

end Recovery

end Papers.arxiv_2604_01507
