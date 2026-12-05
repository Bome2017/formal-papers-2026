module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rabsan Galib Ahmed and Graeme Smith,
"No cardinality bound for squashed entanglement", arXiv:2609.14031 (v1),
https://arxiv.org/abs/2609.14031v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Continuity
public import PaperLib.InformationTheory.QuantumEntropy.EntropicSingularity
public import Papers.arxiv_2609_14031.PurificationSymmetrization
public import Papers.arxiv_2609_14031.SquashedEntanglement

import PaperLib.Analysis.Matrix.SpectralFunction
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Cases 1 and 2: Direct-Sum Mixing and Coherence Perturbation

This module formalizes Cases 1 and 2 of the proof of Theorem 1 in Rabsan Galib Ahmed and
Graeme Smith, *"No cardinality bound for squashed entanglement"* (`arXiv:2609.14031v1`),
Section 2 (lines 162–198):

1. **Case 1 (`c < c'`, `case_one_extension_eq`, `case_one_extension_lt`)**: mixing an extension
   `φ` of `dephasedBell c'` on `G` with the zero-CMI classical extension `classicalBellExt` of
   `dephasedBell 0` on `G ⊕ Fin 2` yields an extension of `dephasedBell c` whose conditional
   mutual information equals `(c / c') * condMutualInfo φ < condMutualInfo φ`.
2. **Case 2 (`c' = c`, `ker P₀ ≠ ker P₁`, `case_two_extension_lt`)**: perturbing one symmetrized
   Kraus operator along a unit vector in `(ker P₀) \ (ker P₁)` (or symmetrically `(ker P₁) \
   (ker P₀)`) increases the coherence linearly (`c'_ε = c + 2 a ε + o(ε) > c`) while perturbing
   the conditional mutual information by `O(ε² log (1 / ε)) = o(ε)` via the Audenaert–Fannes
   continuity bound, reducing to Case 1.

## Main declarations

* `Papers.arxiv_2609_14031.case_one_extension_eq`,
  `Papers.arxiv_2609_14031.case_one_extension_lt`.
* `Papers.arxiv_2609_14031.case_two_extension_lt`.

## Source correspondence

* `main.tex`, Section 2 (lines 162–198):
  eqs. (25)–(27) (`case_one_extension_eq`, `case_one_extension_lt`),
  eqs. (28)–(31) (`case_two_extension_lt`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2609_14031

/-! ### Case 1: `c < c'` (`main.tex` lines 162–175) -/

section CaseOne

/-- Case 1 construction (`main.tex` lines 162–175): given `0 ≤ c ≤ c'` (`0 < c'`) and an extension
`φ` of `dephasedBell c'` on `G`, constructs an extension `ω'` of `dephasedBell c` on `Fin D'`
(`card G + 2 ≤ D'`) with `condMutualInfo ω' = (c / c') * condMutualInfo φ`. -/
theorem case_one_extension_eq {c c' : ℝ} {D' : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (hc₀ : 0 ≤ c) (hcc' : c ≤ c') (hc'₀ : 0 < c')
    {φ : Matrix ((Fin 2 × Fin 2) × G) ((Fin 2 × Fin 2) × G) ℂ}
    (hφ : φ.IsDensityMatrix) (htr : φ.partialTraceRight = dephasedBell c')
    (hD : Fintype.card G + 2 ≤ D') :
    ∃ ω' : Matrix ((Fin 2 × Fin 2) × Fin D') ((Fin 2 × Fin 2) × Fin D') ℂ,
      ω'.IsDensityMatrix ∧ ω'.partialTraceRight = dephasedBell c ∧
      condMutualInfo ω' = (c / c') * condMutualInfo φ := by
  let ωtilde := directSumExtension (c / c') φ classicalBellExt
  have hωtilde_dm : ωtilde.IsDensityMatrix := isDensityMatrix_directSumExtension
    (div_nonneg hc₀ hc'₀.le) ((div_le_one hc'₀).mpr hcc') hφ isDensityMatrix_classicalBellExt
  let e : Fin (Fintype.card G + 2) ≃ G ⊕ Fin 2 :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin])
  refine ⟨padFin hD (ωtilde.submatrix (Equiv.prodCongrRight fun _ ↦ e)
      (Equiv.prodCongrRight fun _ ↦ e)),
    (isDensityMatrix_padFin hD).mpr ((Matrix.isDensityMatrix_submatrix_equiv _).mpr hωtilde_dm),
    ?_, ?_⟩
  · rw [partialTraceRight_padFin, partialTraceRight_submatrix_prodCongrRight,
      partialTraceRight_directSumExtension, htr, partialTraceRight_classicalBellExt,
      ← dephasedBell_eq_smul_add_smul_zero hc'₀.ne']
  · rw [condMutualInfo_padFin, condMutualInfo_submatrix_prodCongrRight,
      condMutualInfo_directSumExtension (c / c') hφ isDensityMatrix_classicalBellExt,
      condMutualInfo_classicalBellExt, mul_zero, add_zero]

/-- Case 1 strict CMI decrease (`main.tex` lines 162–175): when `0 < c < c'` and
`0 < condMutualInfo φ`, the direct-sum extension on `Fin D'` (`card G + 2 ≤ D'`) strictly lowers
the conditional mutual information. -/
theorem case_one_extension_lt {c c' : ℝ} {D' : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (hc₀ : 0 < c) (hcc' : c < c')
    {φ : Matrix ((Fin 2 × Fin 2) × G) ((Fin 2 × Fin 2) × G) ℂ}
    (hφ : φ.IsDensityMatrix) (htr : φ.partialTraceRight = dephasedBell c')
    (hpos : 0 < condMutualInfo φ) (hD : Fintype.card G + 2 ≤ D') :
    ∃ ω' : Matrix ((Fin 2 × Fin 2) × Fin D') ((Fin 2 × Fin 2) × Fin D') ℂ,
      ω'.IsDensityMatrix ∧ ω'.partialTraceRight = dephasedBell c ∧
      condMutualInfo ω' < condMutualInfo φ := by
  have hc'₀ : 0 < c' := hc₀.trans hcc'
  obtain ⟨ω', hω', htr', hcmi'⟩ := case_one_extension_eq hc₀.le hcc'.le hc'₀ hφ htr hD
  exact ⟨ω', hω', htr', hcmi' ▸ mul_lt_of_lt_one_left hpos ((div_lt_one hc'₀).mpr hcc')⟩

end CaseOne

/-! ### Case 2: `c' = c` and `ker P₀ ≠ ker P₁` (`main.tex` lines 179–198) -/

section CaseTwo

private lemma nuclear_toEuclideanLin_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n)
      (Matrix.toEuclideanLin A) = RCLike.re A.trace := by
  rw [Matrix.nuclear_toEuclideanLin_of_isHermitian hA.isHermitian,
    cfc_congr (f := (abs : ℝ → ℝ)) (g := fun x : ℝ ↦ x)
      fun x hx ↦ abs_of_nonneg (spectrum_nonneg_of_nonneg hA.nonneg hx),
    cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]

private lemma nuclear_toEuclideanLin_fromBlocks_zero_right {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ (EuclideanSpace ℂ (n ⊕ n))
        (EuclideanSpace ℂ (n ⊕ n)) (Matrix.toEuclideanLin (Matrix.fromBlocks X 0 0 0)) =
      TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n)
        (Matrix.toEuclideanLin X) := by
  have hfb : (Matrix.fromBlocks X 0 0 (0 : Matrix n n ℂ)).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hX.eq]
  rw [Matrix.nuclear_toEuclideanLin_of_isHermitian hfb,
    Matrix.nuclear_toEuclideanLin_of_isHermitian hX,
    Matrix.cfc_fromBlocks_zero hX Matrix.isHermitian_zero abs,
    show cfc (abs : ℝ → ℝ) (0 : Matrix n n ℂ) = 0 by simp [abs_zero]]
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma nuclear_toEuclideanLin_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℝ) (X : Matrix n n ℂ) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n)
        (Matrix.toEuclideanLin (r • X)) =
      |r| * TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ (EuclideanSpace ℂ n)
        (EuclideanSpace ℂ n) (Matrix.toEuclideanLin X) := by
  rw [show r • X = (r : ℂ) • X by ext i j; simp [Complex.real_smul], map_smul, map_smul_eq_mul,
    Complex.norm_real, Real.norm_eq_abs]

private lemma abs_vonNeumannEntropyTwo_sub_le_of_traceDist_le {n : Type*} [Fintype n]
    [DecidableEq n] (hn : 1 < Fintype.card n) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) {T₀ : ℝ}
    (hT : (1 / 2 : ℝ) * TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
      (EuclideanSpace ℂ n) (EuclideanSpace ℂ n) (Matrix.toEuclideanLin (ρ - σ)) ≤ T₀)
    (hT₀ : T₀ ≤ 1 - 1 / (Fintype.card n : ℝ)) :
    |ρ.vonNeumannEntropyTwo - σ.vonNeumannEntropyTwo| ≤
      (T₀ * Real.log (Fintype.card n - 1) + Real.negMulLog T₀ +
        Real.negMulLog (1 - T₀)) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def, ← sub_div, abs_div,
    abs_of_pos hlog2]
  exact div_le_div_of_nonneg_right
    (hρ.abs_vonNeumannEntropy_sub_le_of_traceDist_le hn hσ hT hT₀) hlog2.le

private lemma negMulLog_one_sub_le {x : ℝ} (hx₁ : x < 1) : Real.negMulLog (1 - x) ≤ x := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx₁
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)) hpos.le
  rw [Real.log_inv, mul_neg, mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at h
  rw [Real.negMulLog]; linarith

private lemma lt_one_sub_inv_of_lt_half {d : ℕ} (hd : 1 < d) {x : ℝ} (hx : x < 1 / 2) :
    x ≤ 1 - 1 / (d : ℝ) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith [div_le_div_of_nonneg_left zero_le_one (by positivity) hd2]

private lemma isDensityMatrix_fromBlocks_of_trace_half {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htrA : A.trace = 1 / 2) (htrB : B.trace = 1 / 2) :
    (Matrix.fromBlocks A 0 0 B).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
  ⟨PosSemidef.fromBlocks_zero hA hB, by
    rw [show (Matrix.fromBlocks A 0 0 B).trace = A.trace + B.trace by
      simp [Matrix.trace, Fintype.sum_sum_type], htrA, htrB]; norm_num⟩

private lemma case_two_extension_lt_aux {c : ℝ} {D' : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (hc₀ : 0 < c) {P₀ P₁ : Matrix G G ℂ} (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef)
    (htr₀ : (P₀ ^ 2).trace = 1 / 2) (htr₁ : (P₁ ^ 2).trace = 1 / 2)
    (htr01 : 2 * RCLike.re (P₀ * P₁).trace = c)
    (hpos : 0 < condMutualInfo (purifiedState P₀ P₁)) (hD : Fintype.card G + 2 ≤ D')
    (hw : ∃ w : G → ℂ, w ≠ 0 ∧ P₀ *ᵥ w = 0 ∧ P₁ *ᵥ w ≠ 0) :
    ∃ ω' : Matrix ((Fin 2 × Fin 2) × Fin D') ((Fin 2 × Fin 2) × Fin D') ℂ,
      ω'.IsDensityMatrix ∧ ω'.partialTraceRight = dephasedBell c ∧
      condMutualInfo ω' < condMutualInfo (purifiedState P₀ P₁) := by
  obtain ⟨w, hw_ne, hw₀, hw₁⟩ := hw
  let wLp : EuclideanSpace ℂ G := WithLp.toLp 2 w
  have hwLp_pos : 0 < ‖wLp‖ := norm_pos_iff.mpr fun h ↦ hw_ne (congrArg WithLp.ofLp h)
  let v : G → ℂ := (‖wLp‖⁻¹ : ℂ) • w
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have hdot : star w ⬝ᵥ w = ((‖wLp‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, wLp, Complex.conj_mul']
    simp only [v, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hdot,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact_mod_cast (by field_simp [hwLp_pos.ne'] : ‖wLp‖⁻¹ * (‖wLp‖⁻¹ * ‖wLp‖ ^ 2) = 1)
  have hv₀ : P₀ *ᵥ v = 0 := by rw [Matrix.mulVec_smul, hw₀, smul_zero]
  have hv₁ : P₁ *ᵥ v ≠ 0 := by
    rw [Matrix.mulVec_smul, ne_eq, smul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero]
    exact not_or.mpr ⟨hwLp_pos.ne', hw₁⟩
  let a : ℝ := RCLike.re (star v ⬝ᵥ P₁ *ᵥ v)
  have ha_nonneg : 0 ≤ star v ⬝ᵥ P₁ *ᵥ v := hP₁.dotProduct_mulVec_nonneg v
  have ha_eq_C : star v ⬝ᵥ P₁ *ᵥ v = (a : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp ha_nonneg).2.symm
  have ha_pos : 0 < a := lt_of_le_of_ne (Complex.nonneg_iff.mp ha_nonneg).1 fun ha0 ↦ hv₁ <|
    hP₁.dotProduct_mulVec_zero_iff.mp (by rw [ha_eq_C, ← ha0, Complex.ofReal_zero])
  let u : Matrix G Unit ℂ := fun i _ ↦ v i
  let V : Matrix G G ℂ := u * uᴴ
  have hV_psd : V.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose u
  have huu : uᴴ * u = 1 := by
    ext ⟨⟩ ⟨⟩; rw [Matrix.mul_apply, Matrix.one_apply_eq]; simp_rw [Matrix.conjTranspose_apply]
    simpa [u, dotProduct] using hv_norm
  have hV_tr : V.trace = 1 := by
    rw [Matrix.trace_mul_comm u uᴴ, huu, Matrix.trace_one, Fintype.card_unit, Nat.cast_one]
  have hV_sq : V ^ 2 = V := by
    rw [sq, Matrix.mul_assoc, ← Matrix.mul_assoc uᴴ u uᴴ, huu, Matrix.one_mul]
  have hP₀u : P₀ * u = 0 := by
    ext i ⟨⟩; rw [Matrix.mul_apply, Matrix.zero_apply]
    simpa [u, Matrix.mulVec, dotProduct] using congrFun hv₀ i
  have hP₀V : P₀ * V = 0 := by dsimp only [V]; rw [← Matrix.mul_assoc, hP₀u, Matrix.zero_mul]
  have hVP₀ : V * P₀ = 0 := by
    simpa [Matrix.conjTranspose_mul, hP₀.isHermitian.eq, hV_psd.isHermitian.eq] using
      congrArg Matrix.conjTranspose hP₀V
  have hVP₁_tr : RCLike.re (V * P₁).trace = a := by
    have htr : (V * P₁).trace = (uᴴ * P₁ * u).trace := by
      dsimp only [V]; rw [Matrix.mul_assoc u uᴴ P₁, Matrix.trace_mul_comm]
    have h00 : (uᴴ * P₁ * u) () () = star v ⬝ᵥ P₁ *ᵥ v := by
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, u, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    rw [htr, Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, h00, ha_eq_C]; simp
  have hcardG : 1 < Fintype.card G := by
    by_contra hle
    have hne : Nonempty G := by
      by_contra hE; rw [not_nonempty_iff] at hE; simp [Matrix.trace] at htr₀
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (not_lt.mp hle)
    obtain ⟨g₀⟩ := hne
    have hvg₀ : v g₀ ≠ 0 := fun h0 ↦ (fun hz : v = 0 ↦ by simp [hz] at hv_norm)
      (funext fun g ↦ (Subsingleton.elim g g₀).symm ▸ h0)
    have hmul0 := congrFun hv₀ g₀
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single g₀
      (fun g hg ↦ absurd (Subsingleton.elim g g₀) hg), Pi.zero_apply, mul_eq_zero] at hmul0
    have hP₀_z : P₀ = 0 := by
      ext i j; rw [Subsingleton.elim i g₀, Subsingleton.elim j g₀]; exact hmul0.resolve_right hvg₀
    simp [hP₀_z] at htr₀
  have hcardGG : 1 < Fintype.card (G ⊕ G) := by simp only [Fintype.card_sum]; omega
  let s : ℝ → ℝ := fun ε ↦ 1 / Real.sqrt (1 + 2 * ε ^ 2)
  let P_ε : ℝ → Matrix G G ℂ := fun ε ↦ s ε • (P₀ + ε • V)
  have hPε_psd (ε : ℝ) (hε : 0 ≤ ε) : (P_ε ε).PosSemidef :=
    (hP₀.add (hV_psd.smul hε)).smul (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))).le
  have hPε_sq (ε : ℝ) : (P_ε ε) ^ 2 = (1 + 2 * ε ^ 2)⁻¹ • (P₀ ^ 2 + (ε ^ 2) • V) := by
    dsimp only [P_ε, s]
    rw [sq, smul_mul_smul_comm, ← sq, div_pow, one_pow, Real.sq_sqrt (by positivity), one_div]
    congr 1
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, hP₀V, hVP₀, smul_zero, add_zero, zero_add, smul_smul,
      ← sq, ← sq, show V * V = V by rw [← sq, hV_sq]]
  have hPε_tr (ε : ℝ) : (P_ε ε ^ 2).trace = 1 / 2 := by
    rw [hPε_sq, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, htr₀, hV_tr,
      Complex.real_smul, Complex.real_smul]
    have hreal : (1 + 2 * ε ^ 2)⁻¹ * (1 / 2 + ε ^ 2 * 1) = (1 / 2 : ℝ) := by
      have : 1 + 2 * ε ^ 2 ≠ 0 := by positivity
      field_simp
    simpa using congrArg ((↑) : ℝ → ℂ) hreal
  let c' : ℝ → ℝ := fun ε ↦ 2 * RCLike.re (P_ε ε * P₁).trace
  have hc'_eq (ε : ℝ) : c' ε = (c + 2 * a * ε) / Real.sqrt (1 + 2 * ε ^ 2) := by
    dsimp only [c', P_ε]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_smul, RCLike.smul_re, map_add, RCLike.smul_re, hVP₁_tr,
      show RCLike.re (P₀ * P₁).trace = c / 2 by linarith [htr01]]
    dsimp only [s]; ring
  have hc'_pos (ε : ℝ) (hε : 0 ≤ ε) : 0 < c' ε :=
    (hc'_eq ε).symm ▸ div_pos (by nlinarith) (Real.sqrt_pos.mpr (by positivity))
  have hPε_diff (ε : ℝ) :
      P_ε ε ^ 2 - P₀ ^ 2 = (ε ^ 2 / (1 + 2 * ε ^ 2)) • (V - (2 : ℝ) • P₀ ^ 2) := by
    have hden : 1 + 2 * ε ^ 2 ≠ 0 := by positivity
    rw [hPε_sq, smul_add, smul_smul, smul_sub, smul_smul]
    rw [show (1 + 2 * ε ^ 2)⁻¹ • P₀ ^ 2 + ((1 + 2 * ε ^ 2)⁻¹ * ε ^ 2) • V - P₀ ^ 2 =
        ((1 + 2 * ε ^ 2)⁻¹ - 1) • P₀ ^ 2 + (ε ^ 2 / (1 + 2 * ε ^ 2)) • V by
      rw [sub_smul, one_smul, show (1 + 2 * ε ^ 2)⁻¹ * ε ^ 2 = ε ^ 2 / (1 + 2 * ε ^ 2) by ring]
      abel]
    rw [show (1 + 2 * ε ^ 2)⁻¹ - 1 = -(ε ^ 2 / (1 + 2 * ε ^ 2) * 2) by field_simp; ring,
      neg_smul]; abel
  let N_G := TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ (EuclideanSpace ℂ G)
    (EuclideanSpace ℂ G)
  have hN_V2P : N_G (Matrix.toEuclideanLin (V - (2 : ℝ) • P₀ ^ 2)) ≤ 2 := by
    rw [map_sub]; refine (map_sub_le_add N_G _ _).trans ?_
    rw [nuclear_toEuclideanLin_of_posSemidef hV_psd, hV_tr, RCLike.one_re,
      nuclear_toEuclideanLin_of_posSemidef ((hP₀.pow 2).smul (by norm_num)),
      Matrix.trace_smul, htr₀, RCLike.smul_re]; norm_num
  let T₀ : ℝ → ℝ := fun ε ↦ ε ^ 2 / (1 + 2 * ε ^ 2)
  have hT₀_nonneg (ε : ℝ) : 0 ≤ T₀ ε := div_nonneg (sq_nonneg _) (by positivity)
  have hT₀_lt_half (ε : ℝ) : T₀ ε < 1 / 2 := by
    dsimp only [T₀]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hdist (ε : ℝ) :
      (1 / 2 : ℝ) * N_G (Matrix.toEuclideanLin (P_ε ε ^ 2 - P₀ ^ 2)) ≤ T₀ ε := by
    rw [hPε_diff, nuclear_toEuclideanLin_real_smul, abs_of_nonneg (hT₀_nonneg ε)]
    nlinarith [hT₀_nonneg ε]
  let I₀ : ℝ := condMutualInfo (purifiedState P₀ P₁)
  let I_ε : ℝ → ℝ := fun ε ↦ condMutualInfo (purifiedState (P_ε ε) P₁)
  let K_log : ℝ := Real.log (Fintype.card (G ⊕ G) - 1) + Real.log (Fintype.card G - 1)
  let B : ℝ → ℝ := fun ε ↦
    (2 / Real.log 2) * ((K_log + 2) * (ε / (1 + 2 * ε ^ 2)) +
      2 * (1 / (1 + 2 * ε ^ 2)) * (2 * Real.negMulLog ε + ε * Real.log (1 + 2 * ε ^ 2)))
  have hCMI_diff (ε : ℝ) (hε : 0 < ε) : |I_ε ε - I₀| ≤ ε * B ε := by
    have hPε := hPε_psd ε hε.le
    have hρ_ε := isDensityMatrix_fromBlocks_of_trace_half (hPε.pow 2) (hP₁.pow 2) (hPε_tr ε) htr₁
    have hρ_0 := isDensityMatrix_fromBlocks_of_trace_half (hP₀.pow 2) (hP₁.pow 2) htr₀ htr₁
    have hσ_ε : (P_ε ε ^ 2 + P₁ ^ 2).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
      ⟨(hPε.pow 2).add (hP₁.pow 2), by rw [Matrix.trace_add, hPε_tr ε, htr₁]; norm_num⟩
    have hσ_0 : (P₀ ^ 2 + P₁ ^ 2).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
      ⟨(hP₀.pow 2).add (hP₁.pow 2), by rw [Matrix.trace_add, htr₀, htr₁]; norm_num⟩
    have hsub_block : Matrix.fromBlocks (P_ε ε ^ 2) 0 0 (P₁ ^ 2) -
        Matrix.fromBlocks (P₀ ^ 2) 0 0 (P₁ ^ 2) =
        Matrix.fromBlocks (P_ε ε ^ 2 - P₀ ^ 2) 0 0 0 := by ext (i | i) (j | j) <;> simp
    have hT_block : (1 / 2 : ℝ) * TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
        (EuclideanSpace ℂ (G ⊕ G)) (EuclideanSpace ℂ (G ⊕ G))
        (Matrix.toEuclideanLin (Matrix.fromBlocks (P_ε ε ^ 2) 0 0 (P₁ ^ 2) -
          Matrix.fromBlocks (P₀ ^ 2) 0 0 (P₁ ^ 2))) ≤ T₀ ε := by
      rw [hsub_block, nuclear_toEuclideanLin_fromBlocks_zero_right
        ((hPε.pow 2).isHermitian.sub (hP₀.pow 2).isHermitian)]
      exact hdist ε
    have hT_sum : (1 / 2 : ℝ) * N_G (Matrix.toEuclideanLin
        ((P_ε ε ^ 2 + P₁ ^ 2) - (P₀ ^ 2 + P₁ ^ 2))) ≤ T₀ ε := by
      rw [add_sub_add_right_eq_sub]; exact hdist ε
    have hAF₁ := abs_vonNeumannEntropyTwo_sub_le_of_traceDist_le hcardGG hρ_ε hρ_0 hT_block
      (lt_one_sub_inv_of_lt_half hcardGG (hT₀_lt_half ε))
    have hAF₂ := abs_vonNeumannEntropyTwo_sub_le_of_traceDist_le hcardG hσ_ε hσ_0 hT_sum
      (lt_one_sub_inv_of_lt_half hcardG (hT₀_lt_half ε))
    have hI_eq : I_ε ε - I₀ =
        2 * ((Matrix.fromBlocks (P_ε ε ^ 2) 0 0 (P₁ ^ 2)).vonNeumannEntropyTwo -
          (Matrix.fromBlocks (P₀ ^ 2) 0 0 (P₁ ^ 2)).vonNeumannEntropyTwo) -
        2 * ((P_ε ε ^ 2 + P₁ ^ 2).vonNeumannEntropyTwo -
          (P₀ ^ 2 + P₁ ^ 2).vonNeumannEntropyTwo) := by
      dsimp only [I_ε, I₀]
      rw [condMutualInfo_purifiedState hPε hP₁, condMutualInfo_purifiedState hP₀ hP₁]; ring
    have hlog_sub := negMulLog_one_sub_le (x := T₀ ε) (by linarith [hT₀_lt_half ε])
    have hlog_T₀ : Real.negMulLog (T₀ ε) =
        (ε / (1 + 2 * ε ^ 2)) * (2 * Real.negMulLog ε + ε * Real.log (1 + 2 * ε ^ 2)) := by
      have hden : 0 < 1 + 2 * ε ^ 2 := by positivity
      dsimp only [Real.negMulLog, T₀]
      rw [Real.log_div (pow_ne_zero 2 hε.ne') hden.ne', Real.log_pow]; push_cast; ring
    have hB_eq : ε * B ε = (2 / Real.log 2) *
        (T₀ ε * K_log + 2 * Real.negMulLog (T₀ ε) + 2 * T₀ ε) := by
      dsimp only [B, T₀]; rw [hlog_T₀]; ring
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : |I_ε ε - I₀| ≤ (2 / Real.log 2) *
        (T₀ ε * K_log + 2 * Real.negMulLog (T₀ ε) + 2 * Real.negMulLog (1 - T₀ ε)) := by
      have h2x (x : ℝ) : |2 * x| = 2 * |x| := by rw [abs_mul, abs_of_pos zero_lt_two]
      have h1' := add_le_add (mul_le_mul_of_nonneg_left hAF₁ zero_le_two)
        (mul_le_mul_of_nonneg_left hAF₂ zero_le_two)
      rw [← h2x, ← h2x] at h1'
      rw [hI_eq]; refine ((abs_sub _ _).trans h1').trans_eq ?_; dsimp only [K_log]; ring
    rw [hB_eq]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_two hlog2.le))
  let q : ℝ → ℝ := fun ε ↦
    (2 * a - 2 * c * ε / (Real.sqrt (1 + 2 * ε ^ 2) + 1)) / Real.sqrt (1 + 2 * ε ^ 2)
  have hq_eq (ε : ℝ) (hε : 0 < ε) : (c' ε - c) / ε = q ε := by
    rw [hc'_eq]
    have hden : 0 < Real.sqrt (1 + 2 * ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hden1 : 0 < Real.sqrt (1 + 2 * ε ^ 2) + 1 := by linarith
    have hconj : Real.sqrt (1 + 2 * ε ^ 2) - 1 = 2 * ε ^ 2 / (Real.sqrt (1 + 2 * ε ^ 2) + 1) := by
      rw [eq_div_iff hden1.ne']
      linarith [sq_sub_sq (Real.sqrt (1 + 2 * ε ^ 2)) 1,
        Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 * ε ^ 2)]
    calc ((c + 2 * a * ε) / Real.sqrt (1 + 2 * ε ^ 2) - c) / ε
        = (2 * a * ε - c * (Real.sqrt (1 + 2 * ε ^ 2) - 1)) /
            (ε * Real.sqrt (1 + 2 * ε ^ 2)) := by field_simp [hε.ne', hden.ne']; ring
      _ = q ε := by dsimp only [q]; rw [hconj]; field_simp [hε.ne', hden.ne', hden1.ne']
  have hB_cont : ContinuousAt B 0 := ContinuousAt.mul continuousAt_const (ContinuousAt.add
    (ContinuousAt.mul continuousAt_const (continuousAt_id.div (by fun_prop) (by norm_num)))
    (ContinuousAt.mul (ContinuousAt.mul continuousAt_const
      (continuousAt_const.div (by fun_prop) (by norm_num)))
      ((continuousAt_const.mul Real.continuous_negMulLog.continuousAt).add
        (continuousAt_id.mul ((Real.continuousAt_log (by norm_num)).comp
          (by fun_prop : ContinuousAt (fun ε : ℝ ↦ 1 + 2 * ε ^ 2) 0))))))
  have hq_cont : ContinuousAt q 0 := by
    have hsq0 : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (1 + 2 * ε ^ 2)) 0 := by fun_prop
    exact (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div
      (hsq0.add continuousAt_const) (by norm_num))).div hsq0 (by norm_num)
  have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 (2 * a)) :=
    ((show q 0 = 2 * a by simp [q]) ▸ hq_cont.tendsto).mono_left nhdsWithin_le_nhds
  have hdiff_lim : Tendsto (fun ε ↦ q ε * I₀ - c * B ε) (𝓝[>] 0) (𝓝 (2 * a * I₀)) := by
    have hB_lim : Tendsto B (𝓝[>] 0) (𝓝 0) :=
      ((show B 0 = 0 by simp [B]) ▸ hB_cont.tendsto).mono_left nhdsWithin_le_nhds
    simpa using (hq_lim.mul_const I₀).sub (hB_lim.const_mul c)
  obtain ⟨ε, ⟨hε_pos, hq_pos⟩, hdiff_pos⟩ := ((eventually_mem_nhdsWithin.and
    (hq_lim.eventually (Ioi_mem_nhds (by positivity)))).and
    (hdiff_lim.eventually (Ioi_mem_nhds (mul_pos (by positivity) hpos)))).exists
  have hε_gt : c < c' ε := by
    have h := mul_pos hε_pos hq_pos
    rw [← hq_eq ε hε_pos, mul_div_cancel₀ _ hε_pos.ne', sub_pos] at h; exact h
  obtain ⟨ω', hω', htr', hcmi'⟩ := case_one_extension_eq hc₀.le hε_gt.le (hc'_pos ε hε_pos.le)
    (isDensityMatrix_purifiedState (hPε_psd ε hε_pos.le) hP₁ (hPε_tr ε) htr₁)
    (partialTraceRight_purifiedState (hPε_psd ε hε_pos.le) hP₁ (hPε_tr ε) htr₁) hD
  refine ⟨ω', hω', htr', ?_⟩
  rw [hcmi', div_mul_eq_mul_div, div_lt_iff₀ (hc'_pos ε hε_pos.le)]
  have hIε_le : I_ε ε - I₀ ≤ ε * B ε := (abs_le.mp (hCMI_diff ε hε_pos)).2
  have hmul := mul_pos hε_pos hdiff_pos
  rw [mul_sub, ← mul_assoc, ← hq_eq ε hε_pos, mul_div_cancel₀ _ hε_pos.ne'] at hmul
  change c * I_ε ε < I₀ * c' ε
  nlinarith [hc₀.le]

/-- Case 2 (`main.tex` lines 179–198): when `2 Re Tr(P₀ P₁) = c` and `ker P₀ ≠ ker P₁`, perturbing
one of `P₀, P₁` into the kernel of the other increases the coherence to `c'_ε > c` and produces an
extension of `dephasedBell c` on `Fin D'` (`card G + 2 ≤ D'`) with strictly lower CMI. -/
theorem case_two_extension_lt {c : ℝ} {D' : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (hc₀ : 0 < c) {P₀ P₁ : Matrix G G ℂ} (hP₀ : P₀.PosSemidef) (hP₁ : P₁.PosSemidef)
    (htr₀ : (P₀ ^ 2).trace = 1 / 2) (htr₁ : (P₁ ^ 2).trace = 1 / 2)
    (htr01 : 2 * RCLike.re (P₀ * P₁).trace = c)
    (hker : LinearMap.ker P₀.mulVecLin ≠ LinearMap.ker P₁.mulVecLin)
    (hpos : 0 < condMutualInfo (purifiedState P₀ P₁)) (hD : Fintype.card G + 2 ≤ D') :
    ∃ ω' : Matrix ((Fin 2 × Fin 2) × Fin D') ((Fin 2 × Fin 2) × Fin D') ℂ,
      ω'.IsDensityMatrix ∧ ω'.partialTraceRight = dephasedBell c ∧
      condMutualInfo ω' < condMutualInfo (purifiedState P₀ P₁) := by
  by_cases hle : LinearMap.ker P₀.mulVecLin ≤ LinearMap.ker P₁.mulVecLin
  · have hnot : ¬ LinearMap.ker P₁.mulVecLin ≤ LinearMap.ker P₀.mulVecLin :=
      fun h ↦ hker (le_antisymm hle h)
    rw [IsConcreteLE.not_le_iff_exists] at hnot
    obtain ⟨w, hw₁, hw₀⟩ := hnot
    have htr10 : 2 * RCLike.re (P₁ * P₀).trace = c := by rw [Matrix.trace_mul_comm]; exact htr01
    have hswap : condMutualInfo (purifiedState P₁ P₀) = condMutualInfo (purifiedState P₀ P₁) := by
      rw [condMutualInfo_purifiedState hP₁ hP₀, condMutualInfo_purifiedState hP₀ hP₁,
        vonNeumannEntropyTwo_fromBlocks_zero (hP₁.pow 2).isHermitian (hP₀.pow 2).isHermitian,
        vonNeumannEntropyTwo_fromBlocks_zero (hP₀.pow 2).isHermitian (hP₁.pow 2).isHermitian,
        add_comm (P₁ ^ 2).vonNeumannEntropyTwo, add_comm (P₁ ^ 2) (P₀ ^ 2)]
    rw [← hswap]
    exact case_two_extension_lt_aux hc₀ hP₁ hP₀ htr₁ htr₀ htr10 (hswap.symm ▸ hpos) hD
      ⟨w, fun h ↦ hw₀ (h ▸ Submodule.zero_mem _), by simpa using hw₁, by simpa using hw₀⟩
  · rw [IsConcreteLE.not_le_iff_exists] at hle
    obtain ⟨w, hw₀, hw₁⟩ := hle
    exact case_two_extension_lt_aux hc₀ hP₀ hP₁ htr₀ htr₁ htr01 hpos hD
      ⟨w, fun h ↦ hw₁ (h ▸ Submodule.zero_mem _), by simpa using hw₀, by simpa using hw₁⟩

end CaseTwo

end Papers.arxiv_2609_14031
