module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Sharma, "Second-Jet Equivariant
   $\eta$ Separations on Lens Spaces", arXiv:2606.06403, https://arxiv.org/abs/2606.06403.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06403.CongruenceShells
public import Papers.arxiv_2606_06403.EquivariantSpinLens
public import Papers.arxiv_2606_06403.NormalizedResidualGerm
public import Papers.arxiv_2606_06403.ResidualEtaContinuation

/-!
# Scalar Shadows, Ordinary Eta Invariant, and the Square Family (`arXiv:2606.06403`, §4)

This module formalizes all residue-level scalar and ordinary-`η` blindness results of Section 4,
connecting the analytically continued ordinary Dirac `η` invariant `ordinaryDiracEta P q` to the
trigonometric `η` sum `trigEtaSum P q.val.val` under standard Lean axioms
(`ResidualEtaContinuation` and `NormalizedResidualGerm`):

## Main definitions

* `Papers.arxiv_2606_06403.scalarMultiplicity`: same-level scalar multiplicity pair
  `m_k(p, q) = (χ_k^+(p, q; 1), χ_k^-(p, q; 1))`.
* `Papers.arxiv_2606_06403.ordinaryDiracEta`: analytically continued ordinary spin Dirac `η`
  invariant `η_D(L(P, q)) = resEtaCont P q 0 0`.
* `Papers.arxiv_2606_06403.sqUnit1`, `Papers.arxiv_2606_06403.sqUnit2`: the square-family unit
  parameters `q₁ = ℓ - 1` and `q₂ = 2ℓ - 1` in `(ℤ / ℓ²ℤ)ˣ` for `ℓ ≥ 5`.

## Main results

* `Papers.arxiv_2606_06403.ordinaryDiracEta_eq_trigEtaSum`: exact identity
  `ordinaryDiracEta P q = (1 / (2 P)) * trigEtaSum P q.val.val` for odd `P ≥ 3`.
* `Papers.arxiv_2606_06403.scalar_multiplicity_not_determine_residue`: same-level scalar
  multiplicity separation for `L(11, 2)` vs `L(11, 4)` at `k = 3`, ruling out `-q`, `q⁻¹`, `-q⁻¹`.
* `Papers.arxiv_2606_06403.L25_pair_nontriviality`,
  `Papers.arxiv_2606_06403.ordinary_eta_shadow_blindness`: ordinary-`η` and scalar-multiplicity
  blindness for `L(25, 4)` vs `L(25, 9)` at `k = 4`.
* `Papers.arxiv_2606_06403.square_family_shells_one`,
  `Papers.arxiv_2606_06403.square_family_shells_two`,
  `Papers.arxiv_2606_06403.square_family_spin_fourier_residues`: exact parity-shell and
  spin-Fourier residue formulas in the infinite square-modulus family `P = ℓ²` (odd `ℓ ≥ 5`).
* `Papers.arxiv_2606_06403.square_family_ordinary_eta_equality`,
  `Papers.arxiv_2606_06403.infinite_ordinary_eta_blind_separation`,
  `Papers.arxiv_2606_06403.square_family_pair_nontriviality`: infinite family of
  ordinary-`η`-blind separations and nontriviality of `(ℓ - 1, 2ℓ - 1)` modulo `ℓ²`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_06403

/-! ### Same-level scalar multiplicity pair, ordinary Dirac `η`, and square-family units -/

/-- Same-level scalar multiplicity pair `m_k(p, q) = (χ_k^+(p, q; 1), χ_k^-(p, q; 1))`. -/
noncomputable def scalarMultiplicity (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) : ℤ × ℤ :=
  (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharPos p q k),
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharNeg p q k))

theorem scalarMultiplicity_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    scalarMultiplicity p q k =
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharPos p q k),
        LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (shellCharNeg p q k)) := (rfl)

/-- Agreement of `scalarMultiplicity` with the actual Dirac eigenspace `ℂ`-dimensions
`(eval₂ 1 (spinFourierChar X.posSpin2Rep), eval₂ 1 (spinFourierChar X.negSpin2Rep))` (`§2.2`,
`§4.1`). -/
theorem scalarMultiplicity_eq_dirac_dims (X : EquivariantSpinLensSpace) :
    scalarMultiplicity X.p X.q X.level =
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (spinFourierChar X.posSpin2Rep),
        LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (spinFourierChar X.negSpin2Rep)) := by
  rw [scalarMultiplicity_def, X.spinFourierChar_posSpin2Rep, X.spinFourierChar_negSpin2Rep]

/-- Ordinary spin Dirac `η` invariant `η_D(L(P, q)) = resEtaCont P q 0 0` obtained by analytic
continuation of the equivariant `η` series to `s = 0` at `δ = 0`. -/
noncomputable def ordinaryDiracEta (P : ℕ) (q : (ZMod P)ˣ) : ℂ :=
  resEtaCont P q 0 0

theorem ordinaryDiracEta_def (P : ℕ) (q : (ZMod P)ˣ) :
    ordinaryDiracEta P q = resEtaCont P q 0 0 := (rfl)

/-- **Ordinary Dirac `η` normalization identity (`§4.2`).**
For odd `P ≥ 3` and `q ∈ (ℤ/Pℤ)ˣ`, `ordinaryDiracEta P q` equals
`(1 / (2 P)) * trigEtaSum P q.val`, linking the analytic `s = 0` continuation directly to the
trigonometric `η` sum. -/
theorem ordinaryDiracEta_eq_trigEtaSum {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P) (q : (ZMod P)ˣ) :
    ordinaryDiracEta P q = (1 / (2 * (P : ℂ))) * (trigEtaSum P q.val.val : ℂ) := by
  have : NeZero P := ⟨by omega⟩
  have hlt : q.val.val < P := ZMod.val_lt q.val
  have hcop : Nat.Coprime q.val.val P :=
    (ZMod.isUnit_iff_coprime q.val.val P).mp (by rw [ZMod.natCast_zmod_val]; exact q.isUnit)
  have h0 : |(0 : ℝ)| < Real.pi / (P : ℝ) := by
    rw [abs_zero]; exact div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hspin : spinLiftRep P q = oddSpinLift P q.val.val := by
    rw [spinLiftRep_def, oddSpinLift_eq_of_lt hlt]
    by_cases hodd : Odd q.val.val
    · have hm : q.val.val % 2 = 1 := Nat.odd_iff.mp hodd
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h,
        ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    · have hm : q.val.val % 2 ≠ 1 := fun hm ↦ hodd (Nat.odd_iff.mpr hm)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  have hgerm : normResEtaGerm P q.val.val 0 = trigEtaSum P q.val.val :=
    normResEtaGerm_zero_eq_trigEtaSum hP hcop hlt
  rw [ordinaryDiracEta_def, resEtaCont_zero_eq_spinLiftRep hP hP3 q h0, hspin, ← hgerm,
    normResEtaGerm_def, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_inv, ← mul_inv, mul_comm]

/-- Square-family first unit parameter `q₁ = ℓ - 1 ∈ (ℤ / ℓ²ℤ)ˣ` for `ℓ ≥ 5`. -/
def sqUnit1 (l : ℕ) (hl : 5 ≤ l) : (ZMod (l ^ 2))ˣ :=
  ZMod.unitOfCoprime (l - 1) (by
    rw [Nat.coprime_pow_right_iff (by decide : 0 < 2)]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpl hpa ↦ ?_)
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ l)] at hpl
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpa).mpr hpl))

/-- Square-family second unit parameter `q₂ = 2ℓ - 1 ∈ (ℤ / ℓ²ℤ)ˣ` for `ℓ ≥ 5`. -/
def sqUnit2 (l : ℕ) (hl : 5 ≤ l) : (ZMod (l ^ 2))ˣ :=
  ZMod.unitOfCoprime (2 * l - 1) (by
    rw [Nat.coprime_pow_right_iff (by decide : 0 < 2)]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpl hpa ↦ ?_)
    have h2l : p ∣ 2 * l := dvd_mul_of_dvd_right hpl 2
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * l)] at h2l
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpa).mpr h2l))

@[simp]
theorem sqUnit1_coe (l : ℕ) (hl : 5 ≤ l) :
    ((sqUnit1 l hl : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) = ((l - 1 : ℕ) : ZMod (l ^ 2)) := by
  simp [sqUnit1, ZMod.coe_unitOfCoprime]

@[simp]
theorem sqUnit2_coe (l : ℕ) (hl : 5 ≤ l) :
    ((sqUnit2 l hl : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) = ((2 * l - 1 : ℕ) : ZMod (l ^ 2)) := by
  simp [sqUnit2, ZMod.coe_unitOfCoprime]

theorem sqUnit1_val_val (l : ℕ) (hl : 5 ≤ l) : (sqUnit1 l hl).val.val = l - 1 := by
  have : NeZero (l ^ 2) := ⟨by positivity⟩
  have hsq : 5 * l ≤ l ^ 2 := by nlinarith
  change ((sqUnit1 l hl : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)).val = l - 1
  rw [sqUnit1_coe l hl, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem sqUnit2_val_val (l : ℕ) (hl : 5 ≤ l) : (sqUnit2 l hl).val.val = 2 * l - 1 := by
  have : NeZero (l ^ 2) := ⟨by positivity⟩
  have hsq : 5 * l ≤ l ^ 2 := by nlinarith
  change ((sqUnit2 l hl : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)).val = 2 * l - 1
  rw [sqUnit2_coe l hl, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem shellRedDiff_eq_sub_symModeRed (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ)
    {m n : ℕ+} (hm : shellCharPos p q k = symMode m) (hn : shellCharNeg p q k = symMode n) :
    shellRedDiff p q k = symModeRed m - symModeRed n := by
  rw [shellRedDiff_def]
  have hd : (⟨shellCharDiff p q k, shellCharDiff_mem_invariant p q k⟩ : RSpinInvariant) =
      symModeInv m - symModeInv n := by
    apply Subtype.ext
    change shellCharDiff p q k = ((symModeInv m - symModeInv n : RSpinInvariant) : RSpin)
    rw [shellCharDiff_def, hm, hn, AddSubgroupClass.coe_sub, symModeInv_coe, symModeInv_coe]
  rw [hd, map_sub, symModeRed_def, symModeRed_def]

/-! ### Separation from ordinary scalar multiplicity (§4.1) -/

private theorem odd_int_iff_mod2 (x : ℤ) : Odd x ↔ x % 2 = 1 := by
  constructor
  · rintro ⟨t, rfl⟩; omega
  · intro h; exact ⟨x / 2, by omega⟩

private def localOdd7 : Finset ℤ := {-7, -5, -3, -1, 1, 3, 5, 7}

private theorem mem_localOdd7 {x : ℤ} (hx : Odd x) (hbd : x.natAbs ≤ 7) :
    x ∈ localOdd7 := by
  have hx0 : x = -7 ∨ x = -5 ∨ x = -3 ∨ x = -1 ∨ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 := by
    obtain ⟨t, rfl⟩ := hx; omega
  rcases hx0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mem_localOdd7_pair_of_affine {p : ℕ} {q : (ZMod p)ˣ} {r : ℕ} {a : ℤ × ℤ}
    (ha : a ∈ affineShell p q 3 r) : r < 4 ∧ a ∈ localOdd7 ×ˢ localOdd7 := by
  have hr : r ≤ 3 := le_of_mem_affineShell ha
  rw [mem_affineShell] at ha
  obtain ⟨h1, h2, _, hnorm⟩ := ha
  have htwo := two_mul_spinOneNorm h1 h2
  rw [hnorm] at htwo
  have hpos1 : 1 ≤ a.1.natAbs := Int.natAbs_pos.mpr (by obtain ⟨t, ht⟩ := h1; omega)
  have hpos2 : 1 ≤ a.2.natAbs := Int.natAbs_pos.mpr (by obtain ⟨t, ht⟩ := h2; omega)
  refine ⟨by omega, Finset.mem_product.mpr ⟨mem_localOdd7 h1 (by omega), mem_localOdd7 h2 ?_⟩⟩
  omega

private theorem mem_posParityShell_11_iff {q : (ZMod 11)ˣ} {qZ : ℤ}
    (hq : (q : ZMod 11) = (qZ : ZMod 11)) {r : ℕ} (a : ℤ × ℤ) :
    a ∈ posParityShell 11 q 3 r ↔
      a ∈ localOdd7 ×ˢ localOdd7 ∧ (a.1 + qZ * a.2) % 11 = 0 ∧
        (a.1.natAbs + a.2.natAbs) / 2 = 4 - r ∧
        ((if a.1 < 0 then 1 else 0) + (if a.2 < 0 then 1 else 0)) % 2 = (r + 1) % 2 := by
  rw [mem_posParityShell, spinOneNorm_def, signParity_def]
  constructor
  · rintro ⟨h1, h2, hcong, hnorm, hpar⟩
    have ha_aff : a ∈ affineShell 11 q 3 r :=
      (mem_affineShell 11 q 3 r a).mpr ⟨h1, h2, hcong, by rw [spinOneNorm_def]; exact hnorm⟩
    have hdvd : ((11 : ℕ) : ℤ) ∣ a.1 + qZ * a.2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, ← hq]
      exact hcong
    exact ⟨(mem_localOdd7_pair_of_affine ha_aff).2, Int.emod_eq_zero_of_dvd hdvd, hnorm, hpar⟩
  · rintro ⟨hmem, hmod, hnorm, hpar⟩
    have hodd7 : ∀ x ∈ localOdd7, x % 2 = 1 := by decide
    have hmem' := Finset.mem_product.mp hmem
    refine ⟨(odd_int_iff_mod2 a.1).mpr (hodd7 a.1 hmem'.1),
      (odd_int_iff_mod2 a.2).mpr (hodd7 a.2 hmem'.2), ?_, hnorm, hpar⟩
    have hcast : ((a.1 + qZ * a.2 : ℤ) : ZMod 11) =
        (a.1 : ZMod 11) + (q : ZMod 11) * (a.2 : ZMod 11) := by
      push_cast; rw [hq]
    rw [← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero hmod

private theorem mem_negParityShell_11_iff {q : (ZMod 11)ˣ} {qZ : ℤ}
    (hq : (q : ZMod 11) = (qZ : ZMod 11)) {r : ℕ} (a : ℤ × ℤ) :
    a ∈ negParityShell 11 q 3 r ↔
      a ∈ localOdd7 ×ˢ localOdd7 ∧ (a.1 + qZ * a.2) % 11 = 0 ∧
        (a.1.natAbs + a.2.natAbs) / 2 = 4 - r ∧
        ((if a.1 < 0 then 1 else 0) + (if a.2 < 0 then 1 else 0)) % 2 = r % 2 := by
  rw [mem_negParityShell, spinOneNorm_def, signParity_def]
  constructor
  · rintro ⟨h1, h2, hcong, hnorm, hpar⟩
    have ha_aff : a ∈ affineShell 11 q 3 r :=
      (mem_affineShell 11 q 3 r a).mpr ⟨h1, h2, hcong, by rw [spinOneNorm_def]; exact hnorm⟩
    have hdvd : ((11 : ℕ) : ℤ) ∣ a.1 + qZ * a.2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, ← hq]
      exact hcong
    exact ⟨(mem_localOdd7_pair_of_affine ha_aff).2, Int.emod_eq_zero_of_dvd hdvd, hnorm, hpar⟩
  · rintro ⟨hmem, hmod, hnorm, hpar⟩
    have hodd7 : ∀ x ∈ localOdd7, x % 2 = 1 := by decide
    have hmem' := Finset.mem_product.mp hmem
    refine ⟨(odd_int_iff_mod2 a.1).mpr (hodd7 a.1 hmem'.1),
      (odd_int_iff_mod2 a.2).mpr (hodd7 a.2 hmem'.2), ?_, hnorm, hpar⟩
    have hcast : ((a.1 + qZ * a.2 : ℤ) : ZMod 11) =
        (a.1 : ZMod 11) + (q : ZMod 11) * (a.2 : ZMod 11) := by
      push_cast; rw [hq]
    rw [← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero hmod

/-- **Theorem (`§4.1`, Scalar multiplicity does not determine the reduced Spin-Fourier residue).**
For `L(11, 2)` and `L(11, 4)` at Dirac level `k = 3`, both data have `m₃(11, q) = (2, 2)`, yet
their reduced Spin-Fourier residues differ (`A₁ - A₅ ≠ A₁ - A₇`), and
`4 ∉ {-2, 2⁻¹, -2⁻¹} (mod 11)`. -/
theorem scalar_multiplicity_not_determine_residue :
    let q₁ : (ZMod 11)ˣ := ZMod.unitOfCoprime 2 (by decide)
    let q₂ : (ZMod 11)ˣ := ZMod.unitOfCoprime 4 (by decide)
    let X₁ : EquivariantSpinLensSpace := EquivariantSpinLensSpace.mkCanonical 11 (by decide) q₁ 3
    let X₂ : EquivariantSpinLensSpace := EquivariantSpinLensSpace.mkCanonical 11 (by decide) q₂ 3
    scalarMultiplicity 11 q₁ 3 = (2, 2) ∧
      scalarMultiplicity 11 q₂ 3 = (2, 2) ∧
      shellCharDiff 11 q₁ 3 = symMode 1 - symMode 5 ∧
      shellCharDiff 11 q₂ 3 = symMode 1 - symMode 7 ∧
      X₁.reducedResidue ≠ X₂.reducedResidue ∧
      q₂ ≠ -q₁ ∧ q₂ ≠ q₁⁻¹ ∧ q₂ ≠ -q₁⁻¹ := by
  intro q₁ q₂ X₁ X₂
  have hq1_val : (q₁ : ZMod 11) = ((2 : ℤ) : ZMod 11) := by simp [q₁, ZMod.coe_unitOfCoprime]
  have hq2_val : (q₂ : ZMod 11) = ((4 : ℤ) : ZMod 11) := by simp [q₂, ZMod.coe_unitOfCoprime]
  have hp1_dec : ∀ r ∈ Finset.range 4, ∀ x ∈ localOdd7 ×ˢ localOdd7,
      ((x.1 + 2 * x.2) % 11 = 0 ∧ (x.1.natAbs + x.2.natAbs) / 2 = 4 - r ∧
        ((if x.1 < 0 then 1 else 0) + (if x.2 < 0 then 1 else 0)) % 2 = (r + 1) % 2 ↔
        r = 1 ∧ (x = (1, 5) ∨ x = (-1, -5))) := by decide
  have hn1_dec : ∀ r ∈ Finset.range 4, ∀ x ∈ localOdd7 ×ˢ localOdd7,
      ((x.1 + 2 * x.2) % 11 = 0 ∧ (x.1.natAbs + x.2.natAbs) / 2 = 4 - r ∧
        ((if x.1 < 0 then 1 else 0) + (if x.2 < 0 then 1 else 0)) % 2 = r % 2 ↔
        r = 0 ∧ (x = (5, 3) ∨ x = (-5, -3))) := by decide
  have hp2_dec : ∀ r ∈ Finset.range 4, ∀ x ∈ localOdd7 ×ˢ localOdd7,
      ((x.1 + 4 * x.2) % 11 = 0 ∧ (x.1.natAbs + x.2.natAbs) / 2 = 4 - r ∧
        ((if x.1 < 0 then 1 else 0) + (if x.2 < 0 then 1 else 0)) % 2 = (r + 1) % 2 ↔
        r = 2 ∧ (x = (1, -3) ∨ x = (-1, 3))) := by decide
  have hn2_dec : ∀ r ∈ Finset.range 4, ∀ x ∈ localOdd7 ×ˢ localOdd7,
      ((x.1 + 4 * x.2) % 11 = 0 ∧ (x.1.natAbs + x.2.natAbs) / 2 = 4 - r ∧
        ((if x.1 < 0 then 1 else 0) + (if x.2 < 0 then 1 else 0)) % 2 = r % 2 ↔
        r = 0 ∧ (x = (7, 1) ∨ x = (-7, -1))) := by decide
  have hpos1 : shellCharPos 11 q₁ 3 = symMode 1 := by
    rw [shellCharPos_def]
    have hsub : ∀ r ∈ Finset.range 4, r ≠ 1 →
        (∑ a ∈ posParityShell 11 q₁ 3 r, (LaurentPolynomial.T a.1 : RSpin)) = 0 := by
      intro r hr hne
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      exfalso
      have hm := (mem_posParityShell_11_iff hq1_val a).mp ha
      exact hne ((hp1_dec r hr a hm.1).mp hm.2).1
    rw [Finset.sum_eq_single 1 hsub (fun h ↦ absurd (by decide : 1 ∈ Finset.range 4) h)]
    have hset : posParityShell 11 q₁ 3 1 = {(1, 5), (-1, -5)} := by
      ext a
      rw [mem_posParityShell_11_iff hq1_val a, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hm⟩; exact ((hp1_dec 1 (by decide) a hx).mp hm).2
      · rintro (rfl | rfl) <;> exact ⟨by decide, by decide⟩
    rw [hset, Finset.sum_pair (by decide), symMode_def]; rfl
  have hneg1 : shellCharNeg 11 q₁ 3 = symMode 5 := by
    rw [shellCharNeg_def]
    have hsub : ∀ r ∈ Finset.range 4, r ≠ 0 →
        (∑ a ∈ negParityShell 11 q₁ 3 r, (LaurentPolynomial.T a.1 : RSpin)) = 0 := by
      intro r hr hne
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      exfalso
      have hm := (mem_negParityShell_11_iff hq1_val a).mp ha
      exact hne ((hn1_dec r hr a hm.1).mp hm.2).1
    rw [Finset.sum_eq_single 0 hsub (fun h ↦ absurd (by decide : 0 ∈ Finset.range 4) h)]
    have hset : negParityShell 11 q₁ 3 0 = {(5, 3), (-5, -3)} := by
      ext a
      rw [mem_negParityShell_11_iff hq1_val a, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hm⟩; exact ((hn1_dec 0 (by decide) a hx).mp hm).2
      · rintro (rfl | rfl) <;> exact ⟨by decide, by decide⟩
    rw [hset, Finset.sum_pair (by decide), symMode_def]; rfl
  have hpos2 : shellCharPos 11 q₂ 3 = symMode 1 := by
    rw [shellCharPos_def]
    have hsub : ∀ r ∈ Finset.range 4, r ≠ 2 →
        (∑ a ∈ posParityShell 11 q₂ 3 r, (LaurentPolynomial.T a.1 : RSpin)) = 0 := by
      intro r hr hne
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      exfalso
      have hm := (mem_posParityShell_11_iff hq2_val a).mp ha
      exact hne ((hp2_dec r hr a hm.1).mp hm.2).1
    rw [Finset.sum_eq_single 2 hsub (fun h ↦ absurd (by decide : 2 ∈ Finset.range 4) h)]
    have hset : posParityShell 11 q₂ 3 2 = {(1, -3), (-1, 3)} := by
      ext a
      rw [mem_posParityShell_11_iff hq2_val a, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hm⟩; exact ((hp2_dec 2 (by decide) a hx).mp hm).2
      · rintro (rfl | rfl) <;> exact ⟨by decide, by decide⟩
    rw [hset, Finset.sum_pair (by decide), symMode_def]; rfl
  have hneg2 : shellCharNeg 11 q₂ 3 = symMode 7 := by
    rw [shellCharNeg_def]
    have hsub : ∀ r ∈ Finset.range 4, r ≠ 0 →
        (∑ a ∈ negParityShell 11 q₂ 3 r, (LaurentPolynomial.T a.1 : RSpin)) = 0 := by
      intro r hr hne
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      exfalso
      have hm := (mem_negParityShell_11_iff hq2_val a).mp ha
      exact hne ((hn2_dec r hr a hm.1).mp hm.2).1
    rw [Finset.sum_eq_single 0 hsub (fun h ↦ absurd (by decide : 0 ∈ Finset.range 4) h)]
    have hset : negParityShell 11 q₂ 3 0 = {(7, 1), (-7, -1)} := by
      ext a
      rw [mem_negParityShell_11_iff hq2_val a, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hm⟩; exact ((hn2_dec 0 (by decide) a hx).mp hm).2
      · rintro (rfl | rfl) <;> exact ⟨by decide, by decide⟩
    rw [hset, Finset.sum_pair (by decide), symMode_def]; rfl
  have hm1 : scalarMultiplicity 11 q₁ 3 = (2, 2) := by
    rw [scalarMultiplicity_def, hpos1, hneg1, symMode_eval_one, symMode_eval_one]
  have hm2 : scalarMultiplicity 11 q₂ 3 = (2, 2) := by
    rw [scalarMultiplicity_def, hpos2, hneg2, symMode_eval_one, symMode_eval_one]
  have hd1 : shellCharDiff 11 q₁ 3 = symMode 1 - symMode 5 := by
    rw [shellCharDiff_def, hpos1, hneg1]
  have hd2 : shellCharDiff 11 q₂ 3 = symMode 1 - symMode 7 := by
    rw [shellCharDiff_def, hpos2, hneg2]
  have hred : X₁.reducedResidue ≠ X₂.reducedResidue := by
    rw [EquivariantSpinLensSpace.mkCanonical_reducedResidue,
      EquivariantSpinLensSpace.mkCanonical_reducedResidue,
      shellRedDiff_eq_sub_symModeRed 11 q₁ 3 hpos1 hneg1,
      shellRedDiff_eq_sub_symModeRed 11 q₂ 3 hpos2 hneg2]
    intro heq
    exact symModeRed_ne (m := 5) (n := 7) (by decide) (sub_right_inj.mp heq)
  refine ⟨hm1, hm2, hd1, hd2, hred, ?_, ?_, ?_⟩
  · intro heq
    have hc := congrArg (Units.val : (ZMod 11)ˣ → ZMod 11) heq
    rw [Units.val_neg, hq1_val, hq2_val] at hc
    exact absurd hc (by decide)
  · intro heq
    have hc := congrArg (fun u : (ZMod 11)ˣ ↦ (u : ZMod 11) * (q₁ : ZMod 11)) heq
    rw [Units.inv_mul, hq1_val, hq2_val] at hc
    exact absurd hc (by decide)
  · intro heq
    have hc := congrArg (fun u : (ZMod 11)ˣ ↦ (u : ZMod 11) * (q₁ : ZMod 11)) heq
    rw [Units.val_neg, neg_mul, Units.inv_mul, hq1_val, hq2_val] at hc
    exact absurd hc (by decide)

/-! ### Square-family shell classification and spin-Fourier residues (§4.3) -/

private theorem one_le_natAbs_of_odd {x : ℤ} (hx : Odd x) : 1 ≤ x.natAbs :=
  Int.natAbs_pos.mpr (by obtain ⟨t, rfl⟩ := hx; omega)

private theorem square_family_affine_diff_cases {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l)
    (q : (ZMod (l ^ 2))ˣ) (hq_mod : (l : ℤ) ∣ (((q : ZMod (l ^ 2)).val : ℕ) : ℤ) + 1)
    {r : ℕ} {a : ℤ × ℤ} (ha : a ∈ affineShell (l ^ 2) q (l - 1) r) :
    a.1 = a.2 ∨ a.1 = a.2 + 2 * (l : ℤ) ∨ a.1 = a.2 - 2 * (l : ℤ) := by
  have : NeZero (l ^ 2) := ⟨by positivity⟩
  rw [mem_affineShell] at ha
  obtain ⟨h1, h2, hcong, hnorm⟩ := ha
  have htwo := two_mul_spinOneNorm h1 h2
  rw [hnorm] at htwo
  have hbound : a.1.natAbs + a.2.natAbs ≤ 2 * l := by omega
  let qZ : ℤ := ((q : ZMod (l ^ 2)).val : ℕ)
  have hq_cast : (qZ : ZMod (l ^ 2)) = (q : ZMod (l ^ 2)) := by simp [qZ]
  have hdvd_sq : ((l ^ 2 : ℕ) : ℤ) ∣ a.1 + qZ * a.2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, hq_cast]
    exact hcong
  have hdvd_l_sum : (l : ℤ) ∣ a.1 + qZ * a.2 :=
    dvd_trans ⟨(l : ℤ), by push_cast; ring⟩ hdvd_sq
  have hdvd_l_diff : (l : ℤ) ∣ a.1 - a.2 := by
    have hrew : a.1 - a.2 = (a.1 + qZ * a.2) - (qZ + 1) * a.2 := by ring
    rw [hrew]
    exact dvd_sub hdvd_l_sum (dvd_mul_of_dvd_left hq_mod a.2)
  have hdvd_2_diff : (2 : ℤ) ∣ a.1 - a.2 := by
    rw [odd_int_iff_mod2] at h1 h2
    exact ⟨(a.1 - a.2) / 2, by omega⟩
  have hcop2l : IsCoprime (2 : ℤ) (l : ℤ) := by
    obtain ⟨m, rfl⟩ := hl_odd
    exact ⟨-(m : ℤ), 1, by push_cast; ring⟩
  obtain ⟨t, ht⟩ := hcop2l.mul_dvd hdvd_2_diff hdvd_l_diff
  have habs_diff : (a.1 - a.2).natAbs ≤ 2 * l := by
    have htri : (a.1 - a.2).natAbs ≤ a.1.natAbs + a.2.natAbs := Int.natAbs_sub_le _ _
    omega
  have hl_pos : (0 : ℤ) < (l : ℤ) := Int.natCast_pos.mpr (by omega)
  have hle_neg2l : -2 * (l : ℤ) ≤ 2 * (l : ℤ) * t := by omega
  have hle_pos2l : 2 * (l : ℤ) * t ≤ 2 * (l : ℤ) := by omega
  have ht_ge : -1 ≤ t := by nlinarith
  have ht_le : t ≤ 1 := by nlinarith
  have hcases : t = 0 ∨ t = 1 ∨ t = -1 := by omega
  rcases hcases with rfl | rfl | rfl
  · left; omega
  · right; left; omega
  · right; right; omega

private theorem square_family_dvd_of_affine {l : ℕ} (hl : 5 ≤ l) (q : (ZMod (l ^ 2))ˣ)
    {qZ : ℤ} (hqZ : (qZ : ZMod (l ^ 2)) = (q : ZMod (l ^ 2)))
    {r : ℕ} {a : ℤ × ℤ} (ha : a ∈ affineShell (l ^ 2) q (l - 1) r) :
    ((l ^ 2 : ℕ) : ℤ) ∣ a.1 + qZ * a.2 := by
  have : NeZero (l ^ 2) := ⟨by positivity⟩
  rw [mem_affineShell] at ha
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, hqZ]
  exact ha.2.2.1

private theorem square_family_diag_eq {l : ℕ} (hl : 5 ≤ l) {b : ℤ}
    (hb_odd : Odd b) (hb_bd : 2 * b.natAbs ≤ 2 * l) (hb_dvd : (l : ℤ) ∣ b) :
    b = (l : ℤ) ∨ b = -(l : ℤ) := by
  have hb1 : 1 ≤ b.natAbs := one_le_natAbs_of_odd hb_odd
  have hb_nat : l ∣ b.natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hb_dvd)
  have hl_le : l ≤ b.natAbs := Nat.le_of_dvd hb1 hb_nat
  have hbsq : b.natAbs = l := by omega
  omega

/-- **Square-family parity-shell classification for `q₁ = ℓ - 1` (`§4.3`, `Prop L808–903`).**
For odd `ℓ ≥ 5`, at level `k = ℓ - 1` in `L(ℓ², ℓ - 1)`, the sole contributing lattice points lie
on `r = 0`: `ℒ_{k,0}^+ = {(ℓ - 2, -(ℓ + 2)), (-(ℓ - 2), ℓ + 2)}` and
`ℒ_{k,0}^- = {(ℓ, ℓ), (-ℓ, -ℓ)}`, while all subshells `r ≥ 1` are empty. -/
theorem square_family_shells_one {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    posParityShell (l ^ 2) (sqUnit1 l hl) (l - 1) 0 =
        {((l : ℤ) - 2, -((l : ℤ) + 2)), (-((l : ℤ) - 2), (l : ℤ) + 2)} ∧
      negParityShell (l ^ 2) (sqUnit1 l hl) (l - 1) 0 =
        {((l : ℤ), (l : ℤ)), (-(l : ℤ), -(l : ℤ))} ∧
      (∀ r : ℕ, 1 ≤ r →
        posParityShell (l ^ 2) (sqUnit1 l hl) (l - 1) r = ∅ ∧
          negParityShell (l ^ 2) (sqUnit1 l hl) (l - 1) r = ∅) := by
  have : NeZero (l ^ 2) := ⟨by positivity⟩
  have hl_ne0 : (l : ℤ) ≠ 0 := by omega
  have hqZ : (((l : ℤ) - 1 : ℤ) : ZMod (l ^ 2)) = (sqUnit1 l hl : ZMod (l ^ 2)) := by
    rw [sqUnit1_coe l hl]
    push_cast [Nat.cast_sub (by omega : 1 ≤ l)]
    rfl
  have hq_mod : (l : ℤ) ∣ (((sqUnit1 l hl : ZMod (l ^ 2)).val : ℕ) : ℤ) + 1 := by
    rw [sqUnit1_val_val l hl]
    refine ⟨1, ?_⟩
    push_cast [Nat.cast_sub (by omega : 1 ≤ l)]
    ring
  have hclass : ∀ r : ℕ, ∀ a : ℤ × ℤ, a ∈ affineShell (l ^ 2) (sqUnit1 l hl) (l - 1) r →
      r = 0 ∧
        (a = ((l : ℤ), (l : ℤ)) ∨ a = (-(l : ℤ), -(l : ℤ)) ∨
          a = ((l : ℤ) - 2, -((l : ℤ) + 2)) ∨ a = (-((l : ℤ) - 2), (l : ℤ) + 2)) := by
    intro r a ha
    have ha_aff := ha
    rw [mem_affineShell] at ha
    obtain ⟨h1, h2, _, hnorm⟩ := ha
    have htwo := two_mul_spinOneNorm h1 h2
    rw [hnorm] at htwo
    have hdvd_sum := square_family_dvd_of_affine hl (sqUnit1 l hl) hqZ ha_aff
    have hcases := square_family_affine_diff_cases hl_odd hl (sqUnit1 l hl) hq_mod ha_aff
    rcases hcases with heq | hplus | hminus
    · have ha_dvd : (l : ℤ) ∣ a.2 := by
        have hrew : a.1 + ((l : ℤ) - 1) * a.2 = (l : ℤ) * a.2 := by rw [heq]; ring
        rw [hrew, show ((l ^ 2 : ℕ) : ℤ) = (l : ℤ) * (l : ℤ) by push_cast; ring] at hdvd_sum
        exact (Int.mul_dvd_mul_iff_left hl_ne0).mp hdvd_sum
      have hdiag := square_family_diag_eq hl h2 (by omega) ha_dvd
      rcases hdiag with hb | hb
      · refine ⟨by omega, Or.inl (Prod.ext (by rw [heq, hb]) hb)⟩
      · refine ⟨by omega, Or.inr (Or.inl (Prod.ext (by rw [heq, hb]) hb))⟩
    · have hb_dvd : (l : ℤ) ∣ a.2 + 2 := by
        have hrew : a.1 + ((l : ℤ) - 1) * a.2 = (l : ℤ) * (a.2 + 2) := by rw [hplus]; ring
        rw [hrew, show ((l ^ 2 : ℕ) : ℤ) = (l : ℤ) * (l : ℤ) by push_cast; ring] at hdvd_sum
        exact (Int.mul_dvd_mul_iff_left hl_ne0).mp hdvd_sum
      have hb_neg : a.2 < 0 := by
        by_contra hge
        push Not at hge
        have ha2_eq0 : a.2 = 0 := by omega
        obtain ⟨t, ht⟩ := h2
        omega
      have ha1_pos : 1 ≤ a.1.natAbs := one_le_natAbs_of_odd h1
      have ha2_lo : -(2 * (l : ℤ)) < a.2 := by omega
      obtain ⟨s, hs⟩ := hb_dvd
      have hs_gt : -2 < s := by
        by_contra hle; push Not at hle
        have hls : (l : ℤ) * s ≤ -2 * (l : ℤ) := by nlinarith
        omega
      have hs_le : s ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hls : (l : ℤ) ≤ (l : ℤ) * s := by nlinarith
        omega
      have hs_cases : s = -1 ∨ s = 0 := by omega
      rcases hs_cases with rfl | rfl
      · have hb_val : a.2 = -((l : ℤ) + 2) := by linarith
        have ha_val : a.1 = (l : ℤ) - 2 := by linarith
        have hnorm_val : a.1.natAbs + a.2.natAbs = 2 * l := by omega
        exact ⟨by omega, Or.inr (Or.inr (Or.inl (Prod.ext ha_val hb_val)))⟩
      · have hb_val : a.2 = -2 := by linarith
        rw [hb_val] at h2
        obtain ⟨t, ht⟩ := h2
        omega
    · have hb_dvd : (l : ℤ) ∣ a.2 - 2 := by
        have hrew : a.1 + ((l : ℤ) - 1) * a.2 = (l : ℤ) * (a.2 - 2) := by rw [hminus]; ring
        rw [hrew, show ((l ^ 2 : ℕ) : ℤ) = (l : ℤ) * (l : ℤ) by push_cast; ring] at hdvd_sum
        exact (Int.mul_dvd_mul_iff_left hl_ne0).mp hdvd_sum
      have hb_pos : 0 < a.2 := by
        by_contra hle
        push Not at hle
        have ha2_eq0 : a.2 = 0 := by omega
        obtain ⟨t, ht⟩ := h2
        omega
      have ha1_pos : 1 ≤ a.1.natAbs := one_le_natAbs_of_odd h1
      have ha2_hi : a.2 < 2 * (l : ℤ) := by omega
      obtain ⟨s, hs⟩ := hb_dvd
      have hs_ge : 0 ≤ s := by
        by_contra hlt; push Not at hlt
        have hls : (l : ℤ) * s ≤ -(l : ℤ) := by nlinarith
        omega
      have hs_lt : s < 2 := by
        by_contra hge; push Not at hge
        have hls : 2 * (l : ℤ) ≤ (l : ℤ) * s := by nlinarith
        omega
      have hs_cases : s = 0 ∨ s = 1 := by omega
      rcases hs_cases with rfl | rfl
      · have hb_val : a.2 = 2 := by linarith
        rw [hb_val] at h2
        obtain ⟨t, ht⟩ := h2
        omega
      · have hb_val : a.2 = (l : ℤ) + 2 := by linarith
        have ha_val : a.1 = -((l : ℤ) - 2) := by linarith
        have hnorm_val : a.1.natAbs + a.2.natAbs = 2 * l := by omega
        exact ⟨by omega, Or.inr (Or.inr (Or.inr (Prod.ext ha_val hb_val)))⟩
  have hodd_lZ : Odd (l : ℤ) := Int.odd_iff.mpr (by obtain ⟨m, rfl⟩ := hl_odd; omega)
  have hodd_lm2 : Odd ((l : ℤ) - 2) := by obtain ⟨m, rfl⟩ := hl_odd; exact ⟨(m : ℤ) - 1, by omega⟩
  have hodd_lp2 : Odd ((l : ℤ) + 2) := by obtain ⟨m, rfl⟩ := hl_odd; exact ⟨(m : ℤ) + 1, by omega⟩
  refine ⟨?_, ?_, fun r hr ↦ ⟨?_, ?_⟩⟩
  · ext a
    simp only [mem_posParityShell, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ha
      have ha_aff : a ∈ affineShell (l ^ 2) (sqUnit1 l hl) (l - 1) 0 := by
        rw [mem_affineShell]; exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
      rcases (hclass 0 a ha_aff).2 with rfl | rfl | rfl | rfl
      · have hp := ha.2.2.2.2
        rw [signParity_def] at hp
        split_ifs at hp
      · have hp := ha.2.2.2.2
        rw [signParity_def] at hp
        split_ifs at hp
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨hodd_lm2, hodd_lp2.neg, ?_, ?_, ?_⟩
        · rw [← hqZ]; push_cast; ring_nf
          have hsq : ((l : ZMod (l ^ 2)) ^ 2) = 0 := by
            have := ZMod.natCast_self (l ^ 2); push_cast at this; exact this
          linear_combination -hsq
        · rw [spinOneNorm_def]; omega
        · rw [signParity_def]; split_ifs <;> omega
      · refine ⟨hodd_lm2.neg, hodd_lp2, ?_, ?_, ?_⟩
        · rw [← hqZ]; push_cast; ring_nf
          have hsq : ((l : ZMod (l ^ 2)) ^ 2) = 0 := by
            have := ZMod.natCast_self (l ^ 2); push_cast at this; exact this
          linear_combination hsq
        · rw [spinOneNorm_def]; omega
        · rw [signParity_def]; split_ifs <;> omega
  · ext a
    simp only [mem_negParityShell, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ha
      have ha_aff : a ∈ affineShell (l ^ 2) (sqUnit1 l hl) (l - 1) 0 := by
        rw [mem_affineShell]; exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
      rcases (hclass 0 a ha_aff).2 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hp := ha.2.2.2.2
        rw [signParity_def] at hp
        split_ifs at hp <;> omega
      · have hp := ha.2.2.2.2
        rw [signParity_def] at hp
        split_ifs at hp <;> omega
    · rintro (rfl | rfl)
      · refine ⟨hodd_lZ, hodd_lZ, ?_, ?_, ?_⟩
        · rw [← hqZ]; push_cast; ring_nf
          have hsq : ((l : ZMod (l ^ 2)) ^ 2) = 0 := by
            have := ZMod.natCast_self (l ^ 2); push_cast at this; exact this
          exact hsq
        · rw [spinOneNorm_def]; omega
        · rw [signParity_def]; split_ifs <;> omega
      · refine ⟨hodd_lZ.neg, hodd_lZ.neg, ?_, ?_, ?_⟩
        · rw [← hqZ]; push_cast; ring_nf
          have hsq : ((l : ZMod (l ^ 2)) ^ 2) = 0 := by
            have := ZMod.natCast_self (l ^ 2); push_cast at this; exact this
          linear_combination -hsq
        · rw [spinOneNorm_def]; omega
        · rw [signParity_def]; split_ifs <;> omega
  · ext a
    simp only [Finset.notMem_empty, iff_false, mem_posParityShell]
    intro ha
    have ha_aff : a ∈ affineShell (l ^ 2) (sqUnit1 l hl) (l - 1) r := by
      rw [mem_affineShell]; exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
    have hr0 := (hclass r a ha_aff).1
    omega
  · ext a
    simp only [Finset.notMem_empty, iff_false, mem_negParityShell]
    intro ha
    have ha_aff : a ∈ affineShell (l ^ 2) (sqUnit1 l hl) (l - 1) r := by
      rw [mem_affineShell]; exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
    have hr0 := (hclass r a ha_aff).1
    omega

/-- **Square-family parity-shell classification for `q₂ = 2ℓ - 1` (`§4.3`, `Prop L905–954`).**
For odd `ℓ ≥ 5`, at level `k = ℓ - 1` in `L(ℓ², 2ℓ - 1)`, the sole contributing lattice points lie
on `r = 0`: `ℒ_{k,0}^+ = {(2ℓ - 1, -1), (-(2ℓ - 1), 1)}` and
`ℒ_{k,0}^- = {(ℓ, ℓ), (-ℓ, -ℓ)}`, while all subshells `r ≥ 1` are empty. -/
theorem square_family_shells_two {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    posParityShell (l ^ 2) (sqUnit2 l hl) (l - 1) 0 =
        {(2 * (l : ℤ) - 1, -1), (-(2 * (l : ℤ) - 1), 1)} ∧
      negParityShell (l ^ 2) (sqUnit2 l hl) (l - 1) 0 =
        {((l : ℤ), (l : ℤ)), (-(l : ℤ), -(l : ℤ))} ∧
      (∀ r : ℕ, 1 ≤ r →
        posParityShell (l ^ 2) (sqUnit2 l hl) (l - 1) r = ∅ ∧
          negParityShell (l ^ 2) (sqUnit2 l hl) (l - 1) r = ∅) := by
  have : NeZero (l ^ 2) := ⟨by positivity⟩
  have hl_ne0 : (l : ℤ) ≠ 0 := by omega
  have hcop2l : IsCoprime (l : ℤ) 2 := by
    obtain ⟨m, rfl⟩ := hl_odd
    exact ⟨1, -(m : ℤ), by push_cast; ring⟩
  have hqZ : ((2 * (l : ℤ) - 1 : ℤ) : ZMod (l ^ 2)) = (sqUnit2 l hl : ZMod (l ^ 2)) := by
    rw [sqUnit2_coe l hl]
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * l)]
    rfl
  have hq_mod : (l : ℤ) ∣ (((sqUnit2 l hl : ZMod (l ^ 2)).val : ℕ) : ℤ) + 1 := by
    rw [sqUnit2_val_val l hl]
    refine ⟨2, ?_⟩
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * l)]
    ring
  have hclass : ∀ r : ℕ, ∀ a : ℤ × ℤ, a ∈ affineShell (l ^ 2) (sqUnit2 l hl) (l - 1) r →
      r = 0 ∧
        (a = ((l : ℤ), (l : ℤ)) ∨ a = (-(l : ℤ), -(l : ℤ)) ∨
          a = (2 * (l : ℤ) - 1, -1) ∨ a = (-(2 * (l : ℤ) - 1), 1)) := by
    intro r a ha
    have ha_aff := ha
    rw [mem_affineShell] at ha
    obtain ⟨h1, h2, _, hnorm⟩ := ha
    have htwo := two_mul_spinOneNorm h1 h2
    rw [hnorm] at htwo
    have hdvd_sum := square_family_dvd_of_affine hl (sqUnit2 l hl) hqZ ha_aff
    have hcases := square_family_affine_diff_cases hl_odd hl (sqUnit2 l hl) hq_mod ha_aff
    rcases hcases with heq | hplus | hminus
    · have ha_dvd : (l : ℤ) ∣ a.2 := by
        have hrew : a.1 + (2 * (l : ℤ) - 1) * a.2 = (l : ℤ) * (2 * a.2) := by rw [heq]; ring
        rw [hrew, show ((l ^ 2 : ℕ) : ℤ) = (l : ℤ) * (l : ℤ) by push_cast; ring] at hdvd_sum
        exact hcop2l.dvd_of_dvd_mul_left ((Int.mul_dvd_mul_iff_left hl_ne0).mp hdvd_sum)
      have hdiag := square_family_diag_eq hl h2 (by omega) ha_dvd
      rcases hdiag with hb | hb
      · refine ⟨by omega, Or.inl (Prod.ext (by rw [heq, hb]) hb)⟩
      · refine ⟨by omega, Or.inr (Or.inl (Prod.ext (by rw [heq, hb]) hb))⟩
    · have hb_dvd : (l : ℤ) ∣ a.2 + 1 := by
        have hrew : a.1 + (2 * (l : ℤ) - 1) * a.2 = (l : ℤ) * (2 * (a.2 + 1)) := by
          rw [hplus]; ring
        rw [hrew, show ((l ^ 2 : ℕ) : ℤ) = (l : ℤ) * (l : ℤ) by push_cast; ring] at hdvd_sum
        exact hcop2l.dvd_of_dvd_mul_left ((Int.mul_dvd_mul_iff_left hl_ne0).mp hdvd_sum)
      have hb_neg : a.2 < 0 := by
        by_contra hge
        push Not at hge
        have ha2_eq0 : a.2 = 0 := by omega
        obtain ⟨t, ht⟩ := h2
        omega
      have ha1_pos : 1 ≤ a.1.natAbs := one_le_natAbs_of_odd h1
      have ha2_lo : -(2 * (l : ℤ)) < a.2 := by omega
      obtain ⟨s, hs⟩ := hb_dvd
      have hs_gt : -2 < s := by
        by_contra hle; push Not at hle
        have hls : (l : ℤ) * s ≤ -2 * (l : ℤ) := by nlinarith
        omega
      have hs_le : s ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hls : (l : ℤ) ≤ (l : ℤ) * s := by nlinarith
        omega
      have hs_cases : s = -1 ∨ s = 0 := by omega
      rcases hs_cases with rfl | rfl
      · have hb_val : a.2 = -((l : ℤ) + 1) := by linarith
        rw [hb_val] at h2
        obtain ⟨m, rfl⟩ := hl_odd
        obtain ⟨t, ht⟩ := h2
        omega
      · have hb_val : a.2 = -1 := by linarith
        have ha_val : a.1 = 2 * (l : ℤ) - 1 := by linarith
        have hnorm_val : a.1.natAbs + a.2.natAbs = 2 * l := by omega
        exact ⟨by omega, Or.inr (Or.inr (Or.inl (Prod.ext ha_val hb_val)))⟩
    · have hb_dvd : (l : ℤ) ∣ a.2 - 1 := by
        have hrew : a.1 + (2 * (l : ℤ) - 1) * a.2 = (l : ℤ) * (2 * (a.2 - 1)) := by
          rw [hminus]; ring
        rw [hrew, show ((l ^ 2 : ℕ) : ℤ) = (l : ℤ) * (l : ℤ) by push_cast; ring] at hdvd_sum
        exact hcop2l.dvd_of_dvd_mul_left ((Int.mul_dvd_mul_iff_left hl_ne0).mp hdvd_sum)
      have hb_pos : 0 < a.2 := by
        by_contra hle
        push Not at hle
        have ha2_eq0 : a.2 = 0 := by omega
        obtain ⟨t, ht⟩ := h2
        omega
      have ha1_pos : 1 ≤ a.1.natAbs := one_le_natAbs_of_odd h1
      have ha2_hi : a.2 < 2 * (l : ℤ) := by omega
      obtain ⟨s, hs⟩ := hb_dvd
      have hs_ge : 0 ≤ s := by
        by_contra hlt; push Not at hlt
        have hls : (l : ℤ) * s ≤ -(l : ℤ) := by nlinarith
        omega
      have hs_lt : s < 2 := by
        by_contra hge; push Not at hge
        have hls : 2 * (l : ℤ) ≤ (l : ℤ) * s := by nlinarith
        omega
      have hs_cases : s = 0 ∨ s = 1 := by omega
      rcases hs_cases with rfl | rfl
      · have hb_val : a.2 = 1 := by linarith
        have ha_val : a.1 = -(2 * (l : ℤ) - 1) := by linarith
        have hnorm_val : a.1.natAbs + a.2.natAbs = 2 * l := by omega
        exact ⟨by omega, Or.inr (Or.inr (Or.inr (Prod.ext ha_val hb_val)))⟩
      · have hb_val : a.2 = (l : ℤ) + 1 := by linarith
        rw [hb_val] at h2
        obtain ⟨m, rfl⟩ := hl_odd
        obtain ⟨t, ht⟩ := h2
        omega
  have hodd_lZ : Odd (l : ℤ) := Int.odd_iff.mpr (by obtain ⟨m, rfl⟩ := hl_odd; omega)
  have hodd_2lm1 : Odd (2 * (l : ℤ) - 1) := ⟨(l : ℤ) - 1, by ring⟩
  refine ⟨?_, ?_, fun r hr ↦ ⟨?_, ?_⟩⟩
  · ext a
    simp only [mem_posParityShell, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ha
      have ha_aff : a ∈ affineShell (l ^ 2) (sqUnit2 l hl) (l - 1) 0 := by
        rw [mem_affineShell]; exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
      rcases (hclass 0 a ha_aff).2 with rfl | rfl | rfl | rfl
      · have hp := ha.2.2.2.2
        rw [signParity_def] at hp
        split_ifs at hp
      · have hp := ha.2.2.2.2
        rw [signParity_def] at hp
        split_ifs at hp
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨hodd_2lm1, ⟨-1, by ring⟩, ?_, ?_, ?_⟩
        · rw [← hqZ]; push_cast; ring
        · rw [spinOneNorm_def]; omega
        · rw [signParity_def]; split_ifs <;> omega
      · refine ⟨hodd_2lm1.neg, ⟨0, by ring⟩, ?_, ?_, ?_⟩
        · rw [← hqZ]; push_cast; ring
        · rw [spinOneNorm_def]; omega
        · rw [signParity_def]; split_ifs <;> omega
  · ext a
    simp only [mem_negParityShell, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ha
      have ha_aff : a ∈ affineShell (l ^ 2) (sqUnit2 l hl) (l - 1) 0 := by
        rw [mem_affineShell]; exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
      rcases (hclass 0 a ha_aff).2 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hp := ha.2.2.2.2
        rw [signParity_def] at hp
        split_ifs at hp <;> omega
      · have hp := ha.2.2.2.2
        rw [signParity_def] at hp
        split_ifs at hp <;> omega
    · rintro (rfl | rfl)
      · refine ⟨hodd_lZ, hodd_lZ, ?_, ?_, ?_⟩
        · rw [← hqZ]; push_cast; ring_nf
          have hsq : ((l : ZMod (l ^ 2)) ^ 2) = 0 := by
            have := ZMod.natCast_self (l ^ 2); push_cast at this; exact this
          linear_combination 2 * hsq
        · rw [spinOneNorm_def]; omega
        · rw [signParity_def]; split_ifs <;> omega
      · refine ⟨hodd_lZ.neg, hodd_lZ.neg, ?_, ?_, ?_⟩
        · rw [← hqZ]; push_cast; ring_nf
          have hsq : ((l : ZMod (l ^ 2)) ^ 2) = 0 := by
            have := ZMod.natCast_self (l ^ 2); push_cast at this; exact this
          linear_combination -2 * hsq
        · rw [spinOneNorm_def]; omega
        · rw [signParity_def]; split_ifs <;> omega
  · ext a
    simp only [Finset.notMem_empty, iff_false, mem_posParityShell]
    intro ha
    have ha_aff : a ∈ affineShell (l ^ 2) (sqUnit2 l hl) (l - 1) r := by
      rw [mem_affineShell]; exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
    have hr0 := (hclass r a ha_aff).1
    omega
  · ext a
    simp only [Finset.notMem_empty, iff_false, mem_negParityShell]
    intro ha
    have ha_aff : a ∈ affineShell (l ^ 2) (sqUnit2 l hl) (l - 1) r := by
      rw [mem_affineShell]; exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
    have hr0 := (hclass r a ha_aff).1
    omega

private theorem sum_range_succ_zero_tail {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α)
    (htail : ∀ r : ℕ, 1 ≤ r → f r = 0) :
    ∑ r ∈ Finset.range (k + 1), f r = f 0 := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
  have hzero : ∑ r ∈ Finset.Ico 1 (k + 1), f r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ htail r (Finset.mem_Ico.mp hr).1
  rw [hzero, add_zero]

/-- **Proposition (`§4.3`, Spin-Fourier residues in the square family).**
For every odd `ℓ ≥ 5`, setting `P = ℓ²`, `q₁ = ℓ - 1`, `q₂ = 2ℓ - 1`, and `k = ℓ - 1`, both data
have `m_k(P, q₁) = m_k(P, q₂) = (2, 2)`, while `Δ_k(P, q₁; u) = A_{ℓ-2}(u) - A_ℓ(u)` and
`Δ_k(P, q₂; u) = A_{2ℓ-1}(u) - A_ℓ(u)`, so `Δ̃_k(P, q₁; u) ≠ Δ̃_k(P, q₂; u)`. -/
theorem square_family_spin_fourier_residues {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    let P := l ^ 2
    let q₁ := sqUnit1 l hl
    let q₂ := sqUnit2 l hl
    let k := l - 1
    scalarMultiplicity P q₁ k = (2, 2) ∧
      scalarMultiplicity P q₂ k = (2, 2) ∧
      shellCharDiff P q₁ k = symMode ⟨l - 2, by omega⟩ - symMode ⟨l, by omega⟩ ∧
      shellCharDiff P q₂ k = symMode ⟨2 * l - 1, by omega⟩ - symMode ⟨l, by omega⟩ ∧
      shellRedDiff P q₁ k ≠ shellRedDiff P q₂ k := by
  intro P q₁ q₂ k
  obtain ⟨hp1, hn1, htail1⟩ := square_family_shells_one hl_odd hl
  obtain ⟨hp2, hn2, htail2⟩ := square_family_shells_two hl_odd hl
  let m₁ : ℕ+ := ⟨l - 2, by omega⟩
  let m₂ : ℕ+ := ⟨2 * l - 1, by omega⟩
  let m₀ : ℕ+ := ⟨l, by omega⟩
  have hm1_val : ((m₁ : ℕ) : ℤ) = (l : ℤ) - 2 := by
    change ((l - 2 : ℕ) : ℤ) = (l : ℤ) - 2
    omega
  have hm2_val : ((m₂ : ℕ) : ℤ) = 2 * (l : ℤ) - 1 := by
    change ((2 * l - 1 : ℕ) : ℤ) = 2 * (l : ℤ) - 1
    omega
  have hm0_val : ((m₀ : ℕ) : ℤ) = (l : ℤ) := rfl
  have hcpos1 : shellCharPos P q₁ k = symMode m₁ := by
    rw [shellCharPos_def, sum_range_succ_zero_tail k _ (fun r hr ↦ by rw [(htail1 r hr).1]; simp),
      hp1, Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega), symMode_def m₁,
      hm1_val]
  have hcneg1 : shellCharNeg P q₁ k = symMode m₀ := by
    rw [shellCharNeg_def, sum_range_succ_zero_tail k _ (fun r hr ↦ by rw [(htail1 r hr).2]; simp),
      hn1, Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega), symMode_def m₀,
      hm0_val]
  have hcpos2 : shellCharPos P q₂ k = symMode m₂ := by
    rw [shellCharPos_def, sum_range_succ_zero_tail k _ (fun r hr ↦ by rw [(htail2 r hr).1]; simp),
      hp2, Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega), symMode_def m₂,
      hm2_val]
  have hcneg2 : shellCharNeg P q₂ k = symMode m₀ := by
    rw [shellCharNeg_def, sum_range_succ_zero_tail k _ (fun r hr ↦ by rw [(htail2 r hr).2]; simp),
      hn2, Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega), symMode_def m₀,
      hm0_val]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [scalarMultiplicity_def, hcpos1, hcneg1, symMode_eval_one m₁, symMode_eval_one m₀]
  · rw [scalarMultiplicity_def, hcpos2, hcneg2, symMode_eval_one m₂, symMode_eval_one m₀]
  · rw [shellCharDiff_def, hcpos1, hcneg1]
  · rw [shellCharDiff_def, hcpos2, hcneg2]
  · rw [shellRedDiff_eq_sub_symModeRed P q₁ k hcpos1 hcneg1,
      shellRedDiff_eq_sub_symModeRed P q₂ k hcpos2 hcneg2]
    intro heq
    have hgen : symModeRed m₁ = symModeRed m₂ := sub_left_inj.mp heq
    exact symModeRed_ne (by intro h; have := congrArg PNat.val h; dsimp [m₁, m₂] at this; omega)
      hgen

/-- **Theorem (`§4.3`, Ordinary `η` equality in the square family).**
For every odd `ℓ ≥ 5`, `trigEtaSum (ℓ²) (ℓ - 1) = trigEtaSum (ℓ²) (2ℓ - 1)` and consequently
`ordinaryDiracEta (ℓ²) (sqUnit1 ℓ hl) = ordinaryDiracEta (ℓ²) (sqUnit2 ℓ hl)`. -/
theorem square_family_ordinary_eta_equality {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    trigEtaSum (l ^ 2) (l - 1) = trigEtaSum (l ^ 2) (2 * l - 1) ∧
      ordinaryDiracEta (l ^ 2) (sqUnit1 l hl) = ordinaryDiracEta (l ^ 2) (sqUnit2 l hl) := by
  have htrig := trigEtaSum_square_family_eq hl_odd hl
  have hP_odd : Odd (l ^ 2) := hl_odd.pow
  have hP3 : 3 ≤ l ^ 2 := by nlinarith
  refine ⟨htrig, ?_⟩
  rw [ordinaryDiracEta_eq_trigEtaSum hP_odd hP3 (sqUnit1 l hl),
    ordinaryDiracEta_eq_trigEtaSum hP_odd hP3 (sqUnit2 l hl),
    sqUnit1_val_val l hl, sqUnit2_val_val l hl, htrig]

/-- **Theorem (`§4.3`, Infinite ordinary-`η`-blind Spin-Fourier separation).**
For every odd `ℓ ≥ 5`, the square-family pair `L(ℓ², ℓ - 1)` and `L(ℓ², 2ℓ - 1)` has equal
ordinary Dirac `η` invariants and equal level-`(ℓ - 1)` scalar multiplicity pairs `(2, 2)`, yet
distinct reduced Spin-Fourier residues `Δ̃_{ℓ-1}(ℓ², ℓ - 1; u) ≠ Δ̃_{ℓ-1}(ℓ², 2ℓ - 1; u)`. -/
theorem infinite_ordinary_eta_blind_separation {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    let P := l ^ 2
    let q₁ := sqUnit1 l hl
    let q₂ := sqUnit2 l hl
    let k := l - 1
    ordinaryDiracEta P q₁ = ordinaryDiracEta P q₂ ∧
      scalarMultiplicity P q₁ k = (2, 2) ∧
      scalarMultiplicity P q₂ k = (2, 2) ∧
      shellRedDiff P q₁ k ≠ shellRedDiff P q₂ k := by
  have heta := (square_family_ordinary_eta_equality hl_odd hl).2
  have hres := square_family_spin_fourier_residues hl_odd hl
  exact ⟨heta, hres.1, hres.2.1, hres.2.2.2.2⟩

/-- **Remark (`§4.3`, Nontriviality of the square-family pairs).**
For every odd `ℓ ≥ 5`, modulo `ℓ²`, `(ℓ - 1)⁻¹ = -(ℓ + 1)`, and
`2ℓ - 1 ∉ {-(ℓ - 1), (ℓ - 1)⁻¹, -(ℓ - 1)⁻¹}`. -/
theorem square_family_pair_nontriviality {l : ℕ} (hl : 5 ≤ l) :
    let q₁ := sqUnit1 l hl
    let q₂ := sqUnit2 l hl
    ((-q₁ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) = ((l ^ 2 - l + 1 : ℕ) : ZMod (l ^ 2)) ∧
      ((q₁⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) = -((l + 1 : ℕ) : ZMod (l ^ 2)) ∧
      ((-q₁⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) = ((l + 1 : ℕ) : ZMod (l ^ 2)) ∧
      q₂ ≠ -q₁ ∧ q₂ ≠ q₁⁻¹ ∧ q₂ ≠ -q₁⁻¹ := by
  intro q₁ q₂
  have : NeZero (l ^ 2) := ⟨by positivity⟩
  have hl_sq0 : ((l : ZMod (l ^ 2)) ^ 2) = 0 := by
    have := ZMod.natCast_self (l ^ 2); push_cast at this; exact this
  have hq1_eq : (q₁ : ZMod (l ^ 2)) = (l : ZMod (l ^ 2)) - 1 := by
    rw [sqUnit1_coe l hl]; push_cast [Nat.cast_sub (by omega : 1 ≤ l)]; rfl
  have hq2_eq : (q₂ : ZMod (l ^ 2)) = 2 * (l : ZMod (l ^ 2)) - 1 := by
    rw [sqUnit2_coe l hl]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * l)]; rfl
  have hinv : ((q₁⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) = -((l + 1 : ℕ) : ZMod (l ^ 2)) := by
    have hmul : (q₁ : ZMod (l ^ 2)) * (-((l + 1 : ℕ) : ZMod (l ^ 2))) = 1 := by
      rw [hq1_eq]; push_cast; linear_combination -hl_sq0
    have h1 := congrArg (fun x ↦ ((q₁⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) * x) hmul
    rw [← mul_assoc, Units.inv_mul, one_mul, mul_one] at h1
    exact h1.symm
  have hneg : ((-q₁ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) =
      ((l ^ 2 - l + 1 : ℕ) : ZMod (l ^ 2)) := by
    have hle : l ≤ l ^ 2 := by nlinarith
    rw [Units.val_neg, hq1_eq, Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
    linear_combination -hl_sq0
  have hneginv : ((-q₁⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) = ((l + 1 : ℕ) : ZMod (l ^ 2)) := by
    rw [Units.val_neg, hinv, neg_neg]
  have h5l : 5 * l ≤ l ^ 2 := by nlinarith
  refine ⟨hneg, hinv, hneginv, ?_, ?_, ?_⟩
  · intro heq
    have hc := congrArg (Units.val : (ZMod (l ^ 2))ˣ → ZMod (l ^ 2)) heq
    rw [Units.val_neg, hq1_eq, hq2_eq] at hc
    have hzero : ((3 * l - 2 : ℕ) : ZMod (l ^ 2)) = 0 := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * l)]
      linear_combination hc
    rw [ZMod.natCast_eq_zero_iff] at hzero
    have hle : l ^ 2 ≤ 3 * l - 2 := Nat.le_of_dvd (by omega) hzero
    omega
  · intro heq
    have hc := congrArg (Units.val : (ZMod (l ^ 2))ˣ → ZMod (l ^ 2)) heq
    rw [hinv, hq2_eq] at hc
    have hzero : ((3 * l : ℕ) : ZMod (l ^ 2)) = 0 := by
      push_cast at hc ⊢
      linear_combination hc
    rw [ZMod.natCast_eq_zero_iff] at hzero
    have hle : l ^ 2 ≤ 3 * l := Nat.le_of_dvd (by omega) hzero
    omega
  · intro heq
    have hc := congrArg (Units.val : (ZMod (l ^ 2))ˣ → ZMod (l ^ 2)) heq
    rw [hneginv, hq2_eq] at hc
    have hzero : ((l - 2 : ℕ) : ZMod (l ^ 2)) = 0 := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ l)] at hc ⊢
      linear_combination hc
    rw [ZMod.natCast_eq_zero_iff] at hzero
    have hle : l ^ 2 ≤ l - 2 := Nat.le_of_dvd (by omega) hzero
    omega

/-! ### Separation from ordinary `η` and same-level scalar multiplicity at `p = 25` (§4.2) -/

/-- **Remark (`§4.2`, Nontriviality of the `p = 25` pair).**
Modulo `25`, `-4 = 21`, `4⁻¹ = 19`, and `-4⁻¹ = 6`, so `q₂ = 9 ∉ {-q₁, q₁⁻¹, -q₁⁻¹}` in
`(ZMod 25)ˣ`. -/
theorem L25_pair_nontriviality :
    let q₁ : (ZMod 25)ˣ := ZMod.unitOfCoprime 4 (by decide)
    let q₂ : (ZMod 25)ˣ := ZMod.unitOfCoprime 9 (by decide)
    ((-q₁ : (ZMod 25)ˣ) : ZMod 25) = 21 ∧
      ((q₁⁻¹ : (ZMod 25)ˣ) : ZMod 25) = 19 ∧
      ((-q₁⁻¹ : (ZMod 25)ˣ) : ZMod 25) = 6 ∧
      q₂ ≠ -q₁ ∧ q₂ ≠ q₁⁻¹ ∧ q₂ ≠ -q₁⁻¹ := by
  intro q₁ q₂
  have h5 := square_family_pair_nontriviality (l := 5) (by decide)
  have hq1 : q₁ = sqUnit1 5 (by decide) := Units.ext (by simp [q₁, ZMod.coe_unitOfCoprime])
  have hq2 : q₂ = sqUnit2 5 (by decide) := Units.ext (by simp [q₂, ZMod.coe_unitOfCoprime])
  rw [hq1, hq2]
  rcases h5 with ⟨hneg, hinv, hneginv, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, h1, h2, h3⟩
  · rw [hneg]; decide
  · rw [hinv]; decide
  · rw [hneginv]; decide

/-- **Theorem (`§4.2`, Ordinary `η`-shadow blindness of the reduced Spin-Fourier residue).**
For `L(25, 4)` and `L(25, 9)` at Dirac level `k = 4`, the ordinary Dirac `η` invariants agree and
both scalar multiplicity pairs equal `(2, 2)`, yet `Δ₄(25, 4; u) = A₃(u) - A₅(u)` differs from
`Δ₄(25, 9; u) = A₉(u) - A₅(u)` in `R̃_spin`. -/
theorem ordinary_eta_shadow_blindness :
    let q₁ : (ZMod 25)ˣ := ZMod.unitOfCoprime 4 (by decide)
    let q₂ : (ZMod 25)ˣ := ZMod.unitOfCoprime 9 (by decide)
    let X₁ : EquivariantSpinLensSpace := EquivariantSpinLensSpace.mkCanonical 25 (by decide) q₁ 4
    let X₂ : EquivariantSpinLensSpace := EquivariantSpinLensSpace.mkCanonical 25 (by decide) q₂ 4
    trigEtaSum 25 4 = trigEtaSum 25 9 ∧
      ordinaryDiracEta 25 q₁ = ordinaryDiracEta 25 q₂ ∧
      scalarMultiplicity 25 q₁ 4 = (2, 2) ∧
      scalarMultiplicity 25 q₂ 4 = (2, 2) ∧
      shellCharDiff 25 q₁ 4 = symMode 3 - symMode 5 ∧
      shellCharDiff 25 q₂ 4 = symMode 9 - symMode 5 ∧
      X₁.reducedResidue ≠ X₂.reducedResidue := by
  intro q₁ q₂ X₁ X₂
  have hq1 : q₁ = sqUnit1 5 (by decide) := Units.ext (by simp [q₁, ZMod.coe_unitOfCoprime])
  have hq2 : q₂ = sqUnit2 5 (by decide) := Units.ext (by simp [q₂, ZMod.coe_unitOfCoprime])
  have heta := square_family_ordinary_eta_equality (l := 5) (by decide) (by decide)
  have hres := square_family_spin_fourier_residues (l := 5) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using heta.1
  · simpa [hq1, hq2] using heta.2
  · simpa [hq1] using hres.1
  · simpa [hq2] using hres.2.1
  · rw [hq1]; exact hres.2.2.1
  · rw [hq2]; exact hres.2.2.2.1
  · rw [EquivariantSpinLensSpace.mkCanonical_reducedResidue,
      EquivariantSpinLensSpace.mkCanonical_reducedResidue, hq1, hq2]
    exact hres.2.2.2.2

end Papers.arxiv_2606_06403
