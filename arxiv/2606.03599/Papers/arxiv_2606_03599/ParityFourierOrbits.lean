module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03599.BodyDiagShiftSymbols
public import Papers.arxiv_2606_03599.Defs
public import Papers.arxiv_2606_03599.ParityOperatorAlgebra

/-!
# Half-Period Fourier Orbits and Quotient Representative Sets

Action of the spatial parity operators `Γ₁₂, Γ₁₃` on 3D Bloch DFT modes, four-element
half-period parity orbits `O(m)`, orbit invariance of discrete Fourier symbols, quotient
representative sets `R`, and the canonical quotient representative set `canonicalRepSet`.

## Main declarations

- `Papers.arxiv_2606_03599.parityOp12_mulVec_blochDFTFun`,
  `Papers.arxiv_2606_03599.parityOp13_mulVec_blochDFTFun`,
  `Papers.arxiv_2606_03599.parityOp12_mul_parityOp13_mulVec_blochDFTFun`.
- `Papers.arxiv_2606_03599.parityOrbit`,
  `Papers.arxiv_2606_03599.mem_parityOrbit_iff`,
  `Papers.arxiv_2606_03599.parityOrbit_card`,
  `Papers.arxiv_2606_03599.bodyDiagShiftSymbol_eq_of_mem_parityOrbit`,
  `Papers.arxiv_2606_03599.cartDerivSymbol_eq_of_mem_parityOrbit`,
  `Papers.arxiv_2606_03599.IsQuotientRepSet`,
  `Papers.arxiv_2606_03599.isQuotientRepSet_card`,
  `Papers.arxiv_2606_03599.canonicalRepSet`,
  `Papers.arxiv_2606_03599.isQuotientRepSet_canonicalRepSet`,
  `Papers.arxiv_2606_03599.canonicalRepSet_card`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 5.2
  (`\label{eq:orbit_unified}`,
  and surrounding prose on quotient representative sets `R`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped Kronecker

private lemma fin_val_add_half {m : ℕ} [NeZero m] (hm : Even m) (p : Fin m) :
    ((p + Fin.ofNat m (m / 2) : Fin m) : ℕ) =
      if (p : ℕ) < m / 2 then (p : ℕ) + m / 2 else (p : ℕ) - m / 2 := by
  rcases hm with ⟨k, rfl⟩; have hk0 : k ≠ 0 := by have := NeZero.ne (k + k); omega
  rw [Fin.val_add, Fin.val_ofNat, show (k + k) / 2 = k by omega,
    Nat.mod_eq_of_lt (by omega : k < k + k)]
  split_ifs with hp
  · exact Nat.mod_eq_of_lt (by omega)
  · have := p.isLt; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma exp_blochAngle1D_add_half {m : ℕ} [NeZero m] (hm : Even m) (φ : ℝ) (p : Fin m) :
    Complex.exp (Complex.I * (blochAngle1D m φ (p + Fin.ofNat m (m / 2)) : ℂ)) =
      -Complex.exp (Complex.I * (blochAngle1D m φ p : ℂ)) := by
  rcases hm with ⟨k, rfl⟩
  have hk0 : k ≠ 0 := by have := NeZero.ne (k + k); omega
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  rw [blochAngle1D_def, blochAngle1D_def, fin_val_add_half ⟨k, rfl⟩ p,
    show (k + k) / 2 = k by omega]
  split_ifs with hp
  · rw [show Complex.I * ((((φ + 2 * Real.pi * (((p : ℕ) + k : ℕ) : ℝ)) /
        ((k + k : ℕ) : ℝ) : ℝ) : ℂ)) = Complex.I * (((φ + 2 * Real.pi * ((p : ℕ) : ℝ)) /
        ((k + k : ℕ) : ℝ) : ℝ) : ℂ) + Real.pi * Complex.I by
        push_cast; field_simp [hkC]; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  · have hsub : (((p : ℕ) - k : ℕ) : ℝ) = ((p : ℕ) : ℝ) - (k : ℝ) := by
      push_cast [Nat.cast_sub (by omega : k ≤ (p : ℕ))]; ring
    rw [show Complex.I * ((((φ + 2 * Real.pi * (((p : ℕ) - k : ℕ) : ℝ)) /
        ((k + k : ℕ) : ℝ) : ℝ) : ℂ)) = Complex.I * (((φ + 2 * Real.pi * ((p : ℕ) : ℝ)) /
        ((k + k : ℕ) : ℝ) : ℝ) : ℂ) - Real.pi * Complex.I by
        rw [hsub]; push_cast; field_simp [hkC]; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

private lemma exp_nat_mul_blochAngle1D_add_half {m : ℕ} [NeZero m] (hm : Even m) (φ : ℝ)
    (r p : Fin m) : Complex.exp (Complex.I * (((r : ℕ) : ℝ) *
        (blochAngle1D m φ (p + Fin.ofNat m (m / 2)) : ℂ))) = (-1 : ℂ) ^ (r : ℕ) *
      Complex.exp (Complex.I * (((r : ℕ) : ℝ) * (blochAngle1D m φ p : ℂ))) := by
  have h1 : ∀ a : ℝ, Complex.I * (((r : ℕ) : ℝ) * (a : ℂ)) = ((r : ℕ) : ℂ) * (Complex.I * a) :=
    fun a ↦ by push_cast; ring
  rw [h1, h1, Complex.exp_nat_mul, Complex.exp_nat_mul, exp_blochAngle1D_add_half hm,
    ← neg_one_mul, mul_pow]

private lemma blochDFTFun_eq_prod {n₁ n₂ n₃ : ℕ} (φ : Fin 3 → ℝ) (m x : Grid3D n₁ n₂ n₃) :
    blochDFTFun n₁ n₂ n₃ φ m x = ((1 / Real.sqrt ((n₁ * n₂ * n₃ : ℕ) : ℝ) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (((x.2.2 : ℕ) : ℝ) * (blochAngle1D n₁ (φ 0) m.2.2 : ℂ))) *
       Complex.exp (Complex.I * (((x.2.1 : ℕ) : ℝ) * (blochAngle1D n₂ (φ 1) m.2.1 : ℂ))) *
       Complex.exp (Complex.I * (((x.1 : ℕ) : ℝ) * (blochAngle1D n₃ (φ 2) m.1 : ℂ)))) := by
  rw [blochDFTFun_def, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Multiplying a 3D Bloch DFT mode `ψ_m` by `parityOp12` shifts its first two indices. -/
theorem parityOp12_mulVec_blochDFTFun (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂]
    (hn₁ : Even n₁) (hn₂ : Even n₂) (φ : Fin 3 → ℝ) (m : Grid3D n₁ n₂ n₃) :
    parityOp12 n₁ n₂ n₃ *ᵥ blochDFTFun n₁ n₂ n₃ φ m =
      blochDFTFun n₁ n₂ n₃ φ (halfShift12 n₁ n₂ n₃ m) := by
  ext x; rw [parityOp12_def, Matrix.mulVec_diagonal, paritySign12_def, blochDFTFun_eq_prod,
    blochDFTFun_eq_prod, halfShift12_apply]; dsimp only
  rw [exp_nat_mul_blochAngle1D_add_half hn₁, exp_nat_mul_blochAngle1D_add_half hn₂, pow_add]; ring

/-- Multiplying a 3D Bloch DFT mode `ψ_m` by `parityOp13` shifts its first and third indices. -/
theorem parityOp13_mulVec_blochDFTFun (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₃]
    (hn₁ : Even n₁) (hn₃ : Even n₃) (φ : Fin 3 → ℝ) (m : Grid3D n₁ n₂ n₃) :
    parityOp13 n₁ n₂ n₃ *ᵥ blochDFTFun n₁ n₂ n₃ φ m =
      blochDFTFun n₁ n₂ n₃ φ (halfShift13 n₁ n₂ n₃ m) := by
  ext x; rw [parityOp13_def, Matrix.mulVec_diagonal, paritySign13_def, blochDFTFun_eq_prod,
    blochDFTFun_eq_prod, halfShift13_apply]; dsimp only
  rw [exp_nat_mul_blochAngle1D_add_half hn₁, exp_nat_mul_blochAngle1D_add_half hn₃, pow_add]; ring

private lemma fin_add_half_add_half {m : ℕ} [NeZero m] (hm : Even m) (p : Fin m) :
    p + Fin.ofNat m (m / 2) + Fin.ofNat m (m / 2) = p := by
  ext; have h1 := fin_val_add_half hm p
  have h2 := fin_val_add_half hm (p + Fin.ofNat m (m / 2))
  rcases hm with ⟨k, rfl⟩; have := p.isLt; split_ifs at h1 h2 <;> omega

private lemma fin_add_half_ne {m : ℕ} [NeZero m] (hm : Even m) (p : Fin m) :
    p + Fin.ofNat m (m / 2) ≠ p := by
  intro h; have h1 := fin_val_add_half hm p; have hv := congrArg Fin.val h
  rcases hm with ⟨k, rfl⟩; have hk0 : k ≠ 0 := by have := NeZero.ne (k + k); omega
  split_ifs at h1 <;> omega

/-- `halfShift12` is an involution on even grids. -/
lemma halfShift12_invol {n₁ n₂ n₃ : ℕ} [NeZero n₁] [NeZero n₂] (hn₁ : Even n₁)
    (hn₂ : Even n₂) (m : Grid3D n₁ n₂ n₃) :
    halfShift12 n₁ n₂ n₃ (halfShift12 n₁ n₂ n₃ m) = m := by
  simp only [halfShift12_apply, fin_add_half_add_half hn₁, fin_add_half_add_half hn₂]

/-- `halfShift13` is an involution on even grids. -/
lemma halfShift13_invol {n₁ n₂ n₃ : ℕ} [NeZero n₁] [NeZero n₃] (hn₁ : Even n₁)
    (hn₃ : Even n₃) (m : Grid3D n₁ n₂ n₃) :
    halfShift13 n₁ n₂ n₃ (halfShift13 n₁ n₂ n₃ m) = m := by
  simp only [halfShift13_apply, fin_add_half_add_half hn₁, fin_add_half_add_half hn₃]

/-- `halfShift23` is an involution on even grids. -/
lemma halfShift23_invol {n₁ n₂ n₃ : ℕ} [NeZero n₂] [NeZero n₃] (hn₂ : Even n₂)
    (hn₃ : Even n₃) (m : Grid3D n₁ n₂ n₃) :
    halfShift23 n₁ n₂ n₃ (halfShift23 n₁ n₂ n₃ m) = m := by
  simp only [halfShift23_apply, fin_add_half_add_half hn₂, fin_add_half_add_half hn₃]

/-- Multiplying a 3D Bloch DFT mode `ψ_m` by `parityOp12 * parityOp13` shifts by `halfShift23`. -/
theorem parityOp12_mul_parityOp13_mulVec_blochDFTFun (n₁ n₂ n₃ : ℕ)
    [NeZero n₁] [NeZero n₂] [NeZero n₃] (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
    (φ : Fin 3 → ℝ) (m : Grid3D n₁ n₂ n₃) :
    (parityOp12 n₁ n₂ n₃ * parityOp13 n₁ n₂ n₃) *ᵥ blochDFTFun n₁ n₂ n₃ φ m =
      blochDFTFun n₁ n₂ n₃ φ (halfShift23 n₁ n₂ n₃ m) := by
  rw [← Matrix.mulVec_mulVec, parityOp13_mulVec_blochDFTFun n₁ n₂ n₃ hn₁ hn₃,
    parityOp12_mulVec_blochDFTFun n₁ n₂ n₃ hn₁ hn₂]
  simp only [halfShift12_apply, halfShift13_apply, halfShift23_apply, fin_add_half_add_half hn₁]

section OrbitBasics
variable {n₁ n₂ n₃ : ℕ} [NeZero n₁] [NeZero n₂] [NeZero n₃]

/-- Four-element half-period parity orbit `O(m) = {m, m + h₁₂, m + h₁₃, m + h₂₃}`. -/
def parityOrbit (m : Grid3D n₁ n₂ n₃) : Finset (Grid3D n₁ n₂ n₃) :=
  {m, halfShift12 n₁ n₂ n₃ m, halfShift13 n₁ n₂ n₃ m, halfShift23 n₁ n₂ n₃ m}
/-- Definitional unfolding of `parityOrbit`. -/
lemma parityOrbit_def (m : Grid3D n₁ n₂ n₃) : parityOrbit m =
    {m, halfShift12 n₁ n₂ n₃ m, halfShift13 n₁ n₂ n₃ m, halfShift23 n₁ n₂ n₃ m} := by rfl
/-- Membership characterization for `parityOrbit`. -/
@[simp] lemma mem_parityOrbit_iff (m m' : Grid3D n₁ n₂ n₃) : m' ∈ parityOrbit m ↔ m' = m ∨
    m' = halfShift12 n₁ n₂ n₃ m ∨ m' = halfShift13 n₁ n₂ n₃ m ∨
    m' = halfShift23 n₁ n₂ n₃ m := by
  rw [parityOrbit_def]; simp only [Finset.mem_insert, Finset.mem_singleton]
/-- Every grid index belongs to its own parity orbit. -/
lemma mem_parityOrbit_self (m : Grid3D n₁ n₂ n₃) : m ∈ parityOrbit m := by
  rw [mem_parityOrbit_iff]; exact Or.inl rfl

/-- Pairwise distinctness of the four elements in `parityOrbit m` on even grids. -/
lemma parityOrbit_pairwise_ne (hn₁ : Even n₁) (hn₂ : Even n₂) (m : Grid3D n₁ n₂ n₃) :
    m ≠ halfShift12 n₁ n₂ n₃ m ∧ m ≠ halfShift13 n₁ n₂ n₃ m ∧ m ≠ halfShift23 n₁ n₂ n₃ m ∧
      halfShift12 n₁ n₂ n₃ m ≠ halfShift13 n₁ n₂ n₃ m ∧
      halfShift12 n₁ n₂ n₃ m ≠ halfShift23 n₁ n₂ n₃ m ∧
      halfShift13 n₁ n₂ n₃ m ≠ halfShift23 n₁ n₂ n₃ m :=
  ⟨fun h ↦ (fin_add_half_ne hn₁ m.2.2).symm (by simpa using congrArg (fun x ↦ x.2.2) h),
   fun h ↦ (fin_add_half_ne hn₁ m.2.2).symm (by simpa using congrArg (fun x ↦ x.2.2) h),
   fun h ↦ (fin_add_half_ne hn₂ m.2.1).symm (by simpa using congrArg (fun x ↦ x.2.1) h),
   fun h ↦ fin_add_half_ne hn₂ m.2.1 (by simpa using congrArg (fun x ↦ x.2.1) h),
   fun h ↦ fin_add_half_ne hn₁ m.2.2 (by simpa using congrArg (fun x ↦ x.2.2) h),
   fun h ↦ fin_add_half_ne hn₁ m.2.2 (by simpa using congrArg (fun x ↦ x.2.2) h)⟩

/-- Every half-period parity orbit `parityOrbit m` has cardinality `4`. -/
theorem parityOrbit_card (hn₁ : Even n₁) (hn₂ : Even n₂) (m : Grid3D n₁ n₂ n₃) :
    (parityOrbit m).card = 4 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := parityOrbit_pairwise_ne hn₁ hn₂ m
  rw [parityOrbit_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]; exact h23
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02, h03⟩

/-- Any element `m'` in `parityOrbit m` generates the same orbit. -/
theorem parityOrbit_eq_of_mem (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
    {m m' : Grid3D n₁ n₂ n₃} (hm' : m' ∈ parityOrbit m) : parityOrbit m' = parityOrbit m := by
  rw [mem_parityOrbit_iff] at hm'; rcases hm' with rfl | rfl | rfl | rfl
  · rfl
  all_goals ext x; simp only [mem_parityOrbit_iff, halfShift12_apply, halfShift13_apply,
    halfShift23_apply, fin_add_half_add_half hn₁, fin_add_half_add_half hn₂,
    fin_add_half_add_half hn₃]; tauto

/-- Membership in `parityOrbit` is symmetric on positive even grids. -/
theorem mem_parityOrbit_comm (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
    (m m' : Grid3D n₁ n₂ n₃) : m' ∈ parityOrbit m ↔ m ∈ parityOrbit m' :=
  ⟨fun h ↦ by rw [parityOrbit_eq_of_mem hn₁ hn₂ hn₃ h]; exact mem_parityOrbit_self _,
   fun h ↦ by rw [parityOrbit_eq_of_mem hn₁ hn₂ hn₃ h]; exact mem_parityOrbit_self _⟩

/-- Any two parity orbits are either disjoint or equal. -/
theorem parityOrbit_disjoint_or_eq (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
    (m₁ m₂ : Grid3D n₁ n₂ n₃) :
    Disjoint (parityOrbit m₁) (parityOrbit m₂) ∨ parityOrbit m₁ = parityOrbit m₂ := by
  by_cases h : (parityOrbit m₁ ∩ parityOrbit m₂).Nonempty
  · rcases h with ⟨x, hx⟩; rw [Finset.mem_inter] at hx
    exact Or.inr ((parityOrbit_eq_of_mem hn₁ hn₂ hn₃ hx.1).symm.trans
      (parityOrbit_eq_of_mem hn₁ hn₂ hn₃ hx.2))
  · exact Or.inl (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h))

/-- The body-diagonal shift symbol is constant on every parity orbit. -/
theorem bodyDiagShiftSymbol_eq_of_mem_parityOrbit (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (φ : Fin 3 → ℝ) (ℓ : Fin 4) {m m' : Grid3D n₁ n₂ n₃}
    (hm' : m' ∈ parityOrbit m) :
    bodyDiagShiftSymbol n₁ n₂ n₃ φ ℓ m' = bodyDiagShiftSymbol n₁ n₂ n₃ φ ℓ m := by
  rw [mem_parityOrbit_iff] at hm'; rcases hm' with rfl | rfl | rfl | rfl
  · rfl
  · exact bodyDiagShiftSymbol_halfShift12 n₁ n₂ n₃ hn₁ hn₂ φ ℓ m
  · exact bodyDiagShiftSymbol_halfShift13 n₁ n₂ n₃ hn₁ hn₃ φ ℓ m
  · exact bodyDiagShiftSymbol_halfShift23 n₁ n₂ n₃ hn₂ hn₃ φ ℓ m

/-- The Cartesian physical derivative symbol is constant on every parity orbit. -/
theorem cartDerivSymbol_eq_of_mem_parityOrbit (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ) (j : Fin 3)
    {m m' : Grid3D n₁ n₂ n₃} (hm' : m' ∈ parityOrbit m) :
    cartDerivSymbol n₁ n₂ n₃ A_lat h φ j m' = cartDerivSymbol n₁ n₂ n₃ A_lat h φ j m := by
  simp only [cartDerivSymbol_def, reconDerivSymbol_def, bodyDiagDiffSymbol_def,
    bodyDiagShiftSymbol_eq_of_mem_parityOrbit hn₁ hn₂ hn₃ φ _ hm']

/-- Predicate stating that `R` contains a unique representative from every parity orbit. -/
def IsQuotientRepSet (R : Finset (Grid3D n₁ n₂ n₃)) : Prop :=
  ∀ m : Grid3D n₁ n₂ n₃, ∃! r ∈ R, m ∈ parityOrbit r
/-- Definitional unfolding of `IsQuotientRepSet`. -/
lemma isQuotientRepSet_def (R : Finset (Grid3D n₁ n₂ n₃)) :
    IsQuotientRepSet R ↔ ∀ m : Grid3D n₁ n₂ n₃, ∃! r ∈ R, m ∈ parityOrbit r := by rfl
/-- Characterization of `IsQuotientRepSet` with an implicit `R` argument. -/
lemma isQuotientRepSet_iff {R : Finset (Grid3D n₁ n₂ n₃)} :
    IsQuotientRepSet R ↔ ∀ m : Grid3D n₁ n₂ n₃, ∃! r ∈ R, m ∈ parityOrbit r := by rfl

/-- Distinct elements of a quotient representative set generate disjoint parity orbits. -/
theorem isQuotientRepSet_disjoint {R : Finset (Grid3D n₁ n₂ n₃)} (hR : IsQuotientRepSet R)
    {r₁ r₂ : Grid3D n₁ n₂ n₃} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hne : r₁ ≠ r₂) :
    Disjoint (parityOrbit r₁) (parityOrbit r₂) := by
  rw [Finset.disjoint_left]; intro m hm₁ hm₂
  obtain ⟨_, _, huniq⟩ := (isQuotientRepSet_iff.mp hR) m
  exact hne ((huniq r₁ ⟨hr₁, hm₁⟩).trans (huniq r₂ ⟨hr₂, hm₂⟩).symm)

/-- The orbits of a quotient representative set partition `Grid3D n₁ n₂ n₃`. -/
theorem isQuotientRepSet_biUnion_parityOrbit {R : Finset (Grid3D n₁ n₂ n₃)}
    (hR : IsQuotientRepSet R) : R.biUnion parityOrbit = Finset.univ := by
  ext m; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  obtain ⟨r, ⟨hr, hmr⟩, _⟩ := (isQuotientRepSet_iff.mp hR) m; exact ⟨r, hr, hmr⟩

/-- Every quotient representative set on a positive even grid has cardinality
`(n₁ * n₂ * n₃) / 4`. -/
theorem isQuotientRepSet_card (hn₁ : Even n₁) (hn₂ : Even n₂) {R : Finset (Grid3D n₁ n₂ n₃)}
    (hR : IsQuotientRepSet R) : R.card = (n₁ * n₂ * n₃) / 4 := by
  have hcard : n₁ * n₂ * n₃ = R.card * 4 := calc
    n₁ * n₂ * n₃ = (Finset.univ : Finset (Grid3D n₁ n₂ n₃)).card := by
        simp [Fintype.card_prod]; ring
    _ = (R.biUnion parityOrbit).card := by rw [isQuotientRepSet_biUnion_parityOrbit hR]
    _ = ∑ r ∈ R, (parityOrbit r).card :=
        Finset.card_biUnion fun r₁ hr₁ r₂ hr₂ hne ↦ isQuotientRepSet_disjoint hR hr₁ hr₂ hne
    _ = R.card * 4 := by
        rw [Finset.sum_congr rfl fun r _ ↦ parityOrbit_card hn₁ hn₂ r, Finset.sum_const,
          smul_eq_mul]
  rw [hcard, Nat.mul_div_cancel _ (by norm_num)]
end OrbitBasics

/-- Canonical quotient representative set selecting `p < n₁ / 2` and `q < n₂ / 2`. -/
def canonicalRepSet (n₁ n₂ n₃ : ℕ) : Finset (Grid3D n₁ n₂ n₃) :=
  Finset.univ.filter fun m : Grid3D n₁ n₂ n₃ ↦ (m.2.2 : ℕ) < n₁ / 2 ∧ (m.2.1 : ℕ) < n₂ / 2
/-- Definitional unfolding of `canonicalRepSet`. -/
lemma canonicalRepSet_def (n₁ n₂ n₃ : ℕ) : canonicalRepSet n₁ n₂ n₃ = Finset.univ.filter
    fun m : Grid3D n₁ n₂ n₃ ↦ (m.2.2 : ℕ) < n₁ / 2 ∧ (m.2.1 : ℕ) < n₂ / 2 := by rfl
/-- Membership characterization for `canonicalRepSet`. -/
@[simp] lemma mem_canonicalRepSet_iff (n₁ n₂ n₃ : ℕ) (m : Grid3D n₁ n₂ n₃) :
    m ∈ canonicalRepSet n₁ n₂ n₃ ↔ (m.2.2 : ℕ) < n₁ / 2 ∧ (m.2.1 : ℕ) < n₂ / 2 := by
  rw [canonicalRepSet_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

private lemma fin_add_half_lt_half_iff {m : ℕ} [NeZero m] (hm : Even m) (p : Fin m) :
    ((p + Fin.ofNat m (m / 2) : Fin m) : ℕ) < m / 2 ↔ ¬ (p : ℕ) < m / 2 := by
  rw [fin_val_add_half hm p]; rcases hm with ⟨k, rfl⟩; have := p.isLt; split_ifs <;> omega

/-- `canonicalRepSet n₁ n₂ n₃` is a quotient representative set on positive even grids. -/
theorem isQuotientRepSet_canonicalRepSet (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃) :
    IsQuotientRepSet (canonicalRepSet n₁ n₂ n₃) := by
  rw [isQuotientRepSet_iff]; intro m
  have huniq : ∀ r₁ ∈ canonicalRepSet n₁ n₂ n₃, ∀ r₂ ∈ canonicalRepSet n₁ n₂ n₃,
      m ∈ parityOrbit r₁ → m ∈ parityOrbit r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ hm₁ hm₂
    have hm12 : r₂ ∈ parityOrbit r₁ := by
      rw [← parityOrbit_eq_of_mem hn₁ hn₂ hn₃ hm₁]
      exact (mem_parityOrbit_comm hn₁ hn₂ hn₃ _ _).mp hm₂
    rw [mem_canonicalRepSet_iff] at hr₁ hr₂; rw [mem_parityOrbit_iff] at hm12
    rcases hm12 with rfl | rfl | rfl | rfl
    · rfl
    · simp only [halfShift12_apply, fin_add_half_lt_half_iff hn₁,
        fin_add_half_lt_half_iff hn₂] at hr₂; tauto
    · simp only [halfShift13_apply, fin_add_half_lt_half_iff hn₁] at hr₂; tauto
    · simp only [halfShift23_apply, fin_add_half_lt_half_iff hn₂] at hr₂; tauto
  have hex : ∃ r ∈ canonicalRepSet n₁ n₂ n₃, m ∈ parityOrbit r := by
    by_cases hp : (m.2.2 : ℕ) < n₁ / 2 <;> by_cases hq : (m.2.1 : ℕ) < n₂ / 2
    · exact ⟨m, (mem_canonicalRepSet_iff _ _ _ _).mpr ⟨hp, hq⟩, mem_parityOrbit_self m⟩
    · refine ⟨halfShift23 n₁ n₂ n₃ m, ?_, ?_⟩
      · rw [mem_canonicalRepSet_iff, halfShift23_apply, fin_add_half_lt_half_iff hn₂]
        exact ⟨hp, hq⟩
      · rw [mem_parityOrbit_comm hn₁ hn₂ hn₃, mem_parityOrbit_iff]; tauto
    · refine ⟨halfShift13 n₁ n₂ n₃ m, ?_, ?_⟩
      · rw [mem_canonicalRepSet_iff, halfShift13_apply, fin_add_half_lt_half_iff hn₁]
        exact ⟨hp, hq⟩
      · rw [mem_parityOrbit_comm hn₁ hn₂ hn₃, mem_parityOrbit_iff]; tauto
    · refine ⟨halfShift12 n₁ n₂ n₃ m, ?_, ?_⟩
      · rw [mem_canonicalRepSet_iff, halfShift12_apply, fin_add_half_lt_half_iff hn₁,
          fin_add_half_lt_half_iff hn₂]; exact ⟨hp, hq⟩
      · rw [mem_parityOrbit_comm hn₁ hn₂ hn₃, mem_parityOrbit_iff]; tauto
  rcases hex with ⟨r₀, hr₀, hm₀⟩
  exact ⟨r₀, ⟨hr₀, hm₀⟩, fun r ⟨hr, hm⟩ ↦ huniq r hr r₀ hr₀ hm hm₀⟩

/-- The canonical quotient representative set has cardinality `(n₁ * n₂ * n₃) / 4`. -/
theorem canonicalRepSet_card (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] [NeZero n₃]
    (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃) :
    (canonicalRepSet n₁ n₂ n₃).card = (n₁ * n₂ * n₃) / 4 :=
  isQuotientRepSet_card hn₁ hn₂ (isQuotientRepSet_canonicalRepSet n₁ n₂ n₃ hn₁ hn₂ hn₃)

end Papers.arxiv_2606_03599
