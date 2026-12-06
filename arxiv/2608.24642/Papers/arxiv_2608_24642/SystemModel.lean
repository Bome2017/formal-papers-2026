module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Zhang, Jian Dang, Zaichen Zhang,
   "Code-Domain Grouped Index Modulation for Spectrally Efficient Spread-Spectrum
   Communications", arXiv:2608.24642 (v1), https://arxiv.org/abs/2608.24642. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# CGIM System Model and Spectral Efficiency

Formalization of the system model and spectral efficiency analysis of Code-Domain Grouped Index
Modulation (CGIM) from `CGIM.tex` (`arXiv:2608.24642v1`) under
standard Lean axioms:

* Orthogonal and Hadamard spreading-code banks with a Sylvester–Hadamard construction for all
  `G * P ≤ 2 ^ k`.
* Symmetric zero-free PAM alphabets, unit-energy square-QAM constellations, binary reflected Gray
  labeling, and group modulation states.
* CGIM group and composite transmit signals, inter-group orthogonality, block energy scaling,
  and average block energy preservation.
* SIMO flat-fading received blocks, unit-modulus phase compensation, and circularly symmetric
  complex Gaussian noise invariance.
* Bits-per-block and spectral efficiency formulas for CIM, GCIM, QCIM, and CGIM, including
  specialization identities and equal-rate benchmark configurations.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder Kronecker

namespace Papers.arxiv_2608_24642

/-! ### Spreading-Code Banks and Sylvester–Hadamard Construction -/

/-- Orthogonal spreading-code bank of `G` codebooks of `P` length-`L` rows satisfying
`C g * (C g')ᵀ = δ_{g,g'} I_P`. -/
def IsOrthonormalCodeBank {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ) : Prop :=
  ∀ g g' : Fin G, C g * (C g')ᵀ = if g = g' then 1 else 0

/-- Definitional unfolding of `IsOrthonormalCodeBank`. -/
theorem isOrthonormalCodeBank_def {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ) :
    IsOrthonormalCodeBank C ↔ ∀ g g' : Fin G, C g * (C g')ᵀ = if g = g' then 1 else 0 :=
  Iff.rfl

/-- Row-wise dot-product characterization of an orthonormal spreading-code bank. -/
theorem isOrthonormalCodeBank_iff {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ) :
    IsOrthonormalCodeBank C ↔
      ∀ (g g' : Fin G) (p p' : Fin P),
        C g p ⬝ᵥ C g' p' = if g = g' ∧ p = p' then 1 else 0 := by
  rw [isOrthonormalCodeBank_def]
  constructor
  · intro h g g' p p'
    have hentry := congrFun (congrFun (h g g') p) p'
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hentry
    by_cases hgg' : g = g'
    · subst hgg'
      simp only [↓reduceIte, Matrix.one_apply, true_and] at hentry ⊢
      exact hentry
    · simp only [hgg', ↓reduceIte, Matrix.zero_apply, false_and] at hentry ⊢
      exact hentry
  · intro h g g'
    ext p p'
    have hp := h g g' p p'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] at hp ⊢
    by_cases hgg' : g = g'
    · subst hgg'
      simpa [Matrix.one_apply] using hp
    · simpa [hgg', Matrix.zero_apply] using hp

/-- Matrix orthogonality `C g * (C g')ᵀ = δ_{g,g'} I_P` for an orthonormal code bank. -/
theorem IsOrthonormalCodeBank.mul_transpose {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C) (g g' : Fin G) :
    C g * (C g')ᵀ = if g = g' then 1 else 0 := hC g g'

/-- Intra-group row orthonormality `C g * (C g)ᵀ = 1`. -/
@[simp]
theorem IsOrthonormalCodeBank.mul_transpose_self {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C) (g : Fin G) :
    C g * (C g)ᵀ = 1 := by simpa using hC g g

/-- Inter-group orthogonality `C g * (C g')ᵀ = 0` for distinct groups `g ≠ g'`. -/
theorem IsOrthonormalCodeBank.mul_transpose_of_ne {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    {g g' : Fin G} (hgg' : g ≠ g') : C g * (C g')ᵀ = 0 := by simpa [hgg'] using hC g g'

/-- Entrywise dot product of two spreading codes in an orthonormal code bank. -/
theorem IsOrthonormalCodeBank.dotProduct_eq {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (g g' : Fin G) (p p' : Fin P) :
    C g p ⬝ᵥ C g' p' = if g = g' ∧ p = p' then 1 else 0 :=
  (isOrthonormalCodeBank_iff C).mp hC g g' p p'

/-- Unit-energy normalization of each spreading code row. -/
@[simp]
theorem IsOrthonormalCodeBank.dotProduct_self {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (g : Fin G) (p : Fin P) : C g p ⬝ᵥ C g p = 1 := by
  simpa using hC.dotProduct_eq g g p p

/-- Orthogonality of distinct spreading code rows within or across groups. -/
theorem IsOrthonormalCodeBank.dotProduct_of_ne {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    {g g' : Fin G} {p p' : Fin P} (hne : g ≠ g' ∨ p ≠ p') : C g p ⬝ᵥ C g' p' = 0 := by
  have hnot : ¬ (g = g' ∧ p = p') := by
    rintro ⟨rfl, rfl⟩
    exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  simpa [hnot] using hC.dotProduct_eq g g' p p'

/-- Sum of squared chips of each spreading code row equals `1`. -/
@[simp]
theorem IsOrthonormalCodeBank.sum_sq_entry {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (g : Fin G) (p : Fin P) : ∑ l : Fin L, C g p l ^ 2 = 1 := by
  simpa [dotProduct, sq] using hC.dotProduct_self g p

/-- Normalized Hadamard spreading-code bank of positive chip length `L` with entries in
`{± 1 / √L}` and mutually orthonormal rows. -/
def IsHadamardCodeBank {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ) : Prop :=
  IsOrthonormalCodeBank C ∧ 0 < L ∧
    ∀ (g : Fin G) (p : Fin P) (l : Fin L),
      C g p l = (Real.sqrt L)⁻¹ ∨ C g p l = -((Real.sqrt L)⁻¹)

/-- Definitional characterization of `IsHadamardCodeBank`. -/
theorem isHadamardCodeBank_def {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ) :
    IsHadamardCodeBank C ↔
      IsOrthonormalCodeBank C ∧ 0 < L ∧
        ∀ (g : Fin G) (p : Fin P) (l : Fin L),
          C g p l = (Real.sqrt L)⁻¹ ∨ C g p l = -((Real.sqrt L)⁻¹) :=
  Iff.rfl

/-- Extract underlying row orthonormality from a Hadamard code bank. -/
theorem IsHadamardCodeBank.isOrthonormalCodeBank {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hH : IsHadamardCodeBank C) :
    IsOrthonormalCodeBank C := hH.1

/-- Extract positivity of the spreading length from a Hadamard code bank. -/
theorem IsHadamardCodeBank.pos_length {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hH : IsHadamardCodeBank C) : 0 < L := hH.2.1

/-- Extract the two-level chip amplitude property from a Hadamard code bank. -/
theorem IsHadamardCodeBank.entry_eq {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hH : IsHadamardCodeBank C)
    (g : Fin G) (p : Fin P) (l : Fin L) :
    C g p l = (Real.sqrt L)⁻¹ ∨ C g p l = -((Real.sqrt L)⁻¹) := hH.2.2 g p l

/-- Every chip of a normalized Hadamard code bank has squared magnitude `L⁻¹`. -/
theorem IsHadamardCodeBank.entry_sq {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hH : IsHadamardCodeBank C)
    (g : Fin G) (p : Fin P) (l : Fin L) : C g p l ^ 2 = (L : ℝ)⁻¹ := by
  rcases hH.entry_eq g p l with h | h <;> simp [h, inv_pow, Real.sq_sqrt (Nat.cast_nonneg L)]

private def sylvesterBase : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 1, -1]

private theorem isHadamard_sylvesterBase : sylvesterBase.IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ (isRegular_iff_ne_zero.mpr (by norm_num))
  · intro i j; fin_cases i <;> fin_cases j <;> simp [sylvesterBase, Unitary.mem_iff]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sylvesterBase, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private def sylvesterIndexEquiv (k : ℕ) : Fin 2 × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- Recursive Sylvester–Hadamard matrix of order `2 ^ k` over `ℝ`. -/
def sylvesterMatrix : (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ
  | 0 => 1
  | k + 1 =>
      Matrix.reindex (sylvesterIndexEquiv k) (sylvesterIndexEquiv k)
        (sylvesterBase ⊗ₖ sylvesterMatrix k)

/-- Base case `sylvesterMatrix 0 = 1`. -/
theorem sylvesterMatrix_zero : sylvesterMatrix 0 = 1 := by rfl

/-- Recursive step defining `sylvesterMatrix (k + 1)` via the `2 × 2` Hadamard kernel. -/
theorem sylvesterMatrix_succ (k : ℕ) :
    sylvesterMatrix (k + 1) =
      Matrix.reindex (finProdFinEquiv.trans (finCongr (by ring)))
        (finProdFinEquiv.trans (finCongr (by ring)))
        (!![(1 : ℝ), 1; 1, -1] ⊗ₖ sylvesterMatrix k) := by rfl

/-- Every Sylvester–Hadamard matrix `sylvesterMatrix k` is a real Hadamard matrix. -/
theorem isHadamard_sylvesterMatrix : ∀ k : ℕ, (sylvesterMatrix k).IsHadamard
  | 0 => by
      refine Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_
        (isRegular_iff_ne_zero.mpr (by norm_num))
      · intro i j; fin_cases i; fin_cases j; simp [sylvesterMatrix_zero]
      · simp [sylvesterMatrix_zero]
  | k + 1 => by
      rw [sylvesterMatrix_succ]
      exact (isHadamard_sylvesterBase.kronecker (isHadamard_sylvesterMatrix k)).reindex _ _

/-- Orthogonality relation `H * Hᵀ = 2 ^ k • 1` for the Sylvester–Hadamard matrix. -/
theorem sylvesterMatrix_mul_transpose (k : ℕ) :
    sylvesterMatrix k * (sylvesterMatrix k)ᵀ = ((2 ^ k : ℕ) : ℝ) • 1 := by
  simpa using (isHadamard_sylvesterMatrix k).mul_conjTranspose

/-- Every entry of `sylvesterMatrix k` equals `+1` or `-1`. -/
theorem sylvesterMatrix_entry_eq (k : ℕ) (i j : Fin (2 ^ k)) :
    sylvesterMatrix k i j = 1 ∨ sylvesterMatrix k i j = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp ((isHadamard_sylvesterMatrix k).apply_mem i j)

/-- Normalized Sylvester–Hadamard code bank partitioning `G * P ≤ 2 ^ k` rows into `G` groups
of `P` codes of length `2 ^ k`. -/
def hadamardCodeBank (k G P : ℕ) (hGP : G * P ≤ 2 ^ k) :
    Fin G → Matrix (Fin P) (Fin (2 ^ k)) ℝ :=
  fun g p l ↦
    (Real.sqrt (2 ^ k : ℕ))⁻¹ *
      sylvesterMatrix k (Fin.castLE hGP (finProdFinEquiv (g, p))) l

/-- Definitional formula for `hadamardCodeBank`. -/
theorem hadamardCodeBank_def (k G P : ℕ) (hGP : G * P ≤ 2 ^ k) :
    hadamardCodeBank k G P hGP = fun g p l ↦
      (Real.sqrt (2 ^ k : ℕ))⁻¹ *
        sylvesterMatrix k (Fin.castLE hGP (finProdFinEquiv (g, p))) l := by rfl

/-- Entrywise evaluation of `hadamardCodeBank`. -/
@[simp]
theorem hadamardCodeBank_apply (k G P : ℕ) (hGP : G * P ≤ 2 ^ k)
    (g : Fin G) (p : Fin P) (l : Fin (2 ^ k)) :
    hadamardCodeBank k G P hGP g p l =
      (Real.sqrt (2 ^ k : ℕ))⁻¹ *
        sylvesterMatrix k (Fin.castLE hGP (finProdFinEquiv (g, p))) l := by rfl

/-- `hadamardCodeBank k G P hGP` is a normalized Hadamard spreading-code bank for every
`G * P ≤ 2 ^ k`. -/
theorem isHadamardCodeBank_hadamardCodeBank (k G P : ℕ) (hGP : G * P ≤ 2 ^ k) :
    IsHadamardCodeBank (hadamardCodeBank k G P hGP) := by
  have hpos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  refine ⟨?_, Nat.two_pow_pos k, ?_⟩
  · rw [isOrthonormalCodeBank_iff]
    intro g g' p p'
    let i := Fin.castLE hGP (finProdFinEquiv (g, p))
    let i' := Fin.castLE hGP (finProdFinEquiv (g', p'))
    have hmul := congrFun (congrFun (sylvesterMatrix_mul_transpose k) i) i'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at hmul
    have hsum :
        ∑ l : Fin (2 ^ k),
          ((Real.sqrt (2 ^ k : ℕ))⁻¹ * sylvesterMatrix k i l) *
            ((Real.sqrt (2 ^ k : ℕ))⁻¹ * sylvesterMatrix k i' l) =
          ((2 ^ k : ℕ) : ℝ)⁻¹ *
            ∑ l : Fin (2 ^ k), sylvesterMatrix k i l * sylvesterMatrix k i' l := by
      have hsq : ∀ l : Fin (2 ^ k),
          ((Real.sqrt (2 ^ k : ℕ))⁻¹ * sylvesterMatrix k i l) *
            ((Real.sqrt (2 ^ k : ℕ))⁻¹ * sylvesterMatrix k i' l) =
          ((Real.sqrt (2 ^ k : ℕ))⁻¹ ^ 2) *
            (sylvesterMatrix k i l * sylvesterMatrix k i' l) := fun l ↦ by ring
      simp_rw [hsq, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hpos.le]
    simp only [hadamardCodeBank_apply, dotProduct]
    rw [hsum, hmul]
    simp only [i, i', Fin.castLE_inj, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs with h
    · exact inv_mul_cancel₀ hpos.ne'
    · ring
  · intro g p l
    rcases sylvesterMatrix_entry_eq k (Fin.castLE hGP (finProdFinEquiv (g, p))) l with h | h
    · left; simp [h]
    · right; simp [h]

/-! ### PAM Alphabets, Square QAM Constellations, and Gray Labeling -/

/-- A finite real PAM alphabet is nonempty, symmetric about zero, and zero-free. -/
def IsSymmetricZeroFreeAlphabet (𝒜 : Finset ℝ) : Prop :=
  𝒜.Nonempty ∧ (∀ a ∈ 𝒜, -a ∈ 𝒜) ∧ (0 : ℝ) ∉ 𝒜

/-- Definitional unfolding of `IsSymmetricZeroFreeAlphabet`. -/
theorem isSymmetricZeroFreeAlphabet_def (𝒜 : Finset ℝ) :
    IsSymmetricZeroFreeAlphabet 𝒜 ↔ 𝒜.Nonempty ∧ (∀ a ∈ 𝒜, -a ∈ 𝒜) ∧ (0 : ℝ) ∉ 𝒜 :=
  Iff.rfl

/-- Nonemptiness of a symmetric zero-free PAM alphabet. -/
theorem IsSymmetricZeroFreeAlphabet.nonempty {𝒜 : Finset ℝ}
    (hA : IsSymmetricZeroFreeAlphabet 𝒜) : 𝒜.Nonempty := hA.1

/-- Sign symmetry of a symmetric zero-free PAM alphabet. -/
theorem IsSymmetricZeroFreeAlphabet.neg_mem {𝒜 : Finset ℝ}
    (hA : IsSymmetricZeroFreeAlphabet 𝒜) {a : ℝ} (ha : a ∈ 𝒜) : -a ∈ 𝒜 := hA.2.1 a ha

/-- Exclusion of zero from a symmetric zero-free PAM alphabet. -/
theorem IsSymmetricZeroFreeAlphabet.zero_notMem {𝒜 : Finset ℝ}
    (hA : IsSymmetricZeroFreeAlphabet 𝒜) : (0 : ℝ) ∉ 𝒜 := hA.2.2

/-- Every symmetric zero-free PAM alphabet contains at least one strictly positive level. -/
theorem IsSymmetricZeroFreeAlphabet.exists_pos {𝒜 : Finset ℝ}
    (hA : IsSymmetricZeroFreeAlphabet 𝒜) : ∃ a ∈ 𝒜, 0 < a := by
  obtain ⟨a, ha⟩ := hA.nonempty
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · exact ⟨-a, hA.neg_mem ha, neg_pos.mpr hlt⟩
  · exact absurd ha hA.zero_notMem
  · exact ⟨a, ha, hgt⟩

/-- Normalized `2 ^ k`-PAM levels whose square `4 ^ k`-QAM constellation has unit average
energy. -/
def unitEnergyPamLevels (k : ℕ) : Fin (2 ^ k) → ℝ :=
  fun i ↦ Real.sqrt (3 / (2 * ((4 ^ k : ℝ) - 1))) * (2 * (i.1 : ℝ) + 1 - (2 ^ k : ℝ))

/-- Definitional formula for `unitEnergyPamLevels`. -/
theorem unitEnergyPamLevels_def (k : ℕ) :
    unitEnergyPamLevels k = fun i ↦
      Real.sqrt (3 / (2 * ((4 ^ k : ℝ) - 1))) * (2 * (i.1 : ℝ) + 1 - (2 ^ k : ℝ)) := by rfl

/-- Pointwise evaluation of `unitEnergyPamLevels`. -/
@[simp]
theorem unitEnergyPamLevels_apply (k : ℕ) (i : Fin (2 ^ k)) :
    unitEnergyPamLevels k i =
      Real.sqrt (3 / (2 * ((4 ^ k : ℝ) - 1))) * (2 * (i.1 : ℝ) + 1 - (2 ^ k : ℝ)) := by rfl

/-- Finite set of `2 ^ k` unit-energy square-QAM PAM coordinate levels. -/
def unitEnergyPamAlphabet (k : ℕ) : Finset ℝ :=
  Finset.univ.image (unitEnergyPamLevels k)

/-- Definitional formula for `unitEnergyPamAlphabet`. -/
theorem unitEnergyPamAlphabet_def (k : ℕ) :
    unitEnergyPamAlphabet k = Finset.univ.image (unitEnergyPamLevels k) := by rfl

/-- Membership characterization for `unitEnergyPamAlphabet`. -/
theorem mem_unitEnergyPamAlphabet_iff (k : ℕ) (x : ℝ) :
    x ∈ unitEnergyPamAlphabet k ↔ ∃ i : Fin (2 ^ k), unitEnergyPamLevels k i = x := by
  simp [unitEnergyPamAlphabet_def]

private theorem pam_scale_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < Real.sqrt (3 / (2 * ((4 ^ k : ℝ) - 1))) := by
  apply Real.sqrt_pos.mpr
  have h4 : (4 : ℝ) ≤ 4 ^ k := by
    have h4nat : 4 ≤ 4 ^ k := by
      calc 4 = 4 ^ 1 := by ring
        _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast h4nat
  have hden : (0 : ℝ) < (4 ^ k : ℝ) - 1 := by linarith
  positivity

private theorem sum_odd_centered (N : ℕ) :
    ∑ i ∈ Finset.range N, (2 * (i : ℝ) + 1 - (N : ℝ)) = 0 := by
  induction N with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ]
      have hshift :
          ∑ i ∈ Finset.range M, (2 * (i : ℝ) + 1 - ((M + 1 : ℕ) : ℝ)) =
            (∑ i ∈ Finset.range M, (2 * (i : ℝ) + 1 - (M : ℝ))) - (M : ℝ) := by
        have hterm : ∀ i ∈ Finset.range M,
            2 * (i : ℝ) + 1 - ((M + 1 : ℕ) : ℝ) = (2 * (i : ℝ) + 1 - (M : ℝ)) - 1 := fun i _ ↦ by
          push_cast; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
        simp
      rw [hshift, ih]; push_cast; ring

private theorem sum_odd_centered_sq (N : ℕ) :
    3 * ∑ i ∈ Finset.range N, (2 * (i : ℝ) + 1 - (N : ℝ)) ^ 2 =
      (N : ℝ) * ((N : ℝ) ^ 2 - 1) := by
  induction N with
  | zero => simp
  | succ M ih =>
      have hlin := sum_odd_centered M
      rw [Finset.sum_range_succ]
      have hsplit :
          ∑ i ∈ Finset.range M, (2 * (i : ℝ) + 1 - ((M + 1 : ℕ) : ℝ)) ^ 2 =
            (∑ i ∈ Finset.range M, (2 * (i : ℝ) + 1 - (M : ℝ)) ^ 2) -
              2 * ∑ i ∈ Finset.range M, (2 * (i : ℝ) + 1 - (M : ℝ)) + (M : ℝ) := by
        have hterm : ∀ i ∈ Finset.range M,
            (2 * (i : ℝ) + 1 - ((M + 1 : ℕ) : ℝ)) ^ 2 =
              (2 * (i : ℝ) + 1 - (M : ℝ)) ^ 2 - 2 * (2 * (i : ℝ) + 1 - (M : ℝ)) + 1 :=
          fun i _ ↦ by push_cast; ring
        rw [Finset.sum_congr rfl hterm]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      calc
        3 * ((∑ i ∈ Finset.range M, (2 * (i : ℝ) + 1 - ((M + 1 : ℕ) : ℝ)) ^ 2) +
              (2 * (M : ℝ) + 1 - ((M + 1 : ℕ) : ℝ)) ^ 2)
          = 3 * (∑ i ∈ Finset.range M, (2 * (i : ℝ) + 1 - (M : ℝ)) ^ 2) -
              6 * (∑ i ∈ Finset.range M, (2 * (i : ℝ) + 1 - (M : ℝ))) +
              3 * (M : ℝ) + 3 * (2 * (M : ℝ) + 1 - ((M + 1 : ℕ) : ℝ)) ^ 2 := by
            rw [hsplit]; ring
        _ = ((M + 1 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) ^ 2 - 1) := by
            rw [ih, hlin]; push_cast; ring

/-- Distinct indices in `Fin (2 ^ k)` produce distinct PAM levels for `k ≥ 1`. -/
theorem unitEnergyPamLevels_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (unitEnergyPamLevels k) := by
  intro i j hij
  simp only [unitEnergyPamLevels_apply] at hij
  have heq := mul_left_cancel₀ (pam_scale_pos hk).ne' hij
  exact Fin.ext (Nat.cast_injective (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))

/-- For `k ≥ 1`, `unitEnergyPamAlphabet k` is nonempty, sign-symmetric, and zero-free. -/
theorem isSymmetricZeroFreeAlphabet_unitEnergyPamAlphabet {k : ℕ} (hk : 1 ≤ k) :
    IsSymmetricZeroFreeAlphabet (unitEnergyPamAlphabet k) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨unitEnergyPamLevels k ⟨0, Nat.two_pow_pos k⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro a ha
    rw [mem_unitEnergyPamAlphabet_iff] at ha ⊢
    obtain ⟨i, rfl⟩ := ha
    refine ⟨Fin.rev i, ?_⟩
    have hrev : ((Fin.rev i).1 : ℝ) = (2 ^ k : ℝ) - 1 - (i.1 : ℝ) := by
      rw [Fin.val_rev i, Nat.cast_sub i.isLt]; push_cast; ring
    simp only [unitEnergyPamLevels_apply, hrev]; ring
  · intro h0
    rw [mem_unitEnergyPamAlphabet_iff] at h0
    obtain ⟨i, hi⟩ := h0
    simp only [unitEnergyPamLevels_apply, mul_eq_zero, (pam_scale_pos hk).ne', false_or] at hi
    have hcast : ((2 * i.1 + 1 : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) := by push_cast; linarith
    have heven : 2 * i.1 + 1 = 2 ^ k := Nat.cast_injective hcast
    have hdvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    omega

/-- `unitEnergyPamAlphabet k` has cardinality `2 ^ k` for `k ≥ 1`. -/
theorem card_unitEnergyPamAlphabet {k : ℕ} (hk : 1 ≤ k) :
    (unitEnergyPamAlphabet k).card = 2 ^ k := by
  rw [unitEnergyPamAlphabet_def,
    Finset.card_image_of_injective _ (unitEnergyPamLevels_injective hk),
    Finset.card_univ, Fintype.card_fin]

/-- Average energy of the `4 ^ k`-QAM constellation formed by `unitEnergyPamAlphabet k` is `1`. -/
theorem avgEnergy_unitEnergyPamAlphabet {k : ℕ} (hk : 1 ≤ k) :
    ((4 ^ k : ℝ)⁻¹) *
      ∑ a ∈ unitEnergyPamAlphabet k, ∑ b ∈ unitEnergyPamAlphabet k, (a ^ 2 + b ^ 2) = 1 := by
  have hcard : ((unitEnergyPamAlphabet k).card : ℝ) = 2 ^ k := by
    exact_mod_cast card_unitEnergyPamAlphabet hk
  have hpow4 : ((2 ^ k : ℝ)) ^ 2 = (4 ^ k : ℝ) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4pos : (0 : ℝ) < (4 ^ k : ℝ) - 1 := by
    have h4 : (4 : ℝ) ≤ 4 ^ k := by
      have h4nat : 4 ≤ 4 ^ k := by
        calc 4 = 4 ^ 1 := by ring
          _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast h4nat
    linarith
  have h1d : ∑ a ∈ unitEnergyPamAlphabet k, a ^ 2 = (2 ^ k : ℝ) / 2 := by
    rw [unitEnergyPamAlphabet_def, Finset.sum_image (fun i _ j _ hij ↦
      unitEnergyPamLevels_injective hk hij)]
    have hodd := sum_odd_centered_sq (2 ^ k)
    push_cast at hodd
    rw [hpow4] at hodd
    have hodd' : ∑ i ∈ Finset.range (2 ^ k), (2 * (i : ℝ) + 1 - (2 ^ k : ℝ)) ^ 2 =
        (2 ^ k : ℝ) * ((4 ^ k : ℝ) - 1) / 3 := by linarith
    have hterm : ∀ i : Fin (2 ^ k), (unitEnergyPamLevels k i) ^ 2 =
        (3 / (2 * ((4 ^ k : ℝ) - 1))) * (2 * ((i : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)) ^ 2 := fun i ↦ by
      simp only [unitEnergyPamLevels_apply, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 / (2 * ((4 ^ k : ℝ) - 1)))]
    simp_rw [hterm, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ (2 * (n : ℝ) + 1 - (2 ^ k : ℝ)) ^ 2), hodd']
    field_simp [h4pos.ne']
  have h2d : ∑ a ∈ unitEnergyPamAlphabet k, ∑ b ∈ unitEnergyPamAlphabet k, (a ^ 2 + b ^ 2) =
      (4 ^ k : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
      h1d]
    linarith [show (2 ^ k : ℝ) * (2 ^ k : ℝ) = (4 ^ k : ℝ) by rw [← sq, hpow4]]
  rw [h2d, inv_mul_cancel₀ (by positivity : (4 ^ k : ℝ) ≠ 0)]

/-- Binary reflected Gray code bit vector `(n ^^^ (n >>> 1))` of length `k` for `n < 2 ^ k`. -/
def grayCodeBits (k : ℕ) : Fin (2 ^ k) → (Fin k → Bool) :=
  fun n j ↦ (n.1 ^^^ (n.1 >>> 1)).testBit j.1

/-- Definitional formula for `grayCodeBits`. -/
theorem grayCodeBits_def (k : ℕ) :
    grayCodeBits k = fun n j ↦ (n.1 ^^^ (n.1 >>> 1)).testBit j.1 := by rfl

/-- Bitwise evaluation of `grayCodeBits`. -/
@[simp]
theorem grayCodeBits_apply (k : ℕ) (n : Fin (2 ^ k)) (j : Fin k) :
    grayCodeBits k n j = (n.1 ^^^ (n.1 >>> 1)).testBit j.1 := by rfl

/-- Binary reflected Gray code labeling on `Fin (2 ^ k)` is injective. -/
theorem injective_grayCodeBits (k : ℕ) : Function.Injective (grayCodeBits k) := by
  intro a b hab
  have hxor : ∀ i : ℕ, (a.1 ^^^ (a.1 >>> 1)).testBit i = (b.1 ^^^ (b.1 >>> 1)).testBit i := by
    intro i
    by_cases hi : i < k
    · exact congrFun hab ⟨i, hi⟩
    · have ha : a.1 < 2 ^ i :=
        lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hb : b.1 < 2 ^ i :=
        lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [Nat.testBit_xor, Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb,
        Nat.testBit_lt_two_pow (lt_of_le_of_lt (Nat.shiftRight_le a.1 1) ha),
        Nat.testBit_lt_two_pow (lt_of_le_of_lt (Nat.shiftRight_le b.1 1) hb)]
  have hbits : ∀ d : ℕ, a.1.testBit (k + d) = b.1.testBit (k + d) := fun d ↦ by
    have ha : a.1 < 2 ^ (k + d) :=
      lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hb : b.1 < 2 ^ (k + d) :=
      lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]
  have hdown : ∀ m : ℕ, m ≤ k → a.1.testBit (k - m) = b.1.testBit (k - m) := by
    intro m hm
    induction m with
    | zero => simpa using hbits 0
    | succ m ih =>
        have hprev := ih (by omega)
        have hx := hxor (k - (m + 1))
        simp only [Nat.testBit_xor, Nat.testBit_shiftRight] at hx
        rw [show 1 + (k - (m + 1)) = k - m by omega, hprev] at hx
        cases ha_bit : a.1.testBit (k - (m + 1)) <;>
          cases hb_bit : b.1.testBit (k - (m + 1)) <;> simp_all
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < k
  · simpa [show k - (k - i) = i by omega] using hdown (k - i) (by omega)
  · simpa [show k + (i - k) = i by omega] using hbits (i - k)

/-- Group modulation tuple `⟨p_I, p_Q, a_I, a_Q⟩` selecting local in-phase and quadrature code
indices in `Fin P` together with real PAM amplitudes `a_I, a_Q`. -/
@[ext]
structure CgimGroupState (P : ℕ) where
  /-- In-phase spreading-code index within the group codebook. -/
  pI : Fin P
  /-- Quadrature spreading-code index within the group codebook. -/
  pQ : Fin P
  /-- In-phase PAM symbol amplitude. -/
  aI : ℝ
  /-- Quadrature PAM symbol amplitude. -/
  aQ : ℝ

/-- Complex QAM modulation symbol `s = a_I + j a_Q` associated with a group state. -/
def qamSymbol {P : ℕ} (s : CgimGroupState P) : ℂ := (s.aI : ℂ) + Complex.I * (s.aQ : ℂ)

/-- Definitional formula for `qamSymbol`. -/
theorem qamSymbol_def {P : ℕ} (s : CgimGroupState P) :
    qamSymbol s = (s.aI : ℂ) + Complex.I * (s.aQ : ℂ) := by rfl

/-- Real part of `qamSymbol s` is `s.aI`. -/
@[simp]
theorem qamSymbol_re {P : ℕ} (s : CgimGroupState P) : (qamSymbol s).re = s.aI := by
  simp [qamSymbol_def s]

/-- Imaginary part of `qamSymbol s` is `s.aQ`. -/
@[simp]
theorem qamSymbol_im {P : ℕ} (s : CgimGroupState P) : (qamSymbol s).im = s.aQ := by
  simp [qamSymbol_def s]

/-- Squared modulus of `qamSymbol s` equals `s.aI ^ 2 + s.aQ ^ 2`. -/
theorem normSq_qamSymbol {P : ℕ} (s : CgimGroupState P) :
    Complex.normSq (qamSymbol s) = s.aI ^ 2 + s.aQ ^ 2 := by
  rw [qamSymbol_def s]; simp [Complex.normSq_apply, sq]

/-! ### CGIM Transmit Signal Mapping and Energy Conservation -/

/-- Length-`L` complex chip vector `x_g = (a_{I,g} c_{p_{I,g}} + j a_{Q,g} c_{p_{Q,g}}) / √G`. -/
def cgimGroupSignal {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (g : Fin G) (u : CgimGroupState P) : Fin L → ℂ :=
  fun l ↦
    (((u.aI : ℂ) * (C g u.pI l : ℂ) + Complex.I * (u.aQ : ℂ) * (C g u.pQ l : ℂ)) /
      (Real.sqrt G : ℂ))

/-- Definitional formula for `cgimGroupSignal`. -/
theorem cgimGroupSignal_def {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (g : Fin G) (u : CgimGroupState P) :
    cgimGroupSignal C g u = fun l ↦
      (((u.aI : ℂ) * (C g u.pI l : ℂ) + Complex.I * (u.aQ : ℂ) * (C g u.pQ l : ℂ)) /
        (Real.sqrt G : ℂ)) := by rfl

/-- Chipwise evaluation of `cgimGroupSignal`. -/
@[simp]
theorem cgimGroupSignal_apply {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (g : Fin G) (u : CgimGroupState P) (l : Fin L) :
    cgimGroupSignal C g u l =
      (((u.aI : ℂ) * (C g u.pI l : ℂ) + Complex.I * (u.aQ : ℂ) * (C g u.pQ l : ℂ)) /
        (Real.sqrt G : ℂ)) := by rfl

/-- Composite length-`L` CGIM transmit chip vector `x = ∑_{g} x_g`. -/
def cgimTransmitSignal {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (u : Fin G → CgimGroupState P) : Fin L → ℂ :=
  fun l ↦ ∑ g : Fin G, cgimGroupSignal C g (u g) l

/-- Definitional formula for `cgimTransmitSignal`. -/
theorem cgimTransmitSignal_def {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (u : Fin G → CgimGroupState P) :
    cgimTransmitSignal C u = fun l ↦ ∑ g : Fin G, cgimGroupSignal C g (u g) l := by rfl

/-- Chipwise evaluation of `cgimTransmitSignal`. -/
@[simp]
theorem cgimTransmitSignal_apply {G P L : ℕ} (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (u : Fin G → CgimGroupState P) (l : Fin L) :
    cgimTransmitSignal C u l = ∑ g : Fin G, cgimGroupSignal C g (u g) l := by rfl

/-- Distinct group signals in an orthonormal spreading-code bank are mutually orthogonal in
`ℂ^L`. -/
theorem dotProduct_conj_cgimGroupSignal_eq_zero {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    {g g' : Fin G} (hgg' : g ≠ g') (u u' : CgimGroupState P) :
    star (cgimGroupSignal C g u) ⬝ᵥ cgimGroupSignal C g' u' = 0 := by
  have hzero : ∀ p p' : Fin P, (∑ l : Fin L, (C g p l : ℂ) * (C g' p' l : ℂ)) = 0 := by
    intro p p'
    have hreal : ∑ l : Fin L, C g p l * C g' p' l = 0 := by
      simpa [dotProduct] using hC.dotProduct_of_ne (Or.inl hgg') (p := p) (p' := p')
    exact_mod_cast hreal
  let d : ℂ := (Real.sqrt G : ℂ) * (Real.sqrt G : ℂ)
  have hterm : ∀ l : Fin L,
      star (cgimGroupSignal C g u l) * cgimGroupSignal C g' u' l =
        ((u.aI : ℂ) * (u'.aI : ℂ) / d) * ((C g u.pI l : ℂ) * (C g' u'.pI l : ℂ)) +
        (Complex.I * (u.aI : ℂ) * (u'.aQ : ℂ) / d) * ((C g u.pI l : ℂ) * (C g' u'.pQ l : ℂ)) -
        (Complex.I * (u.aQ : ℂ) * (u'.aI : ℂ) / d) * ((C g u.pQ l : ℂ) * (C g' u'.pI l : ℂ)) +
        ((u.aQ : ℂ) * (u'.aQ : ℂ) / d) * ((C g u.pQ l : ℂ) * (C g' u'.pQ l : ℂ)) := by
    intro l
    simp only [cgimGroupSignal_apply, star_div₀, star_add, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, d]
    calc
      _ = ((u.aI : ℂ) * (u'.aI : ℂ) / ((Real.sqrt G : ℂ) * (Real.sqrt G : ℂ))) *
            ((C g u.pI l : ℂ) * (C g' u'.pI l : ℂ)) +
          (Complex.I * (u.aI : ℂ) * (u'.aQ : ℂ) / ((Real.sqrt G : ℂ) * (Real.sqrt G : ℂ))) *
            ((C g u.pI l : ℂ) * (C g' u'.pQ l : ℂ)) -
          (Complex.I * (u.aQ : ℂ) * (u'.aI : ℂ) / ((Real.sqrt G : ℂ) * (Real.sqrt G : ℂ))) *
            ((C g u.pQ l : ℂ) * (C g' u'.pI l : ℂ)) -
          (Complex.I ^ 2 * (u.aQ : ℂ) * (u'.aQ : ℂ) / ((Real.sqrt G : ℂ) * (Real.sqrt G : ℂ))) *
            ((C g u.pQ l : ℂ) * (C g' u'.pQ l : ℂ)) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  simp only [dotProduct, Pi.star_apply, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hzero, mul_zero, add_zero, sub_zero]

/-- Squared Euclidean energy of a single group signal equals `(a_{I,g}^2 + a_{Q,g}^2) / G`. -/
theorem sum_norm_sq_cgimGroupSignal {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (hG : 0 < G) (g : Fin G) (u : CgimGroupState P) :
    ∑ l : Fin L, ‖cgimGroupSignal C g u l‖ ^ 2 = (G : ℝ)⁻¹ * (u.aI ^ 2 + u.aQ ^ 2) := by
  have hGpos : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  have hterm : ∀ l : Fin L, ‖cgimGroupSignal C g u l‖ ^ 2 =
      (G : ℝ)⁻¹ * (u.aI ^ 2 * C g u.pI l ^ 2 + u.aQ ^ 2 * C g u.pQ l ^ 2) := by
    intro l
    have hre : (cgimGroupSignal C g u l).re = u.aI * C g u.pI l / Real.sqrt G := by
      simp [cgimGroupSignal_apply, Complex.div_ofReal_re]
    have him : (cgimGroupSignal C g u l).im = u.aQ * C g u.pQ l / Real.sqrt G := by
      simp [cgimGroupSignal_apply, Complex.div_ofReal_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    calc
      _ = (u.aI ^ 2 * C g u.pI l ^ 2 + u.aQ ^ 2 * C g u.pQ l ^ 2) / (Real.sqrt G ^ 2) := by ring
      _ = (G : ℝ)⁻¹ * (u.aI ^ 2 * C g u.pI l ^ 2 + u.aQ ^ 2 * C g u.pQ l ^ 2) := by
            rw [Real.sq_sqrt hGpos.le, div_eq_inv_mul]
  simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hC.sum_sq_entry, mul_one]

/-- Total block energy of a composite CGIM transmit signal equals the average group QAM energy
`(1 / G) ∑_g (a_{I,g}^2 + a_{Q,g}^2)`. -/
theorem sum_norm_sq_cgimTransmitSignal {G P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (hG : 0 < G) (u : Fin G → CgimGroupState P) :
    ∑ l : Fin L, ‖cgimTransmitSignal C u l‖ ^ 2 =
      (G : ℝ)⁻¹ * ∑ g : Fin G, ((u g).aI ^ 2 + (u g).aQ ^ 2) := by
  apply Complex.ofReal_injective
  have hcast : ((∑ l : Fin L, ‖cgimTransmitSignal C u l‖ ^ 2 : ℝ) : ℂ) =
      ∑ l : Fin L, star (cgimTransmitSignal C u l) * cgimTransmitSignal C u l := by
    push_cast; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj']
  have hdiag : ∀ g : Fin G,
      (star (cgimGroupSignal C g (u g)) ⬝ᵥ cgimGroupSignal C g (u g)) =
        ((∑ l : Fin L, ‖cgimGroupSignal C g (u g) l‖ ^ 2 : ℝ) : ℂ) := by
    intro g
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj']
  rw [hcast]
  calc
    ∑ l : Fin L, star (cgimTransmitSignal C u l) * cgimTransmitSignal C u l
      = ∑ g : Fin G, ∑ g' : Fin G,
          (star (cgimGroupSignal C g (u g)) ⬝ᵥ cgimGroupSignal C g' (u g')) := by
          simp only [cgimTransmitSignal_apply, star_sum, dotProduct, Pi.star_apply]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.sum_comm]
    _ = ∑ g : Fin G, (star (cgimGroupSignal C g (u g)) ⬝ᵥ cgimGroupSignal C g (u g)) := by
          refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_eq_single g
            (fun g' _ hgg' ↦ dotProduct_conj_cgimGroupSignal_eq_zero hC hgg'.symm (u g) (u g'))
            (fun hg ↦ absurd (Finset.mem_univ g) hg)
    _ = (((G : ℝ)⁻¹ * ∑ g : Fin G, ((u g).aI ^ 2 + (u g).aQ ^ 2) : ℝ) : ℂ) := by
          simp_rw [hdiag, sum_norm_sq_cgimGroupSignal hC hG]
          push_cast; rw [Finset.mul_sum]

/-- Average block energy preservation: when each group's QAM symbol has expected energy `Es`,
the expected block energy `𝔼[‖x‖₂²]` equals `Es`. -/
theorem integral_sum_norm_sq_cgimTransmitSignal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G P L : ℕ} {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (hG : 0 < G) (u : Ω → Fin G → CgimGroupState P)
    (hint : ∀ g : Fin G, Integrable (fun ω ↦ (u ω g).aI ^ 2 + (u ω g).aQ ^ 2) μ)
    {Es : ℝ} (hEs : ∀ g : Fin G, ∫ ω, ((u ω g).aI ^ 2 + (u ω g).aQ ^ 2) ∂μ = Es) :
    ∫ ω, (∑ l : Fin L, ‖cgimTransmitSignal C (u ω) l‖ ^ 2) ∂μ = Es := by
  have hGne : (G : ℝ) ≠ 0 := (Nat.cast_pos.mpr hG).ne'
  have hsum_int : ∀ s : Finset (Fin G),
      Integrable (fun ω ↦ ∑ g ∈ s, ((u ω g).aI ^ 2 + (u ω g).aQ ^ 2)) μ ∧
        ∫ ω, (∑ g ∈ s, ((u ω g).aI ^ 2 + (u ω g).aQ ^ 2)) ∂μ = (s.card : ℝ) * Es := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        refine ⟨by simp only [Finset.sum_insert ha]; exact (hint a).add ih.1, ?_⟩
        simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add,
          Nat.cast_one]
        rw [integral_add (hint a) ih.1, ih.2, hEs a]; ring
  simp_rw [sum_norm_sq_cgimTransmitSignal hC hG]
  rw [integral_const_mul, (hsum_int Finset.univ).2, Finset.card_univ, Fintype.card_fin]
  field_simp [hGne]

/-! ### SIMO Received Block and Channel Phase Compensation -/

/-- SIMO flat-fading received block `Y = h x + N ∈ ℂ^{N_r × L}`. -/
def cgimReceivedBlock {Nr L : ℕ} (h : Fin Nr → ℂ) (x : Fin L → ℂ)
    (N : Matrix (Fin Nr) (Fin L) ℂ) : Matrix (Fin Nr) (Fin L) ℂ :=
  Matrix.of fun r l ↦ h r * x l + N r l

/-- Definitional formula for `cgimReceivedBlock`. -/
theorem cgimReceivedBlock_def {Nr L : ℕ} (h : Fin Nr → ℂ) (x : Fin L → ℂ)
    (N : Matrix (Fin Nr) (Fin L) ℂ) :
    cgimReceivedBlock h x N = Matrix.of fun r l ↦ h r * x l + N r l := by rfl

/-- Entrywise evaluation of `cgimReceivedBlock`. -/
@[simp]
theorem cgimReceivedBlock_apply {Nr L : ℕ} (h : Fin Nr → ℂ) (x : Fin L → ℂ)
    (N : Matrix (Fin Nr) (Fin L) ℂ) (r : Fin Nr) (l : Fin L) :
    cgimReceivedBlock h x N r l = h r * x l + N r l := by rfl

/-- Outer-product matrix form `Y = vecMulVec h x + N` of the SIMO received block. -/
theorem cgimReceivedBlock_eq_vecMulVec_add {Nr L : ℕ} (h : Fin Nr → ℂ) (x : Fin L → ℂ)
    (N : Matrix (Fin Nr) (Fin L) ℂ) :
    cgimReceivedBlock h x N = Matrix.vecMulVec h x + N := by
  ext r l; simp [Matrix.vecMulVec_apply]

/-- Phase-compensated receive sequence `(h_n^* / |h_n|) (h_n x + n)` at antenna `n`. -/
def phaseCompensatedRow {L : ℕ} (h_n : ℂ) (x n : Fin L → ℂ) : Fin L → ℂ :=
  fun l ↦ (star h_n / (‖h_n‖ : ℂ)) * (h_n * x l + n l)

/-- Definitional formula for `phaseCompensatedRow`. -/
theorem phaseCompensatedRow_def {L : ℕ} (h_n : ℂ) (x n : Fin L → ℂ) :
    phaseCompensatedRow h_n x n = fun l ↦ (star h_n / (‖h_n‖ : ℂ)) * (h_n * x l + n l) := by rfl

/-- Chipwise evaluation of `phaseCompensatedRow`. -/
@[simp]
theorem phaseCompensatedRow_apply {L : ℕ} (h_n : ℂ) (x n : Fin L → ℂ) (l : Fin L) :
    phaseCompensatedRow h_n x n l = (star h_n / (‖h_n‖ : ℂ)) * (h_n * x l + n l) := by rfl

/-- The phase-compensation factor `z^* / |z|` has unit modulus whenever `z ≠ 0`. -/
theorem norm_phaseCompensator_eq_one {z : ℂ} (hz : z ≠ 0) :
    ‖star z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self (norm_ne_zero_iff.mpr hz)]

/-- Channel phase compensation aligns the signal gain to `|h_n|` for nonzero `h_n`. -/
theorem phaseCompensatedRow_eq_norm_mul_add {L : ℕ} {h_n : ℂ} (hh : h_n ≠ 0)
    (x n : Fin L → ℂ) (l : Fin L) :
    phaseCompensatedRow h_n x n l = (‖h_n‖ : ℂ) * x l + (star h_n / (‖h_n‖ : ℂ)) * n l := by
  have hnorm : (‖h_n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hh)
  have hconj : star h_n * h_n = (‖h_n‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj']
  calc
    phaseCompensatedRow h_n x n l
      = (star h_n * h_n / (‖h_n‖ : ℂ)) * x l + (star h_n / (‖h_n‖ : ℂ)) * n l := by
          simp only [phaseCompensatedRow_apply]; ring
    _ = ((‖h_n‖ : ℂ) ^ 2 / (‖h_n‖ : ℂ)) * x l + (star h_n / (‖h_n‖ : ℂ)) * n l := by rw [hconj]
    _ = (‖h_n‖ : ℂ) * x l + (star h_n / (‖h_n‖ : ℂ)) * n l := by
          rw [sq, mul_div_cancel_right₀ _ hnorm]

/-- Multiplying a centered proper complex Gaussian noise vector `n ~ 𝒞𝒩(0, N₀ I_L)` by
`h_n^* / |h_n|` (`h_n ≠ 0`) preserves its exact law `𝒞𝒩(0, N₀ I_L)`. -/
theorem hasLaw_phaseCompensatedNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} {N₀ : ℝ} {h_n : ℂ} (hh : h_n ≠ 0) {n : Ω → Fin L → ℂ}
    (hn : ProbabilityTheory.HasLaw n
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N₀ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))) μ) :
    ProbabilityTheory.HasLaw
      (fun ω l ↦ (star h_n / (‖h_n‖ : ℂ)) * n ω l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N₀ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))) μ := by
  let u : ℂ := star h_n / (‖h_n‖ : ℂ)
  let ν := TauCeti.Probability.properComplexGaussianMeasure 0
    ((N₀ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))
  have hrot : ν.map (fun z : Fin L → ℂ ↦ u • z) = ν :=
    TauCeti.Probability.properComplexGaussianMeasure_centered_rotation
      ((N₀ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) (norm_phaseCompensator_eq_one hh)
  have hcont : Continuous (fun z : Fin L → ℂ ↦ u • z) := by fun_prop
  have hmap : ProbabilityTheory.HasLaw (fun z : Fin L → ℂ ↦ u • z) ν ν := by
    have h0 := ProbabilityTheory.hasLaw_map (P := ν) hcont.aemeasurable
    rwa [hrot] at h0
  have hcomp : ((fun z : Fin L → ℂ ↦ u • z) ∘ n) =
      fun ω l ↦ (star h_n / (‖h_n‖ : ℂ)) * n ω l := by
    ext ω l; simp [u, Pi.smul_apply, smul_eq_mul]
  rw [← hcomp]; exact hmap.comp hn

/-! ### Bits per Block and Spectral Efficiency -/

/-- Number of information bits per CGIM transmission block: `B = G (2 log₂ P + log₂ M)`. -/
def bitsPerBlockCGIM (G P M : ℕ) : ℝ :=
  (G : ℝ) * (2 * Real.logb 2 P + Real.logb 2 M)

/-- Definitional formula for `bitsPerBlockCGIM`. -/
theorem bitsPerBlockCGIM_def (G P M : ℕ) :
    bitsPerBlockCGIM G P M = (G : ℝ) * (2 * Real.logb 2 P + Real.logb 2 M) := by rfl

/-- Exact integer bit count per CGIM block when `P = 2 ^ kP` and `M = 4 ^ kQ`. -/
def bitsPerBlockCGIMNat (G kP kQ : ℕ) : ℕ :=
  G * (2 * kP + 2 * kQ)

/-- Definitional formula for `bitsPerBlockCGIMNat`. -/
theorem bitsPerBlockCGIMNat_def (G kP kQ : ℕ) :
    bitsPerBlockCGIMNat G kP kQ = G * (2 * kP + 2 * kQ) := by rfl

/-- For `P = 2 ^ kP` and `M = 4 ^ kQ`, `bitsPerBlockCGIM` equals `G (2 kP + 2 kQ)`. -/
theorem bitsPerBlockCGIM_pow_two (G kP kQ : ℕ) :
    bitsPerBlockCGIM G (2 ^ kP) (4 ^ kQ) = (bitsPerBlockCGIMNat G kP kQ : ℝ) := by
  have h4 : (4 : ℝ) ^ kQ = (2 : ℝ) ^ (2 * kQ) := by rw [pow_mul]; norm_num
  rw [bitsPerBlockCGIM_def, bitsPerBlockCGIMNat_def]
  push_cast
  rw [h4, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast; ring

/-- Spectral efficiency `(log₂ P + log₂ M) / L` of conventional CIM in bits per chip. -/
def spectralEfficiencyCIM (L P M : ℕ) : ℝ :=
  (Real.logb 2 P + Real.logb 2 M) / L

/-- Definitional formula for `spectralEfficiencyCIM`. -/
theorem spectralEfficiencyCIM_def (L P M : ℕ) :
    spectralEfficiencyCIM L P M = (Real.logb 2 P + Real.logb 2 M) / L := by rfl

/-- Spectral efficiency `(2 log₂ P + log₂ M) / L` of GCIM in bits per chip. -/
def spectralEfficiencyGCIM (L P M : ℕ) : ℝ :=
  (2 * Real.logb 2 P + Real.logb 2 M) / L

/-- Definitional formula for `spectralEfficiencyGCIM`. -/
theorem spectralEfficiencyGCIM_def (L P M : ℕ) :
    spectralEfficiencyGCIM L P M = (2 * Real.logb 2 P + Real.logb 2 M) / L := by rfl

/-- Spectral efficiency `(4 log₂ P + 2 log₂ M) / L` of QCIM in bits per chip. -/
def spectralEfficiencyQCIM (L P M : ℕ) : ℝ :=
  (4 * Real.logb 2 P + 2 * Real.logb 2 M) / L

/-- Definitional formula for `spectralEfficiencyQCIM`. -/
theorem spectralEfficiencyQCIM_def (L P M : ℕ) :
    spectralEfficiencyQCIM L P M = (4 * Real.logb 2 P + 2 * Real.logb 2 M) / L := by rfl

/-- Spectral efficiency `η = B / L = G (2 log₂ P + log₂ M) / L` of CGIM in bits per chip. -/
def spectralEfficiencyCGIM (G L P M : ℕ) : ℝ :=
  bitsPerBlockCGIM G P M / L

/-- Definitional formula for `spectralEfficiencyCGIM`. -/
theorem spectralEfficiencyCGIM_def (G L P M : ℕ) :
    spectralEfficiencyCGIM G L P M = bitsPerBlockCGIM G P M / L := by rfl

/-- GCIM coincides with the `G = 1` special case of CGIM. -/
theorem spectralEfficiencyGCIM_eq_cgim_one (L P M : ℕ) :
    spectralEfficiencyGCIM L P M = spectralEfficiencyCGIM 1 L P M := by
  simp [spectralEfficiencyGCIM_def, spectralEfficiencyCGIM_def, bitsPerBlockCGIM_def]

/-- QCIM coincides with the `G = 2` special case of CGIM. -/
theorem spectralEfficiencyQCIM_eq_cgim_two (L P M : ℕ) :
    spectralEfficiencyQCIM L P M = spectralEfficiencyCGIM 2 L P M := by
  rw [spectralEfficiencyQCIM_def, spectralEfficiencyCGIM_def, bitsPerBlockCGIM_def]
  push_cast; ring

/-- For fixed `(L, P, M)`, CGIM spectral efficiency scales linearly with the group count `G`. -/
theorem spectralEfficiencyCGIM_linear (G L P M : ℕ) :
    spectralEfficiencyCGIM G L P M = (G : ℝ) * spectralEfficiencyGCIM L P M := by
  rw [spectralEfficiencyCGIM_def, bitsPerBlockCGIM_def, spectralEfficiencyGCIM_def]; ring

/-- Dyadic spectral efficiency formula when `L = 2 ^ kL`, `P = 2 ^ kP`, and `M = 4 ^ kQ`. -/
theorem spectralEfficiencyCGIM_pow_two (G kL kP kQ : ℕ) :
    spectralEfficiencyCGIM G (2 ^ kL) (2 ^ kP) (4 ^ kQ) =
      (bitsPerBlockCGIMNat G kP kQ : ℝ) / (2 ^ kL : ℕ) := by
  rw [spectralEfficiencyCGIM_def, bitsPerBlockCGIM_pow_two]

/-- Equal-rate benchmark bit counts: `(G, P, M) ∈ {(1, 8, 1024), (2, 4, 16), (4, 2, 4)}` all
convey `B = 16` bits per block. -/
theorem bitsPerBlockCGIM_benchmarks :
    bitsPerBlockCGIM 1 8 1024 = 16 ∧
      bitsPerBlockCGIM 2 4 16 = 16 ∧
      bitsPerBlockCGIM 4 2 4 = 16 := by
  have h1 : bitsPerBlockCGIM 1 (2 ^ 3) (4 ^ 5) = (bitsPerBlockCGIMNat 1 3 5 : ℝ) :=
    bitsPerBlockCGIM_pow_two 1 3 5
  have h2 : bitsPerBlockCGIM 2 (2 ^ 2) (4 ^ 2) = (bitsPerBlockCGIMNat 2 2 2 : ℝ) :=
    bitsPerBlockCGIM_pow_two 2 2 2
  have h3 : bitsPerBlockCGIM 4 (2 ^ 1) (4 ^ 1) = (bitsPerBlockCGIMNat 4 1 1 : ℝ) :=
    bitsPerBlockCGIM_pow_two 4 1 1
  norm_num [bitsPerBlockCGIMNat_def] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Equal-rate benchmark spectral efficiencies at `L = 8`: GCIM `(1, 8, 1024)`,
QCIM `(2, 4, 16)`, and CGIM `(4, 2, 4)` all achieve `2` bits per chip. -/
theorem spectralEfficiency_benchmarks :
    spectralEfficiencyGCIM 8 8 1024 = 2 ∧
      spectralEfficiencyQCIM 8 4 16 = 2 ∧
      spectralEfficiencyCGIM 4 8 2 4 = 2 := by
  obtain ⟨h1, h2, h3⟩ := bitsPerBlockCGIM_benchmarks
  refine ⟨?_, ?_, ?_⟩
  · rw [spectralEfficiencyGCIM_eq_cgim_one, spectralEfficiencyCGIM_def, h1]; norm_num
  · rw [spectralEfficiencyQCIM_eq_cgim_two, spectralEfficiencyCGIM_def, h2]; norm_num
  · rw [spectralEfficiencyCGIM_def, h3]; norm_num

end Papers.arxiv_2608_24642

attribute [nolint defsWithUnderscore]
  Papers.arxiv_2608_24642.IsOrthonormalCodeBank Papers.arxiv_2608_24642.IsHadamardCodeBank
  Papers.arxiv_2608_24642.sylvesterMatrix Papers.arxiv_2608_24642.hadamardCodeBank
  Papers.arxiv_2608_24642.IsSymmetricZeroFreeAlphabet Papers.arxiv_2608_24642.unitEnergyPamLevels
  Papers.arxiv_2608_24642.unitEnergyPamAlphabet Papers.arxiv_2608_24642.grayCodeBits
  Papers.arxiv_2608_24642.CgimGroupState.pI Papers.arxiv_2608_24642.CgimGroupState.pQ
  Papers.arxiv_2608_24642.CgimGroupState.aI Papers.arxiv_2608_24642.CgimGroupState.aQ
  Papers.arxiv_2608_24642.qamSymbol Papers.arxiv_2608_24642.cgimGroupSignal
  Papers.arxiv_2608_24642.cgimTransmitSignal Papers.arxiv_2608_24642.cgimReceivedBlock
  Papers.arxiv_2608_24642.phaseCompensatedRow Papers.arxiv_2608_24642.bitsPerBlockCGIM
  Papers.arxiv_2608_24642.bitsPerBlockCGIMNat Papers.arxiv_2608_24642.spectralEfficiencyCIM
  Papers.arxiv_2608_24642.spectralEfficiencyGCIM Papers.arxiv_2608_24642.spectralEfficiencyQCIM
  Papers.arxiv_2608_24642.spectralEfficiencyCGIM
