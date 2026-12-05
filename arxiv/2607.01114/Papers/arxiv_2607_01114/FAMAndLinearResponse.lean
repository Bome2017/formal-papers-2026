module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Min Roh, Chao Yang, Jonathan Engel,
   Matthew L. Dai, "Lanczos Method for QRPA Strength Functions in Atomic Nuclei",
   arXiv:2607.01114 (v1), https://arxiv.org/abs/2607.01114v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ParticleHolePencil
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# FAM Equations, QRPA Linear Response, and GMRES Preconditioning

Formalization of the finite-amplitude-method (FAM) formulation of the quasiparticle random-phase
approximation (QRPA) strength function, its equivalence to the `2n × 2n` block particle-hole
linear-response system, the iterative FAM fixed-point scheme, and the diagonally preconditioned
GMRES matrix-vector product from `arXiv:2607.01114v1`.

## Main declarations

* `Papers.arxiv_2607_01114.QuasiparticlePair`: canonical ordered two-quasiparticle index type
  `{ p : ι × ι // p.1 < p.2 }` (`μ < ν`) of cardinality `Nat.choose (Fintype.card ι) 2`.
* `Papers.arxiv_2607_01114.complexFreq`: complex smeared frequency `ω_γ = ω + i γ`.
* `Papers.arxiv_2607_01114.responseFunction` and
  `Papers.arxiv_2607_01114.strengthFunction`: QRPA response function `S(ω; F)` and strength
  function `-(1 / π) * Im (S(ω; F))`, with block inner-product identities
  `responseFunction_eq_star_dotProduct` and `responseFunction_eq_conjTranspose_mul_replicateCol`,
  Lorentzian imaginary-part identities `neg_div_pi_im_inv_sub_complexFreq`,
  `neg_div_pi_im_inv_add_complexFreq`, `neg_div_pi_im_neg_inv_sub_complexFreq`, and
  `neg_div_pi_im_neg_inv_add_complexFreq`, and spectral Lorentzian expansion
  `strengthFunction_eq_lorentzian_sum`.
* `Papers.arxiv_2607_01114.inducedH20` and `Papers.arxiv_2607_01114.inducedH02`: induced
  Hamiltonian expansions `δH^{20}_{μν}` and `δH^{02}_{μν}` in terms of quasiparticle energies
  `E` and QRPA matrices `A, B`.
* `Papers.arxiv_2607_01114.famEquations_iff_linearResponseEq`: equivalence between the
  componentwise FAM equations for all `μ < ν` and the `2n × 2n` block linear-response system
  `(Matrix.particleHoleMatrix A B - ω • Matrix.signatureMatrix (QuasiparticlePair ι) ℂ) *ᵥ
  Sum.elim X Y = -(Sum.elim F20 F02)`.
* `Papers.arxiv_2607_01114.famUpdateX`, `Papers.arxiv_2607_01114.famUpdateY`, and
  `Papers.arxiv_2607_01114.famUpdate_fixedPoint_iff`: iterative FAM fixed-point step and its
  equivalence with the FAM / linear-response equations off the bare poles `E_μ + E_ν ≠ ±ω`
  (and in particular for `ω_γ = ω + i γ` with `γ ≠ 0`).
* `Papers.arxiv_2607_01114.linearResponseMatvec`,
  `Papers.arxiv_2607_01114.gmresPreconditioner`,
  `Papers.arxiv_2607_01114.gmresPreconditionedMatvec`,
  `Papers.arxiv_2607_01114.gmresPreconditioner_mul_linearResponse_eq`, and
  `Papers.arxiv_2607_01114.isUnit_gmresPreconditioner_of_im_ne_zero`: matrix-free evaluation and
  invertibility of the diagonally preconditioned GMRES linear-response operator.
* `Papers.arxiv_2607_01114.nonvacuous_fam_linearResponse_fin_three`: non-vacuity witness on a
  three-quasiparticle basis (`n = 3` ordered pairs).

## Source correspondence

* `main.tex` (`arXiv:2607.01114v1`):
  - Section 2.1, Eqs. `\eqref{eq:lrp1}`--`\eqref{eq:response_amplitude}`:
    `QuasiparticlePair`, `responseFunction`, `strengthFunction`.
  - Section 2.2--2.3, Eqs. `\eqref{eq:dHw_expan1}`--`\eqref{eq:strength2}`,
    `\eqref{eq:strength3}`--`\eqref{eq:Im_strength}`:
    `complexFreq`, `inducedH20`, `inducedH02`, `famEquations_iff_linearResponseEq`,
    `responseFunction_eq_star_dotProduct`, `neg_div_pi_im_inv_sub_complexFreq`,
    `neg_div_pi_im_neg_inv_sub_complexFreq`, `strengthFunction_eq_lorentzian_sum`.
  - Section 3.1.1, Eq. `\eqref{eq:FAM_updates}`:
    `famUpdateX`, `famUpdateY`, `famUpdate_fixedPoint_iff`, `famUpdate_fixedPoint_complexFreq_iff`.
  - Section 3.1.2 & Section 4.1.2, Eqs. `\eqref{eq:lre_matvec}`, `\eqref{eq:matvec}`,
    `\eqref{eq:precond}`, `\eqref{eq:gmres_matvec}`:
    `linearResponseMatvec`, `gmresPreconditioner`, `gmresPreconditionedMatvec`,
    `gmresPreconditioner_mul_linearResponse_eq`, `isUnit_gmresPreconditioner_of_im_ne_zero`.

## Formalization Notes

None. (Notation note: in Eqs. `\eqref{eq:lre_matvec}`, `\eqref{eq:matvec}`, and
`\eqref{eq:gmres_matvec}` of Sections 3.1.2 and 4.1.2, the displayed `2 × 2` block matrix omits
the entrywise complex-conjugation asterisks on `B^*` and `A^*` from Eq. `\eqref{eq:lre}`; the
accompanying two-step matvec specification uses Eqs.
`\eqref{eq:dHw_expan1}`--`\eqref{eq:dHw_expan2}` and therefore agrees with the conjugated block
operator `Matrix.particleHoleMatrix A B` for general complex `A, B` and with
`Matrix.fromBlocks A B B A` when `A` and `B` are entrywise real.)
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2607_01114

/-! ### 1. Ordered Two-Quasiparticle Index Space and Complex Smeared Frequency -/

section IndexAndFrequency

/-- Canonical index type `{ p : ι × ι // p.1 < p.2 }` for ordered two-quasiparticle
indices `μ < ν`. -/
abbrev QuasiparticlePair (ι : Type*) [LT ι] : Type _ :=
  { p : ι × ι // p.1 < p.2 }

namespace QuasiparticlePair

/-- Construct an ordered two-quasiparticle pair `⟨(μ, ν), h⟩` from `h : μ < ν`. -/
def mk {ι : Type*} [LT ι] {μ ν : ι} (h : μ < ν) : QuasiparticlePair ι :=
  ⟨(μ, ν), h⟩

@[simp, grind =]
theorem fst_mk {ι : Type*} [LT ι] {μ ν : ι} (h : μ < ν) :
    (mk h).1.1 = μ :=
  rfl

@[simp, grind =]
theorem snd_mk {ι : Type*} [LT ι] {μ ν : ι} (h : μ < ν) :
    (mk h).1.2 = ν :=
  rfl

/-- Extensionality for ordered two-quasiparticle pairs. -/
@[ext]
theorem ext {ι : Type*} [LT ι] {p q : QuasiparticlePair ι}
    (h₁ : p.1.1 = q.1.1) (h₂ : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

end QuasiparticlePair

/-- The number of ordered two-quasiparticle pairs `μ < ν` in a finite linearly ordered
single-quasiparticle basis `ι` equals `Nat.choose (Fintype.card ι) 2`. -/
theorem card_quasiparticlePair (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Fintype.card (QuasiparticlePair ι) = Nat.choose (Fintype.card ι) 2 := by
  let f : QuasiparticlePair ι →
      {s : Finset ι // s ∈ Finset.powersetCard 2 (Finset.univ : Finset ι)} :=
    fun p => ⟨{p.1.1, p.1.2},
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair p.2.ne⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      have hset : ({p.1.1, p.1.2} : Finset ι) = {q.1.1, q.1.2} :=
        congrArg Subtype.val hpq
      have hp1_mem : p.1.1 ∈ ({q.1.1, q.1.2} : Finset ι) := by
        rw [← hset]
        exact Finset.mem_insert_self _ _
      have hq1_mem : q.1.1 ∈ ({p.1.1, p.1.2} : Finset ι) := by
        rw [hset]
        exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_mem hq1_mem
      have h1 : p.1.1 = q.1.1 := by
        rcases hp1_mem with h11 | h12
        · exact h11
        · rcases hq1_mem with h21 | h22
          · exact h21.symm
          · exact False.elim (lt_asymm p.2 (h12 ▸ h22 ▸ q.2))
      have hp2_mem : p.1.2 ∈ ({q.1.1, q.1.2} : Finset ι) := by
        rw [← hset]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_mem
      have h2 : p.1.2 = q.1.2 := by
        rcases hp2_mem with h21 | h22
        · exact False.elim (p.2.ne (h1.trans h21.symm))
        · exact h22
      exact QuasiparticlePair.ext h1 h2
    · rintro ⟨s, hs⟩
      rw [Finset.mem_powersetCard] at hs
      have hs_pos : s.Nonempty := Finset.card_pos.mp (by omega)
      let a := s.min' hs_pos
      let b := s.max' hs_pos
      have ha_mem : a ∈ s := Finset.min'_mem s hs_pos
      have hb_mem : b ∈ s := Finset.max'_mem s hs_pos
      have hab : a < b := by
        refine lt_of_le_of_ne (s.min'_le b hb_mem) ?_
        intro hab_eq
        have hsub : s ⊆ {a} := by
          intro x hx
          rw [Finset.mem_singleton]
          exact le_antisymm ((s.le_max' x hx).trans hab_eq.symm.le) (s.min'_le x hx)
        have hcard := Finset.card_le_card hsub
        rw [hs.2, Finset.card_singleton] at hcard
        omega
      have hpair_eq : ({a, b} : Finset ι) = s := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hab.ne, hs.2]
      refine ⟨QuasiparticlePair.mk hab, Subtype.ext ?_⟩
      simpa [f] using hpair_eq
  rw [Fintype.card_of_bijective hf_bij, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ]

/-- Complex smeared frequency `ω_γ = ω + i γ` with real excitation energy `ω` and
Lorentzian smearing width `γ`. -/
def complexFreq (ω γ : ℝ) : ℂ :=
  (ω : ℂ) + Complex.I * (γ : ℂ)

/-- Definitional expansion of `complexFreq`. -/
theorem complexFreq_def (ω γ : ℝ) :
    complexFreq ω γ = (ω : ℂ) + Complex.I * (γ : ℂ) :=
  rfl

@[simp, grind =]
theorem complexFreq_re (ω γ : ℝ) :
    (complexFreq ω γ).re = ω := by
  simp [complexFreq]

@[simp, grind =]
theorem complexFreq_im (ω γ : ℝ) :
    (complexFreq ω γ).im = γ := by
  simp [complexFreq]

@[simp]
theorem complexFreq_zero (ω : ℝ) :
    complexFreq ω 0 = (ω : ℂ) := by
  simp [complexFreq]

/-- A real energy `r` cannot equal a complex frequency `ω` with `ω.im ≠ 0`. -/
theorem ofReal_ne_of_im_ne_zero (r : ℝ) {ω : ℂ} (hω : ω.im ≠ 0) :
    (r : ℂ) ≠ ω := by
  intro h
  have him := congrArg Complex.im h
  rw [Complex.ofReal_im] at him
  exact hω him.symm

/-- A real energy `r` cannot equal `-ω` when `ω.im ≠ 0`. -/
theorem ofReal_ne_neg_of_im_ne_zero (r : ℝ) {ω : ℂ} (hω : ω.im ≠ 0) :
    (r : ℂ) ≠ -ω := by
  intro h
  have him := congrArg Complex.im h
  rw [Complex.ofReal_im, Complex.neg_im] at him
  exact hω (by linarith)

/-- Off-real complex frequencies `ω_γ = ω + i γ` (`γ ≠ 0`) avoid every real pole `r`. -/
theorem ofReal_ne_complexFreq (r ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    (r : ℂ) ≠ complexFreq ω γ :=
  ofReal_ne_of_im_ne_zero r (by simpa using hγ)

/-- Off-real complex frequencies `ω_γ = ω + i γ` (`γ ≠ 0`) avoid every negated real pole `-r`. -/
theorem ofReal_ne_neg_complexFreq (r ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    (r : ℂ) ≠ -complexFreq ω γ :=
  ofReal_ne_neg_of_im_ne_zero r (by simpa using hγ)

private lemma nonPole_complexFreq {ι : Type*} [LT ι]
    (E : ι → ℝ) (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (p : QuasiparticlePair ι) :
    (E p.1.1 : ℂ) + (E p.1.2 : ℂ) ≠ complexFreq ω γ ∧
      (E p.1.1 : ℂ) + (E p.1.2 : ℂ) ≠ -complexFreq ω γ :=
  ⟨by simpa only [Complex.ofReal_add] using ofReal_ne_complexFreq (E p.1.1 + E p.1.2) ω hγ,
   by simpa only [Complex.ofReal_add] using ofReal_ne_neg_complexFreq (E p.1.1 + E p.1.2) ω hγ⟩

end IndexAndFrequency

/-! ### 2. QRPA Response Function, Strength Function, and Lorentzian Kernels -/

section ResponseAndStrength

/-- QRPA response function
`S(ω; F) = ∑_{μ < ν} (star (F20_{μν}) * X_{μν} + star (F02_{μν}) * Y_{μν})`. -/
def responseFunction {ι : Type*} [Fintype ι] [LinearOrder ι]
    (F20 F02 X Y : QuasiparticlePair ι → ℂ) : ℂ :=
  ∑ p : QuasiparticlePair ι, (star (F20 p) * X p + star (F02 p) * Y p)

/-- Definitional expansion of `responseFunction`. -/
theorem responseFunction_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (F20 F02 X Y : QuasiparticlePair ι → ℂ) :
    responseFunction F20 F02 X Y =
      ∑ p : QuasiparticlePair ι, (star (F20 p) * X p + star (F02 p) * Y p) :=
  rfl

/-- Hermitian block inner-product representation of the QRPA response function:
`responseFunction F20 F02 X Y = star (Sum.elim F20 F02) ⬝ᵥ Sum.elim X Y`. -/
theorem responseFunction_eq_star_dotProduct {ι : Type*} [Fintype ι] [LinearOrder ι]
    (F20 F02 X Y : QuasiparticlePair ι → ℂ) :
    responseFunction F20 F02 X Y = star (Sum.elim F20 F02) ⬝ᵥ Sum.elim X Y := by
  rw [responseFunction_def, dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp

/-- Block column-vector conjugate-transpose product representation of the QRPA response
function in terms of `Matrix.replicateCol Unit`. -/
theorem responseFunction_eq_conjTranspose_mul_replicateCol
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (F20 F02 X Y : QuasiparticlePair ι → ℂ) :
    ((Matrix.replicateCol Unit (Sum.elim F20 F02))ᴴ *
      Matrix.replicateCol Unit (Sum.elim X Y)) () () =
      responseFunction F20 F02 X Y := by
  rw [responseFunction_eq_star_dotProduct, Matrix.mul_apply]
  simp [dotProduct]

/-- QRPA strength function
`dB(ω; F) / dω = -(1 / π) * Im (responseFunction F20 F02 X Y)`. -/
def strengthFunction {ι : Type*} [Fintype ι] [LinearOrder ι]
    (F20 F02 X Y : QuasiparticlePair ι → ℂ) : ℝ :=
  -(1 / Real.pi) * (responseFunction F20 F02 X Y).im

/-- Definitional expansion of `strengthFunction`. -/
theorem strengthFunction_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (F20 F02 X Y : QuasiparticlePair ι → ℂ) :
    strengthFunction F20 F02 X Y = -(1 / Real.pi) * (responseFunction F20 F02 X Y).im :=
  rfl

/-- Block inner-product formula for the QRPA strength function. -/
theorem strengthFunction_eq_neg_div_pi_im_star_dotProduct
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (F20 F02 X Y : QuasiparticlePair ι → ℂ) :
    strengthFunction F20 F02 X Y =
      -(1 / Real.pi) * (star (Sum.elim F20 F02) ⬝ᵥ Sum.elim X Y).im := by
  rw [strengthFunction_def, responseFunction_eq_star_dotProduct]

/-- Scaled imaginary part `-(1 / π) * Im ((Ω - ω_γ)⁻¹)` at smeared complex frequency
`ω_γ = ω + i γ`. -/
theorem neg_div_pi_im_inv_sub_complexFreq (Ω ω γ : ℝ) :
    -(1 / Real.pi) * ((Ω : ℂ) - complexFreq ω γ)⁻¹.im =
      -(γ / Real.pi) / ((ω - Ω) ^ 2 + γ ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  have hre : ((Ω : ℂ) - complexFreq ω γ).re = Ω - ω := by simp
  have him : ((Ω : ℂ) - complexFreq ω γ).im = -γ := by simp
  rw [hre, him]
  ring

/-- Scaled imaginary part `-(1 / π) * Im ((Ω + ω_γ)⁻¹)` at smeared complex frequency
`ω_γ = ω + i γ`. -/
theorem neg_div_pi_im_inv_add_complexFreq (Ω ω γ : ℝ) :
    -(1 / Real.pi) * ((Ω : ℂ) + complexFreq ω γ)⁻¹.im =
      (γ / Real.pi) / ((ω + Ω) ^ 2 + γ ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  have hre : ((Ω : ℂ) + complexFreq ω γ).re = Ω + ω := by simp
  have him : ((Ω : ℂ) + complexFreq ω γ).im = γ := by simp
  rw [hre, him]
  ring

/-- Positive-frequency Cauchy/Lorentzian kernel identity
`-(1 / π) * Im (-((Ω - ω_γ)⁻¹)) = (γ / π) / ((ω - Ω)^2 + γ^2)` entering the QRPA response
function. -/
theorem neg_div_pi_im_neg_inv_sub_complexFreq (Ω ω γ : ℝ) :
    -(1 / Real.pi) * (-((Ω : ℂ) - complexFreq ω γ)⁻¹).im =
      (γ / Real.pi) / ((ω - Ω) ^ 2 + γ ^ 2) := by
  rw [Complex.neg_im, mul_neg, neg_div_pi_im_inv_sub_complexFreq]
  ring

/-- Negative-frequency Cauchy/Lorentzian kernel identity
`-(1 / π) * Im (-((Ω + ω_γ)⁻¹)) = -(γ / π) / ((ω + Ω)^2 + γ^2)` entering the QRPA response
function. -/
theorem neg_div_pi_im_neg_inv_add_complexFreq (Ω ω γ : ℝ) :
    -(1 / Real.pi) * (-((Ω : ℂ) + complexFreq ω γ)⁻¹).im =
      -(γ / Real.pi) / ((ω + Ω) ^ 2 + γ ^ 2) := by
  rw [Complex.neg_im, mul_neg, neg_div_pi_im_inv_add_complexFreq]
  ring

end ResponseAndStrength

/-! ### 3. Induced Hamiltonian Expansions and Equivalence to the Linear Response System -/

section InducedHamiltonianAndLRE

/-- Induced Hamiltonian `20`-component `δH^{20}_{μν}` expanded in terms of quasiparticle
energies `E` and QRPA matrices `A, B`. -/
def inducedH20 {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (X Y : QuasiparticlePair ι → ℂ) (p : QuasiparticlePair ι) : ℂ :=
  -((E p.1.1 : ℂ) + (E p.1.2 : ℂ)) * X p +
    ∑ q : QuasiparticlePair ι, (A p q * X q + B p q * Y q)

/-- Definitional expansion of `inducedH20`. -/
theorem inducedH20_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (X Y : QuasiparticlePair ι → ℂ) (p : QuasiparticlePair ι) :
    inducedH20 E A B X Y p =
      -((E p.1.1 : ℂ) + (E p.1.2 : ℂ)) * X p +
        ∑ q : QuasiparticlePair ι, (A p q * X q + B p q * Y q) :=
  rfl

/-- Matrix-vector form of `inducedH20`. -/
theorem inducedH20_eq_add_mulVec {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (X Y : QuasiparticlePair ι → ℂ) (p : QuasiparticlePair ι) :
    inducedH20 E A B X Y p =
      -((E p.1.1 : ℂ) + (E p.1.2 : ℂ)) * X p + (A *ᵥ X + B *ᵥ Y) p := by
  rw [inducedH20_def, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    Finset.sum_add_distrib]

/-- Induced Hamiltonian `02`-component `δH^{02}_{μν}` expanded in terms of quasiparticle
energies `E` and QRPA matrices `A, B`. -/
def inducedH02 {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (X Y : QuasiparticlePair ι → ℂ) (p : QuasiparticlePair ι) : ℂ :=
  -((E p.1.1 : ℂ) + (E p.1.2 : ℂ)) * Y p +
    ∑ q : QuasiparticlePair ι, (star (B p q) * X q + star (A p q) * Y q)

/-- Definitional expansion of `inducedH02`. -/
theorem inducedH02_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (X Y : QuasiparticlePair ι → ℂ) (p : QuasiparticlePair ι) :
    inducedH02 E A B X Y p =
      -((E p.1.1 : ℂ) + (E p.1.2 : ℂ)) * Y p +
        ∑ q : QuasiparticlePair ι, (star (B p q) * X q + star (A p q) * Y q) :=
  rfl

/-- Matrix-vector form of `inducedH02`. -/
theorem inducedH02_eq_add_mulVec {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (X Y : QuasiparticlePair ι → ℂ) (p : QuasiparticlePair ι) :
    inducedH02 E A B X Y p =
      -((E p.1.1 : ℂ) + (E p.1.2 : ℂ)) * Y p +
        (B.map star *ᵥ X + A.map star *ᵥ Y) p := by
  rw [inducedH02_def, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    Finset.sum_add_distrib]
  simp

private lemma particleHole_sub_smul_signature_mulVec_inl {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (ω : ℂ) (X Y : n → ℂ) (p : n) :
    ((Matrix.particleHoleMatrix A B - ω • Matrix.signatureMatrix n ℂ) *ᵥ Sum.elim X Y)
        (Sum.inl p) =
      ∑ q : n, (A p q * X q + B p q * Y q) - ω * X p := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.particleHoleMatrix_apply_inl_inl, Matrix.particleHoleMatrix_apply_inl_inr,
    Matrix.signatureMatrix_apply_inl_inl, Matrix.signatureMatrix_apply_inl_inr,
    mul_zero, sub_zero, Sum.elim_inl, Sum.elim_inr, sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hdiag : ∑ q : n, ω * (1 : Matrix n n ℂ) p q * X q = ω * X p := by
    simp [Matrix.one_apply]
  rw [hdiag]
  ring

private lemma particleHole_sub_smul_signature_mulVec_inr {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (ω : ℂ) (X Y : n → ℂ) (p : n) :
    ((Matrix.particleHoleMatrix A B - ω • Matrix.signatureMatrix n ℂ) *ᵥ Sum.elim X Y)
        (Sum.inr p) =
      ∑ q : n, (star (B p q) * X q + star (A p q) * Y q) + ω * Y p := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.particleHoleMatrix_apply_inr_inl, Matrix.particleHoleMatrix_apply_inr_inr,
    Matrix.signatureMatrix_apply_inr_inl, Matrix.signatureMatrix_apply_inr_inr,
    mul_zero, sub_zero, mul_neg, sub_neg_eq_add, Sum.elim_inl, Sum.elim_inr, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hdiag : ∑ q : n, ω * (1 : Matrix n n ℂ) p q * Y q = ω * Y p := by
    simp [Matrix.one_apply]
  rw [hdiag]
  ring

private lemma fam_lhs_inl_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℂ) (X Y : QuasiparticlePair ι → ℂ) (p : QuasiparticlePair ι) :
    ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - ω) * X p + inducedH20 E A B X Y p =
      ((Matrix.particleHoleMatrix A B - ω • Matrix.signatureMatrix (QuasiparticlePair ι) ℂ) *ᵥ
        Sum.elim X Y) (Sum.inl p) := by
  rw [particleHole_sub_smul_signature_mulVec_inl, inducedH20_def]
  ring

private lemma fam_lhs_inr_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℂ) (X Y : QuasiparticlePair ι → ℂ) (p : QuasiparticlePair ι) :
    ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + ω) * Y p + inducedH02 E A B X Y p =
      ((Matrix.particleHoleMatrix A B - ω • Matrix.signatureMatrix (QuasiparticlePair ι) ℂ) *ᵥ
        Sum.elim X Y) (Sum.inr p) := by
  rw [particleHole_sub_smul_signature_mulVec_inr, inducedH02_def]
  ring

/-- Equivalence between the componentwise finite-amplitude-method (FAM) equations for all
ordered quasiparticle pairs `μ < ν` and the `2n × 2n` block QRPA linear-response equation. -/
theorem famEquations_iff_linearResponseEq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℂ) (F20 F02 X Y : QuasiparticlePair ι → ℂ) :
    (∀ p : QuasiparticlePair ι,
      (((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - ω) * X p + inducedH20 E A B X Y p = -F20 p) ∧
      (((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + ω) * Y p + inducedH02 E A B X Y p = -F02 p)) ↔
    (Matrix.particleHoleMatrix A B - ω • Matrix.signatureMatrix (QuasiparticlePair ι) ℂ) *ᵥ
      Sum.elim X Y = -(Sum.elim F20 F02) := by
  rw [funext_iff, Sum.forall, ← forall_and]
  refine forall_congr' fun p => ?_
  simp only [Pi.neg_apply, Sum.elim_inl, Sum.elim_inr, fam_lhs_inl_eq E, fam_lhs_inr_eq E]

end InducedHamiltonianAndLRE

/-! ### 4. Iterative FAM Fixed-Point Update -/

section IterativeFAM

/-- One fixed-point update step for the forward QRPA amplitude `X` in the iterative
finite-amplitude method. -/
def famUpdateX {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℂ) (F20 X Y : QuasiparticlePair ι → ℂ) (p : QuasiparticlePair ι) : ℂ :=
  -((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - ω)⁻¹ * (inducedH20 E A B X Y p + F20 p)

/-- Definitional expansion of `famUpdateX`. -/
theorem famUpdateX_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℂ) (F20 X Y : QuasiparticlePair ι → ℂ) (p : QuasiparticlePair ι) :
    famUpdateX E A B ω F20 X Y p =
      -((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - ω)⁻¹ * (inducedH20 E A B X Y p + F20 p) :=
  rfl

/-- One fixed-point update step for the backward QRPA amplitude `Y` in the iterative
finite-amplitude method. -/
def famUpdateY {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℂ) (F02 X Y : QuasiparticlePair ι → ℂ) (p : QuasiparticlePair ι) : ℂ :=
  -((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + ω)⁻¹ * (inducedH02 E A B X Y p + F02 p)

/-- Definitional expansion of `famUpdateY`. -/
theorem famUpdateY_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℂ) (F02 X Y : QuasiparticlePair ι → ℂ) (p : QuasiparticlePair ι) :
    famUpdateY E A B ω F02 X Y p =
      -((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + ω)⁻¹ * (inducedH02 E A B X Y p + F02 p) :=
  rfl

private lemma add_ne_zero_of_ne_neg {a b : ℂ} (h : a ≠ -b) : a + b ≠ 0 :=
  fun hab => h (eq_neg_of_add_eq_zero_left hab)

private lemma neg_inv_mul_add_eq_iff {d h f x : ℂ} (hd : d ≠ 0) :
    -d⁻¹ * (h + f) = x ↔ d * x + h = -f := by
  constructor
  · intro hx
    calc d * x + h
        = d * (-d⁻¹ * (h + f)) + h := by rw [hx]
      _ = -(d * d⁻¹) * (h + f) + h := by ring
      _ = -1 * (h + f) + h := by rw [mul_inv_cancel₀ hd]
      _ = -f := by ring
  · intro hx
    have hhf : h + f = -(d * x) := by linear_combination hx
    calc -d⁻¹ * (h + f)
        = -d⁻¹ * -(d * x) := by rw [hhf]
      _ = (d⁻¹ * d) * x := by ring
      _ = 1 * x := by rw [inv_mul_cancel₀ hd]
      _ = x := one_mul x

/-- Off the bare two-quasiparticle poles `E_μ + E_ν ≠ ±ω`, fixed points of the iterative FAM
update coincide with solutions of the componentwise FAM equations. -/
theorem famUpdate_fixedPoint_iff_famEquations {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    {ω : ℂ}
    (hNonPole : ∀ p : QuasiparticlePair ι,
      (E p.1.1 : ℂ) + (E p.1.2 : ℂ) ≠ ω ∧ (E p.1.1 : ℂ) + (E p.1.2 : ℂ) ≠ -ω)
    (F20 F02 X Y : QuasiparticlePair ι → ℂ) :
    (famUpdateX E A B ω F20 X Y = X ∧ famUpdateY E A B ω F02 X Y = Y) ↔
    (∀ p : QuasiparticlePair ι,
      (((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - ω) * X p + inducedH20 E A B X Y p = -F20 p) ∧
      (((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + ω) * Y p + inducedH02 E A B X Y p = -F02 p)) := by
  rw [funext_iff, funext_iff, ← forall_and]
  refine forall_congr' fun p => ?_
  have hd1 : (E p.1.1 : ℂ) + (E p.1.2 : ℂ) - ω ≠ 0 := sub_ne_zero.mpr (hNonPole p).1
  have hd2 : (E p.1.1 : ℂ) + (E p.1.2 : ℂ) + ω ≠ 0 := add_ne_zero_of_ne_neg (hNonPole p).2
  rw [famUpdateX_def, famUpdateY_def, neg_inv_mul_add_eq_iff hd1, neg_inv_mul_add_eq_iff hd2]

/-- Off the bare two-quasiparticle poles `E_μ + E_ν ≠ ±ω`, fixed points of the iterative FAM
update coincide with solutions of the `2n × 2n` block QRPA linear-response equation. -/
theorem famUpdate_fixedPoint_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    {ω : ℂ}
    (hNonPole : ∀ p : QuasiparticlePair ι,
      (E p.1.1 : ℂ) + (E p.1.2 : ℂ) ≠ ω ∧ (E p.1.1 : ℂ) + (E p.1.2 : ℂ) ≠ -ω)
    (F20 F02 X Y : QuasiparticlePair ι → ℂ) :
    (famUpdateX E A B ω F20 X Y = X ∧ famUpdateY E A B ω F02 X Y = Y) ↔
    (Matrix.particleHoleMatrix A B - ω • Matrix.signatureMatrix (QuasiparticlePair ι) ℂ) *ᵥ
      Sum.elim X Y = -(Sum.elim F20 F02) :=
  (famUpdate_fixedPoint_iff_famEquations E A B hNonPole F20 F02 X Y).trans
    (famEquations_iff_linearResponseEq E A B ω F20 F02 X Y)

/-- At any smeared complex frequency `ω_γ = ω + i γ` with `γ ≠ 0`, fixed points of the
iterative FAM update coincide with solutions of the QRPA linear-response equation. -/
theorem famUpdate_fixedPoint_complexFreq_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (F20 F02 X Y : QuasiparticlePair ι → ℂ) :
    (famUpdateX E A B (complexFreq ω γ) F20 X Y = X ∧
      famUpdateY E A B (complexFreq ω γ) F02 X Y = Y) ↔
    (Matrix.particleHoleMatrix A B -
      complexFreq ω γ • Matrix.signatureMatrix (QuasiparticlePair ι) ℂ) *ᵥ
      Sum.elim X Y = -(Sum.elim F20 F02) :=
  famUpdate_fixedPoint_iff E A B (nonPole_complexFreq E ω hγ) F20 F02 X Y

end IterativeFAM

/-! ### 5. Linear Response Matvec and GMRES Diagonal Preconditioning -/

section GMRESPreconditioning

/-- Matrix-vector product for the QRPA linear-response operator:
`(particleHoleMatrix A B - ω • signatureMatrix (QuasiparticlePair ι) ℂ) *ᵥ v`. -/
def linearResponseMatvec {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℂ) (v : QuasiparticlePair ι ⊕ QuasiparticlePair ι → ℂ) :
    QuasiparticlePair ι ⊕ QuasiparticlePair ι → ℂ :=
  (Matrix.particleHoleMatrix A B - ω • Matrix.signatureMatrix (QuasiparticlePair ι) ℂ) *ᵥ v

/-- Definitional expansion of `linearResponseMatvec`. -/
theorem linearResponseMatvec_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℂ) (v : QuasiparticlePair ι ⊕ QuasiparticlePair ι → ℂ) :
    linearResponseMatvec A B ω v =
      (Matrix.particleHoleMatrix A B - ω • Matrix.signatureMatrix (QuasiparticlePair ι) ℂ) *ᵥ
        v :=
  rfl

/-- Matrix-free evaluation of `linearResponseMatvec` on a block vector `Sum.elim X Y` via
the induced Hamiltonian components `inducedH20` and `inducedH02`. -/
theorem linearResponseMatvec_sum_elim {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℂ) (X Y : QuasiparticlePair ι → ℂ) :
    linearResponseMatvec A B ω (Sum.elim X Y) =
      Sum.elim
        (fun p => ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - ω) * X p + inducedH20 E A B X Y p)
        (fun p => ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + ω) * Y p + inducedH02 E A B X Y p) := by
  ext (p | p)
  · simp [linearResponseMatvec_def, fam_lhs_inl_eq E]
  · simp [linearResponseMatvec_def, fam_lhs_inr_eq E]

/-- When `A` and `B` are entrywise real (`A.map star = A` and `B.map star = B`),
`linearResponseMatvec` reduces to the real-block operator `Matrix.fromBlocks A B B A`. -/
theorem linearResponseMatvec_of_map_star {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ}
    (hA : A.map star = A) (hB : B.map star = B)
    (ω : ℂ) (v : QuasiparticlePair ι ⊕ QuasiparticlePair ι → ℂ) :
    linearResponseMatvec A B ω v =
      (Matrix.fromBlocks A B B A - ω • Matrix.signatureMatrix (QuasiparticlePair ι) ℂ) *ᵥ v := by
  rw [linearResponseMatvec_def, Matrix.particleHoleMatrix_def, hA, hB]

/-- Diagonal GMRES preconditioner `diag((E_μ + E_ν - ω)⁻¹, (E_μ + E_ν + ω)⁻¹)` for the
QRPA linear-response system. -/
def gmresPreconditioner {ι : Type*} [LinearOrder ι]
    (E : ι → ℝ) (ω : ℂ) :
    Matrix (QuasiparticlePair ι ⊕ QuasiparticlePair ι)
      (QuasiparticlePair ι ⊕ QuasiparticlePair ι) ℂ :=
  Matrix.diagonal (Sum.elim
    (fun p : QuasiparticlePair ι => ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - ω)⁻¹)
    (fun p : QuasiparticlePair ι => ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + ω)⁻¹))

/-- Definitional expansion of `gmresPreconditioner`. -/
theorem gmresPreconditioner_def {ι : Type*} [LinearOrder ι]
    (E : ι → ℝ) (ω : ℂ) :
    gmresPreconditioner E ω =
      Matrix.diagonal (Sum.elim
        (fun p : QuasiparticlePair ι => ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - ω)⁻¹)
        (fun p : QuasiparticlePair ι => ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + ω)⁻¹)) :=
  rfl

/-- Block-diagonal representation of `gmresPreconditioner`. -/
theorem gmresPreconditioner_eq_fromBlocks {ι : Type*} [LinearOrder ι]
    (E : ι → ℝ) (ω : ℂ) :
    gmresPreconditioner E ω =
      Matrix.fromBlocks
        (Matrix.diagonal fun p : QuasiparticlePair ι =>
          ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - ω)⁻¹)
        0 0
        (Matrix.diagonal fun p : QuasiparticlePair ι =>
          ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + ω)⁻¹) := by
  rw [gmresPreconditioner_def, Matrix.fromBlocks_diagonal]

@[simp, grind =]
theorem gmresPreconditioner_apply_inl_inl {ι : Type*} [LinearOrder ι]
    (E : ι → ℝ) (ω : ℂ) (p q : QuasiparticlePair ι) :
    gmresPreconditioner E ω (Sum.inl p) (Sum.inl q) =
      if p = q then ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - ω)⁻¹ else 0 := by
  simp [gmresPreconditioner_def, Matrix.diagonal_apply]

@[simp, grind =]
theorem gmresPreconditioner_apply_inl_inr {ι : Type*} [LinearOrder ι]
    (E : ι → ℝ) (ω : ℂ) (p q : QuasiparticlePair ι) :
    gmresPreconditioner E ω (Sum.inl p) (Sum.inr q) = 0 := by
  simp [gmresPreconditioner_def]

@[simp, grind =]
theorem gmresPreconditioner_apply_inr_inl {ι : Type*} [LinearOrder ι]
    (E : ι → ℝ) (ω : ℂ) (p q : QuasiparticlePair ι) :
    gmresPreconditioner E ω (Sum.inr p) (Sum.inl q) = 0 := by
  simp [gmresPreconditioner_def]

@[simp, grind =]
theorem gmresPreconditioner_apply_inr_inr {ι : Type*} [LinearOrder ι]
    (E : ι → ℝ) (ω : ℂ) (p q : QuasiparticlePair ι) :
    gmresPreconditioner E ω (Sum.inr p) (Sum.inr q) =
      if p = q then ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + ω)⁻¹ else 0 := by
  simp [gmresPreconditioner_def, Matrix.diagonal_apply]

/-- Preconditioned GMRES matrix-vector product
`gmresPreconditioner E ω *ᵥ linearResponseMatvec A B ω v`. -/
def gmresPreconditionedMatvec {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℂ) (v : QuasiparticlePair ι ⊕ QuasiparticlePair ι → ℂ) :
    QuasiparticlePair ι ⊕ QuasiparticlePair ι → ℂ :=
  gmresPreconditioner E ω *ᵥ linearResponseMatvec A B ω v

/-- Definitional expansion of `gmresPreconditionedMatvec`. -/
theorem gmresPreconditionedMatvec_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℂ) (v : QuasiparticlePair ι ⊕ QuasiparticlePair ι → ℂ) :
    gmresPreconditionedMatvec E A B ω v =
      gmresPreconditioner E ω *ᵥ linearResponseMatvec A B ω v :=
  rfl

private lemma inv_mul_add_eq {d x h : ℂ} (hd : d ≠ 0) :
    d⁻¹ * (d * x + h) = x + d⁻¹ * h := by
  calc d⁻¹ * (d * x + h)
      = (d⁻¹ * d) * x + d⁻¹ * h := by ring
    _ = 1 * x + d⁻¹ * h := by rw [inv_mul_cancel₀ hd]
    _ = x + d⁻¹ * h := by rw [one_mul]

/-- Verification of the two-step matrix-free evaluation of the preconditioned GMRES
matrix-vector product off the bare two-quasiparticle poles `E_μ + E_ν ≠ ±ω`:
computing `δH^{20}, δH^{02}` and adding `(E_μ + E_ν ∓ ω)⁻¹ * δH^{20/02}` to `X, Y`
equals `gmresPreconditioner E ω *ᵥ linearResponseMatvec A B ω (Sum.elim X Y)`. -/
theorem gmresPreconditioner_mul_linearResponse_eq
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    {ω : ℂ}
    (hNonPole : ∀ p : QuasiparticlePair ι,
      (E p.1.1 : ℂ) + (E p.1.2 : ℂ) ≠ ω ∧ (E p.1.1 : ℂ) + (E p.1.2 : ℂ) ≠ -ω)
    (X Y : QuasiparticlePair ι → ℂ) :
    gmresPreconditioner E ω *ᵥ linearResponseMatvec A B ω (Sum.elim X Y) =
      Sum.elim
        (fun p => X p + ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - ω)⁻¹ * inducedH20 E A B X Y p)
        (fun p => Y p + ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + ω)⁻¹ * inducedH02 E A B X Y p) := by
  rw [gmresPreconditioner_def, linearResponseMatvec_sum_elim E]
  ext (p | p)
  · simp only [Matrix.mulVec_diagonal, Sum.elim_inl]
    exact inv_mul_add_eq (sub_ne_zero.mpr (hNonPole p).1)
  · simp only [Matrix.mulVec_diagonal, Sum.elim_inr]
    exact inv_mul_add_eq (add_ne_zero_of_ne_neg (hNonPole p).2)

/-- Matrix-free two-step evaluation of `gmresPreconditionedMatvec` at `ω_γ = ω + i γ` (`γ ≠ 0`). -/
theorem gmresPreconditionedMatvec_complexFreq_eq
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (X Y : QuasiparticlePair ι → ℂ) :
    gmresPreconditionedMatvec E A B (complexFreq ω γ) (Sum.elim X Y) =
      Sum.elim
        (fun p => X p + ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) - complexFreq ω γ)⁻¹ *
          inducedH20 E A B X Y p)
        (fun p => Y p + ((E p.1.1 : ℂ) + (E p.1.2 : ℂ) + complexFreq ω γ)⁻¹ *
          inducedH02 E A B X Y p) :=
  gmresPreconditioner_mul_linearResponse_eq E A B (nonPole_complexFreq E ω hγ) X Y

/-- The diagonal GMRES preconditioner is invertible whenever `ω` avoids the bare
two-quasiparticle poles `±(E_μ + E_ν)`. -/
theorem isUnit_gmresPreconditioner {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) {ω : ℂ}
    (hNonPole : ∀ p : QuasiparticlePair ι,
      (E p.1.1 : ℂ) + (E p.1.2 : ℂ) ≠ ω ∧ (E p.1.1 : ℂ) + (E p.1.2 : ℂ) ≠ -ω) :
    IsUnit (gmresPreconditioner E ω) := by
  let invP : Matrix (QuasiparticlePair ι ⊕ QuasiparticlePair ι)
      (QuasiparticlePair ι ⊕ QuasiparticlePair ι) ℂ :=
    Matrix.diagonal (Sum.elim
      (fun p : QuasiparticlePair ι => (E p.1.1 : ℂ) + (E p.1.2 : ℂ) - ω)
      (fun p : QuasiparticlePair ι => (E p.1.1 : ℂ) + (E p.1.2 : ℂ) + ω))
  have hmul1 : gmresPreconditioner E ω * invP = 1 := by
    rw [gmresPreconditioner_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext (p | p)
    · exact inv_mul_cancel₀ (sub_ne_zero.mpr (hNonPole p).1)
    · exact inv_mul_cancel₀ (add_ne_zero_of_ne_neg (hNonPole p).2)
  have hmul2 : invP * gmresPreconditioner E ω = 1 := by
    rw [gmresPreconditioner_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext (p | p)
    · exact mul_inv_cancel₀ (sub_ne_zero.mpr (hNonPole p).1)
    · exact mul_inv_cancel₀ (add_ne_zero_of_ne_neg (hNonPole p).2)
  exact ⟨⟨gmresPreconditioner E ω, invP, hmul1, hmul2⟩, rfl⟩

/-- The diagonal GMRES preconditioner is invertible for every complex frequency `ω` with
nonzero imaginary part `ω.im ≠ 0`. -/
theorem isUnit_gmresPreconditioner_of_im_ne_zero
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) {ω : ℂ} (hω : ω.im ≠ 0) :
    IsUnit (gmresPreconditioner E ω) :=
  isUnit_gmresPreconditioner E fun p =>
    ⟨by simpa only [Complex.ofReal_add] using ofReal_ne_of_im_ne_zero (E p.1.1 + E p.1.2) hω,
     by simpa only [Complex.ofReal_add] using
       ofReal_ne_neg_of_im_ne_zero (E p.1.1 + E p.1.2) hω⟩

/-- The diagonal GMRES preconditioner at smeared complex frequency `ω_γ = ω + i γ` is
invertible for every `γ ≠ 0`. -/
theorem isUnit_gmresPreconditioner_complexFreq
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    IsUnit (gmresPreconditioner E (complexFreq ω γ)) :=
  isUnit_gmresPreconditioner_of_im_ne_zero E (by simpa using hγ)

/-- Off the bare two-quasiparticle poles `E_μ + E_ν ≠ ±ω`, the diagonally preconditioned
linear-response system is equivalent to the unpreconditioned linear-response system. -/
theorem gmresPreconditioned_linearResponseEq_iff
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (E : ι → ℝ) (A B : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ)
    {ω : ℂ}
    (hNonPole : ∀ p : QuasiparticlePair ι,
      (E p.1.1 : ℂ) + (E p.1.2 : ℂ) ≠ ω ∧ (E p.1.1 : ℂ) + (E p.1.2 : ℂ) ≠ -ω)
    (F20 F02 X Y : QuasiparticlePair ι → ℂ) :
    gmresPreconditioner E ω *ᵥ linearResponseMatvec A B ω (Sum.elim X Y) =
      -(gmresPreconditioner E ω *ᵥ Sum.elim F20 F02) ↔
    linearResponseMatvec A B ω (Sum.elim X Y) = -(Sum.elim F20 F02) := by
  rw [← Matrix.mulVec_neg]
  exact (Matrix.mulVec_injective_of_isUnit (isUnit_gmresPreconditioner E hNonPole)).eq_iff

end GMRESPreconditioning

/-! ### 6. Spectral Resolvent and Lorentzian Strength Representation -/

section SpectralResolvent

private lemma star_dotProduct_mulVec {m : Type*} [Fintype m]
    (U : Matrix m m ℂ) (v w : m → ℂ) :
    star v ⬝ᵥ (U *ᵥ w) = star (Uᴴ *ᵥ v) ⬝ᵥ w := by
  have hvec : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
      mul_comm]
  rw [Matrix.dotProduct_mulVec, hvec]

private lemma inv_mul_signature_of_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hSymp : Uᴴ * Matrix.signatureMatrix n ℂ * U = Matrix.signatureMatrix n ℂ) :
    U⁻¹ * Matrix.signatureMatrix n ℂ = Matrix.signatureMatrix n ℂ * Uᴴ := by
  let S := Matrix.signatureMatrix n ℂ
  have hleft : (S * Uᴴ * S) * U = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ S U, hSymp, Matrix.signatureMatrix_mul_self]
  rw [Matrix.inv_eq_left_inv hleft]
  dsimp only [S]
  simp only [Matrix.mul_assoc]
  rw [Matrix.signatureMatrix_mul_self, Matrix.mul_one]

private lemma diagonal_resolvent_mul_signature {n : Type*} [Fintype n] [DecidableEq n]
    (Ω : n → ℝ) (z : ℂ) :
    Matrix.diagonal (Sum.elim (fun p => ((Ω p : ℂ) - z)⁻¹) (fun p => (-(Ω p : ℂ) - z)⁻¹)) *
        Matrix.signatureMatrix n ℂ =
      Matrix.diagonal (Sum.elim (fun p => ((Ω p : ℂ) - z)⁻¹) (fun p => ((Ω p : ℂ) + z)⁻¹)) := by
  have hsig : Matrix.signatureMatrix n ℂ =
      Matrix.diagonal (Sum.elim (fun _ : n => (1 : ℂ)) (fun _ : n => (-1 : ℂ))) := by
    ext (p | p) (q | q) <;> by_cases hpq : p = q <;> simp [hpq]
  rw [hsig, Matrix.diagonal_mul_diagonal]
  congr 1
  ext (p | p)
  · simp
  · simp only [Sum.elim_inr, mul_neg, mul_one, ← inv_neg]
    congr 1
    ring

private lemma div_pi_im_star_mul (w c : ℂ) :
    (1 / Real.pi) * (star w * c * w).im = Complex.normSq w * (-(1 / Real.pi) * (-c).im) := by
  have h : star w * c * w = (Complex.normSq w : ℂ) * c := by
    rw [← Complex.mul_conj]
    change (starRingEnd ℂ w) * c * w = (w * starRingEnd ℂ w) * c
    ring
  rw [h, Complex.im_ofReal_mul, Complex.neg_im]
  ring

/-- Spectral resolvent expansion of the QRPA response function at off-real complex frequency
`ω_γ = ω + i γ` (`γ ≠ 0`) in terms of a pseudo-unitary particle-hole eigendecomposition. -/
theorem responseFunction_eq_spectral_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A B X_eig Y_eig : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ}
    {Ω : QuasiparticlePair ι → ℝ}
    (hEig : Matrix.particleHoleMatrix A B * Matrix.particleHoleEigenvectorMatrix X_eig Y_eig =
      Matrix.signatureMatrix (QuasiparticlePair ι) ℂ *
        Matrix.particleHoleEigenvectorMatrix X_eig Y_eig *
        Matrix.diagonal (Sum.elim (fun p => (Ω p : ℂ)) (fun p => -(Ω p : ℂ))))
    (hSymp : (Matrix.particleHoleEigenvectorMatrix X_eig Y_eig)ᴴ *
      Matrix.signatureMatrix (QuasiparticlePair ι) ℂ *
      Matrix.particleHoleEigenvectorMatrix X_eig Y_eig =
        Matrix.signatureMatrix (QuasiparticlePair ι) ℂ)
    (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (F20 F02 X Y : QuasiparticlePair ι → ℂ)
    (hSol : linearResponseMatvec A B (complexFreq ω γ) (Sum.elim X Y) = -(Sum.elim F20 F02)) :
    let U := Matrix.particleHoleEigenvectorMatrix X_eig Y_eig
    let T : QuasiparticlePair ι → ℂ := fun p => (Uᴴ *ᵥ Sum.elim F20 F02) (Sum.inl p)
    let Ttilde : QuasiparticlePair ι → ℂ := fun p => (Uᴴ *ᵥ Sum.elim F20 F02) (Sum.inr p)
    responseFunction F20 F02 X Y =
      -∑ p : QuasiparticlePair ι,
        (star (T p) * ((Ω p : ℂ) - complexFreq ω γ)⁻¹ * T p +
          star (Ttilde p) * ((Ω p : ℂ) + complexFreq ω γ)⁻¹ * Ttilde p) := by
  intro U T Ttilde
  set z := complexFreq ω γ
  set M := Matrix.particleHoleMatrix A B - z • Matrix.signatureMatrix (QuasiparticlePair ι) ℂ
  have hz : ∀ p : QuasiparticlePair ι, (Ω p : ℂ) - z ≠ 0 ∧ -(Ω p : ℂ) - z ≠ 0 :=
    fun p =>
      ⟨sub_ne_zero.mpr (ofReal_ne_complexFreq (Ω p) ω hγ),
       sub_ne_zero.mpr (by
         simpa only [Complex.ofReal_neg] using ofReal_ne_complexFreq (-Ω p) ω hγ)⟩
  obtain ⟨hUnit, hInv⟩ := Matrix.particleHole_sub_smul_signature_inv_of_symplectic hEig hSymp hz
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hUnit
  let Dplus := Matrix.diagonal
    (Sum.elim (fun p : QuasiparticlePair ι => ((Ω p : ℂ) - z)⁻¹)
      (fun p : QuasiparticlePair ι => ((Ω p : ℂ) + z)⁻¹))
  have hMinv_eq : M⁻¹ = U * Dplus * Uᴴ := by
    rw [hInv, Matrix.mul_assoc (U * _), inv_mul_signature_of_symplectic hSymp,
      ← Matrix.mul_assoc (U * _), Matrix.mul_assoc U _ (Matrix.signatureMatrix _ ℂ),
      diagonal_resolvent_mul_signature Ω z]
  have hXY : Sum.elim X Y = -(U *ᵥ (Dplus *ᵥ (Uᴴ *ᵥ Sum.elim F20 F02))) := by
    have h1 : Sum.elim X Y = M⁻¹ *ᵥ -(Sum.elim F20 F02) := by
      rw [linearResponseMatvec_def] at hSol
      rw [← hSol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_det, Matrix.one_mulVec]
    rw [h1, Matrix.mulVec_neg, hMinv_eq]
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [responseFunction_eq_star_dotProduct, hXY, dotProduct_neg, star_dotProduct_mulVec]
  congr 1
  rw [dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Dplus, Matrix.mulVec_diagonal, Pi.star_apply, Sum.elim_inl, Sum.elim_inr, T, Ttilde]
  ring

/-- Lorentzian spectral sum representation of the smeared QRPA strength function at
`ω_γ = ω + i γ` (`γ ≠ 0`). -/
theorem strengthFunction_eq_lorentzian_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A B X_eig Y_eig : Matrix (QuasiparticlePair ι) (QuasiparticlePair ι) ℂ}
    {Ω : QuasiparticlePair ι → ℝ}
    (hEig : Matrix.particleHoleMatrix A B * Matrix.particleHoleEigenvectorMatrix X_eig Y_eig =
      Matrix.signatureMatrix (QuasiparticlePair ι) ℂ *
        Matrix.particleHoleEigenvectorMatrix X_eig Y_eig *
        Matrix.diagonal (Sum.elim (fun p => (Ω p : ℂ)) (fun p => -(Ω p : ℂ))))
    (hSymp : (Matrix.particleHoleEigenvectorMatrix X_eig Y_eig)ᴴ *
      Matrix.signatureMatrix (QuasiparticlePair ι) ℂ *
      Matrix.particleHoleEigenvectorMatrix X_eig Y_eig =
        Matrix.signatureMatrix (QuasiparticlePair ι) ℂ)
    (ω : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (F20 F02 X Y : QuasiparticlePair ι → ℂ)
    (hSol : linearResponseMatvec A B (complexFreq ω γ) (Sum.elim X Y) = -(Sum.elim F20 F02)) :
    let U := Matrix.particleHoleEigenvectorMatrix X_eig Y_eig
    let T : QuasiparticlePair ι → ℂ := fun p => (Uᴴ *ᵥ Sum.elim F20 F02) (Sum.inl p)
    let Ttilde : QuasiparticlePair ι → ℂ := fun p => (Uᴴ *ᵥ Sum.elim F20 F02) (Sum.inr p)
    strengthFunction F20 F02 X Y =
      ∑ p : QuasiparticlePair ι,
        (Complex.normSq (T p) * ((γ / Real.pi) / ((ω - Ω p) ^ 2 + γ ^ 2)) +
          Complex.normSq (Ttilde p) * (-(γ / Real.pi) / ((ω + Ω p) ^ 2 + γ ^ 2))) := by
  intro U T Ttilde
  rw [strengthFunction_def, responseFunction_eq_spectral_sum hEig hSymp ω hγ F20 F02 X Y hSol,
    Complex.neg_im, neg_mul_neg, Complex.im_sum _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.add_im, mul_add, div_pi_im_star_mul, div_pi_im_star_mul,
    neg_div_pi_im_neg_inv_sub_complexFreq, neg_div_pi_im_neg_inv_add_complexFreq]

end SpectralResolvent

/-! ### 7. Non-Vacuity Witness on a Three-Quasiparticle Basis -/

section NonVacuity

/-- Non-vacuity witness on a 3-quasiparticle single-particle space (`n = 3` ordered pairs) with
nonzero coupling `B ≠ 0` at complex frequency `ω_γ = i`: verifies pair cardinality `3`,
invertibility of `gmresPreconditioner`, an explicit fixed point `(X, Y)` of the iterative FAM
update solving both the linear-response equation and the preconditioned GMRES system, and
strictly positive QRPA strength `3 / (16 * π)`. -/
theorem nonvacuous_fam_linearResponse_fin_three :
    let E : Fin 3 → ℝ := fun _ => 2
    let A : Matrix (QuasiparticlePair (Fin 3)) (QuasiparticlePair (Fin 3)) ℂ :=
      Matrix.diagonal (fun _ => (4 : ℂ))
    let B : Matrix (QuasiparticlePair (Fin 3)) (QuasiparticlePair (Fin 3)) ℂ :=
      Matrix.diagonal (fun _ => (1 : ℂ))
    let F20 : QuasiparticlePair (Fin 3) → ℂ := fun _ => 1
    let F02 : QuasiparticlePair (Fin 3) → ℂ := fun _ => 0
    let X : QuasiparticlePair (Fin 3) → ℂ := fun _ => -((4 : ℂ) + Complex.I) / 16
    let Y : QuasiparticlePair (Fin 3) → ℂ := fun _ => (1 : ℂ) / 16
    Fintype.card (QuasiparticlePair (Fin 3)) = 3 ∧
    IsUnit (gmresPreconditioner E (complexFreq 0 1)) ∧
    famUpdateX E A B (complexFreq 0 1) F20 X Y = X ∧
    famUpdateY E A B (complexFreq 0 1) F02 X Y = Y ∧
    linearResponseMatvec A B (complexFreq 0 1) (Sum.elim X Y) = -(Sum.elim F20 F02) ∧
    gmresPreconditionedMatvec E A B (complexFreq 0 1) (Sum.elim X Y) =
      -(gmresPreconditioner E (complexFreq 0 1) *ᵥ Sum.elim F20 F02) ∧
    strengthFunction F20 F02 X Y = 3 / (16 * Real.pi) := by
  intro E A B F20 F02 X Y
  have hcard : Fintype.card (QuasiparticlePair (Fin 3)) = 3 := by
    rw [card_quasiparticlePair, Fintype.card_fin]
    decide
  have hlre : linearResponseMatvec A B (complexFreq 0 1) (Sum.elim X Y) = -(Sum.elim F20 F02) := by
    rw [linearResponseMatvec_sum_elim E]
    ext (p | p)
    · rw [Sum.elim_inl, inducedH20_eq_add_mulVec]
      simp only [A, B, Matrix.mulVec_diagonal, Pi.add_apply, E, complexFreq, Complex.ofReal_zero,
        Complex.ofReal_one, zero_add, mul_one, X, Y, F20, Pi.neg_apply, Sum.elim_inl]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (1 / 16 : ℂ) * hI2
    · rw [Sum.elim_inr, inducedH02_eq_add_mulVec]
      dsimp only [A, B]
      rw [Matrix.diagonal_map (star_zero ℂ), Matrix.diagonal_map (star_zero ℂ)]
      simp only [Matrix.mulVec_diagonal, Pi.add_apply, E, complexFreq, Complex.ofReal_zero,
        Complex.ofReal_one, zero_add, mul_one, star_one, star_ofNat, X, Y, F02, Pi.neg_apply,
        Sum.elim_inr, neg_zero]
      ring
  have hfam : famUpdateX E A B (complexFreq 0 1) F20 X Y = X ∧
      famUpdateY E A B (complexFreq 0 1) F02 X Y = Y := by
    rw [famUpdate_fixedPoint_complexFreq_iff E A B 0 one_ne_zero F20 F02 X Y]
    simpa [linearResponseMatvec_def] using hlre
  have hgmres : gmresPreconditionedMatvec E A B (complexFreq 0 1) (Sum.elim X Y) =
      -(gmresPreconditioner E (complexFreq 0 1) *ᵥ Sum.elim F20 F02) := by
    rw [gmresPreconditionedMatvec_def, gmresPreconditioned_linearResponseEq_iff E A B
      (nonPole_complexFreq E 0 one_ne_zero) F20 F02 X Y]
    exact hlre
  have hstr : strengthFunction F20 F02 X Y = 3 / (16 * Real.pi) := by
    rw [strengthFunction_def, responseFunction_def]
    simp only [F20, F02, X, Y, star_one, star_zero, one_mul, zero_mul, add_zero,
      Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
    have him : (3 * (-((4 : ℂ) + Complex.I) / 16)).im = -3 / 16 := by
      simp [Complex.div_ofNat]
      ring
    rw [him]
    ring
  exact ⟨hcard, isUnit_gmresPreconditioner_complexFreq E 0 one_ne_zero,
    hfam.1, hfam.2, hlre, hgmres, hstr⟩

end NonVacuity

end Papers.arxiv_2607_01114
