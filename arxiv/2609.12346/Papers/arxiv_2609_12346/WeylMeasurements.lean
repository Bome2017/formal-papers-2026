module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Nengkun Yu, Tianrun Zhao, "The
   Low-Individual-Degree Test Without the Diagonal-Lines Test Is Not Quantum-Sound",
   arXiv:2609.12346, https://arxiv.org/abs/2609.12346. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2609_12346.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination

/-!
# Weyl–Heisenberg Algebra and Point/Line Projective Measurements

This module formalizes Section 4 (together with Lemmas 9 and 11) of `arXiv:2609.12346`
(`FormalLargeQ.tex`), defining the single-prover Hilbert space `ℋ = ℂ^{𝔽_q^3}`, the maximally
entangled state `|Φ⟩`, the generalized Pauli and symmetrized Weyl operators, the point labels
`w(x, y)`, and the Fourier projective measurements `A^u`, `P^ℓ`, and `B^ℓ`, and proving Lemmas
1–9, Lemma 11, and Propositions 1–2 under standard Lean axioms.

## Main definitions

* `BasisIdx`, `StrategyHilbert`, `PhaseSpace`, `maxEntangledState` (`FormalLargeQ.tex`,
  Sections 4.1–4.2).
* `pauliZ`, `pauliX`, `weylOp`, `symplecticForm`, `pointLabel`, `pointProj` (`FormalLargeQ.tex`,
  Section 4.3).
* `lineLabelSubspace`, `LineDual`, `inducedLineAnswer`, `lineDualProj`, `lineProj`,
  `constructedStrategy` (`FormalLargeQ.tex`, Section 4.4).

## Main results

* `pauliX_mul_pauliZ` (`FormalLargeQ.tex`, Lemma 1, `lem:phase-shift-commutation`).
* `weylOp_mul` (`FormalLargeQ.tex`, Lemma 2, `lem:weyl-multiplication-law`).
* `weylOp_conjTranspose` (`FormalLargeQ.tex`, Lemma 3, `lem:weyl-adjoint`).
* `weylOp_smul_pointLabel_mul` (`FormalLargeQ.tex`, Lemma 4, `lem:point-label-weyl-multiplication`).
* `sum_stdAddChar_mul` (`FormalLargeQ.tex`, Lemma 5, `lem:fq-character-orthogonality`).
* `pointProj_conjTranspose`, `pointProj_mul_pointProj`, `sum_pointProj`, `alicePointPOVM`,
  `bobPointPOVM` (`FormalLargeQ.tex`, Proposition 1, `prop:point-measurements`).
* `symplecticForm_pointLabel` (`FormalLargeQ.tex`, Lemma 6, `lem:point-label-symplectic-product`).
* `inducedLineAnswer_hasDegree` (`FormalLargeQ.tex:776-785`, degree-at-most-2 bound).
* `lineLabelSubspace_isotropic`, `weylOp_mul_of_mem_lineLabelSubspace` (`FormalLargeQ.tex`,
  Lemma 7, `lem:line-label-space-isotropic`).
* `sum_lineSubspace_stdAddChar`, `sum_lineDual_stdAddChar` (`FormalLargeQ.tex`, Lemma 8,
  `lem:line-character-orthogonality`).
* `lineDualProj_conjTranspose`, `lineDualProj_mul_lineDualProj`, `sum_lineDualProj`,
  `lineProj_conjTranspose`, `lineProj_mul_lineProj`, `sum_lineProj`, `constructedStrategy`
  (`FormalLargeQ.tex`, Proposition 2, `prop:line-measurements`).
* `maxEntangledState_kronecker_eq_trace` (`FormalLargeQ.tex`, Lemma 9,
  `lem:maximally-entangled-identity`).
* `weylOp_trace_orthogonality` (`FormalLargeQ.tex`, Lemma 11, `lem:weyl-trace-orthogonality`).
-/

public section

namespace Papers.arxiv_2609_12346

open Cslib.PCP.LowIndividualDegree Cslib.Quantum Matrix Finset
open scoped BigOperators Kronecker MatrixOrder ComplexOrder

/-! ### Section 4.1–4.3 Definitions: Hilbert space, Weyl operators, and point measurements -/

/-- Computational-basis index set `𝔽_q^3` (`Fin 3 → ZMod q`) of dimension `q^3`
(`FormalLargeQ.tex:501-503`). -/
abbrev BasisIdx (q : ℕ) := Fin 3 → ZMod q

/-- Single-prover Hilbert space `ℋ = ℂ^{𝔽_q^3}` (`FormalLargeQ.tex:501-503`). -/
abbrev StrategyHilbert (q : ℕ) := EuclideanSpace ℂ (BasisIdx q)

/-- Symplectic phase space `𝔽_q^3 ⊕ 𝔽_q^3` (`FormalLargeQ.tex:525`). -/
abbrev PhaseSpace (q : ℕ) := BasisIdx q × BasisIdx q

/-- Shared maximally entangled state `|Φ⟩ = q^{-3/2} ∑_{z ∈ 𝔽_q^3} |z⟩ ⊗ |z⟩`
(`FormalLargeQ.tex:506-508`). -/
noncomputable abbrev maxEntangledState (q : ℕ) [NeZero q] :
    EuclideanSpace ℂ (BasisIdx q × BasisIdx q) :=
  Cslib.Quantum.maxEntangled (BasisIdx q)

/-- **Maximally entangled-state identity** (`FormalLargeQ.tex:1083-1090`, Lemma 9):
for all operators `M, N` on `ℋ = ℂ^{𝔽_q^3}`,
`⟨Φ| (M ⊗ N) |Φ⟩ = (1 / dim ℋ) Tr(M Nᵀ)`. -/
theorem maxEntangledState_kronecker_eq_trace {q : ℕ} [NeZero q]
    (M N : Matrix (BasisIdx q) (BasisIdx q) ℂ) :
    star (maxEntangledState q).ofLp ⬝ᵥ ((M ⊗ₖ N) *ᵥ (maxEntangledState q).ofLp) =
      (Fintype.card (BasisIdx q) : ℂ)⁻¹ * (M * Nᵀ).trace := by
  rw [maxEntangledState, Cslib.Quantum.star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace,
    div_eq_inv_mul]
  congr 1
  rw [← Matrix.trace_transpose (Mᵀ * N), Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.trace_mul_comm]

/-- Generalized Pauli phase operator `Z(p)|z⟩ = ω^{p · z}|z⟩` (`FormalLargeQ.tex:532-534`), where
`ω^c = ZMod.stdAddChar c = exp(2πi c / q)`. -/
noncomputable def pauliZ {q : ℕ} [NeZero q] (p : BasisIdx q) :
    Matrix (BasisIdx q) (BasisIdx q) ℂ :=
  Matrix.diagonal fun z ↦ ZMod.stdAddChar (p ⬝ᵥ z)

/-- Generalized Pauli shift operator `X(r)|z⟩ = |z + r⟩` (`FormalLargeQ.tex:537-539`). -/
def pauliX {q : ℕ} (r : BasisIdx q) :
    Matrix (BasisIdx q) (BasisIdx q) ℂ :=
  fun z' z ↦ if z' = z + r then 1 else 0

/-- Symmetrized Weyl operator `W(p, r) := ω^{-(1/2) p · r} Z(p) X(r)` on `ℋ = ℂ^{𝔽_q^3}`
(`FormalLargeQ.tex:542-545`), where `1/2 = (2 : ZMod q)⁻¹` in `𝔽_q`. -/
noncomputable def weylOp {q : ℕ} [NeZero q] (v : PhaseSpace q) :
    Matrix (BasisIdx q) (BasisIdx q) ℂ :=
  ZMod.stdAddChar (-((2 : ZMod q)⁻¹ * (v.1 ⬝ᵥ v.2))) • (pauliZ v.1 * pauliX v.2)

/-- Standard symplectic form `⟨(p, r), (p', r')⟩ := p · r' - r · p'` on `𝔽_q^3 ⊕ 𝔽_q^3`
(`FormalLargeQ.tex:552-555`). -/
def symplecticForm {q : ℕ} (v v' : PhaseSpace q) : ZMod q :=
  v.1 ⬝ᵥ v'.2 - v.2 ⬝ᵥ v'.1

/-- Explicit phase-space point label `w(x, y) := (1, y, y^2; x y^2, -2 x y, x) ∈ 𝔽_q^3 ⊕ 𝔽_q^3`
(`FormalLargeQ.tex:523-526`). -/
def pointLabel {q : ℕ} (u : Point (ZMod q) 2) : PhaseSpace q :=
  (![1, u 1, (u 1) ^ 2], ![u 0 * (u 1) ^ 2, -2 * u 0 * u 1, u 0])

/-- Point-measurement operator `A_a^u = (1/q) ∑_{t ∈ 𝔽_q} ω^{-t a} W(t w(u))`
(`FormalLargeQ.tex:511-514`). -/
noncomputable def pointProj {q : ℕ} [NeZero q] (u : Point (ZMod q) 2) (a : ZMod q) :
    Matrix (BasisIdx q) (BasisIdx q) ℂ :=
  (q : ℂ)⁻¹ • ∑ t : ZMod q, ZMod.stdAddChar (-(t * a)) • weylOp (t • pointLabel u)

theorem pointProj_eq_sum {q : ℕ} [NeZero q] (u : Point (ZMod q) 2) (a : ZMod q) :
    pointProj u a =
      (q : ℂ)⁻¹ • ∑ t : ZMod q, ZMod.stdAddChar (-(t * a)) • weylOp (t • pointLabel u) := by
  rfl

/-- Line-label subspace `S_ℓ := span_{𝔽_q} {w(u) : u ∈ ℓ} ≤ 𝔽_q^3 ⊕ 𝔽_q^3`
(`FormalLargeQ.tex:753-757`). -/
def lineLabelSubspace {q : ℕ} (ℓ : Finset (Point (ZMod q) 2)) :
    Submodule (ZMod q) (PhaseSpace q) :=
  Submodule.span (ZMod q) (pointLabel '' (ℓ : Set (Point (ZMod q) 2)))

/-- Dual space `S_ℓ^* := Hom_{𝔽_q}(S_ℓ, 𝔽_q)` of the line-label subspace `S_ℓ`
(`FormalLargeQ.tex:762-767`). -/
abbrev LineDual {q : ℕ} (ℓ : Finset (Point (ZMod q) 2)) :=
  Module.Dual (ZMod q) (lineLabelSubspace ℓ)

/-- Enumeration `Finset` of all vectors in `S_ℓ`. -/
noncomputable def lineSubspaceFinset {q : ℕ} [NeZero q] (ℓ : Finset (Point (ZMod q) 2)) :
    Finset (lineLabelSubspace ℓ) :=
  (Set.toFinite (Set.univ : Set (lineLabelSubspace ℓ))).toFinset

/-- Enumeration `Finset` of all linear functionals in `S_ℓ^*`. -/
noncomputable def lineDualFinset {q : ℕ} [NeZero q] (ℓ : Finset (Point (ZMod q) 2)) :
    Finset (LineDual ℓ) :=
  have : Finite (LineDual ℓ) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  (Set.toFinite (Set.univ : Set (LineDual ℓ))).toFinset

@[simp]
theorem mem_lineSubspaceFinset {q : ℕ} [NeZero q] {ℓ : Finset (Point (ZMod q) 2)}
    (v : lineLabelSubspace ℓ) : v ∈ lineSubspaceFinset ℓ := by
  simp [lineSubspaceFinset]

@[simp]
theorem mem_lineDualFinset {q : ℕ} [NeZero q] {ℓ : Finset (Point (ZMod q) 2)}
    (lam : LineDual ℓ) : lam ∈ lineDualFinset ℓ := by
  simp [lineDualFinset]

/-- Every point `u ∈ ℓ` has its phase-space label `w(u)` in `S_ℓ`. -/
theorem pointLabel_mem_lineLabelSubspace {q : ℕ} {ℓ : Finset (Point (ZMod q) 2)}
    {u : Point (ZMod q) 2} (hu : u ∈ ℓ) : pointLabel u ∈ lineLabelSubspace ℓ :=
  Submodule.subset_span ⟨u, hu, rfl⟩

/-- Induced line answer `h_λ^ℓ : ℓ → 𝔽_q`, `h_λ^ℓ(u) := λ(w(u))`, associated to a linear
functional `λ ∈ S_ℓ^*` (`FormalLargeQ.tex:771-775`). -/
def inducedLineAnswer {q : ℕ} {ℓ : Finset (Point (ZMod q) 2)} (lam : LineDual ℓ)
    (u : ↥ℓ) : ZMod q :=
  lam ⟨pointLabel u.val, pointLabel_mem_lineLabelSubspace u.property⟩

theorem inducedLineAnswer_apply {q : ℕ} {ℓ : Finset (Point (ZMod q) 2)} (lam : LineDual ℓ)
    (u : ↥ℓ) :
    inducedLineAnswer lam u =
      lam ⟨pointLabel u.val, pointLabel_mem_lineLabelSubspace u.property⟩ := by
  rfl

/-- Fourier projector `P_λ^ℓ := |S_ℓ|⁻¹ ∑_{v ∈ S_ℓ} ω^{-λ(v)} W(v)` associated to `λ ∈ S_ℓ^*`
(`FormalLargeQ.tex:789-791`). -/
noncomputable def lineDualProj {q : ℕ} [NeZero q] (ℓ : Finset (Point (ZMod q) 2))
    (lam : LineDual ℓ) : Matrix (BasisIdx q) (BasisIdx q) ℂ :=
  (Nat.card (lineLabelSubspace ℓ) : ℂ)⁻¹ •
    ∑ v ∈ lineSubspaceFinset ℓ, ZMod.stdAddChar (-lam v) • weylOp v.val

theorem lineDualProj_eq_sum {q : ℕ} [NeZero q] (ℓ : Finset (Point (ZMod q) 2))
    (lam : LineDual ℓ) :
    lineDualProj ℓ lam =
      (Nat.card (lineLabelSubspace ℓ) : ℂ)⁻¹ •
        ∑ v ∈ lineSubspaceFinset ℓ, ZMod.stdAddChar (-lam v) • weylOp v.val := by
  rfl

/-- Grouped line-measurement operator `B_g^ℓ := ∑_{λ ∈ S_ℓ^* : h_λ^ℓ = g} P_λ^ℓ`
(`FormalLargeQ.tex:796-801`). -/
noncomputable def lineProj {q : ℕ} [NeZero q] {ℓ : Finset (Point (ZMod q) 2)}
    (g : ↥ℓ → ZMod q) : Matrix (BasisIdx q) (BasisIdx q) ℂ :=
  ∑ lam ∈ lineDualFinset ℓ with inducedLineAnswer lam = g, lineDualProj ℓ lam

theorem lineProj_eq_sum {q : ℕ} [NeZero q] {ℓ : Finset (Point (ZMod q) 2)}
    (g : ↥ℓ → ZMod q) :
    lineProj g = ∑ lam ∈ lineDualFinset ℓ with inducedLineAnswer lam = g, lineDualProj ℓ lam := by
  rfl

/-! ### Arithmetic and character preliminaries for an odd prime `q` -/

/-- Every odd prime `q` satisfies `3 ≤ q`. -/
theorem three_le_of_prime_odd {q : ℕ} [Fact q.Prime] (hq : Odd q) : 3 ≤ q := by
  have hp : q.Prime := Fact.out
  have h2 : 2 ≤ q := hp.two_le
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · exact absurd hq (by decide)
  · exact hlt

/-- In `𝔽_q` for an odd prime `q`, the element `2` is nonzero. -/
theorem two_ne_zero_zmod {q : ℕ} [Fact q.Prime] (hq : Odd q) : (2 : ZMod q) ≠ 0 := by
  have h3 : 3 ≤ q := three_le_of_prime_odd hq
  intro h0
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Every `ZMod.stdAddChar c` has unit complex modulus. -/
theorem norm_stdAddChar {q : ℕ} [NeZero q] (c : ZMod q) : ‖ZMod.stdAddChar c‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- Complex conjugation on `ZMod.stdAddChar` negates the `𝔽_q` argument. -/
theorem star_stdAddChar {q : ℕ} [NeZero q] (c : ZMod q) :
    star (ZMod.stdAddChar c) = ZMod.stdAddChar (-c) := by
  have hnorm : ‖ZMod.stdAddChar c‖ = 1 := norm_stdAddChar c
  have hne : ZMod.stdAddChar c ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  apply mul_left_cancel₀ hne
  have h1 : ZMod.stdAddChar c * star (ZMod.stdAddChar c) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  have h2 : ZMod.stdAddChar c * ZMod.stdAddChar (-c) = 1 := by
    rw [← ZMod.stdAddChar.map_add_eq_mul, add_neg_cancel, ZMod.stdAddChar.map_zero_eq_one]
  exact h1.trans h2.symm

/-- For prime `q`, `ω = ZMod.stdAddChar 1 ≠ 1`. -/
theorem stdAddChar_one_ne_one {q : ℕ} [Fact q.Prime] : ZMod.stdAddChar (1 : ZMod q) ≠ 1 := by
  have h0 : ZMod.stdAddChar (0 : ZMod q) = 1 := ZMod.stdAddChar.map_zero_eq_one
  rw [← h0]
  intro h
  exact one_ne_zero (ZMod.injective_stdAddChar h)

/-! ### Generalized Pauli and Weyl operator algebra (Section 4.3, Lemmas 1–5) -/

/-- Action of `Z(p)` on a computational-basis vector `|z⟩` (`FormalLargeQ.tex:532-534`). -/
theorem pauliZ_mulVec_single {q : ℕ} [NeZero q] (p z : BasisIdx q) :
    pauliZ p *ᵥ Pi.single z (1 : ℂ) = ZMod.stdAddChar (p ⬝ᵥ z) • Pi.single z (1 : ℂ) := by
  ext z'
  simp only [pauliZ, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : z' = z
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Action of `X(r)` on a computational-basis vector `|z⟩` (`FormalLargeQ.tex:537-539`). -/
theorem pauliX_mulVec_single {q : ℕ} [NeZero q] (r z : BasisIdx q) :
    pauliX r *ᵥ Pi.single z (1 : ℂ) = Pi.single (z + r) (1 : ℂ) := by
  ext z'
  simp [pauliX, mulVec, dotProduct, Pi.single_apply]

@[simp]
theorem pauliZ_zero {q : ℕ} [NeZero q] : pauliZ (0 : BasisIdx q) = 1 := by
  ext z' z
  by_cases h : z' = z
  · subst h; simp [pauliZ]
  · simp [pauliZ, h]

@[simp]
theorem pauliX_zero {q : ℕ} : pauliX (0 : BasisIdx q) = 1 := by
  ext z' z
  by_cases h : z' = z
  · subst h; simp [pauliX]
  · simp [pauliX, h]

@[simp]
theorem weylOp_zero {q : ℕ} [NeZero q] : weylOp (0 : PhaseSpace q) = 1 := by
  simp [weylOp]

theorem pauliZ_mul {q : ℕ} [NeZero q] (p p' : BasisIdx q) :
    pauliZ p * pauliZ p' = pauliZ (p + p') := by
  simp only [pauliZ, diagonal_mul_diagonal]
  congr 1
  ext z
  rw [add_dotProduct, ZMod.stdAddChar.map_add_eq_mul]

theorem pauliX_mul {q : ℕ} [NeZero q] (r r' : BasisIdx q) :
    pauliX r * pauliX r' = pauliX (r + r') := by
  ext z'' z
  simp only [Matrix.mul_apply, pauliX]
  rw [Finset.sum_eq_single (z + r')]
  · simp only [↓reduceIte, mul_one]
    congr 1
    exact propext ⟨fun h ↦ by rw [h, add_assoc, add_comm r' r],
      fun h ↦ by rw [h, add_comm r r', ← add_assoc]⟩
  · intro z' _ hz'
    simp [hz']
  · intro h
    exact absurd (mem_univ _) h

theorem pauliZ_conjTranspose {q : ℕ} [NeZero q] (p : BasisIdx q) :
    (pauliZ p)ᴴ = pauliZ (-p) := by
  ext z' z
  by_cases h : z' = z
  · subst h
    simp [pauliZ, star_stdAddChar, neg_dotProduct]
  · simp [pauliZ, h, Ne.symm h]

theorem pauliX_conjTranspose {q : ℕ} (r : BasisIdx q) :
    (pauliX r)ᴴ = pauliX (-r) := by
  ext z' z
  dsimp only [pauliX, conjTranspose_apply]
  by_cases h₁ : z = z' + r
  · subst h₁
    simp only [↓reduceIte, add_neg_cancel_right, star_one]
  · have h₂ : z' ≠ z + -r := fun hk ↦ h₁ (by rw [hk, neg_add_cancel_right])
    simp only [h₁, h₂, ↓reduceIte, star_zero]

/-- **Phase–shift commutation** (`FormalLargeQ.tex:557-563`, Lemma 1):
for all `p, r ∈ 𝔽_q^3`, `X(r) Z(p) = ω^{-p · r} Z(p) X(r)`. -/
theorem pauliX_mul_pauliZ {q : ℕ} [NeZero q] (p r : BasisIdx q) :
    pauliX r * pauliZ p = ZMod.stdAddChar (-(p ⬝ᵥ r)) • (pauliZ p * pauliX r) := by
  ext z' z
  change (pauliX r * Matrix.diagonal fun w ↦ ZMod.stdAddChar (p ⬝ᵥ w)) z' z =
    ZMod.stdAddChar (-(p ⬝ᵥ r)) *
      ((Matrix.diagonal fun w ↦ ZMod.stdAddChar (p ⬝ᵥ w)) * pauliX r) z' z
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  dsimp only [pauliX]
  by_cases h : z' = z + r
  · subst h
    simp only [↓reduceIte, one_mul, mul_one, dotProduct_add]
    rw [← ZMod.stdAddChar.map_add_eq_mul, neg_add_cancel_comm_assoc]
  · simp [h]

/-- **Weyl multiplication law** (`FormalLargeQ.tex:583-590`, Lemma 2):
for all `v, v' ∈ 𝔽_q^3 ⊕ 𝔽_q^3`, `W(v) W(v') = ω^{(1/2)⟨v, v'⟩} W(v + v')`. -/
theorem weylOp_mul {q : ℕ} [Fact q.Prime] (hq : Odd q) (v v' : PhaseSpace q) :
    weylOp v * weylOp v' =
      ZMod.stdAddChar ((2 : ZMod q)⁻¹ * symplecticForm v v') • weylOp (v + v') := by
  have h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod hq)
  simp only [weylOp, smul_mul_smul_comm]
  have hcomm : pauliZ v.1 * pauliX v.2 * (pauliZ v'.1 * pauliX v'.2) =
      ZMod.stdAddChar (-(v'.1 ⬝ᵥ v.2)) • (pauliZ (v.1 + v'.1) * pauliX (v.2 + v'.2)) := by
    calc pauliZ v.1 * pauliX v.2 * (pauliZ v'.1 * pauliX v'.2)
        = pauliZ v.1 * (pauliX v.2 * pauliZ v'.1) * pauliX v'.2 := by simp only [Matrix.mul_assoc]
      _ = ZMod.stdAddChar (-(v'.1 ⬝ᵥ v.2)) •
            ((pauliZ v.1 * pauliZ v'.1) * (pauliX v.2 * pauliX v'.2)) := by
          rw [pauliX_mul_pauliZ v'.1 v.2, Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = ZMod.stdAddChar (-(v'.1 ⬝ᵥ v.2)) • (pauliZ (v.1 + v'.1) * pauliX (v.2 + v'.2)) := by
          rw [pauliZ_mul, pauliX_mul]
  rw [hcomm, smul_smul, smul_smul, ← ZMod.stdAddChar.map_add_eq_mul,
    ← ZMod.stdAddChar.map_add_eq_mul, ← ZMod.stdAddChar.map_add_eq_mul]
  congr 2
  simp only [symplecticForm, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
  have hsym : v.2 ⬝ᵥ v'.1 = v'.1 ⬝ᵥ v.2 := dotProduct_comm v.2 v'.1
  linear_combination (v'.1 ⬝ᵥ v.2) * h2 + (2 : ZMod q)⁻¹ * hsym

/-- **Adjoint of a Weyl operator** (`FormalLargeQ.tex:616-622`, Lemma 3):
for every `v ∈ 𝔽_q^3 ⊕ 𝔽_q^3`, `W(v)† = W(-v)`. -/
theorem weylOp_conjTranspose {q : ℕ} [Fact q.Prime] (hq : Odd q) (v : PhaseSpace q) :
    (weylOp v)ᴴ = weylOp (-v) := by
  have h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod hq)
  simp only [weylOp, conjTranspose_smul, conjTranspose_mul, star_stdAddChar, neg_neg,
    pauliZ_conjTranspose, pauliX_conjTranspose, Prod.fst_neg, Prod.snd_neg]
  rw [pauliX_mul_pauliZ (-v.1) (-v.2), smul_smul, ← ZMod.stdAddChar.map_add_eq_mul]
  congr 2
  simp only [neg_dotProduct, dotProduct_neg, neg_neg]
  linear_combination (v.1 ⬝ᵥ v.2) * h2

/-- Symplectic form is alternating: `⟨v, v⟩ = 0`. -/
@[simp]
theorem symplecticForm_self {q : ℕ} (v : PhaseSpace q) : symplecticForm v v = 0 := by
  simp [symplecticForm, dotProduct_comm]

theorem symplecticForm_skew {q : ℕ} (v v' : PhaseSpace q) :
    symplecticForm v' v = -symplecticForm v v' := by
  simp only [symplecticForm, dotProduct_comm v'.1 v.2, dotProduct_comm v'.2 v.1]
  ring

@[simp]
theorem symplecticForm_neg_left {q : ℕ} (v v' : PhaseSpace q) :
    symplecticForm (-v) v' = -symplecticForm v v' := by
  simp only [symplecticForm, Prod.fst_neg, Prod.snd_neg, neg_dotProduct]
  ring

@[simp]
theorem symplecticForm_neg_right {q : ℕ} (v v' : PhaseSpace q) :
    symplecticForm v (-v') = -symplecticForm v v' := by
  simp only [symplecticForm, Prod.fst_neg, Prod.snd_neg, dotProduct_neg]
  ring

theorem symplecticForm_smul_left {q : ℕ} (s : ZMod q) (v v' : PhaseSpace q) :
    symplecticForm (s • v) v' = s * symplecticForm v v' := by
  simp only [symplecticForm, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
  ring

theorem symplecticForm_smul_right {q : ℕ} (t : ZMod q) (v v' : PhaseSpace q) :
    symplecticForm v (t • v') = t * symplecticForm v v' := by
  simp only [symplecticForm, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
  ring

theorem symplecticForm_add_left {q : ℕ} (u v w : PhaseSpace q) :
    symplecticForm (u + v) w = symplecticForm u w + symplecticForm v w := by
  simp only [symplecticForm, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

theorem symplecticForm_add_right {q : ℕ} (u v w : PhaseSpace q) :
    symplecticForm u (v + w) = symplecticForm u v + symplecticForm u w := by
  simp only [symplecticForm, Prod.fst_add, Prod.snd_add, dotProduct_add]
  ring

@[simp]
theorem symplecticForm_zero_left {q : ℕ} (v : PhaseSpace q) : symplecticForm 0 v = 0 := by
  simp [symplecticForm]

@[simp]
theorem symplecticForm_zero_right {q : ℕ} (v : PhaseSpace q) : symplecticForm v 0 = 0 := by
  simp [symplecticForm]

/-- **Multiplication along a point label** (`FormalLargeQ.tex:638-644`, Lemma 4):
for every `u ∈ 𝔽_q^2` and `s, t ∈ 𝔽_q`, `W(s w(u)) W(t w(u)) = W((s + t) w(u))`. -/
theorem weylOp_smul_pointLabel_mul {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (u : Point (ZMod q) 2) (s t : ZMod q) :
    weylOp (s • pointLabel u) * weylOp (t • pointLabel u) =
      weylOp ((s + t) • pointLabel u) := by
  rw [weylOp_mul hq, symplecticForm_smul_left, symplecticForm_smul_right, symplecticForm_self,
    mul_zero, mul_zero, mul_zero, ZMod.stdAddChar.map_zero_eq_one, one_smul, add_smul]

/-- Sum of all `q`-th roots of unity `∑_{z ∈ 𝔽_q} ω^z = 0`. -/
theorem sum_stdAddChar {q : ℕ} [Fact q.Prime] :
    (∑ z : ZMod q, ZMod.stdAddChar z) = 0 := by
  set S : ℂ := ∑ z : ZMod q, ZMod.stdAddChar z
  have hshift : S * ZMod.stdAddChar (1 : ZMod q) = S := by
    calc S * ZMod.stdAddChar 1
        = ∑ z : ZMod q, ZMod.stdAddChar z * ZMod.stdAddChar 1 := Finset.sum_mul _ _ _
      _ = ∑ z : ZMod q, ZMod.stdAddChar (z + 1) := by
          refine Finset.sum_congr rfl fun z _ ↦ (ZMod.stdAddChar.map_add_eq_mul z 1).symm
      _ = S := Fintype.sum_equiv (Equiv.addRight (1 : ZMod q))
          (fun z ↦ ZMod.stdAddChar (z + 1)) (fun y ↦ ZMod.stdAddChar y) (fun _ ↦ rfl)
  have hmul : S * (1 - ZMod.stdAddChar (1 : ZMod q)) = 0 := by
    linear_combination -hshift
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr stdAddChar_one_ne_one.symm)

/-- **Character orthogonality on `𝔽_q`** (`FormalLargeQ.tex:665-676`, Lemma 5):
`∑_{t ∈ 𝔽_q} ω^{t c}` equals `q` if `c = 0` and `0` if `c ≠ 0`. -/
theorem sum_stdAddChar_mul {q : ℕ} [Fact q.Prime] (c : ZMod q) :
    (∑ t : ZMod q, ZMod.stdAddChar (t * c)) = if c = 0 then (q : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp only [mul_zero, ZMod.stdAddChar.map_zero_eq_one, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  · simp only [hc, ↓reduceIte]
    have hbij : (∑ t : ZMod q, ZMod.stdAddChar (t * c)) = ∑ z : ZMod q, ZMod.stdAddChar z :=
      Fintype.sum_equiv (Equiv.mulRight₀ c hc)
        (fun t ↦ ZMod.stdAddChar (t * c)) (fun z ↦ ZMod.stdAddChar z) (fun _ ↦ rfl)
    rw [hbij, sum_stdAddChar]

/-! ### Lemma 11: Weyl trace orthogonality -/

/-- Trace of a single Weyl operator `Tr(W(v))` vanishes for `v ≠ 0` and equals `dim ℋ` for
`v = 0` (`FormalLargeQ.tex:1301-1312`). -/
theorem trace_weylOp {q : ℕ} [Fact q.Prime] (v : PhaseSpace q) :
    (weylOp v).trace = if v = 0 then (Fintype.card (BasisIdx q) : ℂ) else 0 := by
  rcases v with ⟨p, r⟩
  by_cases hr : r = 0
  · subst hr
    have hw : weylOp (p, 0) = pauliZ p := by
      simp [weylOp]
    rw [hw]
    simp only [Matrix.trace, Matrix.diag_apply, pauliZ, Matrix.diagonal_apply_eq]
    by_cases hp : p = 0
    · subst hp
      simp only [zero_dotProduct, ZMod.stdAddChar.map_zero_eq_one, Prod.mk_zero_zero, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    · have hne : ((p, (0 : BasisIdx q)) : PhaseSpace q) ≠ 0 := fun h ↦ hp (congrArg Prod.fst h)
      simp only [hne, ↓reduceIte]
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, p j ≠ 0 := Function.ne_iff.mp hp
      set S : ℂ := ∑ z : BasisIdx q, ZMod.stdAddChar (p ⬝ᵥ z)
      let z₁ : BasisIdx q := Pi.single j (p j)⁻¹
      have hpz₁ : p ⬝ᵥ z₁ = 1 := by
        simp only [z₁, dotProduct]
        rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx]) (by simp),
          Pi.single_eq_same, mul_inv_cancel₀ hj]
      have hshift : S * ZMod.stdAddChar (1 : ZMod q) = S := by
        calc S * ZMod.stdAddChar 1
            = ∑ z : BasisIdx q, ZMod.stdAddChar (p ⬝ᵥ z) * ZMod.stdAddChar 1 :=
              Finset.sum_mul _ _ _
          _ = ∑ z : BasisIdx q, ZMod.stdAddChar (p ⬝ᵥ (z + z₁)) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [dotProduct_add, hpz₁, ZMod.stdAddChar.map_add_eq_mul]
          _ = S := Fintype.sum_equiv (Equiv.addRight z₁)
              (fun z ↦ ZMod.stdAddChar (p ⬝ᵥ (z + z₁)))
              (fun w ↦ ZMod.stdAddChar (p ⬝ᵥ w)) (fun _ ↦ rfl)
      have hmul : S * (1 - ZMod.stdAddChar (1 : ZMod q)) = 0 := by linear_combination -hshift
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr stdAddChar_one_ne_one.symm)
  · have hne : ((p, r) : PhaseSpace q) ≠ 0 := fun h ↦ hr (congrArg Prod.snd h)
    simp only [hne, ↓reduceIte, weylOp, Matrix.trace_smul, smul_eq_mul]
    have htr : (pauliZ p * pauliX r).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      change (Matrix.diagonal (fun w ↦ ZMod.stdAddChar (p ⬝ᵥ w)) * pauliX r) z z = 0
      rw [Matrix.diagonal_mul]
      dsimp only [pauliX]
      have hzr : z ≠ z + r := fun h ↦ hr (add_left_cancel (a := z) (by simpa using h.symm))
      simp [hzr]
    rw [htr, mul_zero]

/-- **Weyl trace orthogonality** (`FormalLargeQ.tex:1290-1298`, Lemma 11):
for all `v, v' ∈ 𝔽_q^3 ⊕ 𝔽_q^3`, `(1 / dim ℋ) Tr(W(v')† W(v)) = δ_{v', v}`. -/
theorem weylOp_trace_orthogonality {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (v' v : PhaseSpace q) :
    (Fintype.card (BasisIdx q) : ℂ)⁻¹ * ((weylOp v')ᴴ * weylOp v).trace =
      if v' = v then 1 else 0 := by
  have hdim : (Fintype.card (BasisIdx q) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [weylOp_conjTranspose hq, weylOp_mul hq, Matrix.trace_smul, smul_eq_mul, trace_weylOp]
  by_cases hvv : v' = v
  · subst hvv
    simp only [symplecticForm_neg_left, symplecticForm_self, neg_zero, mul_zero,
      ZMod.stdAddChar.map_zero_eq_one, neg_add_cancel, ↓reduceIte, one_mul]
    exact inv_mul_cancel₀ hdim
  · have hsub : -v' + v ≠ 0 := fun h ↦ hvv (neg_add_eq_zero.mp h)
    simp [hvv, hsub]

/-! ### Proposition 1: Point measurements (Section 4.3) -/

/-- Hermiticity of point-measurement projectors (`FormalLargeQ.tex:694`, Proposition 1):
`(A_a^u)† = A_a^u`. -/
theorem pointProj_conjTranspose {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (u : Point (ZMod q) 2) (a : ZMod q) :
    (pointProj u a)ᴴ = pointProj u a := by
  simp only [pointProj, conjTranspose_smul, conjTranspose_sum, star_inv₀, star_natCast,
    star_stdAddChar, neg_neg, weylOp_conjTranspose hq]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg (ZMod q))
    (fun s : ZMod q ↦ ZMod.stdAddChar (s * a) • weylOp (-(s • pointLabel u)))
    (fun t : ZMod q ↦ ZMod.stdAddChar (-(t * a)) • weylOp (t • pointLabel u))
    (fun s ↦ by simp [neg_mul, neg_smul])

/-- Orthogonality and idempotence of point-measurement projectors (`FormalLargeQ.tex:695`,
Proposition 1): `A_a^u A_b^u = δ_{a,b} A_a^u`. -/
theorem pointProj_mul_pointProj {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (u : Point (ZMod q) 2) (a b : ZMod q) :
    pointProj u a * pointProj u b = if a = b then pointProj u a else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  conv_lhs => rw [pointProj, pointProj, smul_mul_smul_comm, Finset.sum_mul]
  have hprod (s t : ZMod q) :
      (ZMod.stdAddChar (-(s * a)) • weylOp (s • pointLabel u)) *
        (ZMod.stdAddChar (-(t * b)) • weylOp (t • pointLabel u)) =
      (ZMod.stdAddChar (s * (b - a)) * ZMod.stdAddChar (-((s + t) * b))) •
        weylOp ((s + t) • pointLabel u) := by
    rw [smul_mul_smul_comm, weylOp_smul_pointLabel_mul hq, ← ZMod.stdAddChar.map_add_eq_mul,
      ← ZMod.stdAddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [Finset.mul_sum, hprod]
  have hswap :
      (∑ s : ZMod q, ∑ t : ZMod q,
        (ZMod.stdAddChar (s * (b - a)) * ZMod.stdAddChar (-((s + t) * b))) •
          weylOp ((s + t) • pointLabel u)) =
      ∑ s : ZMod q, ZMod.stdAddChar (s * (b - a)) •
        ∑ k : ZMod q, ZMod.stdAddChar (-(k * b)) • weylOp (k • pointLabel u) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft s)
      (fun t : ZMod q ↦
        (ZMod.stdAddChar (s * (b - a)) * ZMod.stdAddChar (-((s + t) * b))) •
          weylOp ((s + t) • pointLabel u))
      (fun k : ZMod q ↦
        ZMod.stdAddChar (s * (b - a)) •
          (ZMod.stdAddChar (-(k * b)) • weylOp (k • pointLabel u)))
      (fun _ ↦ by rw [smul_smul]; rfl)
  rw [hswap, ← Finset.sum_smul, sum_stdAddChar_mul (b - a)]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, ↓reduceIte, smul_smul, pointProj]
    congr 1
    field_simp
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    simp only [hba, hab, ↓reduceIte, zero_smul, smul_zero]

/-- Completeness of point-measurement projectors (`FormalLargeQ.tex:696`, Proposition 1):
`∑_{a ∈ 𝔽_q} A_a^u = I`. -/
theorem sum_pointProj {q : ℕ} [Fact q.Prime] (u : Point (ZMod q) 2) :
    (∑ a : ZMod q, pointProj u a) = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  simp only [pointProj, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner (t : ZMod q) :
      (∑ a : ZMod q, ZMod.stdAddChar (-(t * a)) • weylOp (t • pointLabel u)) =
        (if t = 0 then (q : ℂ) else 0) • weylOp (t • pointLabel u) := by
    rw [← Finset.sum_smul]
    congr 1
    have heq : (∑ a : ZMod q, ZMod.stdAddChar (-(t * a))) =
        ∑ a : ZMod q, ZMod.stdAddChar (a * (-t)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      ring
    rw [heq, sum_stdAddChar_mul (-t)]
    by_cases ht : t = 0
    · subst ht; simp
    · simp [ht, neg_eq_zero.not.mpr ht]
  simp_rw [hinner]
  rw [Finset.sum_eq_single 0]
  · simp [smul_smul, hq0]
  · intro t _ ht
    simp [ht]
  · intro h
    exact absurd (mem_univ _) h

/-- Any Hermitian idempotent matrix is positive semidefinite. -/
theorem posSemidef_of_hermitian_idempotent {n : Type*} [Fintype n]
    {P : Matrix n n ℂ} (hH : Pᴴ = P) (hI : P * P = P) : P.PosSemidef := by
  classical
  have hP : Pᴴ * P = P := by rw [hH, hI]
  rw [← hP]
  exact Matrix.posSemidef_conjTranspose_mul_self P

private theorem transpose_conjTranspose_eq_self {n : Type*} {P : Matrix n n ℂ}
    (hH : Pᴴ = P) : (Pᵀ)ᴴ = Pᵀ := by
  ext i j
  exact congrFun (congrFun (congrArg Matrix.transpose hH) i) j

/-- Alice's point projective measurement `A^{Alice, u} = {A_a^u}_{a ∈ 𝔽_q}` as a `Cslib.Quantum`
`POVM` (`FormalLargeQ.tex:688-698`, Proposition 1). -/
noncomputable def alicePointPOVM {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (u : Point (ZMod q) 2) : POVM (ZMod q) (BasisIdx q) where
  effect a := pointProj u a
  posSemidef a := posSemidef_of_hermitian_idempotent (pointProj_conjTranspose hq u a)
    (by simpa using pointProj_mul_pointProj hq u a a)
  sum_effect := sum_pointProj u

theorem alicePointPOVM_isProjective {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (u : Point (ZMod q) 2) : (alicePointPOVM hq u).toMeasurement.IsProjective := by
  intro a
  simpa [alicePointPOVM] using pointProj_mul_pointProj hq u a a

/-- Bob's transposed point projective measurement `A^{Bob, u} = {(A_a^u)ᵀ}_{a ∈ 𝔽_q}`
(`FormalLargeQ.tex:548`). -/
noncomputable def bobPointPOVM {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (u : Point (ZMod q) 2) : POVM (ZMod q) (BasisIdx q) where
  effect a := (pointProj u a)ᵀ
  posSemidef a := posSemidef_of_hermitian_idempotent
    (transpose_conjTranspose_eq_self (pointProj_conjTranspose hq u a))
    (by
      rw [← transpose_mul]
      simpa using congrArg Matrix.transpose (pointProj_mul_pointProj hq u a a))
  sum_effect := by rw [← transpose_sum, sum_pointProj, transpose_one]

theorem bobPointPOVM_isProjective {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (u : Point (ZMod q) 2) : (bobPointPOVM hq u).toMeasurement.IsProjective := by
  intro a
  simp only [POVM.toMeasurement_effect, bobPointPOVM, ← transpose_mul]
  simpa using congrArg Matrix.transpose (pointProj_mul_pointProj hq u a a)

/-! ### Section 4.4: Symplectic pairing, isotropy, and line projective measurements -/

/-- **Symplectic product of point labels** (`FormalLargeQ.tex:812-819`, Lemma 6):
`⟨w(x, y), w(x', y')⟩ = (x' - x)(y' - y)^2`. -/
theorem symplecticForm_pointLabel {q : ℕ} (u u' : Point (ZMod q) 2) :
    symplecticForm (pointLabel u) (pointLabel u') = (u' 0 - u 0) * (u' 1 - u 1) ^ 2 := by
  simp only [symplecticForm, pointLabel, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Every point label `w(u)` is nonzero (`FormalLargeQ.tex:852-855`). -/
theorem pointLabel_ne_zero {q : ℕ} [Fact q.Prime] (u : Point (ZMod q) 2) :
    pointLabel u ≠ 0 := by
  intro h
  have h1 : (pointLabel u).1 0 = 0 := by rw [h]; rfl
  simp only [pointLabel, Matrix.cons_val_zero] at h1
  exact one_ne_zero h1

/-- **Low-degree restriction to axis-parallel lines** (`FormalLargeQ.tex:776-785`):
for every axis-parallel line `ℓ ⊆ 𝔽_q^2` (`q` an odd prime) and every `λ ∈ S_ℓ^*`, the induced
line answer `h_λ^ℓ(u) = λ(w(u))` is a univariate polynomial on `ℓ` of degree at most `2`. -/
theorem inducedLineAnswer_hasDegree {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {ℓ : Finset (Point (ZMod q) 2)} (hℓ : IsAxisParallelLine 2 ℓ) (lam : LineDual ℓ) :
    LineHasDegree (inducedLineAnswer (ℓ := ℓ) lam) 2 := by
  have h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod hq)
  obtain ⟨u₀, i, rfl⟩ := isAxisParallelLine_iff.mp hℓ
  fin_cases i
  · -- Horizontal line (i = 0): affine in t, degree ≤ 1 ≤ 2
    let e₀ : Point (ZMod q) 2 := Pi.single (0 : Fin 2) 1
    have he₀0 : e₀ 0 = 1 := Pi.single_eq_same (0 : Fin 2) 1
    have he₀1 : e₀ 1 = 0 := Pi.single_eq_of_ne (by decide) 1
    let w₀ : lineLabelSubspace (linePoints u₀ e₀) :=
      ⟨pointLabel u₀, pointLabel_mem_lineLabelSubspace
        (by simpa [e₀] using mem_linePoints u₀ e₀ 0)⟩
    let w₁ : lineLabelSubspace (linePoints u₀ e₀) :=
      ⟨pointLabel (u₀ + (1 : ZMod q) • e₀),
        pointLabel_mem_lineLabelSubspace (mem_linePoints u₀ e₀ 1)⟩ - w₀
    let p : Polynomial (ZMod q) := Polynomial.C (lam w₀) + Polynomial.C (lam w₁) * Polynomial.X
    have hp : p.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp only [Polynomial.natDegree_C, zero_le, true_and, sup_le_iff]
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_X_le.trans (by decide))
    refine ⟨u₀, e₀, rfl, p, hp, fun t ↦ ?_⟩
    have hw : (⟨pointLabel (u₀ + t • e₀),
        pointLabel_mem_lineLabelSubspace (mem_linePoints u₀ e₀ t)⟩ :
        lineLabelSubspace (linePoints u₀ e₀)) = w₀ + t • w₁ := by
      apply Subtype.ext
      apply Prod.ext
      · rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
        refine ⟨?_, ?_, ?_, fun k ↦ nomatch k⟩
        · dsimp [w₀, w₁, pointLabel]; ring
        · dsimp [w₀, w₁, pointLabel]; rw [he₀1]; ring
        · dsimp [w₀, w₁, pointLabel]; rw [he₀1]; ring
      · rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
        refine ⟨?_, ?_, ?_, fun k ↦ nomatch k⟩
        · dsimp [w₀, w₁, pointLabel]; rw [he₀0, he₀1]; ring
        · dsimp [w₀, w₁, pointLabel]; rw [he₀0, he₀1]; ring
        · dsimp [w₀, w₁, pointLabel]; rw [he₀0]; ring
    change lam ⟨pointLabel (u₀ + t • e₀), _⟩ = p.eval t
    rw [hw, lam.map_add, lam.map_smul t w₁, smul_eq_mul]
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  · -- Vertical line (i = 1): quadratic in t, degree ≤ 2
    let e₁ : Point (ZMod q) 2 := Pi.single (1 : Fin 2) 1
    have he₁0 : e₁ 0 = 0 := Pi.single_eq_of_ne (by decide) 1
    have he₁1 : e₁ 1 = 1 := Pi.single_eq_same (1 : Fin 2) 1
    let p₀ : lineLabelSubspace (linePoints u₀ e₁) :=
      ⟨pointLabel u₀, pointLabel_mem_lineLabelSubspace
        (by simpa [e₁] using mem_linePoints u₀ e₁ 0)⟩
    let p_pos : lineLabelSubspace (linePoints u₀ e₁) :=
      ⟨pointLabel (u₀ + (1 : ZMod q) • e₁),
        pointLabel_mem_lineLabelSubspace (mem_linePoints u₀ e₁ 1)⟩
    let p_neg : lineLabelSubspace (linePoints u₀ e₁) :=
      ⟨pointLabel (u₀ + (-1 : ZMod q) • e₁),
        pointLabel_mem_lineLabelSubspace (mem_linePoints u₀ e₁ (-1))⟩
    let w₁ : lineLabelSubspace (linePoints u₀ e₁) := (2 : ZMod q)⁻¹ • (p_pos - p_neg)
    let w₂ : lineLabelSubspace (linePoints u₀ e₁) := (2 : ZMod q)⁻¹ • (p_pos + p_neg) - p₀
    let p : Polynomial (ZMod q) :=
      Polynomial.C (lam p₀) + Polynomial.C (lam w₁) * Polynomial.X +
        Polynomial.C (lam w₂) * Polynomial.X ^ 2
    have hp : p.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          (Polynomial.natDegree_X_le.trans (by decide))
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    refine ⟨u₀, e₁, rfl, p, hp, fun t ↦ ?_⟩
    have hw : (⟨pointLabel (u₀ + t • e₁),
        pointLabel_mem_lineLabelSubspace (mem_linePoints u₀ e₁ t)⟩ :
        lineLabelSubspace (linePoints u₀ e₁)) = p₀ + t • w₁ + (t ^ 2) • w₂ := by
      apply Subtype.ext
      apply Prod.ext
      · rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
        refine ⟨?_, ?_, ?_, fun k ↦ nomatch k⟩
        · dsimp [p₀, p_pos, p_neg, w₁, w₂, pointLabel]
          linear_combination -t ^ 2 * h2
        · dsimp [p₀, p_pos, p_neg, w₁, w₂, pointLabel]
          rw [he₁1]
          linear_combination (-t - t ^ 2 * u₀ 1) * h2
        · dsimp [p₀, p_pos, p_neg, w₁, w₂, pointLabel]
          rw [he₁1]
          linear_combination (-2 * u₀ 1 * t - t ^ 2 - t ^ 2 * u₀ 1 ^ 2) * h2
      · rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
        refine ⟨?_, ?_, ?_, fun k ↦ nomatch k⟩
        · dsimp [p₀, p_pos, p_neg, w₁, w₂, pointLabel]
          rw [he₁0, he₁1]
          linear_combination (-2 * u₀ 0 * u₀ 1 * t - u₀ 0 * t ^ 2 - t ^ 2 * u₀ 0 * u₀ 1 ^ 2) * h2
        · dsimp [p₀, p_pos, p_neg, w₁, w₂, pointLabel]
          rw [he₁0, he₁1]
          linear_combination (2 * u₀ 0 * t + 2 * t ^ 2 * u₀ 0 * u₀ 1) * h2
        · dsimp [p₀, p_pos, p_neg, w₁, w₂, pointLabel]
          rw [he₁0]
          linear_combination -t ^ 2 * u₀ 0 * h2
    change lam ⟨pointLabel (u₀ + t • e₁), _⟩ = p.eval t
    rw [hw, lam.map_add (p₀ + t • w₁) ((t ^ 2) • w₂), lam.map_add p₀ (t • w₁),
      lam.map_smul t w₁, lam.map_smul (t ^ 2) w₂, smul_eq_mul, smul_eq_mul]
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    ring

/-- Bundled degree-at-most-`2` line polynomial `h_λ^ℓ` associated to `λ ∈ S_ℓ^*`. -/
def inducedLinePoly {q : ℕ} [Fact q.Prime] (hq : Odd q) {ℓ : Finset (Point (ZMod q) 2)}
    (hℓ : IsAxisParallelLine 2 ℓ) (lam : LineDual ℓ) : LinePoly (ZMod q) ℓ 2 where
  toFun := inducedLineAnswer lam
  hasDegree := inducedLineAnswer_hasDegree hq hℓ lam

theorem inducedLinePoly_toFun {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {ℓ : Finset (Point (ZMod q) 2)} (hℓ : IsAxisParallelLine 2 ℓ) (lam : LineDual ℓ) :
    (inducedLinePoly hq hℓ lam).toFun = inducedLineAnswer lam := by
  rfl

/-- **Isotropy of the line-label space** (`FormalLargeQ.tex:872-880`, Lemma 7, part 1):
for every axis-parallel line `ℓ`, `⟨v, v'⟩ = 0` for all `v, v' ∈ S_ℓ`. -/
theorem lineLabelSubspace_isotropic {q : ℕ} [Fact q.Prime] {ℓ : Finset (Point (ZMod q) 2)}
    (hℓ : IsAxisParallelLine 2 ℓ) {v v' : PhaseSpace q}
    (hv : v ∈ lineLabelSubspace ℓ) (hv' : v' ∈ lineLabelSubspace ℓ) :
    symplecticForm v v' = 0 := by
  have hgen : ∀ u ∈ ℓ, ∀ u' ∈ ℓ, symplecticForm (pointLabel u) (pointLabel u') = 0 := by
    obtain ⟨u₀, i, rfl⟩ := isAxisParallelLine_iff.mp hℓ
    intro u hu u' hu'
    obtain ⟨t, -, rfl⟩ := mem_image.mp hu
    obtain ⟨t', -, rfl⟩ := mem_image.mp hu'
    rw [symplecticForm_pointLabel]
    fin_cases i
    · let e₀ : Point (ZMod q) 2 := Pi.single (0 : Fin 2) 1
      have he₀1 : e₀ 1 = 0 := Pi.single_eq_of_ne (by decide) 1
      have hy : (u₀ + t' • e₀) 1 - (u₀ + t • e₀) 1 = 0 := by
        simp [he₀1]
      change (_ - _) * ((u₀ + t' • e₀) 1 - (u₀ + t • e₀) 1) ^ 2 = 0
      rw [hy]; ring
    · let e₁ : Point (ZMod q) 2 := Pi.single (1 : Fin 2) 1
      have he₁0 : e₁ 0 = 0 := Pi.single_eq_of_ne (by decide) 1
      have hx : (u₀ + t' • e₁) 0 - (u₀ + t • e₁) 0 = 0 := by
        simp [he₁0]
      change ((u₀ + t' • e₁) 0 - (u₀ + t • e₁) 0) * _ = 0
      rw [hx, zero_mul]
  unfold lineLabelSubspace at hv hv'
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨u, hu, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv'
    · rintro _ ⟨u', hu', rfl⟩
      exact hgen u hu u' hu'
    · exact symplecticForm_zero_right _
    · intro y₁ y₂ _ _ hy₁ hy₂
      rw [symplecticForm_add_right, hy₁, hy₂, add_zero]
    · intro c y _ hy
      rw [symplecticForm_smul_right, hy, mul_zero]
  · exact symplecticForm_zero_left _
  · intro x₁ x₂ _ _ hx₁ hx₂
    rw [symplecticForm_add_left, hx₁, hx₂, add_zero]
  · intro c x _ hx
    rw [symplecticForm_smul_left, hx, mul_zero]

/-- **Weyl homomorphic property on `S_ℓ`** (`FormalLargeQ.tex:880-885`, Lemma 7, part 2):
for every axis-parallel line `ℓ` and all `v, v' ∈ S_ℓ`, `W(v) W(v') = W(v + v')`. -/
theorem weylOp_mul_of_mem_lineLabelSubspace {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {ℓ : Finset (Point (ZMod q) 2)} (hℓ : IsAxisParallelLine 2 ℓ)
    {v v' : PhaseSpace q} (hv : v ∈ lineLabelSubspace ℓ) (hv' : v' ∈ lineLabelSubspace ℓ) :
    weylOp v * weylOp v' = weylOp (v + v') := by
  rw [weylOp_mul hq, lineLabelSubspace_isotropic hℓ hv hv', mul_zero,
    ZMod.stdAddChar.map_zero_eq_one, one_smul]

/-- Cardinality of `S_ℓ^*` equals cardinality of `S_ℓ`. -/
theorem natCard_lineDual {q : ℕ} [Fact q.Prime] (ℓ : Finset (Point (ZMod q) 2)) :
    Nat.card (LineDual ℓ) = Nat.card (lineLabelSubspace ℓ) := by
  let b := Module.Basis.ofVectorSpace (ZMod q) (lineLabelSubspace ℓ)
  have e₁ : lineLabelSubspace ℓ ≃ₗ[ZMod q] (_ → ZMod q) := b.equivFun
  have e₂ : (_ → ZMod q) ≃ₗ[ZMod q] LineDual ℓ := b.constr (ZMod q)
  exact (Nat.card_congr (e₁.trans e₂).toEquiv).symm

/-- **Character orthogonality on `S_ℓ`, primal sum** (`FormalLargeQ.tex:906-914`, Lemma 8):
`∑_{v ∈ S_ℓ} ω^{ν(v)}` equals `|S_ℓ|` if `ν = 0` and `0` if `ν ≠ 0`. -/
theorem sum_lineSubspace_stdAddChar {q : ℕ} [Fact q.Prime] {ℓ : Finset (Point (ZMod q) 2)}
    [DecidableEq (LineDual ℓ)] (nu : LineDual ℓ) :
    (∑ v ∈ lineSubspaceFinset ℓ, ZMod.stdAddChar (nu v)) =
      if nu = 0 then (Nat.card (lineLabelSubspace ℓ) : ℂ) else 0 := by
  classical
  have hcard : (lineSubspaceFinset ℓ).card = Nat.card (lineLabelSubspace ℓ) := by
    rw [Nat.card_eq_fintype_card]
    refine Finset.card_eq_of_equiv_fintype ⟨fun x ↦ x.val, fun x ↦ ⟨x, mem_lineSubspaceFinset x⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  by_cases hnu : nu = 0
  · subst hnu
    simp [hcard]
  · simp only [hnu, ↓reduceIte]
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : lineLabelSubspace ℓ, nu v₀ ≠ 0 := by
      by_contra! hall
      exact hnu (LinearMap.ext hall)
    let v₁ : lineLabelSubspace ℓ := (nu v₀)⁻¹ • v₀
    have hv₁ : nu v₁ = 1 := by
      simp [v₁, inv_mul_cancel₀ hv₀]
    set S : ℂ := ∑ v ∈ lineSubspaceFinset ℓ, ZMod.stdAddChar (nu v)
    have hshift : S * ZMod.stdAddChar (1 : ZMod q) = S := by
      calc S * ZMod.stdAddChar 1
          = ∑ v ∈ lineSubspaceFinset ℓ, ZMod.stdAddChar (nu v) * ZMod.stdAddChar 1 :=
            Finset.sum_mul _ _ _
        _ = ∑ v ∈ lineSubspaceFinset ℓ, ZMod.stdAddChar (nu (v + v₁)) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [map_add, hv₁, ZMod.stdAddChar.map_add_eq_mul]
        _ = S := Finset.sum_equiv (Equiv.addRight v₁) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    have hmul : S * (1 - ZMod.stdAddChar (1 : ZMod q)) = 0 := by linear_combination -hshift
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr stdAddChar_one_ne_one.symm)

/-- **Character orthogonality on `S_ℓ`, dual sum** (`FormalLargeQ.tex:915-924`, Lemma 8):
`∑_{λ ∈ S_ℓ^*} ω^{λ(v)}` equals `|S_ℓ|` if `v = 0` and `0` if `v ≠ 0`. -/
theorem sum_lineDual_stdAddChar {q : ℕ} [Fact q.Prime] {ℓ : Finset (Point (ZMod q) 2)}
    (v : lineLabelSubspace ℓ) :
    (∑ lam ∈ lineDualFinset ℓ, ZMod.stdAddChar (lam v)) =
      if v = 0 then (Nat.card (lineLabelSubspace ℓ) : ℂ) else 0 := by
  classical
  have : Finite (LineDual ℓ) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let ftype : Fintype (LineDual ℓ) := Fintype.ofFinite _
  have hcard : (lineDualFinset ℓ).card = Nat.card (lineLabelSubspace ℓ) := by
    rw [← natCard_lineDual ℓ, @Nat.card_eq_fintype_card _ ftype]
    exact @Finset.card_eq_of_equiv_fintype _ _ (lineDualFinset ℓ) ftype
      ⟨fun x ↦ x.val, fun x ↦ ⟨x, mem_lineDualFinset x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  by_cases hv : v = 0
  · subst hv
    simp [hcard]
  · simp only [hv, ↓reduceIte]
    let b := Module.Basis.ofVectorSpace (ZMod q) (lineLabelSubspace ℓ)
    have hrepr : b.equivFun v ≠ 0 := fun h0 ↦ hv (b.equivFun.injective (by simpa using h0))
    obtain ⟨idx, hidx⟩ : ∃ idx, b.equivFun v idx ≠ 0 := Function.ne_iff.mp hrepr
    let lam₁ : LineDual ℓ := (b.equivFun v idx)⁻¹ • b.coord idx
    have hlam₁ : lam₁ v = 1 := by
      change (b.equivFun v idx)⁻¹ * (b.equivFun v idx) = 1
      exact inv_mul_cancel₀ hidx
    set S : ℂ := ∑ lam ∈ lineDualFinset ℓ, ZMod.stdAddChar (lam v)
    have hshift : S * ZMod.stdAddChar (1 : ZMod q) = S := by
      calc S * ZMod.stdAddChar 1
          = ∑ lam ∈ lineDualFinset ℓ, ZMod.stdAddChar (lam v) * ZMod.stdAddChar 1 :=
            Finset.sum_mul _ _ _
        _ = ∑ lam ∈ lineDualFinset ℓ, ZMod.stdAddChar ((lam + lam₁) v) := by
            refine Finset.sum_congr rfl fun lam _ ↦ ?_
            rw [LinearMap.add_apply, hlam₁, ZMod.stdAddChar.map_add_eq_mul]
        _ = S := Finset.sum_equiv (Equiv.addRight lam₁) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    have hmul : S * (1 - ZMod.stdAddChar (1 : ZMod q)) = 0 := by linear_combination -hshift
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr stdAddChar_one_ne_one.symm)

/-! ### Proposition 2: Line measurements and the constructed strategy -/

/-- Hermiticity of `P_λ^ℓ` (`FormalLargeQ.tex:1011`, Proposition 2). -/
theorem lineDualProj_conjTranspose {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (ℓ : Finset (Point (ZMod q) 2)) (lam : LineDual ℓ) :
    (lineDualProj ℓ lam)ᴴ = lineDualProj ℓ lam := by
  simp only [lineDualProj, conjTranspose_smul, conjTranspose_sum, star_inv₀, star_natCast,
    star_stdAddChar, neg_neg, weylOp_conjTranspose hq]
  congr 1
  refine Finset.sum_equiv (Equiv.neg (lineLabelSubspace ℓ)) (fun _ ↦ by simp) fun v _ ↦ ?_
  simp

/-- Orthogonality and idempotence of `P_λ^ℓ` (`FormalLargeQ.tex:1012-1013`, Proposition 2):
`P_λ^ℓ P_μ^ℓ = δ_{λ,μ} P_λ^ℓ`. -/
theorem lineDualProj_mul_lineDualProj {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {ℓ : Finset (Point (ZMod q) 2)} [DecidableEq (LineDual ℓ)]
    (hℓ : IsAxisParallelLine 2 ℓ) (lam mu : LineDual ℓ) :
    lineDualProj ℓ lam * lineDualProj ℓ mu = if lam = mu then lineDualProj ℓ lam else 0 := by
  have hcard0 : (Nat.card (lineLabelSubspace ℓ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  conv_lhs => rw [lineDualProj, lineDualProj, smul_mul_smul_comm, Finset.sum_mul]
  have hprod (v v' : lineLabelSubspace ℓ) :
      (ZMod.stdAddChar (-lam v) • weylOp v.val) * (ZMod.stdAddChar (-mu v') • weylOp v'.val) =
        (ZMod.stdAddChar ((mu - lam) v) * ZMod.stdAddChar (-mu (v + v'))) •
          weylOp (v + v').val := by
    rw [smul_mul_smul_comm, weylOp_mul_of_mem_lineLabelSubspace hq hℓ v.property v'.property,
      ← ZMod.stdAddChar.map_add_eq_mul, ← ZMod.stdAddChar.map_add_eq_mul]
    congr 2
    simp only [LinearMap.sub_apply, map_add]
    ring
  simp_rw [Finset.mul_sum, hprod]
  have hswap :
      (∑ v ∈ lineSubspaceFinset ℓ, ∑ v' ∈ lineSubspaceFinset ℓ,
        (ZMod.stdAddChar ((mu - lam) v) * ZMod.stdAddChar (-mu (v + v'))) •
          weylOp (v + v').val) =
      ∑ v ∈ lineSubspaceFinset ℓ, ZMod.stdAddChar ((mu - lam) v) •
        ∑ z ∈ lineSubspaceFinset ℓ, ZMod.stdAddChar (-mu z) • weylOp z.val := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_equiv (Equiv.addLeft v) (fun _ ↦ by simp) fun v' _ ↦ ?_
    rw [smul_smul]
    rfl
  rw [hswap, ← Finset.sum_smul, sum_lineSubspace_stdAddChar (mu - lam)]
  by_cases hlm : lam = mu
  · subst hlm
    simp only [sub_self, ↓reduceIte, smul_smul, lineDualProj]
    congr 1
    field_simp
  · have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlm)
    simp only [hsub, hlm, ↓reduceIte, zero_smul, smul_zero]

/-- Completeness of `P_λ^ℓ` (`FormalLargeQ.tex:1014`, Proposition 2):
`∑_{λ ∈ S_ℓ^*} P_λ^ℓ = I`. -/
theorem sum_lineDualProj {q : ℕ} [Fact q.Prime] (ℓ : Finset (Point (ZMod q) 2)) :
    (∑ lam ∈ lineDualFinset ℓ, lineDualProj ℓ lam) = 1 := by
  have hcard0 : (Nat.card (lineLabelSubspace ℓ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [lineDualProj, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner (v : lineLabelSubspace ℓ) :
      (∑ lam ∈ lineDualFinset ℓ, ZMod.stdAddChar (-lam v) • weylOp v.val) =
        (if v = 0 then (Nat.card (lineLabelSubspace ℓ) : ℂ) else 0) • weylOp v.val := by
    rw [← Finset.sum_smul]
    congr 1
    have heq : (∑ lam ∈ lineDualFinset ℓ, ZMod.stdAddChar (-lam v)) =
        ∑ lam ∈ lineDualFinset ℓ, ZMod.stdAddChar (lam (-v)) := by
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      congr 1
      exact (map_neg lam v).symm
    rw [heq, sum_lineDual_stdAddChar (-v)]
    by_cases hv : v = 0
    · subst hv; simp
    · simp [hv, neg_eq_zero.not.mpr hv]
  simp_rw [hinner]
  rw [Finset.sum_eq_single 0]
  · simp [smul_smul, hcard0]
  · intro v _ hv
    simp [hv]
  · intro h
    exact absurd (mem_lineSubspaceFinset 0) h

/-- Hermiticity of grouped line projectors `B_g^ℓ` (`FormalLargeQ.tex:1016-1019`, Proposition 2). -/
theorem lineProj_conjTranspose {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {ℓ : Finset (Point (ZMod q) 2)} (g : ↥ℓ → ZMod q) :
    (lineProj g)ᴴ = lineProj g := by
  simp only [lineProj, conjTranspose_sum, lineDualProj_conjTranspose hq]

/-- Orthogonality and idempotence of grouped line projectors `B_g^ℓ` (`FormalLargeQ.tex:1016-1019`,
Proposition 2). -/
theorem lineProj_mul_lineProj {q : ℕ} [Fact q.Prime] (hq : Odd q)
    {ℓ : Finset (Point (ZMod q) 2)} (hℓ : IsAxisParallelLine 2 ℓ) (g g' : ↥ℓ → ZMod q) :
    lineProj g * lineProj g' = if g = g' then lineProj g else 0 := by
  classical
  simp only [lineProj, Finset.sum_mul, Finset.mul_sum, lineDualProj_mul_lineDualProj hq hℓ]
  by_cases hgg : g = g'
  · subst hgg
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    rw [Finset.sum_eq_single lam]
    · simp
    · intro mu _ hmu
      simp only [ite_eq_right_iff]
      intro hml
      exact absurd hml hmu
    · intro hnot
      exact absurd hlam hnot
  · simp only [hgg, ↓reduceIte]
    refine Finset.sum_eq_zero fun mu hmu ↦ Finset.sum_eq_zero fun lam hlam ↦ ?_
    simp only [ite_eq_right_iff]
    intro hml
    subst hml
    exact absurd ((Finset.mem_filter.mp hmu).2.symm.trans (Finset.mem_filter.mp hlam).2)
      (Ne.symm hgg)

/-- Completeness of grouped line projectors `B_g^ℓ` over degree-at-most-`2` line polynomials
(`FormalLargeQ.tex:1016-1019`, Proposition 2). -/
theorem sum_lineProj {q : ℕ} [Fact q.Prime] (hq : Odd q) {ℓ : Finset (Point (ZMod q) 2)}
    (hℓ : IsAxisParallelLine 2 ℓ) :
    (∑ g : LinePoly (ZMod q) ℓ 2, lineProj g.toFun) = 1 := by
  have hpart :
      (∑ g : LinePoly (ZMod q) ℓ 2,
        ∑ lam ∈ lineDualFinset ℓ with inducedLinePoly hq hℓ lam = g, lineDualProj ℓ lam) =
      ∑ lam ∈ lineDualFinset ℓ, lineDualProj ℓ lam :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hfilter (g : LinePoly (ZMod q) ℓ 2) :
      lineProj g.toFun =
        ∑ lam ∈ lineDualFinset ℓ with inducedLinePoly hq hℓ lam = g, lineDualProj ℓ lam := by
    simp only [lineProj]
    refine Finset.sum_congr (by ext lam; simp [LinePoly.ext_iff, inducedLinePoly]) fun _ _ ↦ rfl
  simp_rw [hfilter]
  exact hpart.trans (sum_lineDualProj ℓ)

/-- Alice's grouped line projective measurement `B^{Alice, ℓ} = {B_g^ℓ}_{deg(g) ≤ 2}` as a
`Cslib.Quantum` `POVM` (`FormalLargeQ.tex:804-805, 1005-1020`, Proposition 2). -/
noncomputable def aliceLinePOVM {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (ℓ : AxisParallelLine (ZMod q) 2) : POVM (LinePoly (ZMod q) ℓ.points 2) (BasisIdx q) where
  effect g := lineProj g.toFun
  posSemidef g := posSemidef_of_hermitian_idempotent (lineProj_conjTranspose hq g.toFun)
    (by simpa using lineProj_mul_lineProj hq ℓ.isAxisParallel g.toFun g.toFun)
  sum_effect := sum_lineProj hq ℓ.isAxisParallel

theorem aliceLinePOVM_isProjective {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (ℓ : AxisParallelLine (ZMod q) 2) : (aliceLinePOVM hq ℓ).toMeasurement.IsProjective := by
  intro g
  simpa [aliceLinePOVM] using lineProj_mul_lineProj hq ℓ.isAxisParallel g.toFun g.toFun

/-- Bob's transposed grouped line projective measurement `B^{Bob, ℓ} = {(B_g^ℓ)ᵀ}_{deg(g) ≤ 2}`
(`FormalLargeQ.tex:804-805`). -/
noncomputable def bobLinePOVM {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (ℓ : AxisParallelLine (ZMod q) 2) : POVM (LinePoly (ZMod q) ℓ.points 2) (BasisIdx q) where
  effect g := (lineProj g.toFun)ᵀ
  posSemidef g := posSemidef_of_hermitian_idempotent
    (transpose_conjTranspose_eq_self (lineProj_conjTranspose hq g.toFun))
    (by
      rw [← transpose_mul]
      simpa using congrArg Matrix.transpose
        (lineProj_mul_lineProj hq ℓ.isAxisParallel g.toFun g.toFun))
  sum_effect := by rw [← transpose_sum, sum_lineProj hq ℓ.isAxisParallel, transpose_one]

theorem bobLinePOVM_isProjective {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (ℓ : AxisParallelLine (ZMod q) 2) : (bobLinePOVM hq ℓ).toMeasurement.IsProjective := by
  intro g
  simp only [POVM.toMeasurement_effect, bobLinePOVM, ← transpose_mul]
  simpa using congrArg Matrix.transpose
    (lineProj_mul_lineProj hq ℓ.isAxisParallel g.toFun g.toFun)

/-- The constructed two-prover projective strategy
`(ℋ, |Φ⟩, A^{Alice}, B^{Alice}, A^{Bob}, B^{Bob})` for the `(m, d) = (2, 2)` reduced
low-individual-degree test over `𝔽_q^2` (`FormalLargeQ.tex`, Section 4). -/
noncomputable def constructedStrategy (q : ℕ) [Fact q.Prime] (hq : Odd q) :
    ProjectiveStrategy (ZMod q) 2 2 (BasisIdx q) (BasisIdx q) where
  state := maxEntangledState q
  norm_state := Cslib.Quantum.norm_maxEntangled
  alicePoint := alicePointPOVM hq
  alicePoint_isProjective := alicePointPOVM_isProjective hq
  aliceLine := aliceLinePOVM hq
  aliceLine_isProjective := aliceLinePOVM_isProjective hq
  bobPoint := bobPointPOVM hq
  bobPoint_isProjective := bobPointPOVM_isProjective hq
  bobLine := bobLinePOVM hq
  bobLine_isProjective := bobLinePOVM_isProjective hq

@[simp]
theorem constructedStrategy_state {q : ℕ} [Fact q.Prime] (hq : Odd q) :
    (constructedStrategy q hq).state = maxEntangledState q := by rfl

@[simp]
theorem constructedStrategy_alicePoint_effect {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (u : Point (ZMod q) 2) (a : ZMod q) :
    ((constructedStrategy q hq).alicePoint u).effect a = pointProj u a := by rfl

@[simp]
theorem constructedStrategy_bobPoint_effect {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (u : Point (ZMod q) 2) (a : ZMod q) :
    ((constructedStrategy q hq).bobPoint u).effect a = (pointProj u a)ᵀ := by rfl

@[simp]
theorem constructedStrategy_aliceLine_effect {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (ℓ : AxisParallelLine (ZMod q) 2) (g : LinePoly (ZMod q) ℓ.points 2) :
    ((constructedStrategy q hq).aliceLine ℓ).effect g = lineProj g.toFun := by rfl

@[simp]
theorem constructedStrategy_bobLine_effect {q : ℕ} [Fact q.Prime] (hq : Odd q)
    (ℓ : AxisParallelLine (ZMod q) 2) (g : LinePoly (ZMod q) ℓ.points 2) :
    ((constructedStrategy q hq).bobLine ℓ).effect g = (lineProj g.toFun)ᵀ := by rfl

end Papers.arxiv_2609_12346
