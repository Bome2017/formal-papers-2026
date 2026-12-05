module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter DelMastro, Daniel Appelö, Yingda
   Cheng, "Completely Positive and Trace Preserving Schemes with Tensor Train Compression for
   the Lindblad Equation", arXiv:2605.01494 (v1), https://arxiv.org/abs/2605.01494v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import Papers.arxiv_2605_01494.QuantumModels

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Qudit-Resonator Chain Operators, Kerr Hamiltonians, and Three-Site Embeddings

This module formalizes the bosonic operator algebra, rotating-frame device and control
Hamiltonians, Lindblad jump operators, and three-site embedding algebra for the multi-level
qudit-resonator chain benchmark from DelMastro, Appelö, and Cheng, *Completely Positive and Trace
Preserving Schemes with Tensor Train Compression for the Lindblad Equation* (`arXiv:2605.01494v1`,
Section 6.3 and Appendix E), under standard Lean axioms.

## Main declarations

* 11-site chain dimensions and truncated bosonic operators (reusing canonical
  `QuantumInformation.bosonAnnihilate`, `bosonNumber`, `bosonSelfKerr`): `quditResChainDims`,
  `conjTranspose_bosonAnnihilate_mul_self`, `conjTranspose_sq_bosonAnnihilate_mul_sq`,
  `siteLoweringOp`.
* Rotating-frame device/control Hamiltonians and Lindblad jump operators:
  `quditResDeviceHamiltonian`, `isHermitian_quditResDeviceHamiltonian`, `piecewiseMidpointTime`,
  `quditResControlHamiltonian`, `isHermitian_quditResControlHamiltonian`, `quditResDecayJumpOp`,
  `quditResDephaseJumpOp`.
* Three-site Kerr blocks and adjacent-triple operator embeddings: `quditResCrossKerrBlock`,
  `quditResSelfKerrBlock`, `commute_quditResCrossKerrBlock`, `adjTripleMatrix`,
  `adjTripleMatrix_mul_same`, `adjTripleMatrix_pow`, `adjTripleMatrix_mem_unitaryGroup`,
  `schrodingerFlow_adjTripleMatrix`, `commute_adjTripleMatrix_of_disjoint`,
  `adjTripleMatrix_mulVec_single`, `threeSiteTensor`, `threeSiteTensor_mul`,
  `threeSiteCrossKerrLocal`, `threeSiteSelfKerrLocal`, `quditResCrossKerrBlock_eq_adjTripleMatrix`,
  `quditResSelfKerrBlock_eq_adjTripleMatrix`, `commute_quditResCrossKerrBlock_of_dist`,
  `commute_quditResSelfKerr_add_crossKerr_of_dist`.

## Source correspondence

* Section 6.3 (`main.tex`, lines 1040–1160, Eqs. (6.12)–(6.15)) & Appendix E (`supplement.tex`,
  lines 223–288, Eqs. (E.1)–(E.9) and unnumbered $H_{CK}^{(r)}$ / 3-site
  displays):
  `quditResChainDims`, `conjTranspose_bosonAnnihilate_mul_self`,
  `conjTranspose_sq_bosonAnnihilate_mul_sq`, `quditResDeviceHamiltonian`,
  `quditResControlHamiltonian`, `piecewiseMidpointTime`, `quditResDecayJumpOp`,
  `quditResDephaseJumpOp`, `quditResCrossKerrBlock`, `quditResSelfKerrBlock`, `adjTripleMatrix`,
  `commute_quditResCrossKerrBlock_of_dist`, `commute_quditResSelfKerr_add_crossKerr_of_dist`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` §4 for Eqs. (E.5)–(E.7)).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder
open QuantumInformation (bosonAnnihilate bosonCreate bosonCreate_def bosonNumber bosonNumber_def
  bosonNumber_eq_diagonal bosonNumber_isHermitian bosonSelfKerr bosonSelfKerr_def
  bosonSelfKerr_eq_diagonal)

namespace Papers.arxiv_2605_01494

/-- Alternating 11-site qudit-resonator chain local dimensions: 6 four-level qudits at even indices
and 5 ten-level resonators at odd indices (`4^6 * 10^5 = 409600000`). -/
def quditResChainDims (k : Fin 11) : ℕ :=
  match k.1 with
  | 1 | 3 | 5 | 7 | 9 => 10
  | _ => 4

noncomputable section

section QuditResonatorOps

/-- Number-operator identity `(bosonAnnihilate m)ᴴ * bosonAnnihilate m = bosonNumber m`. -/
theorem conjTranspose_bosonAnnihilate_mul_self (m : ℕ) :
    (bosonAnnihilate m)ᴴ * bosonAnnihilate m = bosonNumber m := by
  rw [← bosonCreate_def, ← bosonNumber_def]

/-- Self-Kerr quartic identity
`((bosonAnnihilate m)ᴴ) ^ 2 * (bosonAnnihilate m) ^ 2 = bosonSelfKerr m`. -/
theorem conjTranspose_sq_bosonAnnihilate_mul_sq (m : ℕ) :
    ((bosonAnnihilate m)ᴴ) ^ 2 * (bosonAnnihilate m) ^ 2 = bosonSelfKerr m := by
  rw [sq, sq, ← bosonCreate_def, bosonSelfKerr_def]
  simp only [Matrix.mul_assoc]

/-- Composite lowering operator `a_q = I ⊗ ⋯ ⊗ bosonAnnihilate (n q) ⊗ ⋯ ⊗ I` at site `q`. -/
def siteLoweringOp {d : ℕ} (n : Fin d → ℕ) (q : Fin d) :
    Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  singleSiteMatrix n q (bosonAnnihilate (n q))

/-- Definitional expansion of `siteLoweringOp`. -/
theorem siteLoweringOp_def {d : ℕ} (n : Fin d → ℕ) (q : Fin d) :
    siteLoweringOp n q = singleSiteMatrix n q (bosonAnnihilate (n q)) :=
  rfl

/-- Rotating-frame device Hamiltonian
`H_d = ∑_q ((ω_q - ω_q^{\mathrm{rot}}) a_q† a_q - (ξ_q / 2) (a_q†)^2 a_q^2)
       - ∑_{(p,q)} ξ_{pq} a_p† a_p a_q† a_q`. -/
def quditResDeviceHamiltonian {d : ℕ} (n : Fin d → ℕ)
    (ω ωRot ξSelf : Fin d → ℝ) (edges : List (Fin d × Fin d)) (ξCross : Fin d → Fin d → ℝ) :
    Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  (∑ q : Fin d,
    (((ω q - ωRot q : ℝ) : ℂ) • ((siteLoweringOp n q)ᴴ * siteLoweringOp n q) -
      ((ξSelf q / 2 : ℝ) : ℂ) •
        (((siteLoweringOp n q)ᴴ) ^ 2 * (siteLoweringOp n q) ^ 2))) -
  (edges.map fun pq ↦
    ((ξCross pq.1 pq.2 : ℝ) : ℂ) •
      (((siteLoweringOp n pq.1)ᴴ * siteLoweringOp n pq.1) *
        ((siteLoweringOp n pq.2)ᴴ * siteLoweringOp n pq.2))).sum

/-- Definitional expansion of `quditResDeviceHamiltonian`. -/
theorem quditResDeviceHamiltonian_def {d : ℕ} (n : Fin d → ℕ)
    (ω ωRot ξSelf : Fin d → ℝ) (edges : List (Fin d × Fin d)) (ξCross : Fin d → Fin d → ℝ) :
    quditResDeviceHamiltonian n ω ωRot ξSelf edges ξCross =
      (∑ q : Fin d,
        (((ω q - ωRot q : ℝ) : ℂ) • ((siteLoweringOp n q)ᴴ * siteLoweringOp n q) -
          ((ξSelf q / 2 : ℝ) : ℂ) •
            (((siteLoweringOp n q)ᴴ) ^ 2 * (siteLoweringOp n q) ^ 2))) -
      (edges.map fun pq ↦
        ((ξCross pq.1 pq.2 : ℝ) : ℂ) •
          (((siteLoweringOp n pq.1)ᴴ * siteLoweringOp n pq.1) *
            ((siteLoweringOp n pq.2)ᴴ * siteLoweringOp n pq.2))).sum :=
  rfl

/-- Hermiticity of `quditResDeviceHamiltonian`. -/
theorem isHermitian_quditResDeviceHamiltonian {d : ℕ} (n : Fin d → ℕ)
    (ω ωRot ξSelf : Fin d → ℝ) (edges : List (Fin d × Fin d)) (ξCross : Fin d → Fin d → ℝ) :
    (quditResDeviceHamiltonian n ω ωRot ξSelf edges ξCross).IsHermitian := by
  have hnum (q : Fin d) : ((siteLoweringOp n q)ᴴ * siteLoweringOp n q).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_self _
  have hkerr (q : Fin d) :
      (((siteLoweringOp n q)ᴴ) ^ 2 * (siteLoweringOp n q) ^ 2).IsHermitian := by
    rw [sq, sq, ← Matrix.conjTranspose_mul]
    exact Matrix.isHermitian_conjTranspose_mul_self _
  have hedge (pq : Fin d × Fin d) :
      (((ξCross pq.1 pq.2 : ℝ) : ℂ) •
        (((siteLoweringOp n pq.1)ᴴ * siteLoweringOp n pq.1) *
          ((siteLoweringOp n pq.2)ᴴ * siteLoweringOp n pq.2))).IsHermitian := by
    let n1 := (siteLoweringOp n pq.1)ᴴ * siteLoweringOp n pq.1
    let n2 := (siteLoweringOp n pq.2)ᴴ * siteLoweringOp n pq.2
    have hcomm : n2 * n1 = n1 * n2 := by
      by_cases h : pq.1 = pq.2
      · simp only [n1, n2, h]
      · simp only [n1, n2, siteLoweringOp, singleSiteMatrix_conjTranspose,
          singleSiteMatrix_mul_same]
        exact (commute_singleSiteMatrix_of_ne n h _ _).symm.eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, (hnum pq.1).eq, (hnum pq.2).eq]
    exact congrArg (((ξCross pq.1 pq.2 : ℝ) : ℂ) • ·) hcomm
  have h1 : (∑ q : Fin d,
      (((ω q - ωRot q : ℝ) : ℂ) • ((siteLoweringOp n q)ᴴ * siteLoweringOp n q) -
        ((ξSelf q / 2 : ℝ) : ℂ) •
          (((siteLoweringOp n q)ᴴ) ^ 2 * (siteLoweringOp n q) ^ 2))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, RCLike.star_def,
      Complex.conj_ofReal, (hnum q).eq, (hkerr q).eq]
  have h2 : (edges.map fun pq ↦
      ((ξCross pq.1 pq.2 : ℝ) : ℂ) •
        (((siteLoweringOp n pq.1)ᴴ * siteLoweringOp n pq.1) *
          ((siteLoweringOp n pq.2)ᴴ * siteLoweringOp n pq.2))).sum.IsHermitian := by
    induction edges with
    | nil => simp [Matrix.isHermitian_zero]
    | cons pq rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hedge pq).add ih
  exact h1.sub h2

/-- Piecewise-constant midpoint time selector `T(t) = ⌊t / T_signal⌋ * T_signal + T_signal / 2`. -/
def piecewiseMidpointTime (T_signal t : ℝ) : ℝ :=
  (Int.floor (t / T_signal) : ℝ) * T_signal + T_signal / 2

/-- Time-dependent control Hamiltonian `H_c(t) = ∑_q (d_q(t) a_q + conj(d_q(t)) a_q†)`. -/
def quditResControlHamiltonian {d : ℕ} (n : Fin d → ℕ) (ctrl : Fin d → ℂ) :
    Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  ∑ q : Fin d, (ctrl q • siteLoweringOp n q + star (ctrl q) • (siteLoweringOp n q)ᴴ)

/-- Definitional expansion of `quditResControlHamiltonian`. -/
theorem quditResControlHamiltonian_def {d : ℕ} (n : Fin d → ℕ) (ctrl : Fin d → ℂ) :
    quditResControlHamiltonian n ctrl =
      ∑ q : Fin d, (ctrl q • siteLoweringOp n q + star (ctrl q) • (siteLoweringOp n q)ᴴ) :=
  rfl

/-- Hermiticity of `quditResControlHamiltonian`. -/
theorem isHermitian_quditResControlHamiltonian {d : ℕ} (n : Fin d → ℕ) (ctrl : Fin d → ℂ) :
    (quditResControlHamiltonian n ctrl).IsHermitian := by
  rw [Matrix.IsHermitian, quditResControlHamiltonian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, star_star, add_comm]

/-- Single-site amplitude-damping jump operator `a_q / √T_q^{\mathrm{decay}}`. -/
def quditResDecayJumpOp {d : ℕ} (n : Fin d → ℕ) (T_decay : Fin d → ℝ) (q : Fin d) :
    Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  (((Real.sqrt (T_decay q))⁻¹ : ℝ) : ℂ) • siteLoweringOp n q

/-- Single-site dephasing jump operator `a_q† a_q / √T_q^{\mathrm{dephase}}`. -/
def quditResDephaseJumpOp {d : ℕ} (n : Fin d → ℕ) (T_dephase : Fin d → ℝ) (q : Fin d) :
    Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  (((Real.sqrt (T_dephase q))⁻¹ : ℝ) : ℂ) • ((siteLoweringOp n q)ᴴ * siteLoweringOp n q)

/-- Three-site cross-Kerr block `H_{CK}^{(r)}` coupling resonator site `2r + 1` with adjacent
qudit sites `2r` and `2r + 2`. -/
def quditResCrossKerrBlock {d : ℕ} (n : Fin d → ℕ) (r : ℕ) (hr : 2 * r + 2 < d)
    (ξCross : Fin d → Fin d → ℝ) : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  let qL : Fin d := ⟨2 * r, by omega⟩
  let qR : Fin d := ⟨2 * r + 1, by omega⟩
  let qU : Fin d := ⟨2 * r + 2, hr⟩
  let num : Fin d → Matrix (MultiIndex n) (MultiIndex n) ℂ :=
    fun p ↦ (siteLoweringOp n p)ᴴ * siteLoweringOp n p
  (-((ξCross qL qR : ℝ) : ℂ) • (num qL * num qR)) -
    ((ξCross qR qU : ℝ) : ℂ) • (num qR * num qU) -
    ((ξCross qL qU : ℝ) : ℂ) • (num qL * num qU)

/-- Definitional expansion of `quditResCrossKerrBlock`. -/
theorem quditResCrossKerrBlock_def {d : ℕ} (n : Fin d → ℕ) (r : ℕ) (hr : 2 * r + 2 < d)
    (ξCross : Fin d → Fin d → ℝ) :
    quditResCrossKerrBlock n r hr ξCross =
      let qL : Fin d := ⟨2 * r, by omega⟩
      let qR : Fin d := ⟨2 * r + 1, by omega⟩
      let qU : Fin d := ⟨2 * r + 2, hr⟩
      let num : Fin d → Matrix (MultiIndex n) (MultiIndex n) ℂ :=
        fun p ↦ (siteLoweringOp n p)ᴴ * siteLoweringOp n p
      (-((ξCross qL qR : ℝ) : ℂ) • (num qL * num qR)) -
        ((ξCross qR qU : ℝ) : ℂ) • (num qR * num qU) -
        ((ξCross qL qU : ℝ) : ℂ) • (num qL * num qU) :=
  rfl

/-- Three-site self-Kerr block `H_{SK}^{(r)}` across sites `{2r, 2r + 1, 2r + 2}`. -/
def quditResSelfKerrBlock {d : ℕ} (n : Fin d → ℕ) (r : ℕ) (hr : 2 * r + 2 < d)
    (ξSelf : Fin d → ℝ) : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  let qL : Fin d := ⟨2 * r, by omega⟩
  let qR : Fin d := ⟨2 * r + 1, by omega⟩
  let qU : Fin d := ⟨2 * r + 2, hr⟩
  let sk0 : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
    ((ξSelf qL / 2 : ℝ) : ℂ) • (((siteLoweringOp n qL)ᴴ) ^ 2 * (siteLoweringOp n qL) ^ 2)
  let sk1 : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
    ((ξSelf qR / 2 : ℝ) : ℂ) • (((siteLoweringOp n qR)ᴴ) ^ 2 * (siteLoweringOp n qR) ^ 2)
  let sk2 : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
    ((ξSelf qU / 2 : ℝ) : ℂ) • (((siteLoweringOp n qU)ᴴ) ^ 2 * (siteLoweringOp n qU) ^ 2)
  (0 - sk0 - sk1 - sk2)

/-- Definitional expansion of `quditResSelfKerrBlock`. -/
theorem quditResSelfKerrBlock_def {d : ℕ} (n : Fin d → ℕ) (r : ℕ) (hr : 2 * r + 2 < d)
    (ξSelf : Fin d → ℝ) :
    quditResSelfKerrBlock n r hr ξSelf =
      let qL : Fin d := ⟨2 * r, by omega⟩
      let qR : Fin d := ⟨2 * r + 1, by omega⟩
      let qU : Fin d := ⟨2 * r + 2, hr⟩
      let sk0 : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
        ((ξSelf qL / 2 : ℝ) : ℂ) • (((siteLoweringOp n qL)ᴴ) ^ 2 * (siteLoweringOp n qL) ^ 2)
      let sk1 : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
        ((ξSelf qR / 2 : ℝ) : ℂ) • (((siteLoweringOp n qR)ᴴ) ^ 2 * (siteLoweringOp n qR) ^ 2)
      let sk2 : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
        ((ξSelf qU / 2 : ℝ) : ℂ) • (((siteLoweringOp n qU)ᴴ) ^ 2 * (siteLoweringOp n qU) ^ 2)
      (0 - sk0 - sk1 - sk2) :=
  rfl

private lemma commute_singleSite_of_val_ne {d : ℕ} (n : Fin d → ℕ) {p q : Fin d}
    (hpq : p.1 ≠ q.1) (A : Matrix (Fin (n p)) (Fin (n p)) ℂ)
    (B : Matrix (Fin (n q)) (Fin (n q)) ℂ) :
    Commute (singleSiteMatrix n p A) (singleSiteMatrix n q B) :=
  commute_singleSiteMatrix_of_ne n (fun h ↦ hpq (congr_arg Fin.val h)) A B

/-- Any two three-site cross-Kerr blocks separated by `r + 2 ≤ r'` act on disjoint triples of
sites and therefore commute. -/
theorem commute_quditResCrossKerrBlock {d : ℕ} (n : Fin d → ℕ) {r r' : ℕ}
    (hr : 2 * r + 2 < d) (hr' : 2 * r' + 2 < d) (hdisj : r + 2 ≤ r')
    (ξCross : Fin d → Fin d → ℝ) :
    Commute (quditResCrossKerrBlock n r hr ξCross) (quditResCrossKerrBlock n r' hr' ξCross) := by
  let num : Fin d → Matrix (MultiIndex n) (MultiIndex n) ℂ :=
    fun p ↦ (siteLoweringOp n p)ᴴ * siteLoweringOp n p
  have hnum_comm : ∀ {a b : Fin d}, a.1 ≠ b.1 → Commute (num a) (num b) := fun {a b} hab ↦ by
    simp only [num, siteLoweringOp, singleSiteMatrix_conjTranspose, singleSiteMatrix_mul_same]
    exact commute_singleSite_of_val_ne n hab _ _
  have hpair_comm : ∀ {a b x y : Fin d},
      a.1 ≠ x.1 → a.1 ≠ y.1 → b.1 ≠ x.1 → b.1 ≠ y.1 →
      Commute (num a * num b) (num x * num y) := fun hax hay hbx hby ↦
    ((hnum_comm hax).mul_right (hnum_comm hay)).mul_left
      ((hnum_comm hbx).mul_right (hnum_comm hby))
  have hc (a b x y : Fin d) (ha : a.1 ≤ 2 * r + 2) (hb : b.1 ≤ 2 * r + 2)
      (hx : 2 * r' ≤ x.1) (hy : 2 * r' ≤ y.1) (c₁ c₂ : ℂ) :
      Commute (c₁ • (num a * num b)) (c₂ • (num x * num y)) :=
    ((hpair_comm (by omega) (by omega) (by omega) (by omega)).smul_left c₁).smul_right c₂
  have hcomb : ∀ (X₁ X₂ X₃ Y₁ Y₂ Y₃ : Matrix (MultiIndex n) (MultiIndex n) ℂ),
      Commute X₁ Y₁ → Commute X₁ Y₂ → Commute X₁ Y₃ →
      Commute X₂ Y₁ → Commute X₂ Y₂ → Commute X₂ Y₃ →
      Commute X₃ Y₁ → Commute X₃ Y₂ → Commute X₃ Y₃ →
      Commute (X₁ - X₂ - X₃) (Y₁ - Y₂ - Y₃) := by
    intro X₁ X₂ X₃ Y₁ Y₂ Y₃ h11 h12 h13 h21 h22 h23 h31 h32 h33
    have hY123 : ∀ {X : Matrix (MultiIndex n) (MultiIndex n) ℂ},
        Commute X Y₁ → Commute X Y₂ → Commute X Y₃ → Commute X (Y₁ - Y₂ - Y₃) :=
      fun h1 h2 h3 ↦ (h1.sub_right h2).sub_right h3
    exact ((hY123 h11 h12 h13).sub_left (hY123 h21 h22 h23)).sub_left (hY123 h31 h32 h33)
  dsimp only [quditResCrossKerrBlock]
  have h0L : (⟨2 * r, by omega⟩ : Fin d).1 ≤ 2 * r + 2 := by dsimp; omega
  have h1L : (⟨2 * r + 1, by omega⟩ : Fin d).1 ≤ 2 * r + 2 := by dsimp; omega
  have h2L : (⟨2 * r + 2, hr⟩ : Fin d).1 ≤ 2 * r + 2 := by dsimp; omega
  have h0R : 2 * r' ≤ (⟨2 * r', by omega⟩ : Fin d).1 := by dsimp; omega
  have h1R : 2 * r' ≤ (⟨2 * r' + 1, by omega⟩ : Fin d).1 := by dsimp; omega
  have h2R : 2 * r' ≤ (⟨2 * r' + 2, hr'⟩ : Fin d).1 := by dsimp; omega
  have h11 := hc _ _ _ _ h0L h1L h0R h1R
    (-((ξCross ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ : ℝ) : ℂ))
    (-((ξCross ⟨2 * r', by omega⟩ ⟨2 * r' + 1, by omega⟩ : ℝ) : ℂ))
  have h12 := hc _ _ _ _ h0L h1L h1R h2R
    (-((ξCross ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ : ℝ) : ℂ))
    ((ξCross ⟨2 * r' + 1, by omega⟩ ⟨2 * r' + 2, hr'⟩ : ℝ) : ℂ)
  have h13 := hc _ _ _ _ h0L h1L h0R h2R
    (-((ξCross ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ : ℝ) : ℂ))
    ((ξCross ⟨2 * r', by omega⟩ ⟨2 * r' + 2, hr'⟩ : ℝ) : ℂ)
  have h21 := hc _ _ _ _ h1L h2L h0R h1R ((ξCross ⟨2 * r + 1, by omega⟩ ⟨2 * r + 2, hr⟩ : ℝ) : ℂ)
    (-((ξCross ⟨2 * r', by omega⟩ ⟨2 * r' + 1, by omega⟩ : ℝ) : ℂ))
  have h22 := hc _ _ _ _ h1L h2L h1R h2R ((ξCross ⟨2 * r + 1, by omega⟩ ⟨2 * r + 2, hr⟩ : ℝ) : ℂ)
    ((ξCross ⟨2 * r' + 1, by omega⟩ ⟨2 * r' + 2, hr'⟩ : ℝ) : ℂ)
  have h23 := hc _ _ _ _ h1L h2L h0R h2R ((ξCross ⟨2 * r + 1, by omega⟩ ⟨2 * r + 2, hr⟩ : ℝ) : ℂ)
    ((ξCross ⟨2 * r', by omega⟩ ⟨2 * r' + 2, hr'⟩ : ℝ) : ℂ)
  have h31 := hc _ _ _ _ h0L h2L h0R h1R ((ξCross ⟨2 * r, by omega⟩ ⟨2 * r + 2, hr⟩ : ℝ) : ℂ)
    (-((ξCross ⟨2 * r', by omega⟩ ⟨2 * r' + 1, by omega⟩ : ℝ) : ℂ))
  have h32 := hc _ _ _ _ h0L h2L h1R h2R ((ξCross ⟨2 * r, by omega⟩ ⟨2 * r + 2, hr⟩ : ℝ) : ℂ)
    ((ξCross ⟨2 * r' + 1, by omega⟩ ⟨2 * r' + 2, hr'⟩ : ℝ) : ℂ)
  have h33 := hc _ _ _ _ h0L h2L h0R h2R ((ξCross ⟨2 * r, by omega⟩ ⟨2 * r + 2, hr⟩ : ℝ) : ℂ)
    ((ξCross ⟨2 * r', by omega⟩ ⟨2 * r' + 2, hr'⟩ : ℝ) : ℂ)
  exact hcomb _ _ _ _ _ _ h11 h12 h13 h21 h22 h23 h31 h32 h33

/-- Composite operator acting as the three-site local matrix `B` on adjacent subsystems
`(q₀, q₀ + 1, q₀ + 2)` and as the identity on all other sites. -/
def adjTripleMatrix {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d)
    (B : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ) :
    Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  Matrix.of fun i j ↦
    if ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → i k = j k then
      B (i ⟨q₀, by omega⟩, i ⟨q₀ + 1, by omega⟩, i ⟨q₀ + 2, hq⟩)
        (j ⟨q₀, by omega⟩, j ⟨q₀ + 1, by omega⟩, j ⟨q₀ + 2, hq⟩)
    else 0

/-- Definitional expansion of `adjTripleMatrix`. -/
theorem adjTripleMatrix_def {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d)
    (B : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ) :
    adjTripleMatrix n q₀ hq B = Matrix.of fun i j ↦
      if ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → i k = j k then
        B (i ⟨q₀, by omega⟩, i ⟨q₀ + 1, by omega⟩, i ⟨q₀ + 2, hq⟩)
          (j ⟨q₀, by omega⟩, j ⟨q₀ + 1, by omega⟩, j ⟨q₀ + 2, hq⟩)
      else 0 := rfl

/-- Entrywise evaluation of `adjTripleMatrix`. -/
@[simp, grind =]
theorem adjTripleMatrix_apply {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d)
    (B : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ)
    (i j : MultiIndex n) :
    adjTripleMatrix n q₀ hq B i j =
      if ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → i k = j k then
        B (i ⟨q₀, by omega⟩, i ⟨q₀ + 1, by omega⟩, i ⟨q₀ + 2, hq⟩)
          (j ⟨q₀, by omega⟩, j ⟨q₀ + 1, by omega⟩, j ⟨q₀ + 2, hq⟩)
      else 0 := rfl

/-- Zero three-site matrix embeds to the zero composite matrix under `adjTripleMatrix`. -/
@[simp, grind =]
theorem adjTripleMatrix_zero {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d) :
    adjTripleMatrix n q₀ hq 0 = 0 := by
  ext i j; simp [adjTripleMatrix_apply]

/-- Addition linearity of `adjTripleMatrix` in the local three-site matrix. -/
theorem adjTripleMatrix_add {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d)
    (B₁ B₂ : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ) :
    adjTripleMatrix n q₀ hq (B₁ + B₂) =
      adjTripleMatrix n q₀ hq B₁ + adjTripleMatrix n q₀ hq B₂ := by
  ext i j; simp only [adjTripleMatrix_apply, Matrix.add_apply]; split_ifs <;> ring

/-- Subtraction linearity of `adjTripleMatrix` in the local three-site matrix. -/
theorem adjTripleMatrix_sub {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d)
    (B₁ B₂ : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ) :
    adjTripleMatrix n q₀ hq (B₁ - B₂) =
      adjTripleMatrix n q₀ hq B₁ - adjTripleMatrix n q₀ hq B₂ := by
  ext i j; simp only [adjTripleMatrix_apply, Matrix.sub_apply]; split_ifs <;> ring

/-- Scalar-multiplication linearity of `adjTripleMatrix` in the local three-site matrix. -/
theorem adjTripleMatrix_smul {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d) (c : ℂ)
    (B : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ) :
    adjTripleMatrix n q₀ hq (c • B) = c • adjTripleMatrix n q₀ hq B := by
  ext i j; simp only [adjTripleMatrix_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Identity preservation `adjTripleMatrix n q₀ hq 1 = 1`. -/
@[simp, grind =]
theorem adjTripleMatrix_one {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d) :
    adjTripleMatrix n q₀ hq 1 = 1 := by
  ext i j; simp only [adjTripleMatrix_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]; split_ifs with hrest htriple
    · refine False.elim (hij (funext fun k ↦ ?_))
      by_cases hk0 : k.1 = q₀
      · rw [show k = ⟨q₀, by omega⟩ from Fin.ext hk0]; exact htriple.1
      · by_cases hk1 : k.1 = q₀ + 1
        · rw [show k = ⟨q₀ + 1, by omega⟩ from Fin.ext hk1]; exact htriple.2.1
        · by_cases hk2 : k.1 = q₀ + 2
          · rw [show k = ⟨q₀ + 2, hq⟩ from Fin.ext hk2]; exact htriple.2.2
          · exact hrest k ⟨hk0, hk1, hk2⟩
    · rfl
    · rfl

/-- Conjugate-transpose equivariance of `adjTripleMatrix`. -/
@[simp, grind =]
theorem adjTripleMatrix_conjTranspose {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d)
    (B : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ) :
    (adjTripleMatrix n q₀ hq B)ᴴ = adjTripleMatrix n q₀ hq Bᴴ := by
  ext i j; simp only [Matrix.conjTranspose_apply, adjTripleMatrix_apply]
  have hiff : (∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → j k = i k) ↔
      (∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → i k = j k) :=
    ⟨fun h k hk ↦ (h k hk).symm, fun h k hk ↦ (h k hk).symm⟩
  by_cases h : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → i k = j k
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (hiff.mpr h)),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h (hiff.mp hp)),
      ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp), star_zero]

private def adjTripleSplitEquiv {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d) :
    ((Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ×
      ((k : {k : Fin d // k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2}) → Fin (n k.1))) ≃
      MultiIndex n where
  toFun p k :=
    if h0 : k.1 = q₀ then Fin.cast (congr_arg n (Fin.ext h0.symm)) p.1.1
    else if h1 : k.1 = q₀ + 1 then Fin.cast (congr_arg n (Fin.ext h1.symm)) p.1.2.1
    else if h2 : k.1 = q₀ + 2 then Fin.cast (congr_arg n (Fin.ext h2.symm)) p.1.2.2
    else p.2 ⟨k, ⟨h0, h1, h2⟩⟩
  invFun m := ((m ⟨q₀, by omega⟩, m ⟨q₀ + 1, by omega⟩, m ⟨q₀ + 2, hq⟩), fun k ↦ m k.1)
  left_inv p := by
    ext1
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp
      · simp
    · ext ⟨k, hk⟩; simp [hk.1, hk.2.1, hk.2.2]
  right_inv m := funext fun k ↦ by
    dsimp only; split_ifs with h0 h1 h2
    · apply Fin.ext; rw [Fin.val_cast, show (⟨q₀, by omega⟩ : Fin d) = k from Fin.ext h0.symm]
    · apply Fin.ext
      rw [Fin.val_cast, show (⟨q₀ + 1, by omega⟩ : Fin d) = k from Fin.ext h1.symm]
    · apply Fin.ext; rw [Fin.val_cast, show (⟨q₀ + 2, hq⟩ : Fin d) = k from Fin.ext h2.symm]
    · rfl

/-- Multiplicativity of `adjTripleMatrix` on the same three-site window `(q₀, q₀ + 1, q₀ + 2)`. -/
theorem adjTripleMatrix_mul_same {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d)
    (B₁ B₂ : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ) :
    adjTripleMatrix n q₀ hq (B₁ * B₂) =
      adjTripleMatrix n q₀ hq B₁ * adjTripleMatrix n q₀ hq B₂ := by
  ext i j; rw [Matrix.mul_apply, ← (adjTripleSplitEquiv n q₀ hq).sum_comp, Fintype.sum_prod_type]
  simp only [adjTripleMatrix_apply, Matrix.mul_apply]
  let rest_i : (k : {k : Fin d // k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2}) → Fin (n k.1) :=
    fun k ↦ i k.1
  by_cases hij : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → i k = j k
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hij)]
    refine Finset.sum_congr rfl fun abc _ ↦ ?_; rw [Finset.sum_eq_single rest_i]
    · have linv := (adjTripleSplitEquiv n q₀ hq).left_inv (abc, rest_i)
      have htri : (adjTripleSplitEquiv n q₀ hq (abc, rest_i) ⟨q₀, by omega⟩,
          adjTripleSplitEquiv n q₀ hq (abc, rest_i) ⟨q₀ + 1, by omega⟩,
          adjTripleSplitEquiv n q₀ hq (abc, rest_i) ⟨q₀ + 2, hq⟩) = abc :=
        congr_arg Prod.fst linv
      have hcond1 : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 →
          i k = adjTripleSplitEquiv n q₀ hq (abc, rest_i) k :=
        fun k hk ↦ (congr_fun (congr_arg Prod.snd linv) ⟨k, hk⟩).symm
      have hcond2 : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 →
          adjTripleSplitEquiv n q₀ hq (abc, rest_i) k = j k :=
        fun k hk ↦ (hcond1 k hk).symm.trans (hij k hk)
      rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcond1),
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcond2), htri]
    · intro rest _ hne; obtain ⟨⟨k, hk⟩, hki⟩ := Function.ne_iff.mp hne
      have hnot : ¬ (∀ r : Fin d, r.1 ≠ q₀ ∧ r.1 ≠ q₀ + 1 ∧ r.1 ≠ q₀ + 2 →
          i r = adjTripleSplitEquiv n q₀ hq (abc, rest) r) := fun hall ↦
        hki ((congr_fun (congr_arg Prod.snd
          ((adjTripleSplitEquiv n q₀ hq).left_inv (abc, rest))) ⟨k, hk⟩).symm.trans
          (hall k hk).symm)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), zero_mul]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]; symm
    refine Finset.sum_eq_zero fun abc _ ↦ Finset.sum_eq_zero fun rest _ ↦ ?_
    by_cases h1 : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 →
        i k = adjTripleSplitEquiv n q₀ hq (abc, rest) k
    · have hnot2 : ¬ (∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 →
          adjTripleSplitEquiv n q₀ hq (abc, rest) k = j k) :=
        fun h2 ↦ hij fun k hk ↦ (h1 k hk).trans (h2 k hk)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot2 h), mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h), zero_mul]

/-- Power equivariance `(adjTripleMatrix n q₀ hq B) ^ m = adjTripleMatrix n q₀ hq (B ^ m)`. -/
theorem adjTripleMatrix_pow {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d)
    (B : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ) (m : ℕ) :
    adjTripleMatrix n q₀ hq B ^ m = adjTripleMatrix n q₀ hq (B ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, pow_succ, adjTripleMatrix_mul_same]

/-- Unitarity preservation: embedding a unitary 3-site matrix via `adjTripleMatrix` yields a
unitary composite operator. -/
theorem adjTripleMatrix_mem_unitaryGroup {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d)
    {B : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ}
    (hB : B ∈ Matrix.unitaryGroup
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ) :
    adjTripleMatrix n q₀ hq B ∈ Matrix.unitaryGroup (MultiIndex n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hB ⊢
  rw [Matrix.star_eq_conjTranspose, adjTripleMatrix_conjTranspose, ← adjTripleMatrix_mul_same,
    ← Matrix.star_eq_conjTranspose, hB, adjTripleMatrix_one]

/-- Exact matrix-exponential locality for adjacent three-site generators:
`schrodingerFlow h (adjTripleMatrix n q₀ hq B) = adjTripleMatrix n q₀ hq (schrodingerFlow h B)`. -/
theorem schrodingerFlow_adjTripleMatrix {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d)
    (h : ℝ)
    (B : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ) :
    schrodingerFlow h (adjTripleMatrix n q₀ hq B) =
      adjTripleMatrix n q₀ hq (schrodingerFlow h B) := by
  open scoped Matrix.Norms.Operator in
  let Φ : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ →ₗ[ℂ]
      Matrix (MultiIndex n) (MultiIndex n) ℂ :=
    { toFun := adjTripleMatrix n q₀ hq
      map_add' := adjTripleMatrix_add n q₀ hq
      map_smul' := adjTripleMatrix_smul n q₀ hq }
  have hcont : Continuous Φ := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    by_cases hcond : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → i k = j k
    · exact (continuous_apply_apply
        (i ⟨q₀, by omega⟩, i ⟨q₀ + 1, by omega⟩, i ⟨q₀ + 2, hq⟩)
        (j ⟨q₀, by omega⟩, j ⟨q₀ + 1, by omega⟩, j ⟨q₀ + 2, hq⟩)).congr fun X ↦
          (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcond)).symm
    · exact continuous_const.congr fun X ↦
        (ite_eq_right_iff.mpr fun hp ↦ False.elim (hcond hp)).symm
  let S := (-Complex.I * (h : ℂ)) • B
  let L := ContinuousLinearMap.mk Φ hcont
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Φ S)
  have h2 : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • (Φ S ^ m)) (Φ (NormedSpace.exp S)) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) S).mapL L).congr_fun fun m ↦ by
      change ((m.factorial : ℂ)⁻¹) • (Φ S ^ m) = Φ (((m.factorial : ℂ)⁻¹) • S ^ m)
      rw [Φ.map_smul ((m.factorial : ℂ)⁻¹) (S ^ m)]
      exact congr_arg (((m.factorial : ℂ)⁻¹) • ·) (adjTripleMatrix_pow n q₀ hq S m)
  change NormedSpace.exp ((-Complex.I * (h : ℂ)) • Φ B) = Φ (NormedSpace.exp S)
  rw [← Φ.map_smul]; exact h1.unique h2

/-- Any two three-site operators acting on disjoint adjacent triples (`q₀ + 3 ≤ l₀`) commute. -/
theorem commute_adjTripleMatrix_of_disjoint {d : ℕ} (n : Fin d → ℕ) {q₀ l₀ : ℕ}
    (hq : q₀ + 2 < d) (hl : l₀ + 2 < d) (hdisj : q₀ + 3 ≤ l₀)
    (B₁ : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ)
    (B₂ : Matrix (Fin (n ⟨l₀, by omega⟩) × Fin (n ⟨l₀ + 1, by omega⟩) × Fin (n ⟨l₀ + 2, hl⟩))
      (Fin (n ⟨l₀, by omega⟩) × Fin (n ⟨l₀ + 1, by omega⟩) × Fin (n ⟨l₀ + 2, hl⟩)) ℂ) :
    Commute (adjTripleMatrix n q₀ hq B₁) (adjTripleMatrix n l₀ hl B₂) := by
  rw [commute_iff_eq]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
  let midL : MultiIndex n := fun k ↦
    if k.1 = q₀ ∨ k.1 = q₀ + 1 ∨ k.1 = q₀ + 2 then i k else j k
  let midR : MultiIndex n := fun k ↦
    if k.1 = q₀ ∨ k.1 = q₀ + 1 ∨ k.1 = q₀ + 2 then j k else i k
  by_cases hout : ∀ k : Fin d,
      k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 →
      k.1 ≠ l₀ ∧ k.1 ≠ l₀ + 1 ∧ k.1 ≠ l₀ + 2 → i k = j k
  · rw [Finset.sum_eq_single midR, Finset.sum_eq_single midL]
    · have hcR1 : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → i k = midR k :=
        fun k hk ↦ by simp [midR, hk.1, hk.2.1, hk.2.2]
      have hcR2 : ∀ k : Fin d, k.1 ≠ l₀ ∧ k.1 ≠ l₀ + 1 ∧ k.1 ≠ l₀ + 2 → midR k = j k := by
        intro k hl'
        by_cases hq' : k.1 = q₀ ∨ k.1 = q₀ + 1 ∨ k.1 = q₀ + 2
        · simp [midR, hq']
        · push Not at hq'
          simpa [midR, hq'.1, hq'.2.1, hq'.2.2] using hout k hq' hl'
      have hcL1 : ∀ k : Fin d, k.1 ≠ l₀ ∧ k.1 ≠ l₀ + 1 ∧ k.1 ≠ l₀ + 2 → i k = midL k := by
        intro k hl'
        by_cases hq' : k.1 = q₀ ∨ k.1 = q₀ + 1 ∨ k.1 = q₀ + 2
        · simp [midL, hq']
        · push Not at hq'
          simpa [midL, hq'.1, hq'.2.1, hq'.2.2] using hout k hq' hl'
      have hcL2 : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → midL k = j k :=
        fun k hk ↦ by simp [midL, hk.1, hk.2.1, hk.2.2]
      rw [adjTripleMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcR1),
        adjTripleMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcR2),
        adjTripleMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcL1),
        adjTripleMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcL2)]
      have hl_ne0 : ¬ (l₀ = q₀ ∨ l₀ = q₀ + 1 ∨ l₀ = q₀ + 2) := by omega
      have hl_ne1 : ¬ (l₀ + 1 = q₀ ∨ l₀ + 1 = q₀ + 1 ∨ l₀ + 1 = q₀ + 2) := by omega
      have hl_ne2 : ¬ (l₀ + 2 = q₀ ∨ l₀ + 2 = q₀ + 1 ∨ l₀ + 2 = q₀ + 2) := by omega
      simp only [midR, midL, true_or, or_true, ↓reduceIte, hl_ne0, hl_ne1, hl_ne2]
      ring
    · intro m _ hm; simp only [adjTripleMatrix_apply]
      by_cases h1 : ∀ k : Fin d, k.1 ≠ l₀ ∧ k.1 ≠ l₀ + 1 ∧ k.1 ≠ l₀ + 2 → i k = m k
      · by_cases h2 : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → m k = j k
        · refine False.elim (hm (funext fun k ↦ ?_))
          by_cases hq' : k.1 = q₀ ∨ k.1 = q₀ + 1 ∨ k.1 = q₀ + 2
          · simp only [midL, hq', ↓reduceIte]
            exact (h1 k ⟨by omega, by omega, by omega⟩).symm
          · push Not at hq'
            simpa [midL, hq'.1, hq'.2.1, hq'.2.2] using h2 k hq'
        · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h2 hp), mul_zero]
      · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 hp), zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    · intro m _ hm; simp only [adjTripleMatrix_apply]
      by_cases h1 : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → i k = m k
      · by_cases h2 : ∀ k : Fin d, k.1 ≠ l₀ ∧ k.1 ≠ l₀ + 1 ∧ k.1 ≠ l₀ + 2 → m k = j k
        · refine False.elim (hm (funext fun k ↦ ?_))
          by_cases hq' : k.1 = q₀ ∨ k.1 = q₀ + 1 ∨ k.1 = q₀ + 2
          · simp only [midR, hq', ↓reduceIte]
            exact h2 k ⟨by omega, by omega, by omega⟩
          · push Not at hq'
            simpa [midR, hq'.1, hq'.2.1, hq'.2.2] using (h1 k hq').symm
        · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h2 hp), mul_zero]
      · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 hp), zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  · push Not at hout; obtain ⟨k, hkq, hkl, hijk⟩ := hout
    have hL0 : ∑ m : MultiIndex n,
        adjTripleMatrix n q₀ hq B₁ i m * adjTripleMatrix n l₀ hl B₂ m j = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        simp only [adjTripleMatrix_apply]
        by_cases h1 : ∀ r : Fin d, r.1 ≠ q₀ ∧ r.1 ≠ q₀ + 1 ∧ r.1 ≠ q₀ + 2 → i r = m r
        · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1),
            ite_eq_right_iff.mpr fun hp ↦
              False.elim (hijk ((h1 k hkq).trans (hp k hkl))), mul_zero]
        · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 hp), zero_mul]
    have hR0 : ∑ m : MultiIndex n,
        adjTripleMatrix n l₀ hl B₂ i m * adjTripleMatrix n q₀ hq B₁ m j = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        simp only [adjTripleMatrix_apply]
        by_cases h1 : ∀ r : Fin d, r.1 ≠ l₀ ∧ r.1 ≠ l₀ + 1 ∧ r.1 ≠ l₀ + 2 → i r = m r
        · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1),
            ite_eq_right_iff.mpr fun hp ↦
              False.elim (hijk ((h1 k hkl).trans (hp k hkq))), mul_zero]
        · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 hp), zero_mul]
    rw [hL0, hR0]

/-- Action of `adjTripleMatrix n q₀ hq B` on a computational basis ket `Pi.single b 1`: whenever
`B` maps the local triple of `b` to the local triple of `b'` and `b'` agrees with `b` outside
`{q₀, q₀ + 1, q₀ + 2}`, the composite operator maps `Pi.single b 1` to `Pi.single b' 1`. -/
theorem adjTripleMatrix_mulVec_single {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ) (hq : q₀ + 2 < d)
    (B : Matrix (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩))
      (Fin (n ⟨q₀, by omega⟩) × Fin (n ⟨q₀ + 1, by omega⟩) × Fin (n ⟨q₀ + 2, hq⟩)) ℂ)
    (b b' : MultiIndex n)
    (hlocal : B *ᵥ Pi.single (b ⟨q₀, by omega⟩, b ⟨q₀ + 1, by omega⟩, b ⟨q₀ + 2, hq⟩) (1 : ℂ) =
      Pi.single (b' ⟨q₀, by omega⟩, b' ⟨q₀ + 1, by omega⟩, b' ⟨q₀ + 2, hq⟩) 1)
    (hrest : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → b' k = b k) :
    adjTripleMatrix n q₀ hq B *ᵥ Pi.single b (1 : ℂ) = Pi.single b' 1 := by
  ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, adjTripleMatrix_apply]
  have hB : B (i ⟨q₀, by omega⟩, i ⟨q₀ + 1, by omega⟩, i ⟨q₀ + 2, hq⟩)
      (b ⟨q₀, by omega⟩, b ⟨q₀ + 1, by omega⟩, b ⟨q₀ + 2, hq⟩) =
      Pi.single (M := fun _ ↦ ℂ)
        (b' ⟨q₀, by omega⟩, b' ⟨q₀ + 1, by omega⟩, b' ⟨q₀ + 2, hq⟩) (1 : ℂ)
        (i ⟨q₀, by omega⟩, i ⟨q₀ + 1, by omega⟩, i ⟨q₀ + 2, hq⟩) := by
    have := congr_fun hlocal (i ⟨q₀, by omega⟩, i ⟨q₀ + 1, by omega⟩, i ⟨q₀ + 2, hq⟩)
    rwa [Matrix.mulVec_single_one, Matrix.col_apply] at this
  rw [hB]
  by_cases hi : i = b'
  · rw [hi, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hrest)]
    simp
  · rw [Pi.single_eq_of_ne hi]
    by_cases hcond : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → i k = b k
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcond)]
      have hne_tri : (i ⟨q₀, by omega⟩, i ⟨q₀ + 1, by omega⟩, i ⟨q₀ + 2, hq⟩) ≠
          (b' ⟨q₀, by omega⟩, b' ⟨q₀ + 1, by omega⟩, b' ⟨q₀ + 2, hq⟩) := by
        intro heq
        refine hi (funext fun k ↦ ?_)
        by_cases hk0 : k.1 = q₀
        · rw [show k = ⟨q₀, by omega⟩ from Fin.ext hk0]; exact congr_arg Prod.fst heq
        · by_cases hk1 : k.1 = q₀ + 1
          · rw [show k = ⟨q₀ + 1, by omega⟩ from Fin.ext hk1]
            exact congr_arg (fun p ↦ p.2.1) heq
          · by_cases hk2 : k.1 = q₀ + 2
            · rw [show k = ⟨q₀ + 2, hq⟩ from Fin.ext hk2]
              exact congr_arg (fun p ↦ p.2.2) heq
            · exact (hcond k ⟨hk0, hk1, hk2⟩).trans (hrest k ⟨hk0, hk1, hk2⟩).symm
      exact Pi.single_eq_of_ne hne_tri 1
    · exact ite_eq_right_iff.mpr fun hp ↦ False.elim (hcond hp)

/-- Three-site Kronecker product `M₁ ⊗ M₂ ⊗ M₃` on `Fin nL × Fin nM × Fin nR`. -/
def threeSiteTensor {nL nM nR : ℕ} (M₁ : Matrix (Fin nL) (Fin nL) ℂ)
    (M₂ : Matrix (Fin nM) (Fin nM) ℂ) (M₃ : Matrix (Fin nR) (Fin nR) ℂ) :
    Matrix (Fin nL × Fin nM × Fin nR) (Fin nL × Fin nM × Fin nR) ℂ :=
  Matrix.of fun x y ↦ M₁ x.1 y.1 * M₂ x.2.1 y.2.1 * M₃ x.2.2 y.2.2

@[simp, grind =]
theorem threeSiteTensor_apply {nL nM nR : ℕ} (M₁ : Matrix (Fin nL) (Fin nL) ℂ)
    (M₂ : Matrix (Fin nM) (Fin nM) ℂ) (M₃ : Matrix (Fin nR) (Fin nR) ℂ)
    (x y : Fin nL × Fin nM × Fin nR) :
    threeSiteTensor M₁ M₂ M₃ x y = M₁ x.1 y.1 * M₂ x.2.1 y.2.1 * M₃ x.2.2 y.2.2 := rfl

/-- Multiplicativity `(M₁ * N₁) ⊗ (M₂ * N₂) ⊗ (M₃ * N₃) = (M₁ ⊗ M₂ ⊗ M₃) * (N₁ ⊗ N₂ ⊗ N₃)`. -/
theorem threeSiteTensor_mul {nL nM nR : ℕ}
    (M₁ N₁ : Matrix (Fin nL) (Fin nL) ℂ) (M₂ N₂ : Matrix (Fin nM) (Fin nM) ℂ)
    (M₃ N₃ : Matrix (Fin nR) (Fin nR) ℂ) :
    threeSiteTensor (M₁ * N₁) (M₂ * N₂) (M₃ * N₃) =
      threeSiteTensor M₁ M₂ M₃ * threeSiteTensor N₁ N₂ N₃ := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, threeSiteTensor_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

private lemma adjTripleMatrix_threeSiteTensor_left {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ)
    (hq : q₀ + 2 < d) (M₁ : Matrix (Fin (n ⟨q₀, by omega⟩)) (Fin (n ⟨q₀, by omega⟩)) ℂ) :
    adjTripleMatrix n q₀ hq (threeSiteTensor M₁ 1 1) =
      singleSiteMatrix n ⟨q₀, by omega⟩ M₁ := by
  ext i j
  simp only [adjTripleMatrix_apply, threeSiteTensor_apply, Matrix.one_apply,
    singleSiteMatrix_apply]
  by_cases hall : ∀ k : Fin d, k ≠ ⟨q₀, by omega⟩ → i k = j k
  · have htri : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → i k = j k :=
      fun k hk ↦ hall k fun h ↦ hk.1 (congr_arg Fin.val h)
    have h1 : i ⟨q₀ + 1, by omega⟩ = j ⟨q₀ + 1, by omega⟩ :=
      hall _ fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega
    have h2 : i ⟨q₀ + 2, hq⟩ = j ⟨q₀ + 2, hq⟩ :=
      hall _ fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn htri),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hall)]
    simp [h1, h2]
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hall hp)]
    push Not at hall; obtain ⟨k, hk0, hne⟩ := hall
    have hk0' : k.1 ≠ q₀ := fun h ↦ hk0 (Fin.ext h)
    by_cases hk1 : k.1 = q₀ + 1
    · have hne1 : i ⟨q₀ + 1, by omega⟩ ≠ j ⟨q₀ + 1, by omega⟩ := by
        rwa [← show k = ⟨q₀ + 1, by omega⟩ from Fin.ext hk1]
      simp only [hne1, ↓reduceIte, mul_zero, zero_mul, ite_self]
    · by_cases hk2 : k.1 = q₀ + 2
      · have hne2 : i ⟨q₀ + 2, hq⟩ ≠ j ⟨q₀ + 2, hq⟩ := by
          rwa [← show k = ⟨q₀ + 2, hq⟩ from Fin.ext hk2]
        simp only [hne2, ↓reduceIte, mul_zero, ite_self]
      · exact ite_eq_right_iff.mpr fun hp ↦ False.elim (hne (hp k ⟨hk0', hk1, hk2⟩))

private lemma adjTripleMatrix_threeSiteTensor_mid {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ)
    (hq : q₀ + 2 < d) (M₂ : Matrix (Fin (n ⟨q₀ + 1, by omega⟩)) (Fin (n ⟨q₀ + 1, by omega⟩)) ℂ) :
    adjTripleMatrix n q₀ hq (threeSiteTensor 1 M₂ 1) =
      singleSiteMatrix n ⟨q₀ + 1, by omega⟩ M₂ := by
  ext i j
  simp only [adjTripleMatrix_apply, threeSiteTensor_apply, Matrix.one_apply,
    singleSiteMatrix_apply]
  by_cases hall : ∀ k : Fin d, k ≠ ⟨q₀ + 1, by omega⟩ → i k = j k
  · have htri : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → i k = j k :=
      fun k hk ↦ hall k fun h ↦ hk.2.1 (congr_arg Fin.val h)
    have h0 : i ⟨q₀, by omega⟩ = j ⟨q₀, by omega⟩ :=
      hall _ fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega
    have h2 : i ⟨q₀ + 2, hq⟩ = j ⟨q₀ + 2, hq⟩ :=
      hall _ fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn htri),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hall)]
    simp [h0, h2]
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hall hp)]
    push Not at hall; obtain ⟨k, hk1, hne⟩ := hall
    have hk1' : k.1 ≠ q₀ + 1 := fun h ↦ hk1 (Fin.ext h)
    by_cases hk0 : k.1 = q₀
    · have hne0 : i ⟨q₀, by omega⟩ ≠ j ⟨q₀, by omega⟩ := by
        rwa [← show k = ⟨q₀, by omega⟩ from Fin.ext hk0]
      simp only [hne0, ↓reduceIte, zero_mul, ite_self]
    · by_cases hk2 : k.1 = q₀ + 2
      · have hne2 : i ⟨q₀ + 2, hq⟩ ≠ j ⟨q₀ + 2, hq⟩ := by
          rwa [← show k = ⟨q₀ + 2, hq⟩ from Fin.ext hk2]
        simp only [hne2, ↓reduceIte, mul_zero, ite_self]
      · exact ite_eq_right_iff.mpr fun hp ↦ False.elim (hne (hp k ⟨hk0, hk1', hk2⟩))

private lemma adjTripleMatrix_threeSiteTensor_right {d : ℕ} (n : Fin d → ℕ) (q₀ : ℕ)
    (hq : q₀ + 2 < d) (M₃ : Matrix (Fin (n ⟨q₀ + 2, hq⟩)) (Fin (n ⟨q₀ + 2, hq⟩)) ℂ) :
    adjTripleMatrix n q₀ hq (threeSiteTensor 1 1 M₃) =
      singleSiteMatrix n ⟨q₀ + 2, hq⟩ M₃ := by
  ext i j
  simp only [adjTripleMatrix_apply, threeSiteTensor_apply, Matrix.one_apply,
    singleSiteMatrix_apply]
  by_cases hall : ∀ k : Fin d, k ≠ ⟨q₀ + 2, hq⟩ → i k = j k
  · have htri : ∀ k : Fin d, k.1 ≠ q₀ ∧ k.1 ≠ q₀ + 1 ∧ k.1 ≠ q₀ + 2 → i k = j k :=
      fun k hk ↦ hall k fun h ↦ hk.2.2 (congr_arg Fin.val h)
    have h0 : i ⟨q₀, by omega⟩ = j ⟨q₀, by omega⟩ :=
      hall _ fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega
    have h1 : i ⟨q₀ + 1, by omega⟩ = j ⟨q₀ + 1, by omega⟩ :=
      hall _ fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn htri),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hall)]
    simp [h0, h1]
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hall hp)]
    push Not at hall; obtain ⟨k, hk2, hne⟩ := hall
    have hk2' : k.1 ≠ q₀ + 2 := fun h ↦ hk2 (Fin.ext h)
    by_cases hk0 : k.1 = q₀
    · have hne0 : i ⟨q₀, by omega⟩ ≠ j ⟨q₀, by omega⟩ := by
        rwa [← show k = ⟨q₀, by omega⟩ from Fin.ext hk0]
      simp only [hne0, ↓reduceIte, zero_mul, ite_self]
    · by_cases hk1 : k.1 = q₀ + 1
      · have hne1 : i ⟨q₀ + 1, by omega⟩ ≠ j ⟨q₀ + 1, by omega⟩ := by
          rwa [← show k = ⟨q₀ + 1, by omega⟩ from Fin.ext hk1]
        simp only [hne1, ↓reduceIte, mul_zero, zero_mul, ite_self]
      · exact ite_eq_right_iff.mpr fun hp ↦ False.elim (hne (hp k ⟨hk0, hk1, hk2'⟩))

/-- Local three-site cross-Kerr Hamiltonian `H_{CK}^{(r, 3\text{-site})}` on dimensions
`(nL, nM, nR)` with pairwise couplings `(ξLM, ξMR, ξLR)`. -/
def threeSiteCrossKerrLocal (nL nM nR : ℕ) (ξLM ξMR ξLR : ℝ) :
    Matrix (Fin nL × Fin nM × Fin nR) (Fin nL × Fin nM × Fin nR) ℂ :=
  let num (m : ℕ) : Matrix (Fin m) (Fin m) ℂ := (bosonAnnihilate m)ᴴ * bosonAnnihilate m
  (-((ξLM : ℝ) : ℂ) • threeSiteTensor (num nL) (num nM) 1) -
    ((ξMR : ℝ) : ℂ) • threeSiteTensor 1 (num nM) (num nR) -
    ((ξLR : ℝ) : ℂ) • threeSiteTensor (num nL) 1 (num nR)

/-- Local three-site self-Kerr Hamiltonian `H_{SK}^{(r, 3\text{-site})}` on dimensions
`(nL, nM, nR)` with self-Kerr coefficients `(ξL, ξM, ξR)`. -/
def threeSiteSelfKerrLocal (nL nM nR : ℕ) (ξL ξM ξR : ℝ) :
    Matrix (Fin nL × Fin nM × Fin nR) (Fin nL × Fin nM × Fin nR) ℂ :=
  let kerr (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
    ((bosonAnnihilate m)ᴴ) ^ 2 * (bosonAnnihilate m) ^ 2
  (0 - ((ξL / 2 : ℝ) : ℂ) • threeSiteTensor (kerr nL) 1 1 -
    ((ξM / 2 : ℝ) : ℂ) • threeSiteTensor 1 (kerr nM) 1 -
    ((ξR / 2 : ℝ) : ℂ) • threeSiteTensor 1 1 (kerr nR))

/-- Embedding `threeSiteCrossKerrLocal` onto `(2r, 2r + 1, 2r + 2)` via `adjTripleMatrix` recovers
`quditResCrossKerrBlock`. -/
theorem quditResCrossKerrBlock_eq_adjTripleMatrix {d : ℕ} (n : Fin d → ℕ) (r : ℕ)
    (hr : 2 * r + 2 < d) (ξCross : Fin d → Fin d → ℝ) :
    quditResCrossKerrBlock n r hr ξCross =
      adjTripleMatrix n (2 * r) hr
        (threeSiteCrossKerrLocal (n ⟨2 * r, by omega⟩) (n ⟨2 * r + 1, by omega⟩)
          (n ⟨2 * r + 2, hr⟩)
          (ξCross ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩)
          (ξCross ⟨2 * r + 1, by omega⟩ ⟨2 * r + 2, hr⟩)
          (ξCross ⟨2 * r, by omega⟩ ⟨2 * r + 2, hr⟩)) := by
  let qL : Fin d := ⟨2 * r, by omega⟩
  let qR : Fin d := ⟨2 * r + 1, by omega⟩
  let qU : Fin d := ⟨2 * r + 2, hr⟩
  let I_L : Matrix (Fin (n qL)) (Fin (n qL)) ℂ := 1
  let I_R : Matrix (Fin (n qR)) (Fin (n qR)) ℂ := 1
  let I_U : Matrix (Fin (n qU)) (Fin (n qU)) ℂ := 1
  let locNum (m : ℕ) : Matrix (Fin m) (Fin m) ℂ := (bosonAnnihilate m)ᴴ * bosonAnnihilate m
  have hsite (p : Fin d) :
      (siteLoweringOp n p)ᴴ * siteLoweringOp n p = singleSiteMatrix n p (locNum (n p)) := by
    rw [siteLoweringOp, singleSiteMatrix_conjTranspose, ← singleSiteMatrix_mul_same]
  have hLR : adjTripleMatrix n (2 * r) hr (threeSiteTensor (locNum (n qL)) (locNum (n qR)) I_U) =
      ((siteLoweringOp n qL)ᴴ * siteLoweringOp n qL) *
        ((siteLoweringOp n qR)ᴴ * siteLoweringOp n qR) := by
    have hmul : threeSiteTensor (locNum (n qL)) (locNum (n qR)) I_U =
        threeSiteTensor (locNum (n qL)) I_R I_U * threeSiteTensor I_L (locNum (n qR)) I_U := by
      rw [← threeSiteTensor_mul, mul_one, one_mul, mul_one]
    rw [hmul, adjTripleMatrix_mul_same, adjTripleMatrix_threeSiteTensor_left,
      adjTripleMatrix_threeSiteTensor_mid, hsite qL, hsite qR]
  have hRU : adjTripleMatrix n (2 * r) hr (threeSiteTensor I_L (locNum (n qR)) (locNum (n qU))) =
      ((siteLoweringOp n qR)ᴴ * siteLoweringOp n qR) *
        ((siteLoweringOp n qU)ᴴ * siteLoweringOp n qU) := by
    have hmul : threeSiteTensor I_L (locNum (n qR)) (locNum (n qU)) =
        threeSiteTensor I_L (locNum (n qR)) I_U * threeSiteTensor I_L I_R (locNum (n qU)) := by
      rw [← threeSiteTensor_mul, mul_one, mul_one, one_mul]
    rw [hmul, adjTripleMatrix_mul_same, adjTripleMatrix_threeSiteTensor_mid,
      adjTripleMatrix_threeSiteTensor_right, hsite qR, hsite qU]
  have hLU : adjTripleMatrix n (2 * r) hr (threeSiteTensor (locNum (n qL)) I_R (locNum (n qU))) =
      ((siteLoweringOp n qL)ᴴ * siteLoweringOp n qL) *
        ((siteLoweringOp n qU)ᴴ * siteLoweringOp n qU) := by
    have hmul : threeSiteTensor (locNum (n qL)) I_R (locNum (n qU)) =
        threeSiteTensor (locNum (n qL)) I_R I_U * threeSiteTensor I_L I_R (locNum (n qU)) := by
      rw [← threeSiteTensor_mul, mul_one, one_mul, one_mul]
    rw [hmul, adjTripleMatrix_mul_same, adjTripleMatrix_threeSiteTensor_left,
      adjTripleMatrix_threeSiteTensor_right, hsite qL, hsite qU]
  dsimp only [quditResCrossKerrBlock, threeSiteCrossKerrLocal]
  rw [adjTripleMatrix_sub, adjTripleMatrix_sub, adjTripleMatrix_smul,
    adjTripleMatrix_smul, adjTripleMatrix_smul, hLR, hRU, hLU]

/-- Embedding `threeSiteSelfKerrLocal` onto `(2r, 2r + 1, 2r + 2)` via `adjTripleMatrix` recovers
`quditResSelfKerrBlock`. -/
theorem quditResSelfKerrBlock_eq_adjTripleMatrix {d : ℕ} (n : Fin d → ℕ) (r : ℕ)
    (hr : 2 * r + 2 < d) (ξSelf : Fin d → ℝ) :
    quditResSelfKerrBlock n r hr ξSelf =
      adjTripleMatrix n (2 * r) hr
        (threeSiteSelfKerrLocal (n ⟨2 * r, by omega⟩) (n ⟨2 * r + 1, by omega⟩)
          (n ⟨2 * r + 2, hr⟩)
          (ξSelf ⟨2 * r, by omega⟩) (ξSelf ⟨2 * r + 1, by omega⟩)
          (ξSelf ⟨2 * r + 2, hr⟩)) := by
  have hkerr (p : Fin d) :
      ((siteLoweringOp n p)ᴴ) ^ 2 * (siteLoweringOp n p) ^ 2 =
        singleSiteMatrix n p (((bosonAnnihilate (n p))ᴴ) ^ 2 * (bosonAnnihilate (n p)) ^ 2) := by
    rw [siteLoweringOp, singleSiteMatrix_conjTranspose, sq, sq, sq, sq,
      singleSiteMatrix_mul_same, singleSiteMatrix_mul_same, singleSiteMatrix_mul_same]
  dsimp only [quditResSelfKerrBlock, threeSiteSelfKerrLocal]
  rw [adjTripleMatrix_sub, adjTripleMatrix_sub, adjTripleMatrix_sub, adjTripleMatrix_zero,
    adjTripleMatrix_smul, adjTripleMatrix_smul, adjTripleMatrix_smul,
    adjTripleMatrix_threeSiteTensor_left, adjTripleMatrix_threeSiteTensor_mid,
    adjTripleMatrix_threeSiteTensor_right, hkerr, hkerr, hkerr]

/-- Any two three-site cross-Kerr blocks at distance `|r - r'| > 1` (`r + 1 < r' ∨ r' + 1 < r`)
commute. -/
theorem commute_quditResCrossKerrBlock_of_dist {d : ℕ} (n : Fin d → ℕ) {r r' : ℕ}
    (hr : 2 * r + 2 < d) (hr' : 2 * r' + 2 < d) (hdist : r + 1 < r' ∨ r' + 1 < r)
    (ξCross : Fin d → Fin d → ℝ) :
    Commute (quditResCrossKerrBlock n r hr ξCross) (quditResCrossKerrBlock n r' hr' ξCross) := by
  rcases hdist with h | h
  · exact commute_quditResCrossKerrBlock n hr hr' (by omega) ξCross
  · exact (commute_quditResCrossKerrBlock n hr' hr (by omega) ξCross).symm

/-- Any two combined self-Kerr plus cross-Kerr three-site blocks `H_{SK}^{(r)} + H_{CK}^{(r)}` at
distance `|r - r'| > 1` (`r + 1 < r' ∨ r' + 1 < r`) act on disjoint triples and commute. -/
theorem commute_quditResSelfKerr_add_crossKerr_of_dist {d : ℕ} (n : Fin d → ℕ) {r r' : ℕ}
    (hr : 2 * r + 2 < d) (hr' : 2 * r' + 2 < d) (hdist : r + 1 < r' ∨ r' + 1 < r)
    (ξSelf : Fin d → ℝ) (ξCross : Fin d → Fin d → ℝ) :
    Commute (quditResSelfKerrBlock n r hr ξSelf + quditResCrossKerrBlock n r hr ξCross)
      (quditResSelfKerrBlock n r' hr' ξSelf + quditResCrossKerrBlock n r' hr' ξCross) := by
  rw [quditResSelfKerrBlock_eq_adjTripleMatrix, quditResCrossKerrBlock_eq_adjTripleMatrix,
    ← adjTripleMatrix_add, quditResSelfKerrBlock_eq_adjTripleMatrix,
    quditResCrossKerrBlock_eq_adjTripleMatrix, ← adjTripleMatrix_add]
  rcases hdist with h | h
  · exact commute_adjTripleMatrix_of_disjoint n hr hr' (by omega) _ _
  · exact (commute_adjTripleMatrix_of_disjoint n hr' hr (by omega) _ _).symm

end QuditResonatorOps

end

end Papers.arxiv_2605_01494
