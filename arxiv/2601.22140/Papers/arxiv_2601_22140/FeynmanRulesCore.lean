module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2601_22140.Defs

/-!
# Free Propagators, Tree FDT, and Three-Point Feynman Rules

Formalizes the Schwinger–Keldysh leg types, free propagators, kinetic matrix inversion, tree-level
density correlators and quantum/classical FDT, vertex evaluators `vertex3`/`vertex4`, and all 13
three-point Feynman rules in Section 4.1 and Appendix A of `arXiv:2601.22140v1`:

* `SKLegType`, `propRA`, `propRR`, `propAA`, `kineticMatrix`, `propMatrix`, `prop_matrix_inv`,
  `prop_matrix_inv_right`, `propRR_split`: $S_2$ kinetic matrix inversion and propagator splitting
  (`eq (1133–1159)`).
* `sourceVEar`, `sourceVaEr`, `sourceVEaEr`, `treeRetardedNN`, `treeSymmetricNN`,
  `quantum_fdt_tree`, `classical_fdt_tree`: tree density correlators (`eq (1162–1201)`) and
  quantum/classical FDT (`eq (160, 264, 475)`).
* `vertex3`, `vertex4`, and `vertex3_arr` .. `vertex3_EaEaEa`: three- and four-point Fourier
  vertex evaluators and exact matching theorems for all 13 three-point rules
  (`eq (1222–1243)`, `eq (2112–2142)`).
-/

namespace Papers.arxiv_2601_22140

open Complex
open scoped Nat

public section

/-- Diagram leg types in the Schwinger–Keldysh expansion (`main.tex:1116–1129`):
`r` for $\delta\varphi_r$, `a` for $\varphi_a$, `Er` for $A_{rt}$, and `Ea` for $i A_{at}$. -/
inductive SKLegType : Type | r | a | Er | Ea deriving DecidableEq

/-- Retarded propagator $G_{ra}(p) = \frac{1}{\chi_0 \omega \Delta(p)}$ (`eq (1137–1140)`). -/
@[expose] noncomputable def propRA {d : ℕ} (χ₀ D : ℂ) (p : FourMomentum d) : ℂ :=
  1 / (χ₀ * (p.1 : ℂ) * diffusiveDenom D p)

/-- Symmetric propagator $G_{rr}(p)$ (`eq (1145–1150)`). -/
@[expose] noncomputable def propRR {d : ℕ} (χ₀ σ₀ β hb D : ℂ) (p : FourMomentum d) : ℂ :=
  2 * (‖p.2‖ ^ 2 : ℂ) * σ₀ * freqD hb (p.1 : ℂ) /
    (χ₀ ^ 2 * (p.1 : ℂ) ^ 2 * β * diffusiveSymDenom D p)

/-- Vanishing noise-noise propagator $G_{aa}(p) = 0$ (`main.tex:1159`). -/
@[expose] def propAA {d : ℕ} (_p : FourMomentum d) : ℂ := 0

/-- $2 \times 2$ kinetic matrix $K_2(p)$ of $i S_2$. -/
@[expose] noncomputable def kineticMatrix {d : ℕ} (χ₀ σ₀ β hb D : ℂ) (p : FourMomentum d) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -χ₀ * (p.1 : ℂ) * diffusiveDenom D p; χ₀ * (p.1 : ℂ) * diffusiveDenom D (-p),
    -(2 / β) * (‖p.2‖ ^ 2 : ℂ) * σ₀ * freqD hb (p.1 : ℂ)]

/-- $2 \times 2$ free propagator matrix $G(p) = \langle \Phi(-p)\Phi(p)^T \rangle$. -/
@[expose] noncomputable def propMatrix {d : ℕ} (χ₀ σ₀ β hb D : ℂ) (p : FourMomentum d) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![propRR χ₀ σ₀ β hb D p, propRA χ₀ D (-p); propRA χ₀ D p, propAA p]

/-- Linear background insertion $V_{E_a r}(\omega_r) = -i \omega_r \chi_0$ (`eq (1168)`). -/
@[expose] noncomputable def sourceVEar (χ₀ ω_r : ℂ) : ℂ := -Complex.I * ω_r * χ₀

/-- Linear background insertion $V_{a E_r}(\omega_a) = \omega_a \chi_0$ (`eq (1165)`). -/
@[expose] def sourceVaEr (χ₀ ω_a : ℂ) : ℂ := ω_a * χ₀

/-- Contact insertion $V_{E_a E_r} = \chi_0$ (`eq (1171)`). -/
@[expose] def sourceVEaEr (χ₀ : ℂ) : ℂ := χ₀

/-- Spatial momentum inner product $\mathbf{p} \cdot \mathbf{q} \in \mathbb{C}$. -/
@[expose] noncomputable def kDot {d : ℕ} (p q : FourMomentum d) : ℂ := (inner ℝ p.2 q.2 : ℂ)

/-- Fourier symbol of $B_{rt}$: $-i\omega$ for `.r`, $1$ for `.Er`, $0$ otherwise. -/
@[expose] noncomputable def legBrt {d : ℕ} (t : SKLegType) (p : FourMomentum d) : ℂ :=
  match t with | .r => -Complex.I * (p.1 : ℂ) | .Er => 1 | _ => 0

/-- Fourier symbol of $B_{at}$: $-i\omega$ for `.a`, $-i$ for `.Ea`, $0$ otherwise. -/
@[expose] noncomputable def legBat {d : ℕ} (t : SKLegType) (p : FourMomentum d) : ℂ :=
  match t with | .a => -Complex.I * (p.1 : ℂ) | .Ea => -Complex.I | _ => 0

/-- Spatial $B_{ri}$ coefficient: $i$ for `.r` and $0$ otherwise. -/
@[expose] noncomputable def legBriCoeff (t : SKLegType) : ℂ :=
  match t with | .r => Complex.I | _ => 0

/-- Spatial $B_{ai}$ coefficient: $i$ for `.a` and $0$ otherwise. -/
@[expose] noncomputable def legBaiCoeff (t : SKLegType) : ℂ :=
  match t with | .a => Complex.I | _ => 0

/-- Multiplicity of leg type `x` among `n` legs. -/
@[expose] def legMult {n : ℕ} (t : Fin n → SKLegType) (x : SKLegType) : ℕ :=
  (Finset.univ.filter fun i ↦ t i = x).card

/-- Integer symmetry factorial factor $\prod_{\tau} (\mathrm{mult}_\tau)!$. -/
@[expose] def symFactorNat {n : ℕ} (t : Fin n → SKLegType) : ℕ :=
  (legMult t .r)! * (legMult t .a)! * (legMult t .Er)! * (legMult t .Ea)!

/-- Complex symmetry factorial factor $\prod_{\tau} (\mathrm{mult}_\tau)!$. -/
@[expose] def symFactor {n : ℕ} (t : Fin n → SKLegType) : ℂ := (symFactorNat t : ℂ)

/-- Unsymmetrized $S_3$ monomial evaluation for `(j₀, j₁, j₂)`. -/
@[expose] noncomputable def vertex3Term {d : ℕ} (χ₁ σ₁ β ħ : ℂ)
    (t : Fin 3 → SKLegType) (p : Fin 3 → FourMomentum d) (j₀ j₁ j₂ : Fin 3) : ℂ :=
  let brt j := legBrt (t j) (p j); let bat j := legBat (t j) (p j)
  let br j := legBriCoeff (t j); let ba j := legBaiCoeff (t j)
  let om j := ((p j).1 : ℂ); let fD j := freqD (ħ * β) (om j)
  (χ₁ / 2) * brt j₀ * brt j₁ * bat j₂ + (χ₁ * ħ ^ 2 / 24) * bat j₀ * bat j₁ * bat j₂ -
    σ₁ * brt j₀ * (ba j₁ * br j₂ * kDot (p j₁) (p j₂)) * (-Complex.I * om j₂) -
    (ħ ^ 2 * σ₁ / 8) * (ba j₀ * ba j₁ * kDot (p j₀) (p j₁)) * (-Complex.I * om j₂) * bat j₂ +
    (Complex.I * σ₁ / β) *
      (brt j₀ * (ba j₁ * ba j₂ * kDot (p j₁) (p j₂)) * fD j₂ +
        bat j₀ * (br j₁ * ba j₂ * kDot (p j₁) (p j₂)) * fD j₂ -
        (br j₀ * ba j₁ * kDot (p j₀) (p j₁)) * fD j₂ * bat j₂)

/-- Three-point Fourier vertex evaluator
$i \sum_{\sigma \in S_3} \mathrm{term}(\sigma) / \prod m!$. -/
@[expose] noncomputable def vertex3 {d : ℕ} (χ₁ σ₁ β ħ : ℂ)
    (t : Fin 3 → SKLegType) (p : Fin 3 → FourMomentum d) : ℂ :=
  Complex.I * (∑ σ : Equiv.Perm (Fin 3), vertex3Term χ₁ σ₁ β ħ t p (σ 0) (σ 1) (σ 2)) /
    symFactor t

/-- Unsymmetrized $\mathcal{L}_4$ monomial evaluation for `(j₀, j₁, j₂, j₃)`. -/
@[expose] noncomputable def vertex4Term {d : ℕ} (χ₂ σ₂ β ħ : ℂ)
    (t : Fin 4 → SKLegType) (q : Fin 4 → FourMomentum d) (j₀ j₁ j₂ j₃ : Fin 4) : ℂ :=
  let brt j := legBrt (t j) (q j); let bat j := legBat (t j) (q j)
  let br j := legBriCoeff (t j); let ba j := legBaiCoeff (t j)
  let om j := ((q j).1 : ℂ); let fD := freqD (ħ * β)
  (χ₂ / 6) * brt j₀ * brt j₁ * brt j₂ * bat j₃ +
    (χ₂ * ħ ^ 2 / 24) * brt j₀ * bat j₁ * bat j₂ * bat j₃ -
    (σ₂ / 2) * brt j₀ * brt j₁ *
      (ba j₂ * br j₃ * kDot (q j₂) (q j₃)) * (-Complex.I * om j₃) -
    (ħ ^ 2 * σ₂ / 8) * bat j₀ * bat j₁ *
      (ba j₂ * br j₃ * kDot (q j₂) (q j₃)) * (-Complex.I * om j₃) -
    (ħ ^ 2 * σ₂ / 8) * (ba j₀ * ba j₁ * kDot (q j₀) (q j₁)) *
      (-Complex.I * (om j₂ + om j₃)) * bat j₂ * brt j₃ +
    (Complex.I * σ₂ / β) *
      ((1 / 2 : ℂ) * brt j₀ * brt j₁ * (ba j₂ * ba j₃ * kDot (q j₂) (q j₃)) * fD (om j₃) +
        (ħ ^ 2 / 8) * bat j₀ * bat j₁ * (ba j₂ * ba j₃ * kDot (q j₂) (q j₃)) * fD (om j₃) +
        bat j₀ * brt j₁ * (br j₂ * ba j₃ * kDot (q j₂) (q j₃)) * fD (om j₃) -
        (br j₀ * ba j₁ * kDot (q j₀) (q j₁)) * fD (om j₂ + om j₃) * bat j₂ * brt j₃)

/-- Four-point Fourier vertex evaluator
$i \sum_{\sigma \in S_4} \mathrm{term}(\sigma) / \prod m!$. -/
@[expose] noncomputable def vertex4 {d : ℕ} (χ₂ σ₂ β ħ : ℂ)
    (t : Fin 4 → SKLegType) (q : Fin 4 → FourMomentum d) : ℂ :=
  Complex.I * (∑ σ : Equiv.Perm (Fin 4), vertex4Term χ₂ σ₂ β ħ t q (σ 0) (σ 1) (σ 2) (σ 3)) /
    symFactor t

/-! ### Definitional unfolding lemmas -/

theorem propRA_def {d : ℕ} (χ₀ D : ℂ) (p : FourMomentum d) :
    propRA χ₀ D p = 1 / (χ₀ * (p.1 : ℂ) * diffusiveDenom D p) := rfl
theorem propRR_def {d : ℕ} (χ₀ σ₀ β hb D : ℂ) (p : FourMomentum d) :
    propRR χ₀ σ₀ β hb D p = 2 * (‖p.2‖ ^ 2 : ℂ) * σ₀ * freqD hb (p.1 : ℂ) /
      (χ₀ ^ 2 * (p.1 : ℂ) ^ 2 * β * diffusiveSymDenom D p) := rfl
@[simp] theorem propAA_def {d : ℕ} (p : FourMomentum d) : propAA p = 0 := rfl
theorem kineticMatrix_def {d : ℕ} (χ₀ σ₀ β hb D : ℂ) (p : FourMomentum d) :
    kineticMatrix χ₀ σ₀ β hb D p = !![0, -χ₀ * (p.1 : ℂ) * diffusiveDenom D p;
      χ₀ * (p.1 : ℂ) * diffusiveDenom D (-p),
      -(2 / β) * (‖p.2‖ ^ 2 : ℂ) * σ₀ * freqD hb (p.1 : ℂ)] := rfl
theorem propMatrix_def {d : ℕ} (χ₀ σ₀ β hb D : ℂ) (p : FourMomentum d) :
    propMatrix χ₀ σ₀ β hb D p =
      !![propRR χ₀ σ₀ β hb D p, propRA χ₀ D (-p); propRA χ₀ D p, propAA p] := rfl
theorem sourceVEar_def (χ₀ ω_r : ℂ) : sourceVEar χ₀ ω_r = -Complex.I * ω_r * χ₀ := rfl
theorem sourceVaEr_def (χ₀ ω_a : ℂ) : sourceVaEr χ₀ ω_a = ω_a * χ₀ := rfl
theorem sourceVEaEr_def (χ₀ : ℂ) : sourceVEaEr χ₀ = χ₀ := rfl
@[simp] theorem kDot_def {d : ℕ} (p q : FourMomentum d) : kDot p q = (inner ℝ p.2 q.2 : ℂ) := rfl
theorem legBrt_def {d : ℕ} (t : SKLegType) (p : FourMomentum d) :
    legBrt t p = match t with | .r => -Complex.I * (p.1 : ℂ) | .Er => 1 | _ => 0 := rfl
theorem legBat_def {d : ℕ} (t : SKLegType) (p : FourMomentum d) :
    legBat t p = match t with | .a => -Complex.I * (p.1 : ℂ) | .Ea => -Complex.I | _ => 0 := rfl
theorem legBriCoeff_def (t : SKLegType) :
    legBriCoeff t = match t with | .r => Complex.I | _ => 0 := rfl
theorem legBaiCoeff_def (t : SKLegType) :
    legBaiCoeff t = match t with | .a => Complex.I | _ => 0 := rfl
theorem legMult_def {n : ℕ} (t : Fin n → SKLegType) (x : SKLegType) :
    legMult t x = (Finset.univ.filter fun i ↦ t i = x).card := rfl
theorem symFactorNat_def {n : ℕ} (t : Fin n → SKLegType) :
    symFactorNat t = (legMult t .r)! * (legMult t .a)! * (legMult t .Er)! * (legMult t .Ea)! :=
  rfl
theorem symFactor_def {n : ℕ} (t : Fin n → SKLegType) : symFactor t = (symFactorNat t : ℂ) := rfl
theorem vertex3_def {d : ℕ} (χ₁ σ₁ β ħ : ℂ) (t : Fin 3 → SKLegType) (p : Fin 3 → FourMomentum d) :
    vertex3 χ₁ σ₁ β ħ t p = Complex.I *
      (∑ σ : Equiv.Perm (Fin 3), vertex3Term χ₁ σ₁ β ħ t p (σ 0) (σ 1) (σ 2)) / symFactor t :=
  rfl
theorem vertex4_def {d : ℕ} (χ₂ σ₂ β ħ : ℂ) (t : Fin 4 → SKLegType) (q : Fin 4 → FourMomentum d) :
    vertex4 χ₂ σ₂ β ħ t q = Complex.I *
      (∑ σ : Equiv.Perm (Fin 4), vertex4Term χ₂ σ₂ β ħ t q (σ 0) (σ 1) (σ 2) (σ 3)) /
        symFactor t := rfl

/-! ### Free propagators, kinetic matrix inversion, and tree FDT (`eq (1133–1201)`) -/

private noncomputable def freqDRegDen (hb ω : ℂ) : ℂ :=
  if hb * ω = 0 then 1 else Complex.sinh (hb * ω / 2)

private lemma freqDRegDen_ne_zero {hb ω : ℂ}
    (hsh : hb * ω ≠ 0 → Complex.sinh (hb * ω / 2) ≠ 0) :
    freqDRegDen hb ω ≠ 0 := by
  unfold freqDRegDen
  split_ifs with h0
  · exact one_ne_zero
  · exact hsh h0

private lemma freqD_eq_div_regDen (hb ω : ℂ) :
    freqD hb ω =
      (if hb * ω = 0 then 1 else (hb * ω / 2) * Complex.cosh (hb * ω / 2)) /
        freqDRegDen hb ω := by
  by_cases h0 : hb * ω = 0
  · simp [freqD_def, freqDRegDen, h0]
  · have hz : hb * ω / 2 ≠ 0 := div_ne_zero h0 two_ne_zero
    simp only [freqD_def, freqDRegDen, h0, ↓reduceIte, Complex.mulCoth_of_ne_zero hz,
      Complex.coth_def]
    ring

private lemma sinh_neg_freq_ne_zero {hb ω : ℂ}
    (hsh : hb * ω ≠ 0 → Complex.sinh (hb * ω / 2) ≠ 0) :
    hb * (-ω) ≠ 0 → Complex.sinh (hb * (-ω) / 2) ≠ 0 := by
  intro hneg h0
  have h1 : hb * ω ≠ 0 := fun h ↦ hneg (by rw [mul_neg, h, neg_zero])
  rw [mul_neg, neg_div, Complex.sinh_neg, neg_eq_zero] at h0
  exact hsh h1 h0

/-- Exact matrix inversion `-K_2(p) * G(p) = 1` for the free SK kinetic matrix. -/
theorem prop_matrix_inv {d : ℕ} {χ₀ σ₀ β hb D : ℂ} {p : FourMomentum d}
    (hχ₀ : χ₀ ≠ 0) (hω : (p.1 : ℂ) ≠ 0) (hβ : β ≠ 0)
    (hΔ : diffusiveDenom D p ≠ 0) (hΔneg : diffusiveDenom D (-p) ≠ 0)
    (hsh : hb * (p.1 : ℂ) ≠ 0 → Complex.sinh (hb * (p.1 : ℂ) / 2) ≠ 0) :
    -kineticMatrix χ₀ σ₀ β hb D p * propMatrix χ₀ σ₀ β hb D p = 1 := by
  have hS : diffusiveSymDenom D p ≠ 0 := by
    rw [← diffusiveDenom_mul_neg D p]; exact mul_ne_zero hΔ hΔneg
  have hfd := freqDRegDen_ne_zero hsh
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, kineticMatrix_def, propMatrix_def, propRA_def,
      propRR_def, propAA_def, ← diffusiveDenom_mul_neg D p, freqD_eq_div_regDen] <;>
    field_simp [hχ₀, hω, hβ, hΔ, hΔneg, hS, hfd]
  ring

/-- Right-inverse form `-G(p) * K_2(p) = 1` for the free SK kinetic matrix. -/
theorem prop_matrix_inv_right {d : ℕ} {χ₀ σ₀ β hb D : ℂ} {p : FourMomentum d}
    (hχ₀ : χ₀ ≠ 0) (hω : (p.1 : ℂ) ≠ 0) (hβ : β ≠ 0)
    (hΔ : diffusiveDenom D p ≠ 0) (hΔneg : diffusiveDenom D (-p) ≠ 0)
    (hsh : hb * (p.1 : ℂ) ≠ 0 → Complex.sinh (hb * (p.1 : ℂ) / 2) ≠ 0) :
    -propMatrix χ₀ σ₀ β hb D p * kineticMatrix χ₀ σ₀ β hb D p = 1 := by
  have hS : diffusiveSymDenom D p ≠ 0 := by
    rw [← diffusiveDenom_mul_neg D p]; exact mul_ne_zero hΔ hΔneg
  have hfd := freqDRegDen_ne_zero hsh
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, kineticMatrix_def, propMatrix_def, propRA_def,
      propRR_def, propAA_def, ← diffusiveDenom_mul_neg D p, freqD_eq_div_regDen] <;>
    field_simp [hχ₀, hω, hβ, hΔ, hΔneg, hS, hfd]
  ring

/-- Propagator partial-fraction splitting (`eq (1152–1154)`). -/
theorem propRR_split {d : ℕ} {χ₀ σ₀ β hb D : ℂ} {p : FourMomentum d}
    (hσ : σ₀ = D * χ₀) (hχ₀ : χ₀ ≠ 0) (hω : (p.1 : ℂ) ≠ 0) (hβ : β ≠ 0)
    (hΔ : diffusiveDenom D p ≠ 0) (hΔneg : diffusiveDenom D (-p) ≠ 0)
    (hsh : hb * (p.1 : ℂ) ≠ 0 → Complex.sinh (hb * (p.1 : ℂ) / 2) ≠ 0) :
    propRR χ₀ σ₀ β hb D p = (freqD hb (p.1 : ℂ) / (χ₀ * (p.1 : ℂ) ^ 2 * β)) *
      (1 / diffusiveDenom D p + 1 / diffusiveDenom D (-p)) := by
  have hadd : diffusiveDenom D p + diffusiveDenom D (-p) = 2 * D * (‖p.2‖ ^ 2 : ℂ) := by
    simp only [diffusiveDenom_def, Prod.fst_neg, Prod.snd_neg, norm_neg, Complex.ofReal_neg]; ring
  have hfd := freqDRegDen_ne_zero hsh
  set fnum : ℂ := if hb * (p.1 : ℂ) = 0 then 1
    else (hb * (p.1 : ℂ) / 2) * Complex.cosh (hb * (p.1 : ℂ) / 2)
  have hfd_eq : freqD hb (p.1 : ℂ) = fnum / freqDRegDen hb (p.1 : ℂ) :=
    freqD_eq_div_regDen hb (p.1 : ℂ)
  rw [propRR_def, hσ, ← diffusiveDenom_mul_neg D p, hfd_eq]
  have hS : diffusiveDenom D p * diffusiveDenom D (-p) ≠ 0 := mul_ne_zero hΔ hΔneg
  field_simp [hχ₀, hω, hβ, hΔ, hΔneg, hS, hfd]
  linear_combination -fnum * hadd

/-- Tree-level retarded density-density correlator $G^R_{nn}(p)_{\mathrm{tree}}$
(`eq (1175–1189)`). -/
theorem treeRetardedNN {d : ℕ} {χ₀ σ₀ D : ℂ} {p : FourMomentum d}
    (hσ : σ₀ = D * χ₀) (hχ₀ : χ₀ ≠ 0) (hω : (p.1 : ℂ) ≠ 0) (hΔ : diffusiveDenom D p ≠ 0) :
    sourceVEar χ₀ (-(p.1 : ℂ)) * propRA χ₀ D p * sourceVaEr χ₀ (p.1 : ℂ) + sourceVEaEr χ₀ =
      (‖p.2‖ ^ 2 : ℂ) * σ₀ / diffusiveDenom D p := by
  have htail : sourceVEar χ₀ (-(p.1 : ℂ)) * propRA χ₀ D p = Complex.I / diffusiveDenom D p := by
    rw [sourceVEar_def, propRA_def]
    field_simp [hχ₀, hω]
  rw [htail, sourceVaEr_def, sourceVEaEr_def, hσ]
  field_simp [hΔ]
  rw [diffusiveDenom_def]
  ring

/-- Tree-level symmetric density-density correlator $G^S_{nn}(p)_{\mathrm{tree}}$
(`eq (1192–1200)`). -/
theorem treeSymmetricNN {d : ℕ} {χ₀ σ₀ β hb D : ℂ} {p : FourMomentum d}
    (hχ₀ : χ₀ ≠ 0) (hω : (p.1 : ℂ) ≠ 0) (hβ : β ≠ 0)
    (hΔS : diffusiveSymDenom D p ≠ 0)
    (hsh : hb * (p.1 : ℂ) ≠ 0 → Complex.sinh (hb * (p.1 : ℂ) / 2) ≠ 0) :
    sourceVEar χ₀ (-(p.1 : ℂ)) * propRR χ₀ σ₀ β hb D p * sourceVEar χ₀ (p.1 : ℂ) =
      (2 / β) * ((‖p.2‖ ^ 2 : ℂ) * σ₀ * freqD hb (p.1 : ℂ) / diffusiveSymDenom D p) := by
  have hfd := freqDRegDen_ne_zero hsh
  rw [sourceVEar_def, sourceVEar_def, propRR_def, freqD_eq_div_regDen]
  field_simp [hχ₀, hω, hβ, hΔS, hfd]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma treeRetarded_im {d : ℕ} (σ₀ D : ℝ) {p : FourMomentum d} :
    (((‖p.2‖ ^ 2 : ℂ) * (σ₀ : ℂ)) / diffusiveDenom (D : ℂ) p).im =
      ‖p.2‖ ^ 2 * σ₀ * p.1 / ((D * ‖p.2‖ ^ 2) ^ 2 + p.1 ^ 2) := by
  have hnum : (‖p.2‖ ^ 2 : ℂ) * (σ₀ : ℂ) = ((‖p.2‖ ^ 2 * σ₀ : ℝ) : ℂ) := by push_cast; rfl
  have hden : diffusiveDenom (D : ℂ) p =
      ((D * ‖p.2‖ ^ 2 : ℝ) : ℂ) + ((-p.1 : ℝ) : ℂ) * Complex.I := by
    rw [diffusiveDenom_def]; push_cast; ring
  rw [hnum, hden, Complex.div_im]
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, zero_div, zero_sub, Complex.add_im, Complex.mul_im,
    mul_one, zero_add, Complex.normSq_apply]; ring

private lemma diffusiveDenom_ne_zero_of_freq {d : ℕ} (D : ℝ) {p : FourMomentum d} (hω : p.1 ≠ 0) :
    diffusiveDenom (D : ℂ) p ≠ 0 := by
  intro h0; have him := congrArg Complex.im h0
  rw [diffusiveDenom_def, ← Complex.ofReal_pow] at him
  simp only [Complex.sub_im, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, one_mul, zero_add, zero_sub] at him
  exact hω (neg_eq_zero.mp him)

private lemma diffusiveSymDenom_ne_zero_of_freq {d : ℕ} (D : ℝ) {p : FourMomentum d}
    (hω : p.1 ≠ 0) : diffusiveSymDenom (D : ℂ) p ≠ 0 := by
  rw [diffusiveSymDenom_def]
  have hpos : 0 < (D * ‖p.2‖ ^ 2) ^ 2 + p.1 ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hω)
  rw [show ((D : ℂ) * (‖p.2‖ ^ 2 : ℂ)) ^ 2 + (p.1 : ℂ) ^ 2 =
      (((D * ‖p.2‖ ^ 2) ^ 2 + p.1 ^ 2 : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma tree_fdt_core {d : ℕ} {χ₀ σ₀ D β : ℝ} (hb c : ℂ) {p : FourMomentum d}
    (hσ : σ₀ = D * χ₀) (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0) (hω : p.1 ≠ 0)
    (hsh : hb * (p.1 : ℂ) ≠ 0 → Complex.sinh (hb * (p.1 : ℂ) / 2) ≠ 0)
    (hc : (2 / (β : ℂ)) * freqD hb (p.1 : ℂ) = c * (p.1 : ℂ)) :
    sourceVEar (χ₀ : ℂ) (-(p.1 : ℂ)) * propRR (χ₀ : ℂ) (σ₀ : ℂ) (β : ℂ) hb (D : ℂ) p *
        sourceVEar (χ₀ : ℂ) (p.1 : ℂ) =
      c * (((sourceVEar (χ₀ : ℂ) (-(p.1 : ℂ)) * propRA (χ₀ : ℂ) (D : ℂ) p *
        sourceVaEr (χ₀ : ℂ) (p.1 : ℂ) + sourceVEaEr (χ₀ : ℂ)).im : ℝ) : ℂ) := by
  have hχ₀C : (χ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hχ₀
  have hωC : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hσC : (σ₀ : ℂ) = (D : ℂ) * (χ₀ : ℂ) := by exact_mod_cast hσ
  rw [treeSymmetricNN hχ₀C hωC hβC (diffusiveSymDenom_ne_zero_of_freq D hω) hsh,
    treeRetardedNN hσC hχ₀C hωC (diffusiveDenom_ne_zero_of_freq D hω),
    treeRetarded_im σ₀ D, diffusiveSymDenom_def]; push_cast
  calc (2 / (β : ℂ)) * ((‖p.2‖ ^ 2 : ℂ) * (σ₀ : ℂ) * freqD hb (p.1 : ℂ) /
        (((D : ℂ) * (‖p.2‖ ^ 2 : ℂ)) ^ 2 + (p.1 : ℂ) ^ 2))
      = ((2 / (β : ℂ)) * freqD hb (p.1 : ℂ)) * ((‖p.2‖ ^ 2 : ℂ) * (σ₀ : ℂ) /
          (((D : ℂ) * (‖p.2‖ ^ 2 : ℂ)) ^ 2 + (p.1 : ℂ) ^ 2)) := by ring
    _ = c * (p.1 : ℂ) * ((‖p.2‖ ^ 2 : ℂ) * (σ₀ : ℂ) /
          (((D : ℂ) * (‖p.2‖ ^ 2 : ℂ)) ^ 2 + (p.1 : ℂ) ^ 2)) := by rw [hc]
    _ = c * (((‖p.2‖ ^ 2 : ℂ) * (σ₀ : ℂ) * (p.1 : ℂ)) /
          (((D : ℂ) * (‖p.2‖ ^ 2 : ℂ)) ^ 2 + (p.1 : ℂ) ^ 2)) := by ring

/-- Tree-level quantum fluctuation-dissipation theorem (`eq (264, 475)`). -/
theorem quantum_fdt_tree {d : ℕ} {χ₀ σ₀ D β ħ : ℝ} {p : FourMomentum d}
    (hσ : σ₀ = D * χ₀) (hχ₀ : χ₀ ≠ 0) (hβ : 0 < β) (hħ : 0 < ħ) (hω : p.1 ≠ 0) :
    sourceVEar (χ₀ : ℂ) (-(p.1 : ℂ)) *
        propRR (χ₀ : ℂ) (σ₀ : ℂ) (β : ℂ) ((ħ * β : ℝ) : ℂ) (D : ℂ) p *
        sourceVEar (χ₀ : ℂ) (p.1 : ℂ) =
      ((ħ * Real.coth (ħ * β * p.1 / 2) *
        (sourceVEar (χ₀ : ℂ) (-(p.1 : ℂ)) * propRA (χ₀ : ℂ) (D : ℂ) p *
          sourceVaEr (χ₀ : ℂ) (p.1 : ℂ) + sourceVEaEr (χ₀ : ℂ)).im : ℝ) : ℂ) := by
  have hne : ħ * β * p.1 / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hħ.ne' hβ.ne') hω) two_ne_zero
  have hsh : ((ħ * β : ℝ) : ℂ) * (p.1 : ℂ) ≠ 0 →
      Complex.sinh (((ħ * β : ℝ) : ℂ) * (p.1 : ℂ) / 2) ≠ 0 := fun _ ↦ by
    rw [show (((ħ * β : ℝ) : ℂ) * (p.1 : ℂ) / 2) = ((ħ * β * p.1 / 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_sinh, Complex.ofReal_ne_zero]
    exact Real.sinh_ne_zero.mpr hne
  have hc : (2 / (β : ℂ)) * freqD ((ħ * β : ℝ) : ℂ) (p.1 : ℂ) =
      ((ħ * Real.coth (ħ * β * p.1 / 2) : ℝ) : ℂ) * (p.1 : ℂ) := by
    rw [freqD_def, show (((ħ * β : ℝ) : ℂ) * (p.1 : ℂ) / 2) = ((ħ * β * p.1 / 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.mulCoth_ofReal, Real.mulCoth_of_ne_zero hne]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hβ.ne']
  simpa only [Complex.ofReal_mul] using
    tree_fdt_core ((ħ * β : ℝ) : ℂ) ((ħ * Real.coth (ħ * β * p.1 / 2) : ℝ) : ℂ)
      hσ hχ₀ hβ.ne' hω hsh hc

/-- Tree-level classical fluctuation-dissipation theorem at $\hbar = 0$ (`eq (160)`). -/
theorem classical_fdt_tree {d : ℕ} {χ₀ σ₀ D β : ℝ} {p : FourMomentum d}
    (hσ : σ₀ = D * χ₀) (hχ₀ : χ₀ ≠ 0) (hβ : β ≠ 0) (hω : p.1 ≠ 0) :
    sourceVEar (χ₀ : ℂ) (-(p.1 : ℂ)) * propRR (χ₀ : ℂ) (σ₀ : ℂ) (β : ℂ) 0 (D : ℂ) p *
        sourceVEar (χ₀ : ℂ) (p.1 : ℂ) =
      (((2 / (β * p.1)) *
        (sourceVEar (χ₀ : ℂ) (-(p.1 : ℂ)) * propRA (χ₀ : ℂ) (D : ℂ) p *
          sourceVaEr (χ₀ : ℂ) (p.1 : ℂ) + sourceVEaEr (χ₀ : ℂ)).im : ℝ) : ℂ) := by
  have hsh : (0 : ℂ) * (p.1 : ℂ) ≠ 0 → Complex.sinh ((0 : ℂ) * (p.1 : ℂ) / 2) ≠ 0 :=
    fun h ↦ absurd (zero_mul (p.1 : ℂ)) h
  have hc : (2 / (β : ℂ)) * freqD 0 (p.1 : ℂ) = ((2 / (β * p.1) : ℝ) : ℂ) * (p.1 : ℂ) := by
    rw [freqD_hb_zero]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hβ, Complex.ofReal_ne_zero.mpr hω]
  simpa only [Complex.ofReal_mul] using
    tree_fdt_core 0 ((2 / (β * p.1) : ℝ) : ℂ) hσ hχ₀ hβ hω hsh hc

/-! ### Momentum-conservation and $S_2 / S_3$ sum helpers -/

private lemma kDot_comm {d : ℕ} (p q : FourMomentum d) : kDot p q = kDot q p := by
  simp only [kDot_def, real_inner_comm]
private lemma kDot_self {d : ℕ} (p : FourMomentum d) : kDot p p = (‖p.2‖ ^ 2 : ℂ) := by
  simp only [kDot_def, real_inner_self_eq_norm_sq, Complex.ofReal_pow]
private lemma kDot_neg_right {d : ℕ} (p q : FourMomentum d) : kDot p (-q) = -kDot p q := by
  simp only [kDot_def, Prod.snd_neg, inner_neg_right, Complex.ofReal_neg]
private lemma kDot_neg_left {d : ℕ} (p q : FourMomentum d) : kDot (-p) q = -kDot p q := by
  simp only [kDot_def, Prod.snd_neg, inner_neg_left, Complex.ofReal_neg]
private lemma kDot_add_right {d : ℕ} (p q r : FourMomentum d) :
    kDot p (q + r) = kDot p q + kDot p r := by
  simp only [kDot_def, Prod.snd_add, inner_add_right, Complex.ofReal_add]
private lemma kDot_add_left {d : ℕ} (p q r : FourMomentum d) :
    kDot (p + q) r = kDot p r + kDot q r := by
  simp only [kDot_def, Prod.snd_add, inner_add_left, Complex.ofReal_add]
private lemma vec3_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
@[local simp] private lemma I_pow_2 : Complex.I ^ 2 = -1 := Complex.I_sq
@[local simp] private lemma I_pow_3 : Complex.I ^ 3 = -Complex.I := by simp
@[local simp] private lemma I_pow_4 : Complex.I ^ 4 = 1 := by simp
@[local simp] private lemma I_pow_5 : Complex.I ^ 5 = Complex.I := by
  rw [pow_succ, I_pow_4, one_mul]
@[local simp] private lemma I_pow_6 : Complex.I ^ 6 = -1 := by
  rw [pow_succ, I_pow_5, ← sq, Complex.I_sq]
private lemma symFactor_eq {n : ℕ} (t : Fin n → SKLegType) (k : ℕ) (hk : symFactorNat t = k) :
    symFactor t = (k : ℂ) := by rw [symFactor_def, hk]

private lemma sum_perm_succ {n : ℕ} (f : Equiv.Perm (Fin (n + 1)) → ℂ) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), f σ) = ∑ p : Fin (n + 1),
      ∑ e : Equiv.Perm (Fin n), f (Equiv.Perm.decomposeFin.symm (p, e)) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
private lemma perm_apply_1 {n : ℕ} (p : Fin (n + 2)) (e : Equiv.Perm (Fin (n + 1))) :
    (Equiv.Perm.decomposeFin.symm (p, e)) 1 = Equiv.swap 0 p (e 0).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ e p 0
private lemma perm_apply_2 {n : ℕ} (p : Fin (n + 3)) (e : Equiv.Perm (Fin (n + 2))) :
    (Equiv.Perm.decomposeFin.symm (p, e)) 2 = Equiv.swap 0 p (e 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ e p 1

private lemma sum_perm_fin2 (g : Fin 2 → Fin 2 → ℂ) :
    (∑ σ : Equiv.Perm (Fin 2), g (σ 0) (σ 1)) = g 0 1 + g 1 0 := by
  have h1 : (default : Equiv.Perm (Fin 1)) 0 = 0 := Fin.eq_zero _
  rw [sum_perm_succ, Fin.sum_univ_two]
  simp only [Fintype.sum_unique, Equiv.Perm.decomposeFin_symm_apply_zero, perm_apply_1, h1,
    Fin.reduceSucc, Equiv.swap_apply_def, Fin.isValue]; norm_num [Fin.ext_iff]

private lemma sum_perm_fin3 (g : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    (∑ σ : Equiv.Perm (Fin 3), g (σ 0) (σ 1) (σ 2)) =
      g 0 1 2 + g 0 2 1 + g 1 0 2 + g 1 2 0 + g 2 0 1 + g 2 1 0 := by
  rw [sum_perm_succ, Fin.sum_univ_three]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, perm_apply_1, perm_apply_2]
  rw [sum_perm_fin2 (fun a b ↦ g 0 (Equiv.swap 0 0 a.succ) (Equiv.swap 0 0 b.succ)),
    sum_perm_fin2 (fun a b ↦ g 1 (Equiv.swap 0 1 a.succ) (Equiv.swap 0 1 b.succ)),
    sum_perm_fin2 (fun a b ↦ g 2 (Equiv.swap 0 2 a.succ) (Equiv.swap 0 2 b.succ))]
  simp only [Fin.reduceSucc, Equiv.swap_apply_def, Fin.isValue]; norm_num [Fin.ext_iff]; ring

private theorem vertex3_unfold {d : ℕ} (χ₁ σ₁ β ħ : ℂ) (τs : Fin 3 → SKLegType)
    (ps : Fin 3 → FourMomentum d) (n : ℕ) (hn : symFactorNat τs = n) :
    vertex3 χ₁ σ₁ β ħ τs ps = Complex.I *
      (vertex3Term χ₁ σ₁ β ħ τs ps 0 1 2 + vertex3Term χ₁ σ₁ β ħ τs ps 0 2 1 +
       vertex3Term χ₁ σ₁ β ħ τs ps 1 0 2 + vertex3Term χ₁ σ₁ β ħ τs ps 1 2 0 +
       vertex3Term χ₁ σ₁ β ħ τs ps 2 0 1 + vertex3Term χ₁ σ₁ β ħ τs ps 2 1 0) / (n : ℂ) := by
  rw [vertex3_def, sum_perm_fin3, symFactor_eq _ n hn]

/-! ### All 13 three-point Feynman rules (`eq (1222–1243)`, `eq (2112–2142)`) -/

/-- Three-point `arr` rule (`eq (1222–1224)`). -/
theorem vertex3_arr {d : ℕ} (χ₁ σ₁ β ħ : ℂ) {p₁ p₂ p₃ : FourMomentum d} (hp : p₁ + p₂ + p₃ = 0) :
    vertex3 χ₁ σ₁ β ħ ![.a, .r, .r] ![p₁, p₂, p₃] = (Complex.I / 2) * (p₂.1 : ℂ) * (p₃.1 : ℂ) *
      (χ₁ * Complex.I * (p₁.1 : ℂ) + σ₁ * (‖p₁.2‖ ^ 2 : ℂ)) := by
  have hp3 := eq_neg_of_add_eq_zero_right hp
  rw [vertex3_unfold _ _ _ _ _ _ 2 (by decide)]
  simp only [vertex3Term, legBrt, legBat, legBriCoeff, legBaiCoeff, vec3_0, vec3_1, vec3_2]
  subst hp3
  simp only [Prod.fst_neg, Prod.fst_add, Complex.ofReal_neg, Complex.ofReal_add,
    kDot_neg_right, kDot_neg_left, kDot_add_right, kDot_add_left, kDot_self]
  ring_nf; simp; ring

/-- Three-point `aar` rule (`eq (1227–1233)`). -/
theorem vertex3_aar {d : ℕ} (χ₁ σ₁ β ħ : ℂ) {p₁ p₂ p₃ : FourMomentum d}
    (_hp : p₁ + p₂ + p₃ = 0) (hβ : β ≠ 0)
    (hsh₁ : ħ * β * (p₁.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p₁.1 : ℂ) / 2) ≠ 0)
    (hsh₂ : ħ * β * (p₂.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p₂.1 : ℂ) / 2) ≠ 0) :
    vertex3 χ₁ σ₁ β ħ ![.a, .a, .r] ![p₁, p₂, p₃] =
      -(σ₁ / (2 * β)) * (Complex.I * (p₃.1 : ℂ) * kDot p₁ p₂ *
          (freqD (ħ * β) (p₁.1 : ℂ) + freqD (ħ * β) (p₂.1 : ℂ)) +
        (Complex.I * (p₂.1 : ℂ) * kDot p₁ p₃ - Complex.I * (p₁.1 : ℂ) * kDot p₂ p₃) *
          (freqD (ħ * β) (p₁.1 : ℂ) - freqD (ħ * β) (p₂.1 : ℂ))) := by
  have hfd₁ := freqDRegDen_ne_zero hsh₁
  have hfd₂ := freqDRegDen_ne_zero hsh₂
  rw [vertex3_unfold _ _ _ _ _ _ 2 (by decide)]
  simp only [vertex3Term, legBrt, legBat, legBriCoeff, legBaiCoeff, vec3_0, vec3_1, vec3_2,
    kDot_comm p₂ p₁, kDot_comm p₃ p₁, kDot_comm p₃ p₂]
  rw [freqD_eq_div_regDen (ħ * β) (p₁.1 : ℂ), freqD_eq_div_regDen (ħ * β) (p₂.1 : ℂ)]
  field_simp [hβ, hfd₁, hfd₂]
  ring_nf; simp

/-- Three-point `aaa` rule (`eq (1236–1243)`). -/
theorem vertex3_aaa {d : ℕ} (χ₁ σ₁ β ħ : ℂ) {p₁ p₂ p₃ : FourMomentum d}
    (_hp : p₁ + p₂ + p₃ = 0) : vertex3 χ₁ σ₁ β ħ ![.a, .a, .a] ![p₁, p₂, p₃] =
      -(ħ ^ 2 * χ₁ / 24) * (p₁.1 : ℂ) * (p₂.1 : ℂ) * (p₃.1 : ℂ) -
        (Complex.I * ħ ^ 2 * σ₁ / 24) * (kDot p₁ p₂ * (p₃.1 : ℂ) ^ 2 +
          kDot p₂ p₃ * (p₁.1 : ℂ) ^ 2 + kDot p₃ p₁ * (p₂.1 : ℂ) ^ 2) := by
  rw [vertex3_unfold _ _ _ _ _ _ 6 (by decide)]
  simp only [vertex3Term, legBrt, legBat, legBriCoeff, legBaiCoeff, vec3_0, vec3_1, vec3_2,
    kDot_comm p₂ p₁, kDot_comm p₁ p₃, kDot_comm p₃ p₂]
  ring_nf; simp; ring

/-- Three-point `Earr` rule (`eq (2112–2113)`). -/
theorem vertex3_Earr {d : ℕ} (χ₁ σ₁ β ħ : ℂ) {p₁ p₂ p₃ : FourMomentum d}
    (_hp : p₁ + p₂ + p₃ = 0) :
    vertex3 χ₁ σ₁ β ħ ![.Ea, .r, .r] ![p₁, p₂, p₃] = -(χ₁ / 2) * (p₂.1 : ℂ) * (p₃.1 : ℂ) := by
  rw [vertex3_unfold _ _ _ _ _ _ 2 (by decide)]
  simp only [vertex3Term, legBrt, legBat, legBriCoeff, legBaiCoeff, vec3_0, vec3_1, vec3_2]
  ring_nf; simp

/-- Three-point `arEr` rule (`eq (2115–2117)`). -/
theorem vertex3_arEr {d : ℕ} (χ₁ σ₁ β ħ : ℂ) {p₁ p₂ p₃ : FourMomentum d}
    (_hp : p₁ + p₂ + p₃ = 0) : vertex3 χ₁ σ₁ β ħ ![.a, .r, .Er] ![p₁, p₂, p₃] =
      -Complex.I * χ₁ * (p₁.1 : ℂ) * (p₂.1 : ℂ) + σ₁ * (p₂.1 : ℂ) * kDot p₁ p₂ := by
  rw [vertex3_unfold _ _ _ _ _ _ 1 (by decide)]
  simp only [vertex3Term, legBrt, legBat, legBriCoeff, legBaiCoeff, vec3_0, vec3_1, vec3_2]
  ring_nf; simp

/-- Three-point `aaEr` rule (`eq (2119–2120)`). -/
theorem vertex3_aaEr {d : ℕ} (χ₁ σ₁ β ħ : ℂ) {p₁ p₂ p₃ : FourMomentum d}
    (_hp : p₁ + p₂ + p₃ = 0) (hβ : β ≠ 0)
    (hsh₁ : ħ * β * (p₁.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p₁.1 : ℂ) / 2) ≠ 0)
    (hsh₂ : ħ * β * (p₂.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p₂.1 : ℂ) / 2) ≠ 0) :
    vertex3 χ₁ σ₁ β ħ ![.a, .a, .Er] ![p₁, p₂, p₃] =
      (σ₁ / (2 * β)) * kDot p₁ p₂ * (freqD (ħ * β) (p₁.1 : ℂ) + freqD (ħ * β) (p₂.1 : ℂ)) := by
  have hfd₁ := freqDRegDen_ne_zero hsh₁
  have hfd₂ := freqDRegDen_ne_zero hsh₂
  rw [vertex3_unfold _ _ _ _ _ _ 2 (by decide)]
  simp only [vertex3Term, legBrt, legBat, legBriCoeff, legBaiCoeff, vec3_0, vec3_1, vec3_2,
    kDot_comm p₂ p₁]
  rw [freqD_eq_div_regDen (ħ * β) (p₁.1 : ℂ), freqD_eq_div_regDen (ħ * β) (p₂.1 : ℂ)]
  field_simp [hβ, hfd₁, hfd₂]
  ring_nf; simp

/-- Three-point `Eaar` rule (`eq (2122–2123)`). -/
theorem vertex3_Eaar {d : ℕ} (χ₁ σ₁ β ħ : ℂ) {p₁ p₂ p₃ : FourMomentum d}
    (_hp : p₁ + p₂ + p₃ = 0) (hβ : β ≠ 0)
    (hsh₁ : ħ * β * (p₁.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p₁.1 : ℂ) / 2) ≠ 0)
    (hsh₂ : ħ * β * (p₂.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (p₂.1 : ℂ) / 2) ≠ 0) :
    vertex3 χ₁ σ₁ β ħ ![.Ea, .a, .r] ![p₁, p₂, p₃] =
      (Complex.I * σ₁ / β) * kDot p₂ p₃ *
        (freqD (ħ * β) (p₁.1 : ℂ) - freqD (ħ * β) (p₂.1 : ℂ)) := by
  have hfd₁ := freqDRegDen_ne_zero hsh₁
  have hfd₂ := freqDRegDen_ne_zero hsh₂
  rw [vertex3_unfold _ _ _ _ _ _ 1 (by decide)]
  simp only [vertex3Term, legBrt, legBat, legBriCoeff, legBaiCoeff, vec3_0, vec3_1, vec3_2,
    kDot_comm p₃ p₂]
  rw [freqD_eq_div_regDen (ħ * β) (p₁.1 : ℂ), freqD_eq_div_regDen (ħ * β) (p₂.1 : ℂ)]
  field_simp [hβ, hfd₁, hfd₂]
  ring_nf; simp

/-- Three-point `Eaaa` rule (`eq (2125–2127)`). -/
theorem vertex3_Eaaa {d : ℕ} (χ₁ σ₁ β ħ : ℂ) {p₁ p₂ p₃ : FourMomentum d}
    (hp : p₁ + p₂ + p₃ = 0) : vertex3 χ₁ σ₁ β ħ ![.Ea, .a, .a] ![p₁, p₂, p₃] =
      -(ħ ^ 2 * χ₁ / 8) * (p₂.1 : ℂ) * (p₃.1 : ℂ) +
        (Complex.I * ħ ^ 2 * σ₁ / 8) * ((p₂.1 : ℂ) + (p₃.1 : ℂ)) * kDot p₂ p₃ := by
  have hp3 := eq_neg_of_add_eq_zero_right hp
  rw [vertex3_unfold _ _ _ _ _ _ 2 (by decide)]
  simp only [vertex3Term, legBrt, legBat, legBriCoeff, legBaiCoeff, vec3_0, vec3_1, vec3_2]
  subst hp3
  simp only [Prod.fst_neg, Prod.fst_add, Complex.ofReal_neg, Complex.ofReal_add,
    kDot_neg_right, kDot_neg_left, kDot_add_right, kDot_add_left, kDot_comm p₂ p₁]
  ring_nf; simp; ring

/-- Three-point `aErEr` rule (`eq (2129–2130)`). -/
theorem vertex3_aErEr {d : ℕ} (χ₁ σ₁ β ħ : ℂ) {p₁ p₂ p₃ : FourMomentum d}
    (_hp : p₁ + p₂ + p₃ = 0) :
    vertex3 χ₁ σ₁ β ħ ![.a, .Er, .Er] ![p₁, p₂, p₃] = (χ₁ / 2) * (p₁.1 : ℂ) := by
  rw [vertex3_unfold _ _ _ _ _ _ 2 (by decide)]
  simp only [vertex3Term, legBrt, legBat, legBriCoeff, legBaiCoeff, vec3_0, vec3_1, vec3_2]
  ring_nf; simp; ring

/-- Three-point `EarEr` rule (`eq (2132–2133)`). -/
theorem vertex3_EarEr {d : ℕ} (χ₁ σ₁ β ħ : ℂ) {p₁ p₂ p₃ : FourMomentum d}
    (_hp : p₁ + p₂ + p₃ = 0) :
    vertex3 χ₁ σ₁ β ħ ![.Ea, .r, .Er] ![p₁, p₂, p₃] = -Complex.I * χ₁ * (p₂.1 : ℂ) := by
  rw [vertex3_unfold _ _ _ _ _ _ 1 (by decide)]
  simp only [vertex3Term, legBrt, legBat, legBriCoeff, legBaiCoeff, vec3_0, vec3_1, vec3_2]
  ring_nf; simp

/-- Three-point `EaEaa` rule (`eq (2135–2136)`). -/
theorem vertex3_EaEaa {d : ℕ} (χ₁ σ₁ β ħ : ℂ) {p₁ p₂ p₃ : FourMomentum d}
    (_hp : p₁ + p₂ + p₃ = 0) :
    vertex3 χ₁ σ₁ β ħ ![.Ea, .Ea, .a] ![p₁, p₂, p₃] = -(ħ ^ 2 * χ₁ / 8) * (p₃.1 : ℂ) := by
  rw [vertex3_unfold _ _ _ _ _ _ 2 (by decide)]
  simp only [vertex3Term, legBrt, legBat, legBriCoeff, legBaiCoeff, vec3_0, vec3_1, vec3_2]
  ring_nf; simp

/-- Three-point `EaErEr` rule (`eq (2138–2139)`). -/
theorem vertex3_EaErEr {d : ℕ} (χ₁ σ₁ β ħ : ℂ) {p₁ p₂ p₃ : FourMomentum d}
    (_hp : p₁ + p₂ + p₃ = 0) : vertex3 χ₁ σ₁ β ħ ![.Ea, .Er, .Er] ![p₁, p₂, p₃] = χ₁ / 2 := by
  rw [vertex3_unfold _ _ _ _ _ _ 2 (by decide)]
  simp only [vertex3Term, legBrt, legBat, legBriCoeff, legBaiCoeff, vec3_0, vec3_1, vec3_2]
  ring_nf; simp; ring

/-- Three-point `EaEaEa` rule (`eq (2141–2142)`). -/
theorem vertex3_EaEaEa {d : ℕ} (χ₁ σ₁ β ħ : ℂ) {p₁ p₂ p₃ : FourMomentum d}
    (_hp : p₁ + p₂ + p₃ = 0) :
    vertex3 χ₁ σ₁ β ħ ![.Ea, .Ea, .Ea] ![p₁, p₂, p₃] = -(ħ ^ 2 * χ₁ / 24) := by
  rw [vertex3_unfold _ _ _ _ _ _ 6 (by decide)]
  simp only [vertex3Term, legBrt, legBat, legBriCoeff, legBaiCoeff, vec3_0, vec3_1, vec3_2]
  ring_nf; simp

end

end Papers.arxiv_2601_22140
