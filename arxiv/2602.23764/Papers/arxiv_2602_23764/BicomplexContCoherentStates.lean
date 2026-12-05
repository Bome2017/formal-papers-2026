module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23764.BicomplexDiscreteResolution

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous-Spectrum Bicomplex Coherent States and Resolution of Unity

Formalizes the continuous-spectrum bicomplex coherent states from Section 4 of Bera, Das, and
Banerjee (`arXiv:2602.23764v1`, `main.tex` lines 553–650) on `Multicomplex ℝ 2` (`Bicomplex`)
and `Multicomplex.multiperplex ℝ 2` (`Hyperbolic`) under standard Lean axioms:

- Continuous bicomplex Fock space `BicomplexContFockSpace` and inner product.
- Continuous normalization $\tilde{\mathcal{N}}_b^{(m,n)}$, parameter $\tilde{\rho}_b^{(m,n)}$,
  and bicomplex FW-generalized multi-parameter $\nu$-function
  $\mathcal{V}_b^{(m,n)}$.
- Continuous coherent states $|m;n;\tilde{Z}\rangle$, overlap formula, normalization, and
  continuity on $\{W \in \mathbb{BC} \mid \forall p, 0 < \mathrm{Re}(w_p)\}$.
- Bicomplex Mellin moment identity `\label{eq:cha}`, continuous Fox $H$-function resolution of
  unity `\label{eq:csm}`, and balanced positive instantiation.

## Source correspondence
- `main.tex`: lines 553–650.
-/

public section
noncomputable section

open Complex Real Filter Set Topology MeasureTheory
open scoped BigOperators Nat ComplexOrder ENNReal

namespace Papers.arxiv_2602_23764

private lemma gamma_ne0' {x : ℝ} (hx : 0 < x) : Complex.Gamma (x : ℂ) ≠ 0 := by
  rw [Complex.Gamma_ofReal]; exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'
private abbrev bpμ' {m : ℕ} (p : Fin 2) (μ : Fin m → Bicomplex) : Fin m → ℂ :=
  fun i ↦ bicomplexProj p (μ i)
private abbrev hpM' {m : ℕ} (p : Fin 2) (M : Fin m → Hyperbolic) : Fin m → ℝ :=
  fun i ↦ hyperbolicProj p (M i)
private lemma posProj' {X : Hyperbolic} (hX : IsPosHyperbolic X) (p : Fin 2) :
    0 < hyperbolicProj p X := by
  fin_cases p <;> [exact ((isPosHyperbolic_iff X).mp hX).1;
    exact ((isPosHyperbolic_iff X).mp hX).2]
private lemma posP' {k : ℕ} {v : Fin k → Hyperbolic} (hv : ∀ i, IsPosHyperbolic (v i))
    (p : Fin 2) : ∀ i, 0 < hyperbolicProj p (v i) := fun i ↦ posProj' (hv i) p
private lemma bicomplexProj_hypVec' (p : Fin 2) {m : ℕ} (v : Fin m → Hyperbolic) :
    (fun i ↦ bicomplexProj p ((v i : Bicomplex))) = fun i ↦ (hyperbolicProj p (v i) : ℂ) :=
  funext fun i ↦ (Multicomplex.projPerplex_real_coe 1 p (v i)).symm
private lemma re_bicomplexProj_hypVec' (p : Fin 2) {k : ℕ} (v : Fin k → Hyperbolic) :
    (fun i ↦ (bicomplexProj p (v i : Bicomplex)).re) = hpM' p v := by
  ext i; rw [(Multicomplex.projPerplex_real_coe 1 p (v i)).symm, Complex.ofReal_re]
private lemma delta_pos_of_upsilon_gt' {m n : ℕ} {M : Fin m → Hyperbolic}
    {N : Fin n → Hyperbolic} (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N) (p : Fin 2) :
    0 < foxWrightDelta (hpM' p M) (hpM' p N) := by
  simp only [hyperbolicStrictLt_iff, map_neg, map_one] at hΥ
  exact (foxWrightDelta_pos_iff _ _).mpr
    (by fin_cases p <;> [simpa using hΥ.1; simpa using hΥ.2])
private lemma upsilon_gt_neg_one_self' {m : ℕ} (M : Fin m → Hyperbolic) :
    (-1 : Hyperbolic) <_h bicomplexUpsilon M M := by
  rw [hyperbolicStrictLt_iff]; simp only [map_neg, map_one, hyperbolicProj_bicomplexUpsilon]
  have h0 (A : Fin m → ℝ) : foxWrightUpsilon A A = 0 := by rw [foxWrightUpsilon_def, sub_self]
  rw [h0, h0]; norm_num

/-! ### 1. Continuous-Spectrum Bicomplex Coherent States and Resolution of Unity -/

/-- Continuous-spectrum bicomplex Fock space
$\mathcal{H}_b^c = L^2((0, \infty); \mathbb{C}) e_1 \oplus L^2((0, \infty); \mathbb{C}) e_2$. -/
abbrev BicomplexContFockSpace : Type := ContFockSpace × ContFockSpace
/-- Idempotent component projection on `BicomplexContFockSpace`. -/
def bicomplexContProj (p : Fin 2) (Ψ : BicomplexContFockSpace) : ContFockSpace :=
  if p = 0 then Ψ.1 else Ψ.2
@[simp] theorem bicomplexContProj_zero (Ψ : BicomplexContFockSpace) :
    bicomplexContProj 0 Ψ = Ψ.1 := by rw [bicomplexContProj]; simp
@[simp] theorem bicomplexContProj_one (Ψ : BicomplexContFockSpace) :
    bicomplexContProj 1 Ψ = Ψ.2 := by rw [bicomplexContProj]; simp
/-- `Bicomplex` scalar action $Z \bullet_c \Psi = (z_1 \psi_1, z_2 \psi_2)$ on
`BicomplexContFockSpace`. -/
def bicomplexContSMul (Z : Bicomplex) (Ψ : BicomplexContFockSpace) : BicomplexContFockSpace :=
  (bicomplexProj 0 Z • Ψ.1, bicomplexProj 1 Z • Ψ.2)
/-- Scoped notation `Z •_c Ψ` for `bicomplexContSMul Z Ψ`. -/
scoped infixr:73 " •_c " => bicomplexContSMul
theorem bicomplexContSMul_def (Z : Bicomplex) (Ψ : BicomplexContFockSpace) :
    Z •_c Ψ = (bicomplexProj 0 Z • Ψ.1, bicomplexProj 1 Z • Ψ.2) := by
  rw [bicomplexContSMul]
/-- Bicomplex inner product on `BicomplexContFockSpace`. -/
def bicomplexContInner (Φ Ψ : BicomplexContFockSpace) : Bicomplex :=
  ofIdem (inner ℂ Φ.1 Ψ.1) (inner ℂ Φ.2 Ψ.2)
theorem bicomplexContInner_def (Φ Ψ : BicomplexContFockSpace) :
    bicomplexContInner Φ Ψ = ofIdem (inner ℂ Φ.1 Ψ.1) (inner ℂ Φ.2 Ψ.2) := by
  rw [bicomplexContInner]
/-- Hyperbolic norm on `BicomplexContFockSpace`. -/
def bicomplexContNorm (Ψ : BicomplexContFockSpace) : Hyperbolic := hyperbolicOfIdem ‖Ψ.1‖ ‖Ψ.2‖
theorem bicomplexContNorm_def (Ψ : BicomplexContFockSpace) :
    bicomplexContNorm Ψ = hyperbolicOfIdem ‖Ψ.1‖ ‖Ψ.2‖ := by
  rw [bicomplexContNorm]
@[simp] theorem bicomplexProj_contInner (p : Fin 2) (Φ Ψ : BicomplexContFockSpace) :
    bicomplexProj p (bicomplexContInner Φ Ψ) =
      inner ℂ (bicomplexContProj p Φ) (bicomplexContProj p Ψ) := by
  fin_cases p <;> simp [bicomplexContInner_def]
@[simp] theorem hyperbolicProj_contNorm (p : Fin 2) (Ψ : BicomplexContFockSpace) :
    hyperbolicProj p (bicomplexContNorm Ψ) = ‖bicomplexContProj p Ψ‖ := by
  fin_cases p <;> simp [bicomplexContNorm_def]
/-- Sesquilinearity, Parseval integral completeness, and hyperbolic norm squared
identity on `BicomplexContFockSpace`. -/
theorem bicomplexContInner_eq_integral_and_norm_sq
    (Z : Bicomplex) (Φ Ψ : BicomplexContFockSpace) :
    bicomplexContInner (Z •_c Φ) Ψ = Multicomplex.totalConj ℝ 2 Z * bicomplexContInner Φ Ψ ∧
      bicomplexContInner Φ (Z •_c Ψ) = Z * bicomplexContInner Φ Ψ ∧
      bicomplexContInner Ψ Φ = Multicomplex.totalConj ℝ 2 (bicomplexContInner Φ Ψ) ∧
      bicomplexContInner Ψ Ψ = ((bicomplexContNorm Ψ : Hyperbolic) : Bicomplex) ^ 2 ∧
      0 ≤ bicomplexContNorm Ψ ∧ (bicomplexContNorm Ψ = 0 ↔ Ψ = 0) ∧
      bicomplexContInner Φ Ψ =
        ofIdem (∫ E : ℝ in Set.Ioi 0, star ((Φ.1 : ℝ → ℂ) E) * (Ψ.1 : ℝ → ℂ) E)
          (∫ E : ℝ in Set.Ioi 0, star ((Φ.2 : ℝ → ℂ) E) * (Ψ.2 : ℝ → ℂ) E) := by
  have hint_c (χ₁ χ₂ : ContFockSpace) :
      inner ℂ χ₁ χ₂ = ∫ E : ℝ in Set.Ioi 0, star ((χ₁ : ℝ → ℂ) E) * (χ₂ : ℝ → ℂ) E := by
    rw [MeasureTheory.L2.inner_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun E _ ↦ ?_
    rw [RCLike.inner_apply', Complex.star_def]
  refine ⟨by apply bicomplex_ext <;>
      simp [bicomplexContSMul_def, inner_smul_left, (bicomplexProj_conj_and_norm_sq _ Z).1],
    by apply bicomplex_ext <;> simp [bicomplexContSMul_def, inner_smul_right],
    by apply bicomplex_ext <;> simp [(bicomplexProj_conj_and_norm_sq _ _).1, inner_conj_symm],
    by apply bicomplex_ext <;> simp [bicomplexContNorm_def, inner_self_eq_norm_sq_to_K],
    Multicomplex.nonneg_iff_forall_projPerplex_nonneg.mpr fun p ↦ by
      change 0 ≤ hyperbolicProj p (bicomplexContNorm Ψ); simp,
    ⟨fun h ↦ Prod.ext (norm_eq_zero.mp (by simpa using congrArg (hyperbolicProj 0) h))
      (norm_eq_zero.mp (by simpa using congrArg (hyperbolicProj 1) h)),
     fun h ↦ by subst h; apply hyperbolic_ext <;> simp [bicomplexContNorm_def]⟩,
    by apply bicomplex_ext <;> simp [bicomplexContInner_def, hint_c]⟩
/-- Bicomplex continuous normalization $\tilde{\mathcal{N}}_b^{(m,n)}(W)$. -/
def bicomplexFoxWrightContNormFactor {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (W : Bicomplex) : Bicomplex :=
  ofIdem (foxWrightContNormFactor (bpμ' 0 μ) (hpM' 0 M) (bpμ' 0 ν) (hpM' 0 N) (bicomplexProj 0 W))
    (foxWrightContNormFactor (bpμ' 1 μ) (hpM' 1 M) (bpμ' 1 ν) (hpM' 1 N) (bicomplexProj 1 W))
/-- Bicomplex continuous parameter $\tilde{\rho}_b^{(m,n)}(E)$. -/
def bicomplexFoxWrightContParamRho {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (E₁ E₂ : ℝ) : Bicomplex :=
  ofIdem (foxWrightContParamRho (bpμ' 0 μ) (hpM' 0 M) (bpμ' 0 ν) (hpM' 0 N) E₁)
    (foxWrightContParamRho (bpμ' 1 μ) (hpM' 1 M) (bpμ' 1 ν) (hpM' 1 N) E₂)
/-- Bicomplex FW-generalized multi-parameter $\nu$-function $\mathcal{V}_b^{(m,n)}(W)$
(`main.tex` line 585). -/
def bicomplexFwGenNuFun {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (W : Bicomplex) : Bicomplex :=
  ofIdem (fwGenNuFun (bpμ' 0 μ) (hpM' 0 M) (bpμ' 0 ν) (hpM' 0 N) (bicomplexProj 0 W))
    (fwGenNuFun (bpμ' 1 μ) (hpM' 1 M) (bpμ' 1 ν) (hpM' 1 N) (bicomplexProj 1 W))
@[simp] theorem bicomplexProj_contNormFactor (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (W : Bicomplex) :
    bicomplexProj p (bicomplexFoxWrightContNormFactor μ M ν N W) =
      foxWrightContNormFactor (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j)) (bicomplexProj p W) := by
  fin_cases p <;> simp [bicomplexFoxWrightContNormFactor]
@[simp] theorem bicomplexProj_contParamRho (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (E₁ E₂ : ℝ) :
    bicomplexProj p (bicomplexFoxWrightContParamRho μ M ν N E₁ E₂) =
      foxWrightContParamRho (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j))
        (if p = 0 then E₁ else E₂) := by fin_cases p <;> simp [bicomplexFoxWrightContParamRho]
@[simp] theorem bicomplexProj_fwGenNuFun (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (W : Bicomplex) :
    bicomplexProj p (bicomplexFwGenNuFun μ M ν N W) =
      fwGenNuFun (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j)) (bicomplexProj p W) := by
  fin_cases p <;> simp [bicomplexFwGenNuFun]
/-- Identity $\tilde{\mathcal{N}}_b^{(m,n)}(W) = \mathcal{V}_b^{(m,n)}(W)$ (`main.tex` line 585),
continuous DOOT representation (`main.tex` line 602), and strict hyperbolic positivity. -/
theorem bicomplexFoxWrightCont_identities {m n : ℕ} {μ M : Fin m → Hyperbolic}
    {ν N : Fin n → Hyperbolic} (hμ : ∀ i, IsPosHyperbolic (μ i))
    (hν : ∀ j, IsPosHyperbolic (ν j)) (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N)
    (W : Bicomplex) {E X : Hyperbolic} (hE : IsPosHyperbolic E) (hX : IsPosHyperbolic X) :
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    bicomplexFoxWrightContNormFactor μB M νB N W = bicomplexFwGenNuFun μB M νB N W ∧
      ofIdem
        (∫ E₁ : ℝ in Set.Ioi 0, (bicomplexProj 0 W) ^ (E₁ : ℂ) /
          bicomplexProj 0 (bicomplexFoxWrightContParamRho μB M νB N E₁ 1))
        (∫ E₂ : ℝ in Set.Ioi 0, (bicomplexProj 1 W) ^ (E₂ : ℂ) /
          bicomplexProj 1 (bicomplexFoxWrightContParamRho μB M νB N 1 E₂)) =
        bicomplexFwGenNuFun μB M νB N W ∧
      (∃ R : Hyperbolic, IsPosHyperbolic R ∧
        bicomplexFoxWrightContParamRho μB M νB N (hyperbolicProj 0 E) (hyperbolicProj 1 E) =
          (R : Bicomplex)) ∧
      (∃ V : Hyperbolic, IsPosHyperbolic V ∧
        bicomplexFwGenNuFun μB M νB N (X : Bicomplex) = (V : Bicomplex)) := by
  intro μB νB
  have hga (p : Fin 2) (i) : Complex.Gamma (bicomplexProj p (μB i)) ≠ 0 := by
    rw [← Multicomplex.projPerplex_real_coe]; exact gamma_ne0' (posProj' (hμ i) p)
  have hgb (p : Fin 2) (j) : Complex.Gamma (bicomplexProj p (νB j)) ≠ 0 := by
    rw [← Multicomplex.projPerplex_real_coe]; exact gamma_ne0' (posProj' (hν j) p)
  have hgaE (p : Fin 2) (i) {s : ℝ} (hs : 0 < s) :
      Complex.Gamma (bicomplexProj p (μB i) + (s : ℂ) * (hyperbolicProj p (M i) : ℂ)) ≠ 0 := by
    rw [← Multicomplex.projPerplex_real_coe, ← ofReal_mul, ← ofReal_add]
    exact gamma_ne0' (add_pos (posProj' (hμ i) p) (mul_pos hs (posProj' (hM i) p)))
  have hgbE (p : Fin 2) (j) {s : ℝ} (hs : 0 < s) :
      Complex.Gamma (bicomplexProj p (νB j) + (s : ℂ) * (hyperbolicProj p (N j) : ℂ)) ≠ 0 := by
    rw [← Multicomplex.projPerplex_real_coe, ← ofReal_mul, ← ofReal_add]
    exact gamma_ne0' (add_pos (posProj' (hν j) p) (mul_pos hs (posProj' (hN j) p)))
  obtain ⟨r₀, hr₀p, hr₀⟩ := foxWrightContParamRho_real_pos (posP' hμ 0) (posP' hν 0) (posP' hM 0)
    (posP' hN 0) (posProj' hE 0)
  obtain ⟨r₁, hr₁p, hr₁⟩ := foxWrightContParamRho_real_pos (posP' hμ 1) (posP' hν 1) (posP' hM 1)
    (posP' hN 1) (posProj' hE 1)
  obtain ⟨v₀, hv₀p, hv₀⟩ := fwGenNuFun_real_pos (posP' hμ 0) (posP' hν 0) (posP' hM 0) (posP' hN 0)
    (delta_pos_of_upsilon_gt' hΥ 0) (posProj' hX 0)
  obtain ⟨v₁, hv₁p, hv₁⟩ := fwGenNuFun_real_pos (posP' hμ 1) (posP' hν 1) (posP' hM 1) (posP' hN 1)
    (delta_pos_of_upsilon_gt' hΥ 1) (posProj' hX 1)
  refine ⟨(by apply bicomplex_ext <;>
        (simp only [bicomplexProj_contNormFactor, bicomplexProj_fwGenNuFun]
         exact foxWrightContNormFactor_eq_fwGenNuFun (hga _) (hgb _) _)),
    (by apply bicomplex_ext
        · simpa using integral_cpow_div_foxWrightContParamRho (hga 0) (hgb 0) (hgaE 0) (hgbE 0)
            (bicomplexProj 0 W)
        · simpa using integral_cpow_div_foxWrightContParamRho (hga 1) (hgb 1) (hgaE 1) (hgbE 1)
            (bicomplexProj 1 W)),
    ⟨hyperbolicOfIdem r₀ r₁, by simp [hr₀p, hr₁p], by
      apply bicomplex_ext <;>
        · simp only [bicomplexProj_contParamRho, ↓reduceIte, one_ne_zero, coe_hyperbolicOfIdem,
            bicomplexProj_zero_ofIdem, bicomplexProj_one_ofIdem, μB, νB,
            ← Multicomplex.projPerplex_real_coe]
          first | exact hr₀ | exact hr₁⟩,
    ⟨hyperbolicOfIdem v₀ v₁, by simp [hv₀p, hv₁p], by
      apply bicomplex_ext <;>
        · simp only [bicomplexProj_fwGenNuFun, coe_hyperbolicOfIdem, bicomplexProj_zero_ofIdem,
            bicomplexProj_one_ofIdem, μB, νB, ← Multicomplex.projPerplex_real_coe]
          first | exact hv₀ | exact hv₁⟩⟩
/-- Continuous-spectrum bicomplex Fox–Wright coherent state $|m; n; \tilde{Z}\rangle \in
\mathcal{H}_b^c$ (`main.tex` line 587). -/
def bicomplexFoxWrightContState {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (Z : Bicomplex) : BicomplexContFockSpace :=
  (foxWrightContState (bpμ' 0 μ) (hpM' 0 M) (bpμ' 0 ν) (hpM' 0 N) (bicomplexProj 0 Z),
   foxWrightContState (bpμ' 1 μ) (hpM' 1 M) (bpμ' 1 ν) (hpM' 1 N) (bicomplexProj 1 Z))
/-- Logarithmic-cover continuous bicomplex coherent state parametrized by
$(r_1, r_2), (\theta_1, \theta_2)$ (`main.tex` lines 573, 617–650). -/
def bicomplexFoxWrightContLogState {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (r₁ r₂ θ₁ θ₂ : ℝ) :
    BicomplexContFockSpace :=
  (foxWrightContLogState (bpμ' 0 μ) (hpM' 0 M) (bpμ' 0 ν) (hpM' 0 N) r₁ θ₁,
   foxWrightContLogState (bpμ' 1 μ) (hpM' 1 M) (bpμ' 1 ν) (hpM' 1 N) r₂ θ₂)
@[simp] theorem bicomplexContProj_contState (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (Z : Bicomplex) :
    bicomplexContProj p (bicomplexFoxWrightContState μ M ν N Z) =
      foxWrightContState (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j)) (bicomplexProj p Z) := by
  fin_cases p <;> simp [bicomplexFoxWrightContState]
@[simp] theorem bicomplexContProj_contLogState (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic)
    (r₁ r₂ θ₁ θ₂ : ℝ) :
    bicomplexContProj p (bicomplexFoxWrightContLogState μ M ν N r₁ r₂ θ₁ θ₂) =
      foxWrightContLogState (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j))
        (if p = 0 then r₁ else r₂) (if p = 0 then θ₁ else θ₂) := by
  fin_cases p <;> simp [bicomplexFoxWrightContLogState]
/-- Properties (i) normalizability $\langle m; n; \tilde{Z} | m; n; \tilde{Z} \rangle = 1$,
overlap formula (`main.tex` line 591), and (ii) continuity on the bicomplex half-plane
$\{Z \in \mathbb{BC} \mid \forall p, 0 < \mathrm{Re}(z_p)\}$. -/
theorem bicomplexContState_overlap_norm_continuous {m n : ℕ} {μ M : Fin m → Hyperbolic}
    {ν N : Fin n → Hyperbolic} (hμ : ∀ i, IsPosHyperbolic (μ i))
    (hν : ∀ j, IsPosHyperbolic (ν j)) (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N)
    {Z Z' : Bicomplex} (hZ : IsUnit Z) (hZ' : IsUnit Z')
    (harg : ∀ p : Fin 2, |(bicomplexProj p Z').arg - (bicomplexProj p Z).arg| < Real.pi) :
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    bicomplexContInner (bicomplexFoxWrightContState μB M νB N Z)
        (bicomplexFoxWrightContState μB M νB N Z') =
      bicomplexDiv (bicomplexFwGenNuFun μB M νB N (Multicomplex.totalConj ℝ 2 Z * Z'))
        (bicomplexSqrt (bicomplexFwGenNuFun μB M νB N
            (((hyperbolicNorm Z : Hyperbolic) : Bicomplex) ^ 2)) *
          bicomplexSqrt (bicomplexFwGenNuFun μB M νB N
            (((hyperbolicNorm Z' : Hyperbolic) : Bicomplex) ^ 2))) ∧
    bicomplexContInner (bicomplexFoxWrightContState μB M νB N Z)
        (bicomplexFoxWrightContState μB M νB N Z) = 1 ∧
    ContinuousOn (bicomplexFoxWrightContState μB M νB N)
      {W : Bicomplex | ∀ p : Fin 2, 0 < (bicomplexProj p W).re} := by
  intro μB νB
  have hZne := (Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 Z).mp hZ
  have hZ'ne := (Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 Z').mp hZ'
  refine ⟨?_, ?_, ?_⟩
  · apply bicomplex_ext <;>
      · simp only [bicomplexProj_contInner, bicomplexContProj_contState, bicomplexProj_div,
          bicomplexProj_fwGenNuFun, map_mul, (bicomplexProj_conj_and_norm_sq _ Z).1,
          bicomplexProj_sqrt, map_pow, ← Multicomplex.projPerplex_real_coe,
          Multicomplex.projPerplex_mplexNorm, μB, νB, ← ofReal_pow]
        exact inner_foxWrightContState (posP' hμ _) (posP' hν _) (posP' hM _) (posP' hN _)
          (delta_pos_of_upsilon_gt' hΥ _) (hZne _) (hZ'ne _) (harg _)
  · apply bicomplex_ext <;>
      · simp only [bicomplexProj_contInner, bicomplexContProj_contState, map_one, μB, νB,
          ← Multicomplex.projPerplex_real_coe]
        exact inner_foxWrightContState_self (posP' hμ _) (posP' hν _) (posP' hM _) (posP' hN _)
          (delta_pos_of_upsilon_gt' hΥ _) (hZne _)
  · have hp (p : Fin 2) : ContinuousOn (fun W ↦ foxWrightContState (bpμ' p μB) (hpM' p M)
        (bpμ' p νB) (hpM' p N) (bicomplexProj p W))
        {W : Bicomplex | ∀ q : Fin 2, 0 < (bicomplexProj q W).re} := by
      rw [show bpμ' p μB = fun i ↦ (hyperbolicProj p (μ i) : ℂ) from bicomplexProj_hypVec' p μ,
        show bpμ' p νB = fun j ↦ (hyperbolicProj p (ν j) : ℂ) from bicomplexProj_hypVec' p ν]
      exact (continuousOn_foxWrightContState (posP' hμ p) (posP' hν p) (posP' hM p) (posP' hN p)
        (delta_pos_of_upsilon_gt' hΥ p)).comp (continuous_bicomplexProj p).continuousOn
        fun W hW ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hW p))
    exact (hp 0).prodMk (hp 1)
/-- Bicomplex normalized Mellin moment density $h_b^{(m,n)}(r_1, r_2)$. -/
def bicomplexFoxWrightHDensity {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (r₁ r₂ : ℝ) : Bicomplex :=
  ofIdem (foxWrightHDensity (fun i ↦ (bicomplexProj 0 (μ i)).re) (hpM' 0 M)
      (fun j ↦ (bicomplexProj 0 (ν j)).re) (hpM' 0 N) r₁)
    (foxWrightHDensity (fun i ↦ (bicomplexProj 1 (μ i)).re) (hpM' 1 M)
      (fun j ↦ (bicomplexProj 1 (ν j)).re) (hpM' 1 N) r₂)
theorem bicomplexFoxWrightHDensity_def {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (r₁ r₂ : ℝ) :
    bicomplexFoxWrightHDensity μ M ν N r₁ r₂ =
      ofIdem (foxWrightHDensity (fun i ↦ (bicomplexProj 0 (μ i)).re)
          (fun i ↦ hyperbolicProj 0 (M i)) (fun j ↦ (bicomplexProj 0 (ν j)).re)
          (fun j ↦ hyperbolicProj 0 (N j)) r₁)
        (foxWrightHDensity (fun i ↦ (bicomplexProj 1 (μ i)).re)
          (fun i ↦ hyperbolicProj 1 (M i)) (fun j ↦ (bicomplexProj 1 (ν j)).re)
          (fun j ↦ hyperbolicProj 1 (N j)) r₂) := by
  rw [bicomplexFoxWrightHDensity]
/-- Bicomplex continuous Fox–$H$ radial weight $\tilde{W}_b(r_1, r_2)$ (`main.tex` line 642). -/
def bicomplexFoxWrightContWeight {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (r₁ r₂ : ℝ) : Bicomplex :=
  ofIdem (foxWrightContWeight (fun i ↦ (bicomplexProj 0 (μ i)).re) (hpM' 0 M)
      (fun j ↦ (bicomplexProj 0 (ν j)).re) (hpM' 0 N) r₁)
    (foxWrightContWeight (fun i ↦ (bicomplexProj 1 (μ i)).re) (hpM' 1 M)
      (fun j ↦ (bicomplexProj 1 (ν j)).re) (hpM' 1 N) r₂)
theorem bicomplexFoxWrightContWeight_def {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (r₁ r₂ : ℝ) :
    bicomplexFoxWrightContWeight μ M ν N r₁ r₂ =
      ofIdem (foxWrightContWeight (fun i ↦ (bicomplexProj 0 (μ i)).re)
          (fun i ↦ hyperbolicProj 0 (M i)) (fun j ↦ (bicomplexProj 0 (ν j)).re)
          (fun j ↦ hyperbolicProj 0 (N j)) r₁)
        (foxWrightContWeight (fun i ↦ (bicomplexProj 1 (μ i)).re)
          (fun i ↦ hyperbolicProj 1 (M i)) (fun j ↦ (bicomplexProj 1 (ν j)).re)
          (fun j ↦ hyperbolicProj 1 (N j)) r₂) := by
  rw [bicomplexFoxWrightContWeight]
/-- Bicomplex Mellin moment identity `\label{eq:cha}` and continuous weight factorization
(`main.tex` lines 631–643). -/
theorem integral_bicomplexFoxWrightHDensity_cpow {m n : ℕ} {μ M : Fin m → Hyperbolic}
    {ν N : Fin n → Hyperbolic} (hμ : ∀ i, IsPosHyperbolic (μ i))
    (hν : ∀ j, IsPosHyperbolic (ν j)) (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N)
    {E₁ E₂ : ℝ} (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    ofIdem
        (∫ r : ℝ in Set.Ioi 0, bicomplexProj 0 (bicomplexFoxWrightHDensity μB M νB N r 1) *
          (r : ℂ) ^ (E₁ : ℂ))
        (∫ r : ℝ in Set.Ioi 0, bicomplexProj 1 (bicomplexFoxWrightHDensity μB M νB N 1 r) *
          (r : ℂ) ^ (E₂ : ℂ)) =
      bicomplexFoxWrightContParamRho μB M νB N E₁ E₂ ∧
    bicomplexFoxWrightContWeight μB M νB N r₁ r₂ =
      bicomplexFwGenNuFun μB M νB N (hyperbolicOfIdem r₁ r₂ : Bicomplex) *
        bicomplexDiv (∏ i : Fin m, bicomplexGamma (μB i)) (∏ j : Fin n, bicomplexGamma (νB j)) *
        ofIdem
          (Hypergeometric.foxHReal (n + 1) 0
            (fun i ↦ ((hyperbolicProj 0 (μ i) - hyperbolicProj 0 (M i) : ℝ) : ℂ))
            (fun i ↦ hyperbolicProj 0 (M i))
            (Fin.cons 0 fun j ↦ ((hyperbolicProj 0 (ν j) - hyperbolicProj 0 (N j) : ℝ) : ℂ))
            (Fin.cons 1 fun j ↦ hyperbolicProj 0 (N j))
            (foxWrightKernelAbscissa (fun j ↦ hyperbolicProj 0 (ν j))
              (fun j ↦ hyperbolicProj 0 (N j))) r₁)
          (Hypergeometric.foxHReal (n + 1) 0
            (fun i ↦ ((hyperbolicProj 1 (μ i) - hyperbolicProj 1 (M i) : ℝ) : ℂ))
            (fun i ↦ hyperbolicProj 1 (M i))
            (Fin.cons 0 fun j ↦ ((hyperbolicProj 1 (ν j) - hyperbolicProj 1 (N j) : ℝ) : ℂ))
            (Fin.cons 1 fun j ↦ hyperbolicProj 1 (N j))
            (foxWrightKernelAbscissa (fun j ↦ hyperbolicProj 1 (ν j))
              (fun j ↦ hyperbolicProj 1 (N j))) r₂) := by
  intro μB νB
  refine ⟨?_, ?_⟩
  · have hcpow0 : ∫ r : ℝ in Set.Ioi 0,
        bicomplexProj 0 (bicomplexFoxWrightHDensity μB M νB N r 1) * (r : ℂ) ^ (E₁ : ℂ) =
        bicomplexProj 0 (bicomplexFoxWrightContParamRho μB M νB N E₁ E₂) := by
      simp only [bicomplexFoxWrightHDensity_def, bicomplexProj_zero_ofIdem,
        bicomplexProj_contParamRho, ↓reduceIte, μB, νB]
      rw [re_bicomplexProj_hypVec' 0 μ, re_bicomplexProj_hypVec' 0 ν,
        bicomplexProj_hypVec' 0 μ, bicomplexProj_hypVec' 0 ν]
      exact integral_foxWrightHDensity_cpow (posP' hν 0) (posP' hM 0) (posP' hN 0)
        (delta_pos_of_upsilon_gt' hΥ 0) hE₁
    have hcpow1 : ∫ r : ℝ in Set.Ioi 0,
        bicomplexProj 1 (bicomplexFoxWrightHDensity μB M νB N 1 r) * (r : ℂ) ^ (E₂ : ℂ) =
        bicomplexProj 1 (bicomplexFoxWrightContParamRho μB M νB N E₁ E₂) := by
      simp only [bicomplexFoxWrightHDensity_def, bicomplexProj_one_ofIdem,
        bicomplexProj_contParamRho, one_ne_zero, ↓reduceIte, μB, νB]
      rw [re_bicomplexProj_hypVec' 1 μ, re_bicomplexProj_hypVec' 1 ν,
        bicomplexProj_hypVec' 1 μ, bicomplexProj_hypVec' 1 ν]
      exact integral_foxWrightHDensity_cpow (posP' hν 1) (posP' hM 1) (posP' hN 1)
        (delta_pos_of_upsilon_gt' hΥ 1) hE₂
    exact bicomplex_ext (by simpa only [bicomplexProj_zero_ofIdem] using hcpow0)
      (by simpa only [bicomplexProj_one_ofIdem] using hcpow1)
  · have hp (p : Fin 2) (r : ℝ) (hr : 0 < r) :
        (foxWrightContWeight (hpM' p μ) (hpM' p M) (hpM' p ν) (hpM' p N) r : ℂ) =
        fwGenNuFun (fun i ↦ (hyperbolicProj p (μ i) : ℂ)) (hpM' p M)
          (fun j ↦ (hyperbolicProj p (ν j) : ℂ)) (hpM' p N) (r : ℂ) *
          ((∏ i : Fin m, Complex.Gamma (hyperbolicProj p (μ i) : ℂ)) /
            (∏ j : Fin n, Complex.Gamma (hyperbolicProj p (ν j) : ℂ))) *
          Hypergeometric.foxHReal (n + 1) 0
            (fun i ↦ ((hyperbolicProj p (μ i) - hyperbolicProj p (M i) : ℝ) : ℂ)) (hpM' p M)
            (Fin.cons 0 fun j ↦ ((hyperbolicProj p (ν j) - hyperbolicProj p (N j) : ℝ) : ℂ))
            (Fin.cons 1 fun j ↦ hyperbolicProj p (N j))
            (foxWrightKernelAbscissa (hpM' p ν) (hpM' p N)) r := by
      rw [ofReal_foxWrightContWeight_eq_fwGenNuFun_mul_density (posP' hμ p) (posP' hν p)
          (posP' hM p) (posP' hN p) (delta_pos_of_upsilon_gt' hΥ p) hr, foxWrightHDensity_apply,
        ofReal_mul, ofReal_div, ofReal_prod, ofReal_prod, ofReal_foxWrightHKernel _ _ _ _ hr]
      simp only [Complex.Gamma_ofReal]; ring
    have hw0 : bicomplexProj 0 (bicomplexFoxWrightContWeight μB M νB N r₁ r₂) =
        bicomplexProj 0 (bicomplexFwGenNuFun μB M νB N (hyperbolicOfIdem r₁ r₂ : Bicomplex) *
          bicomplexDiv (∏ i : Fin m, bicomplexGamma (μB i))
            (∏ j : Fin n, bicomplexGamma (νB j)) *
          ofIdem
            (Hypergeometric.foxHReal (n + 1) 0
              (fun i ↦ ((hyperbolicProj 0 (μ i) - hyperbolicProj 0 (M i) : ℝ) : ℂ))
              (fun i ↦ hyperbolicProj 0 (M i))
              (Fin.cons 0 fun j ↦ ((hyperbolicProj 0 (ν j) - hyperbolicProj 0 (N j) : ℝ) : ℂ))
              (Fin.cons 1 fun j ↦ hyperbolicProj 0 (N j))
              (foxWrightKernelAbscissa (fun j ↦ hyperbolicProj 0 (ν j))
                (fun j ↦ hyperbolicProj 0 (N j))) r₁)
            (Hypergeometric.foxHReal (n + 1) 0
              (fun i ↦ ((hyperbolicProj 1 (μ i) - hyperbolicProj 1 (M i) : ℝ) : ℂ))
              (fun i ↦ hyperbolicProj 1 (M i))
              (Fin.cons 0 fun j ↦ ((hyperbolicProj 1 (ν j) - hyperbolicProj 1 (N j) : ℝ) : ℂ))
              (Fin.cons 1 fun j ↦ hyperbolicProj 1 (N j))
              (foxWrightKernelAbscissa (fun j ↦ hyperbolicProj 1 (ν j))
                (fun j ↦ hyperbolicProj 1 (N j))) r₂)) := by
      simp only [bicomplexFoxWrightContWeight_def, bicomplexProj_zero_ofIdem, map_mul,
        bicomplexProj_fwGenNuFun, coe_hyperbolicOfIdem, bicomplexProj_div, map_prod,
        bicomplexProj_gamma, μB, νB,
        fun i ↦ (Multicomplex.projPerplex_real_coe 1 0 (μ i)).symm,
        fun j ↦ (Multicomplex.projPerplex_real_coe 1 0 (ν j)).symm, Complex.ofReal_re]
      exact hp 0 r₁ hr₁
    have hw1 : bicomplexProj 1 (bicomplexFoxWrightContWeight μB M νB N r₁ r₂) =
        bicomplexProj 1 (bicomplexFwGenNuFun μB M νB N (hyperbolicOfIdem r₁ r₂ : Bicomplex) *
          bicomplexDiv (∏ i : Fin m, bicomplexGamma (μB i))
            (∏ j : Fin n, bicomplexGamma (νB j)) *
          ofIdem
            (Hypergeometric.foxHReal (n + 1) 0
              (fun i ↦ ((hyperbolicProj 0 (μ i) - hyperbolicProj 0 (M i) : ℝ) : ℂ))
              (fun i ↦ hyperbolicProj 0 (M i))
              (Fin.cons 0 fun j ↦ ((hyperbolicProj 0 (ν j) - hyperbolicProj 0 (N j) : ℝ) : ℂ))
              (Fin.cons 1 fun j ↦ hyperbolicProj 0 (N j))
              (foxWrightKernelAbscissa (fun j ↦ hyperbolicProj 0 (ν j))
                (fun j ↦ hyperbolicProj 0 (N j))) r₁)
            (Hypergeometric.foxHReal (n + 1) 0
              (fun i ↦ ((hyperbolicProj 1 (μ i) - hyperbolicProj 1 (M i) : ℝ) : ℂ))
              (fun i ↦ hyperbolicProj 1 (M i))
              (Fin.cons 0 fun j ↦ ((hyperbolicProj 1 (ν j) - hyperbolicProj 1 (N j) : ℝ) : ℂ))
              (Fin.cons 1 fun j ↦ hyperbolicProj 1 (N j))
              (foxWrightKernelAbscissa (fun j ↦ hyperbolicProj 1 (ν j))
                (fun j ↦ hyperbolicProj 1 (N j))) r₂)) := by
      simp only [bicomplexFoxWrightContWeight_def, bicomplexProj_one_ofIdem, map_mul,
        bicomplexProj_fwGenNuFun, coe_hyperbolicOfIdem, bicomplexProj_div, map_prod,
        bicomplexProj_gamma, μB, νB,
        fun i ↦ (Multicomplex.projPerplex_real_coe 1 1 (μ i)).symm,
        fun j ↦ (Multicomplex.projPerplex_real_coe 1 1 (ν j)).symm, Complex.ofReal_re]
      exact hp 1 r₂ hr₂
    exact bicomplex_ext hw0 hw1
/-- **Continuous-Spectrum Bicomplex Resolution of Unity**: under componentwise
nonnegativity of $H_{m, n+1}^{n+1, 0}$ on $(0, \infty)$ (satisfied unconditionally for balanced
families $\mu = \nu, M = N$), integrating logarithmic continuous coherent states against
`bicomplexFoxWrightContWeight` recovers $\langle \Phi | \Psi \rangle$. -/
theorem bicomplex_resolution_of_unity_cont_foxH {m n : ℕ} {μ M : Fin m → Hyperbolic}
    {ν N : Fin n → Hyperbolic} (hμ : ∀ i, IsPosHyperbolic (μ i))
    (hν : ∀ j, IsPosHyperbolic (ν j)) (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N)
    (hpos : ∀ (p : Fin 2) (r : ℝ), 0 < r →
      0 ≤ foxWrightHKernel (fun i ↦ hyperbolicProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ hyperbolicProj p (ν j)) (fun j ↦ hyperbolicProj p (N j)) r)
    (Φ Ψ : BicomplexContFockSpace) :
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    ofIdem
      (∫ r₁ : ℝ in Set.Ioi 0, (∫ θ₁ : ℝ, bicomplexProj 0
          (bicomplexContInner Φ (bicomplexFoxWrightContLogState μB M νB N r₁ 1 θ₁ 0) *
            bicomplexContInner (bicomplexFoxWrightContLogState μB M νB N r₁ 1 θ₁ 0) Ψ) *
          (1 / (2 * Real.pi : ℂ))) *
        bicomplexProj 0 (bicomplexFoxWrightContWeight μB M νB N r₁ 1))
      (∫ r₂ : ℝ in Set.Ioi 0, (∫ θ₂ : ℝ, bicomplexProj 1
          (bicomplexContInner Φ (bicomplexFoxWrightContLogState μB M νB N 1 r₂ 0 θ₂) *
            bicomplexContInner (bicomplexFoxWrightContLogState μB M νB N 1 r₂ 0 θ₂) Ψ) *
          (1 / (2 * Real.pi : ℂ))) *
        bicomplexProj 1 (bicomplexFoxWrightContWeight μB M νB N 1 r₂)) =
      bicomplexContInner Φ Ψ := by
  intro μB νB
  have hres0 : ∫ r₁ : ℝ in Set.Ioi 0, (∫ θ₁ : ℝ, bicomplexProj 0
        (bicomplexContInner Φ (bicomplexFoxWrightContLogState μB M νB N r₁ 1 θ₁ 0) *
          bicomplexContInner (bicomplexFoxWrightContLogState μB M νB N r₁ 1 θ₁ 0) Ψ) *
        (1 / (2 * Real.pi : ℂ))) *
      bicomplexProj 0 (bicomplexFoxWrightContWeight μB M νB N r₁ 1) =
      bicomplexProj 0 (bicomplexContInner Φ Ψ) := by
    simp only [bicomplexFoxWrightContWeight_def, bicomplexProj_zero_ofIdem, map_mul,
      bicomplexProj_contInner, bicomplexContProj_contLogState, ↓reduceIte,
      bicomplexContProj_zero, μB, νB]
    rw [re_bicomplexProj_hypVec' 0 μ, re_bicomplexProj_hypVec' 0 ν,
      bicomplexProj_hypVec' 0 μ, bicomplexProj_hypVec' 0 ν]
    exact resolution_of_unity_cont_foxH (posP' hμ 0) (posP' hν 0) (posP' hM 0) (posP' hN 0)
      (delta_pos_of_upsilon_gt' hΥ 0) (hpos 0) Φ.1 Ψ.1
  have hres1 : ∫ r₂ : ℝ in Set.Ioi 0, (∫ θ₂ : ℝ, bicomplexProj 1
        (bicomplexContInner Φ (bicomplexFoxWrightContLogState μB M νB N 1 r₂ 0 θ₂) *
          bicomplexContInner (bicomplexFoxWrightContLogState μB M νB N 1 r₂ 0 θ₂) Ψ) *
        (1 / (2 * Real.pi : ℂ))) *
      bicomplexProj 1 (bicomplexFoxWrightContWeight μB M νB N 1 r₂) =
      bicomplexProj 1 (bicomplexContInner Φ Ψ) := by
    simp only [bicomplexFoxWrightContWeight_def, bicomplexProj_one_ofIdem, map_mul,
      bicomplexProj_contInner, bicomplexContProj_contLogState, one_ne_zero, ↓reduceIte,
      bicomplexContProj_one, μB, νB]
    rw [re_bicomplexProj_hypVec' 1 μ, re_bicomplexProj_hypVec' 1 ν,
      bicomplexProj_hypVec' 1 μ, bicomplexProj_hypVec' 1 ν]
    exact resolution_of_unity_cont_foxH (posP' hμ 1) (posP' hν 1) (posP' hM 1) (posP' hN 1)
      (delta_pos_of_upsilon_gt' hΥ 1) (hpos 1) Φ.2 Ψ.2
  exact bicomplex_ext (by simpa only [bicomplexProj_zero_ofIdem] using hres0)
    (by simpa only [bicomplexProj_one_ofIdem] using hres1)
/-- Unconditional continuous resolution of unity for balanced bicomplex families $\mu = \nu,
M = N$ where $H_{m, m+1}^{m+1, 0}(r) = e^{-r} > 0$. -/
theorem bicomplex_resolution_of_unity_cont_foxH_balanced {m : ℕ} {μ M : Fin m → Hyperbolic}
    (hμ : ∀ i, IsPosHyperbolic (μ i)) (hM : ∀ i, IsPosHyperbolic (M i))
    (Φ Ψ : BicomplexContFockSpace) :
    let μB := fun i ↦ (μ i : Bicomplex)
    ofIdem
      (∫ r₁ : ℝ in Set.Ioi 0, (∫ θ₁ : ℝ, bicomplexProj 0
          (bicomplexContInner Φ (bicomplexFoxWrightContLogState μB M μB M r₁ 1 θ₁ 0) *
            bicomplexContInner (bicomplexFoxWrightContLogState μB M μB M r₁ 1 θ₁ 0) Ψ) *
          (1 / (2 * Real.pi : ℂ))) *
        bicomplexProj 0 (bicomplexFoxWrightContWeight μB M μB M r₁ 1))
      (∫ r₂ : ℝ in Set.Ioi 0, (∫ θ₂ : ℝ, bicomplexProj 1
          (bicomplexContInner Φ (bicomplexFoxWrightContLogState μB M μB M 1 r₂ 0 θ₂) *
            bicomplexContInner (bicomplexFoxWrightContLogState μB M μB M 1 r₂ 0 θ₂) Ψ) *
          (1 / (2 * Real.pi : ℂ))) *
        bicomplexProj 1 (bicomplexFoxWrightContWeight μB M μB M 1 r₂)) =
      bicomplexContInner Φ Ψ :=
  bicomplex_resolution_of_unity_cont_foxH hμ hμ hM hM (upsilon_gt_neg_one_self' M)
    (fun p r hr ↦ by
      rw [foxWrightHKernel_eq_exp_neg_of_eq (posP' hM p) hr]; positivity)
    Φ Ψ

end Papers.arxiv_2602_23764
