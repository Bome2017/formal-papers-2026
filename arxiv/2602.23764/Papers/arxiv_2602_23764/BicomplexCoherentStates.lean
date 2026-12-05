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

public import Papers.arxiv_2602_23764.BicomplexFoxWright
public import Papers.arxiv_2602_23764.FoxHKernel

/-!
# Bicomplex Fox–Wright Coherent States for the Discrete Spectrum

Formalizes Section 4 (discrete spectrum) of Bera, Das, and Banerjee (`arXiv:2602.23764v1`,
`main.tex` lines 477–516) on `Multicomplex ℝ 2` (`Bicomplex`) and
`Multicomplex.multiperplex ℝ 2` (`Hyperbolic`) under standard Lean axioms:
discrete bicomplex Fock space `BicomplexFockSpace`, bicomplex inner product and norm, Fock
basis pairs/states, discrete Fox–Wright coherent states, overlap formula, unit normalization,
and Euclidean continuity.

## Source correspondence
- `main.tex`: lines 477–516.
-/

public section
noncomputable section

open Complex Real Filter Set Topology
open scoped BigOperators Nat ComplexOrder ENNReal

namespace Papers.arxiv_2602_23764

private lemma complex_sqrt_ofReal_nn {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_of_nonneg (by simpa using hx), Complex.ofReal_re]
private lemma gamma_real_ne_zero {x : ℝ} (hx : 0 < x) : Complex.Gamma (x : ℂ) ≠ 0 := by
  rw [Complex.Gamma_ofReal]; exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'
private abbrev bpμ {m : ℕ} (p : Fin 2) (μ : Fin m → Bicomplex) : Fin m → ℂ :=
  fun i ↦ bicomplexProj p (μ i)
private abbrev hpM {m : ℕ} (p : Fin 2) (M : Fin m → Hyperbolic) : Fin m → ℝ :=
  fun i ↦ hyperbolicProj p (M i)
private abbrev hpC {m : ℕ} (p : Fin 2) (μ : Fin m → Hyperbolic) : Fin m → ℂ :=
  fun i ↦ (hyperbolicProj p (μ i) : ℂ)
private lemma posProj {X : Hyperbolic} (hX : IsPosHyperbolic X) (p : Fin 2) :
    0 < hyperbolicProj p X := by
  fin_cases p <;> [exact ((isPosHyperbolic_iff X).mp hX).1;
    exact ((isPosHyperbolic_iff X).mp hX).2]
private lemma posP {k : ℕ} {v : Fin k → Hyperbolic} (hv : ∀ i, IsPosHyperbolic (v i))
    (p : Fin 2) : ∀ i, 0 < hyperbolicProj p (v i) := fun i ↦ posProj (hv i) p

/-! ### 1. Bicomplex Discrete Fock Space, Inner Product, and Fock Basis -/

/-- Discrete bicomplex Fock space
$\mathcal{H}_b = \ell^2(\mathbb{N}; \mathbb{C}) e_1 \oplus \ell^2(\mathbb{N}; \mathbb{C}) e_2$. -/
abbrev BicomplexFockSpace : Type := FockSpace × FockSpace
/-- Idempotent component projection on `BicomplexFockSpace`. -/
def bicomplexFockProj (p : Fin 2) (Ψ : BicomplexFockSpace) : FockSpace :=
  if p = 0 then Ψ.1 else Ψ.2
@[simp] theorem bicomplexFockProj_zero (Ψ : BicomplexFockSpace) :
    bicomplexFockProj 0 Ψ = Ψ.1 := by rw [bicomplexFockProj]; simp
@[simp] theorem bicomplexFockProj_one (Ψ : BicomplexFockSpace) :
    bicomplexFockProj 1 Ψ = Ψ.2 := by rw [bicomplexFockProj]; simp
@[simp] theorem bicomplexFockProj_sub (p : Fin 2) (Φ Ψ : BicomplexFockSpace) :
    bicomplexFockProj p (Φ - Ψ) = bicomplexFockProj p Φ - bicomplexFockProj p Ψ := by
  fin_cases p <;> simp
/-- Extensionality on `BicomplexFockSpace` via idempotent projections. -/
theorem bicomplexFock_ext {Φ Ψ : BicomplexFockSpace}
    (h0 : bicomplexFockProj 0 Φ = bicomplexFockProj 0 Ψ)
    (h1 : bicomplexFockProj 1 Φ = bicomplexFockProj 1 Ψ) : Φ = Ψ :=
  Prod.ext (by simpa using h0) (by simpa using h1)
/-- `Bicomplex` scalar action $Z \bullet_b \Psi = (z_1 \psi_1, z_2 \psi_2)$. -/
def bicomplexFockSMul (Z : Bicomplex) (Ψ : BicomplexFockSpace) : BicomplexFockSpace :=
  (bicomplexProj 0 Z • Ψ.1, bicomplexProj 1 Z • Ψ.2)
/-- Scoped notation `Z •_b Ψ` for `bicomplexFockSMul Z Ψ`. -/
scoped infixr:73 " •_b " => bicomplexFockSMul
theorem bicomplexFockSMul_def (Z : Bicomplex) (Ψ : BicomplexFockSpace) :
    Z •_b Ψ = (bicomplexProj 0 Z • Ψ.1, bicomplexProj 1 Z • Ψ.2) := by rw [bicomplexFockSMul]
@[simp] theorem bicomplexFockSMul_fst (Z : Bicomplex) (Ψ : BicomplexFockSpace) :
    (Z •_b Ψ).1 = bicomplexProj 0 Z • Ψ.1 := by rw [bicomplexFockSMul_def]
@[simp] theorem bicomplexFockSMul_snd (Z : Bicomplex) (Ψ : BicomplexFockSpace) :
    (Z •_b Ψ).2 = bicomplexProj 1 Z • Ψ.2 := by rw [bicomplexFockSMul_def]
@[simp] theorem bicomplexFockProj_smul (p : Fin 2) (Z : Bicomplex) (Ψ : BicomplexFockSpace) :
    bicomplexFockProj p (Z •_b Ψ) = bicomplexProj p Z • bicomplexFockProj p Ψ := by
  fin_cases p <;> simp
@[simp] theorem bicomplexFockSMul_one (Ψ : BicomplexFockSpace) : (1 : Bicomplex) •_b Ψ = Ψ :=
  Prod.ext (by simp [bicomplexFockSMul_def]) (by simp [bicomplexFockSMul_def])
theorem bicomplexFockSMul_mul (Z W : Bicomplex) (Ψ : BicomplexFockSpace) :
    (Z * W) •_b Ψ = Z •_b (W •_b Ψ) :=
  Prod.ext (by simp [bicomplexFockSMul_def, mul_smul])
    (by simp [bicomplexFockSMul_def, mul_smul])
@[simp] theorem bicomplexFockSMul_zero_right (Z : Bicomplex) :
    Z •_b (0 : BicomplexFockSpace) = 0 :=
  Prod.ext (by simp [bicomplexFockSMul_def]) (by simp [bicomplexFockSMul_def])
/-- Module axioms for the `Bicomplex` action `•_b` on `BicomplexFockSpace`. -/
theorem bicomplexFockSMul_module_laws (Z W : Bicomplex) (Φ Ψ : BicomplexFockSpace) :
    (1 : Bicomplex) •_b Ψ = Ψ ∧ (Z * W) •_b Ψ = Z •_b (W •_b Ψ) ∧
      (Z + W) •_b Ψ = Z •_b Ψ + W •_b Ψ ∧ Z •_b (Φ + Ψ) = Z •_b Φ + Z •_b Ψ ∧
      (0 : Bicomplex) •_b Ψ = 0 ∧ Z •_b (0 : BicomplexFockSpace) = 0 := by
  refine ⟨by simp, bicomplexFockSMul_mul Z W Ψ, ?_, ?_, ?_, by simp⟩ <;>
    apply Prod.ext <;> simp [bicomplexFockSMul_def, add_smul, smul_add]
/-- Bicomplex-valued inner product on `BicomplexFockSpace`. -/
def bicomplexInner (Φ Ψ : BicomplexFockSpace) : Bicomplex :=
  ofIdem (inner ℂ Φ.1 Ψ.1) (inner ℂ Φ.2 Ψ.2)
theorem bicomplexInner_def (Φ Ψ : BicomplexFockSpace) :
    bicomplexInner Φ Ψ = ofIdem (inner ℂ Φ.1 Ψ.1) (inner ℂ Φ.2 Ψ.2) := by rw [bicomplexInner]
@[simp] theorem bicomplexProj_inner (p : Fin 2) (Φ Ψ : BicomplexFockSpace) :
    bicomplexProj p (bicomplexInner Φ Ψ) =
      inner ℂ (bicomplexFockProj p Φ) (bicomplexFockProj p Ψ) := by
  fin_cases p <;> simp [bicomplexInner_def]
/-- Hyperbolic norm $\|\Psi\|_h = \|\psi_1\| e_1 + \|\psi_2\| e_2 \in \mathbb{D}^+$. -/
def bicomplexFockNorm (Ψ : BicomplexFockSpace) : Hyperbolic := hyperbolicOfIdem ‖Ψ.1‖ ‖Ψ.2‖
theorem bicomplexFockNorm_def (Ψ : BicomplexFockSpace) :
    bicomplexFockNorm Ψ = hyperbolicOfIdem ‖Ψ.1‖ ‖Ψ.2‖ := by rw [bicomplexFockNorm]
@[simp] theorem hyperbolicProj_fockNorm (p : Fin 2) (Ψ : BicomplexFockSpace) :
    hyperbolicProj p (bicomplexFockNorm Ψ) = ‖bicomplexFockProj p Ψ‖ := by
  fin_cases p <;> simp [bicomplexFockNorm_def]
/-- Conjugate-linearity of `bicomplexInner` in the first argument under `bicomplexConj`. -/
theorem bicomplexInner_smul_left (Z : Bicomplex) (Φ Ψ : BicomplexFockSpace) :
    bicomplexInner (Z •_b Φ) Ψ = Multicomplex.totalConj ℝ 2 Z * bicomplexInner Φ Ψ := by
  apply bicomplex_ext <;> simp [inner_smul_left, (bicomplexProj_conj_and_norm_sq _ Z).1]
/-- `Bicomplex`-linearity of `bicomplexInner` in the second argument and additivity in both. -/
theorem bicomplexInner_smul_right_and_add (Z : Bicomplex) (Φ Φ' Ψ Ψ' : BicomplexFockSpace) :
    bicomplexInner Φ (Z •_b Ψ) = Z * bicomplexInner Φ Ψ ∧
      bicomplexInner (Φ + Φ') Ψ = bicomplexInner Φ Ψ + bicomplexInner Φ' Ψ ∧
      bicomplexInner Φ (Ψ + Ψ') = bicomplexInner Φ Ψ + bicomplexInner Φ Ψ' :=
  ⟨by apply bicomplex_ext <;> simp [inner_smul_right],
   by apply bicomplex_ext <;> simp [inner_add_left],
   by apply bicomplex_ext <;> simp [inner_add_right]⟩
/-- Conjugate symmetry $\langle \Psi | \Phi \rangle = \langle \Phi | \Psi \rangle^\dagger$. -/
theorem bicomplexInner_conj_symm (Φ Ψ : BicomplexFockSpace) :
    bicomplexInner Ψ Φ = Multicomplex.totalConj ℝ 2 (bicomplexInner Φ Ψ) := by
  apply bicomplex_ext <;> simp [(bicomplexProj_conj_and_norm_sq _ _).1, inner_conj_symm]
/-- Hyperbolic norm identity $\langle \Psi | \Psi \rangle = \|\Psi\|_h^2$, nonnegativity, and
definiteness on `BicomplexFockSpace`. -/
theorem bicomplexInner_self_eq_fockNorm_sq (Ψ : BicomplexFockSpace) :
    bicomplexInner Ψ Ψ = ((bicomplexFockNorm Ψ : Hyperbolic) : Bicomplex) ^ 2 ∧
      0 ≤ bicomplexFockNorm Ψ ∧ (bicomplexFockNorm Ψ = 0 ↔ Ψ = 0) :=
  ⟨by apply bicomplex_ext <;> simp [bicomplexFockNorm_def, inner_self_eq_norm_sq_to_K],
   Multicomplex.nonneg_iff_forall_projPerplex_nonneg.mpr fun p ↦ by
     change 0 ≤ hyperbolicProj p (bicomplexFockNorm Ψ); simp,
   ⟨fun h ↦ Prod.ext (norm_eq_zero.mp (by simpa using congrArg (hyperbolicProj 0) h))
     (norm_eq_zero.mp (by simpa using congrArg (hyperbolicProj 1) h)),
    fun h ↦ by subst h; apply hyperbolic_ext <;> simp⟩⟩
/-- Pair-indexed bicomplex Fock basis state. -/
def bicomplexFockPair (k₁ k₂ : ℕ) : BicomplexFockSpace := (fockState k₁, fockState k₂)
/-- Diagonal bicomplex Fock basis state $|k\rangle = |k\rangle e_1 + |k\rangle e_2$. -/
def bicomplexFockState (k : ℕ) : BicomplexFockSpace := bicomplexFockPair k k
theorem bicomplexFockState_def (k : ℕ) : bicomplexFockState k = bicomplexFockPair k k := by
  rw [bicomplexFockState]
@[simp] theorem bicomplexFockProj_fockPair (p : Fin 2) (k₁ k₂ : ℕ) :
    bicomplexFockProj p (bicomplexFockPair k₁ k₂) = fockState (if p = 0 then k₁ else k₂) := by
  fin_cases p <;> simp [bicomplexFockPair]
@[simp] theorem bicomplexFockProj_fockState (p : Fin 2) (k : ℕ) :
    bicomplexFockProj p (bicomplexFockState k) = fockState k := by
  fin_cases p <;> simp [bicomplexFockState]
/-- Idempotent decomposition $|k_1, k_2\rangle = e_1 \bullet_b |k_1\rangle + e_2 \bullet_b
|k_2\rangle$. -/
theorem bicomplexFockPair_eq_sum_idem (k₁ k₂ : ℕ) :
    bicomplexFockPair k₁ k₂ =
      bicomplexE1 •_b bicomplexFockState k₁ + bicomplexE2 •_b bicomplexFockState k₂ := by
  apply Prod.ext <;> simp [bicomplexFockPair, bicomplexFockState, bicomplexFockSMul_def,
    Multicomplex.projℂ_canonIdem]
/-- Orthogonality $\langle k_1, k_2 | l_1, l_2 \rangle = \sum_{p=1}^2 \delta_{k_p l_p} e_p$. -/
theorem bicomplexInner_fockPair (k₁ k₂ l₁ l₂ : ℕ) :
    bicomplexInner (bicomplexFockPair k₁ k₂) (bicomplexFockPair l₁ l₂) =
      ofIdem (if k₁ = l₁ then 1 else 0) (if k₂ = l₂ then 1 else 0) := by
  apply bicomplex_ext <;> simp [inner_fockState]
/-- Orthonormality $\langle k | l \rangle = \delta_{kl}$ of diagonal Fock states. -/
@[simp] theorem bicomplexInner_fockState (k l : ℕ) :
    bicomplexInner (bicomplexFockState k) (bicomplexFockState l) = if k = l then 1 else 0 := by
  rw [bicomplexFockState, bicomplexFockState, bicomplexInner_fockPair]
  split_ifs <;> apply bicomplex_ext <;> simp
/-- Parseval completeness relation $\sum_{k=0}^\infty \langle \Phi | k \rangle \langle k | \Psi
\rangle = \langle \Phi | \Psi \rangle$. -/
theorem hasSum_bicomplexFockState_proj (Φ Ψ : BicomplexFockSpace) :
    HasSum (fun k : ℕ ↦
      bicomplexInner Φ (bicomplexFockState k) * bicomplexInner (bicomplexFockState k) Ψ)
      (bicomplexInner Φ Ψ) := by
  rw [hasSum_bicomplex_iff]
  have hp (p : Fin 2) : HasSum (fun k : ℕ ↦ inner ℂ (bicomplexFockProj p Φ) (fockState k) *
      inner ℂ (fockState k) (bicomplexFockProj p Ψ))
      (inner ℂ (bicomplexFockProj p Φ) (bicomplexFockProj p Ψ)) := by
    have hterm (k : ℕ) : inner ℂ (bicomplexFockProj p Φ) (fockState k) *
        inner ℂ (fockState k) (bicomplexFockProj p Ψ) =
        inner ℂ ((bicomplexFockProj p Φ) k) ((bicomplexFockProj p Ψ) k) := by
      have hc (χ : FockSpace) : inner ℂ (fockState k) χ = χ k := by
        rw [show fockState k = lp.single 2 k 1 from rfl, lp.inner_single_left]; simp
      have hc' : inner ℂ (bicomplexFockProj p Φ) (fockState k) =
          (starRingEnd ℂ) ((bicomplexFockProj p Φ) k) := by rw [← inner_conj_symm, hc]
      rw [hc', hc, RCLike.inner_apply', mul_comm]
    simp_rw [hterm]
    exact lp.hasSum_inner (𝕜 := ℂ) (bicomplexFockProj p Φ) (bicomplexFockProj p Ψ)
  simpa using ⟨hp 0, hp 1⟩

/-! ### 2. Discrete-Spectrum Bicomplex Fox–Wright Coherent States -/

/-- Componentwise principal square root $\sqrt{W} = \sqrt{w_1} e_1 + \sqrt{w_2} e_2$. -/
def bicomplexSqrt (W : Bicomplex) : Bicomplex :=
  ofIdem (Complex.sqrt (bicomplexProj 0 W)) (Complex.sqrt (bicomplexProj 1 W))
/-- Componentwise nonnegative square root $\sqrt{X} = \sqrt{x_1} e_1 + \sqrt{x_2} e_2$. -/
def hyperbolicSqrt (X : Hyperbolic) : Hyperbolic :=
  hyperbolicOfIdem (Real.sqrt (hyperbolicProj 0 X)) (Real.sqrt (hyperbolicProj 1 X))
@[simp] theorem bicomplexProj_sqrt (p : Fin 2) (W : Bicomplex) :
    bicomplexProj p (bicomplexSqrt W) = Complex.sqrt (bicomplexProj p W) := by
  fin_cases p <;> simp [bicomplexSqrt]
@[simp] theorem hyperbolicProj_sqrt (p : Fin 2) (X : Hyperbolic) :
    hyperbolicProj p (hyperbolicSqrt X) = Real.sqrt (hyperbolicProj p X) := by
  fin_cases p <;> simp [hyperbolicSqrt]
/-- Algebraic identity $(\sqrt{W})^2 = W$ for all $W \in \mathbb{BC}$. -/
@[simp] theorem bicomplexSqrt_sq (W : Bicomplex) : (bicomplexSqrt W) ^ 2 = W := by
  have hsq (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
    rcases eq_or_ne z 0 with rfl | hz <;> [simp; rw [Complex.sqrt, sq, ← Complex.cpow_add _ _ hz]]
    norm_num
  apply bicomplex_ext <;> simp [hsq]
/-- Compatibility of `bicomplexSqrt` and `hyperbolicSqrt`, and $Z^\dagger Z = |Z|_h^2$. -/
theorem bicomplexSqrt_coe_and_conj_mul_self (Z : Bicomplex) {X : Hyperbolic} (hX : 0 ≤ X) :
    bicomplexSqrt (X : Bicomplex) = (hyperbolicSqrt X : Bicomplex) ∧
      Multicomplex.totalConj ℝ 2 Z * Z = ((hyperbolicNorm Z : Hyperbolic) : Bicomplex) ^ 2 := by
  have hXp := Multicomplex.nonneg_iff_forall_projPerplex_nonneg.mp hX
  refine ⟨by apply bicomplex_ext <;>
      simp [← Multicomplex.projPerplex_real_coe, complex_sqrt_ofReal_nn (hXp _)], ?_⟩
  apply bicomplex_ext <;>
    · simp only [map_mul, (bicomplexProj_conj_and_norm_sq _ Z).1, map_pow,
        ← Multicomplex.projPerplex_real_coe, Multicomplex.projPerplex_mplexNorm]
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
/-- Bicomplex Fox–Wright normalization function $\mathcal{N}_b^{(m,n)}(W)$. -/
def bicomplexFoxWrightNormFactor {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (W : Bicomplex) : Bicomplex :=
  bicomplexDiv (∏ j : Fin n, bicomplexGamma (ν j)) (∏ i : Fin m, bicomplexGamma (μ i)) *
    bicomplexFoxWright μ M ν N W
theorem bicomplexFoxWrightNormFactor_def {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (W : Bicomplex) :
    bicomplexFoxWrightNormFactor μ M ν N W =
      bicomplexDiv (∏ j : Fin n, bicomplexGamma (ν j)) (∏ i : Fin m, bicomplexGamma (μ i)) *
        bicomplexFoxWright μ M ν N W := by rw [bicomplexFoxWrightNormFactor]
@[simp] theorem bicomplexProj_normFactor (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (W : Bicomplex) :
    bicomplexProj p (bicomplexFoxWrightNormFactor μ M ν N W) =
      foxWrightNormFactor (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j)) (bicomplexProj p W) := by
  rw [bicomplexFoxWrightNormFactor_def, map_mul, bicomplexProj_div, map_prod, map_prod,
    bicomplexProj_foxWright]; simp only [bicomplexProj_gamma]; rfl
/-- Pair-indexed bicomplex parameter function $\rho_b^{(m,n)}(k_1, k_2)$. -/
def bicomplexFoxWrightParamRhoPair {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (k₁ k₂ : ℕ) : Bicomplex :=
  ofIdem (foxWrightParamRho (bpμ 0 μ) (hpM 0 M) (bpμ 0 ν) (hpM 0 N) k₁)
    (foxWrightParamRho (bpμ 1 μ) (hpM 1 M) (bpμ 1 ν) (hpM 1 N) k₂)
/-- Diagonal bicomplex parameter sequence $\rho_b^{(m,n)}(k)$. -/
def bicomplexFoxWrightParamRho {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (k : ℕ) : Bicomplex :=
  bicomplexFoxWrightParamRhoPair μ M ν N k k
@[simp] theorem bicomplexProj_paramRhoPair (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (k₁ k₂ : ℕ) :
    bicomplexProj p (bicomplexFoxWrightParamRhoPair μ M ν N k₁ k₂) =
      foxWrightParamRho (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j))
        (if p = 0 then k₁ else k₂) := by fin_cases p <;> simp [bicomplexFoxWrightParamRhoPair]
@[simp] theorem bicomplexProj_paramRho (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (k : ℕ) :
    bicomplexProj p (bicomplexFoxWrightParamRho μ M ν N k) =
      foxWrightParamRho (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j)) k := by
  fin_cases p <;> simp [bicomplexFoxWrightParamRho]
/-- Bicomplex ladder coefficient function $f_b^{(m,n)}(r)$ (`main.tex` line 502). -/
def bicomplexFoxWrightLadderCoeff {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (r : Hyperbolic) : Bicomplex :=
  ofIdem (foxWrightLadderCoeff (bpμ 0 μ) (hpM 0 M) (bpμ 0 ν) (hpM 0 N) (hyperbolicProj 0 r))
    (foxWrightLadderCoeff (bpμ 1 μ) (hpM 1 M) (bpμ 1 ν) (hpM 1 N) (hyperbolicProj 1 r))
@[simp] theorem bicomplexProj_ladderCoeff (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (r : Hyperbolic) :
    bicomplexProj p (bicomplexFoxWrightLadderCoeff μ M ν N r) =
      foxWrightLadderCoeff (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j))
        (hyperbolicProj p r) := by fin_cases p <;> simp [bicomplexFoxWrightLadderCoeff]
/-- Base value $\rho_b^{(m,n)}(0) = 1$, recurrence, and finite product. -/
theorem bicomplexFoxWrightParamRho_recurrence_and_prod {m n : ℕ} {μ : Fin m → Bicomplex}
    {M : Fin m → Hyperbolic} {ν : Fin n → Bicomplex} {N : Fin n → Hyperbolic}
    (hnum : ∀ p : Fin 2, FoxWrightNumerNonPole (fun i ↦ bicomplexProj p (μ i))
      (fun i ↦ hyperbolicProj p (M i)))
    (hden : ∀ p : Fin 2, FoxWrightDenomNonPole (fun j ↦ bicomplexProj p (ν j))
      (fun j ↦ hyperbolicProj p (N j))) (k : ℕ) :
    bicomplexFoxWrightParamRho μ M ν N 0 = bicomplexE1 + bicomplexE2 ∧
      bicomplexFoxWrightParamRho μ M ν N 0 = 1 ∧
      bicomplexFoxWrightParamRho μ M ν N (k + 1) =
        bicomplexFoxWrightParamRho μ M ν N k *
          (bicomplexFoxWrightLadderCoeff μ M ν N (k : Hyperbolic)) ^ 2 ∧
      (∏ s ∈ Finset.range k, bicomplexFoxWrightLadderCoeff μ M ν N (s : Hyperbolic)) ^ 2 =
        bicomplexFoxWrightParamRho μ M ν N k := by
  have hz : bicomplexFoxWrightParamRho μ M ν N 0 = 1 := by
    apply bicomplex_ext <;>
      · simp only [bicomplexProj_paramRho, map_one]
        exact foxWrightParamRho_zero ((hnum _).gamma_base_ne_zero) ((hden _).gamma_base_ne_zero)
  refine ⟨hz.trans bicomplex_idem_identities.1.symm, hz,
    by apply bicomplex_ext <;>
      · simp only [bicomplexProj_paramRho, map_mul, map_pow, bicomplexProj_ladderCoeff,
          map_natCast]; exact foxWrightParamRho_succ (hnum _) (hden _) k,
    by apply bicomplex_ext <;>
      · simp only [map_pow, map_prod, bicomplexProj_ladderCoeff, map_natCast,
          bicomplexProj_paramRho]; exact prod_foxWrightLadderCoeff_sq (hnum _) (hden _) k⟩
private lemma bicomplexProj_hypVec (p : Fin 2) {m : ℕ} (v : Fin m → Hyperbolic) :
    (fun i ↦ bicomplexProj p ((v i : Bicomplex))) = fun i ↦ (hyperbolicProj p (v i) : ℂ) :=
  funext fun i ↦ (Multicomplex.projPerplex_real_coe 1 p (v i)).symm
private lemma delta_pos_of_upsilon_gt {m n : ℕ} {M : Fin m → Hyperbolic} {N : Fin n → Hyperbolic}
    (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N) (p : Fin 2) :
    0 < foxWrightDelta (hpM p M) (hpM p N) := by
  simp only [hyperbolicStrictLt_iff, map_neg, map_one] at hΥ
  exact (foxWrightDelta_pos_iff _ _).mpr (by fin_cases p <;> [simpa using hΥ.1; simpa using hΥ.2])
private lemma hyp_fw_summable {m n : ℕ} {μ M : Fin m → Hyperbolic} {ν N : Fin n → Hyperbolic}
    (hμ : ∀ i, IsPosHyperbolic (μ i)) (hν : ∀ j, IsPosHyperbolic (ν j))
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j))
    (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N) (p : Fin 2) (z : ℂ) :
    Summable fun k : ℕ ↦ foxWrightTerm (hpC p μ) (hpM p M) (hpC p ν) (hpM p N) z k :=
  (summable_norm_foxWrightTerm_of_delta_pos (posP hM p) (posP hN p)
    (foxWrightNumerNonPole_of_pos (posP hμ p) (posP hM p))
    (foxWrightDenomNonPole_of_pos (posP hν p) (posP hN p))
    (delta_pos_of_upsilon_gt hΥ p) z).of_norm
/-- Strict hyperbolic positivity of $\rho_b^{(m,n)}(k)$, $f_b^{(m,n)}(r)$, and
$\mathcal{N}_b^{(m,n)}(W)$ when $\mu_i, \nu_j, M_i, N_j \in \mathbb{D}^+ \setminus \mathbb{O}_2$
(`main.tex` lines 508–511). -/
theorem bicomplexFoxWright_params_posHyperbolic {m n : ℕ} {μ M : Fin m → Hyperbolic}
    {ν N : Fin n → Hyperbolic} (hμ : ∀ i, IsPosHyperbolic (μ i)) (hν : ∀ j, IsPosHyperbolic (ν j))
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j))
    (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N) (k : ℕ) {r W : Hyperbolic}
    (hr : 0 ≤ r) (hW : 0 ≤ W) :
    (∃ R : Hyperbolic, IsPosHyperbolic R ∧
      bicomplexFoxWrightParamRho (fun i ↦ (μ i : Bicomplex)) M (fun j ↦ (ν j : Bicomplex)) N k =
        (R : Bicomplex)) ∧
    (∃ U : Hyperbolic, IsPosHyperbolic U ∧
      bicomplexFoxWrightLadderCoeff (fun i ↦ (μ i : Bicomplex)) M (fun j ↦ (ν j : Bicomplex)) N
        r = (U : Bicomplex)) ∧
    (∃ Nz : Hyperbolic, IsPosHyperbolic Nz ∧
      bicomplexFoxWrightNormFactor (fun i ↦ (μ i : Bicomplex)) M (fun j ↦ (ν j : Bicomplex)) N
        (W : Bicomplex) = (Nz : Bicomplex)) := by
  have hrp := Multicomplex.nonneg_iff_forall_projPerplex_nonneg.mp hr
  have hWp := Multicomplex.nonneg_iff_forall_projPerplex_nonneg.mp hW
  obtain ⟨r₀, hr₀p, hr₀⟩ :=
    foxWrightParamRho_real_pos (posP hμ 0) (posP hν 0) (posP hM 0) (posP hN 0) k
  obtain ⟨r₁, hr₁p, hr₁⟩ :=
    foxWrightParamRho_real_pos (posP hμ 1) (posP hν 1) (posP hM 1) (posP hN 1) k
  obtain ⟨u₀, hu₀p, hu₀⟩ :=
    foxWrightLadderCoeff_real_pos (posP hμ 0) (posP hν 0) (posP hM 0) (posP hN 0) (hrp 0)
  obtain ⟨u₁, hu₁p, hu₁⟩ :=
    foxWrightLadderCoeff_real_pos (posP hμ 1) (posP hν 1) (posP hM 1) (posP hN 1) (hrp 1)
  obtain ⟨N₀, hN₀p, hN₀⟩ := foxWrightNormFactor_real_pos (posP hμ 0) (posP hν 0) (posP hM 0)
    (posP hN 0) (hWp 0) (hyp_fw_summable hμ hν hM hN hΥ 0 _)
  obtain ⟨N₁, hN₁p, hN₁⟩ := foxWrightNormFactor_real_pos (posP hμ 1) (posP hν 1) (posP hM 1)
    (posP hN 1) (hWp 1) (hyp_fw_summable hμ hν hM hN hΥ 1 _)
  refine ⟨⟨hyperbolicOfIdem r₀ r₁, by simp [hr₀p, hr₁p], ?_⟩,
    ⟨hyperbolicOfIdem u₀ u₁, by simp [hu₀p, hu₁p], ?_⟩,
    ⟨hyperbolicOfIdem N₀ N₁, by simp [hN₀p, hN₁p], ?_⟩⟩ <;>
    · apply bicomplex_ext <;>
        simp [← Multicomplex.projPerplex_real_coe, hr₀, hr₁, hu₀, hu₁, hN₀, hN₁]
/-- Discrete-spectrum bicomplex Fox–Wright coherent state $|m; n; Z\rangle \in
\mathcal{H}_b$. -/
def bicomplexFoxWrightCoherentState {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (Z : Bicomplex) : BicomplexFockSpace :=
  (foxWrightCoherentState (bpμ 0 μ) (hpM 0 M) (bpμ 0 ν) (hpM 0 N) (bicomplexProj 0 Z),
   foxWrightCoherentState (bpμ 1 μ) (hpM 1 M) (bpμ 1 ν) (hpM 1 N) (bicomplexProj 1 Z))
@[simp] theorem bicomplexFockProj_coherentState (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (Z : Bicomplex) :
    bicomplexFockProj p (bicomplexFoxWrightCoherentState μ M ν N Z) =
      foxWrightCoherentState (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j)) (bicomplexProj p Z) := by
  fin_cases p <;> simp [bicomplexFoxWrightCoherentState]
/-- Fock-state series expansion of $|m; n; Z\rangle$ (`\label{cs1}`, `main.tex` line 488). -/
theorem hasSum_bicomplexFoxWrightCoherentState {m n : ℕ} {μ : Fin m → Bicomplex}
    {M : Fin m → Hyperbolic} {ν : Fin n → Bicomplex} {N : Fin n → Hyperbolic}
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j))
    (hnum : ∀ p : Fin 2, FoxWrightNumerNonPole (fun i ↦ bicomplexProj p (μ i))
      (fun i ↦ hyperbolicProj p (M i)))
    (hden : ∀ p : Fin 2, FoxWrightDenomNonPole (fun j ↦ bicomplexProj p (ν j))
      (fun j ↦ hyperbolicProj p (N j)))
    (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N) (Z : Bicomplex) :
    HasSum (fun k : ℕ ↦
      bicomplexDiv (Z ^ k)
        (bicomplexSqrt (bicomplexFoxWrightNormFactor μ M ν N
            (((hyperbolicNorm Z : Hyperbolic) : Bicomplex) ^ 2)) *
          bicomplexSqrt (bicomplexFoxWrightParamRho μ M ν N k)) •_b
        bicomplexFockState k)
      (bicomplexFoxWrightCoherentState μ M ν N Z) := by
  have hp (p : Fin 2) : HasSum (fun k : ℕ ↦ (foxWrightCoherentSeq (bpμ p μ) (hpM p M)
        (bpμ p ν) (hpM p N) (bicomplexProj p Z) k) • fockState k)
      (bicomplexFockProj p (bicomplexFoxWrightCoherentState μ M ν N Z)) := by
    have hmem := memℓp_foxWrightCoherentSeq_of_delta_pos (posP hM p) (posP hN p) (hnum p) (hden p)
      (delta_pos_of_upsilon_gt hΥ p) (bicomplexProj p Z)
    have hsingle := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (foxWrightCoherentState (bpμ p μ) (hpM p M) (bpμ p ν) (hpM p N) (bicomplexProj p Z))
    have hterm_s (k : ℕ) : lp.single 2 k ((foxWrightCoherentState (bpμ p μ) (hpM p M) (bpμ p ν)
        (hpM p N) (bicomplexProj p Z)) k) =
        foxWrightCoherentSeq (bpμ p μ) (hpM p M) (bpμ p ν) (hpM p N) (bicomplexProj p Z) k •
          fockState k := by
      rw [foxWrightCoherentState_apply hmem, show fockState k = lp.single 2 k 1 from rfl]
      ext j; simp only [lp.coeFn_single, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = k <;> simp [hj]
    simpa [bicomplexFockProj_coherentState, hterm_s] using hsingle
  have hterm (p : Fin 2) (k : ℕ) : bicomplexProj p (bicomplexDiv (Z ^ k)
        (bicomplexSqrt (bicomplexFoxWrightNormFactor μ M ν N
            (((hyperbolicNorm Z : Hyperbolic) : Bicomplex) ^ 2)) *
          bicomplexSqrt (bicomplexFoxWrightParamRho μ M ν N k))) =
      foxWrightCoherentSeq (bpμ p μ) (hpM p M) (bpμ p ν) (hpM p N) (bicomplexProj p Z) k := by
    change _ = (Complex.sqrt (foxWrightNormFactor _ _ _ _
        ((‖bicomplexProj p Z‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
      ((bicomplexProj p Z) ^ k / Complex.sqrt (foxWrightParamRho _ _ _ _ k))
    simp only [bicomplexProj_div, map_pow, map_mul, bicomplexProj_sqrt, bicomplexProj_normFactor,
      bicomplexProj_paramRho, ← Multicomplex.projPerplex_real_coe,
      Multicomplex.projPerplex_mplexNorm, ← ofReal_pow]; ring
  have hp0' := hp 0; rw [bicomplexFockProj_zero] at hp0'
  have hp1' := hp 1; rw [bicomplexFockProj_one] at hp1'
  refine HasSum.prodMk (hp0'.congr_fun fun k ↦ ?_) (hp1'.congr_fun fun k ↦ ?_) <;>
    [rw [hterm 0 k]; rw [hterm 1 k]] <;> rfl
/-- Overlap formula `\label{cs4}`, unit normalization $\langle m;n;Z | m;n;Z \rangle = 1$,
non-orthogonality with the vacuum coherent state, and Euclidean continuity of
`bicomplexFoxWrightCoherentState` when $\Upsilon >_h -1$ (`main.tex` lines 513–516). -/
theorem bicomplexFoxWrightCoherentState_overlap_norm_continuous {m n : ℕ}
    {μ M : Fin m → Hyperbolic} {ν N : Fin n → Hyperbolic}
    (hμ : ∀ i, IsPosHyperbolic (μ i)) (hν : ∀ j, IsPosHyperbolic (ν j))
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j))
    (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N) (Z Z' : Bicomplex) :
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    let den := bicomplexSqrt (bicomplexFoxWrightNormFactor μB M νB N
        (((hyperbolicNorm Z : Hyperbolic) : Bicomplex) ^ 2)) *
      bicomplexSqrt (bicomplexFoxWrightNormFactor μB M νB N
        (((hyperbolicNorm Z' : Hyperbolic) : Bicomplex) ^ 2))
    IsUnit den ∧
      bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N Z)
          (bicomplexFoxWrightCoherentState μB M νB N Z') =
        bicomplexDiv (bicomplexFoxWrightNormFactor μB M νB N
          (Multicomplex.totalConj ℝ 2 Z * Z')) den ∧
      bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N Z)
          (bicomplexFoxWrightCoherentState μB M νB N Z) = 1 ∧
      IsUnit (bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N 0)
          (bicomplexFoxWrightCoherentState μB M νB N Z)) ∧
      Continuous (bicomplexFoxWrightCoherentState μB M νB N) := by
  intro μB νB den
  have hsqrt_ne (W : Bicomplex) (p : Fin 2) :
      Complex.sqrt (foxWrightNormFactor (hpC p μ) (hpM p M) (hpC p ν) (hpM p N)
        ((‖bicomplexProj p W‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    obtain ⟨Nw, hNw_pos, hNw⟩ := foxWrightNormFactor_real_pos (posP hμ p) (posP hν p) (posP hM p)
      (posP hN p) (sq_nonneg _) (hyp_fw_summable hμ hν hM hN hΥ p _)
    rw [hNw, complex_sqrt_ofReal_nn hNw_pos.le]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNw_pos).ne'
  have hden_unit : IsUnit den := by
    rw [Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1]; intro p; change bicomplexProj p den ≠ 0
    simpa [den, μB, νB, ← Multicomplex.projPerplex_real_coe, Multicomplex.projPerplex_mplexNorm,
      ofReal_pow] using mul_ne_zero (hsqrt_ne Z p) (hsqrt_ne Z' p)
  have hover (W₁ W₂ : Bicomplex) :
      bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N W₁)
          (bicomplexFoxWrightCoherentState μB M νB N W₂) =
        bicomplexDiv (bicomplexFoxWrightNormFactor μB M νB N
          (Multicomplex.totalConj ℝ 2 W₁ * W₂))
          (bicomplexSqrt (bicomplexFoxWrightNormFactor μB M νB N
              (((hyperbolicNorm W₁ : Hyperbolic) : Bicomplex) ^ 2)) *
            bicomplexSqrt (bicomplexFoxWrightNormFactor μB M νB N
              (((hyperbolicNorm W₂ : Hyperbolic) : Bicomplex) ^ 2))) := by
    apply bicomplex_ext <;>
      · simp only [bicomplexProj_inner, bicomplexFockProj_coherentState, bicomplexProj_div,
          bicomplexProj_normFactor, map_mul, (bicomplexProj_conj_and_norm_sq _ W₁).1,
          bicomplexProj_sqrt, map_pow, ← Multicomplex.projPerplex_real_coe,
          Multicomplex.projPerplex_mplexNorm, μB, νB, ← ofReal_pow]
        exact inner_foxWrightCoherentState (posP hμ _) (posP hν _) (posP hM _) (posP hN _)
          (bicomplexProj _ W₁) (bicomplexProj _ W₂) (hyp_fw_summable hμ hν hM hN hΥ _ _)
          (hyp_fw_summable hμ hν hM hN hΥ _ _)
  refine ⟨hden_unit, hover Z Z', ?_, ?_, ?_⟩
  · apply bicomplex_ext <;>
      · simp only [bicomplexProj_inner, bicomplexFockProj_coherentState, map_one, μB, νB,
          ← Multicomplex.projPerplex_real_coe]
        exact inner_foxWrightCoherentState_self (posP hμ _) (posP hν _) (posP hM _) (posP hN _)
          (bicomplexProj _ Z) (hyp_fw_summable hμ hν hM hN hΥ _ _)
  · rw [hover 0 Z, Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1]; intro p
    change bicomplexProj p _ ≠ 0
    have hN0 : foxWrightNormFactor (hpC p μ) (hpM p M) (hpC p ν) (hpM p N) 0 = 1 := by
      rw [foxWrightNormFactor_eq_tsum_div_rho
        (foxWrightNumerNonPole_of_pos (posP hμ p) (posP hM p))
        (foxWrightDenomNonPole_of_pos (posP hν p) (posP hN p)) 0, tsum_eq_single 0]
      · rw [foxWrightParamRho_zero (fun i ↦ gamma_real_ne_zero (posProj (hμ i) p))
          (fun j ↦ gamma_real_ne_zero (posProj (hν j) p))]; simp
      · intro k hk; simp [zero_pow hk]
    simp only [bicomplexProj_div, bicomplexProj_normFactor, map_zero, zero_mul, map_mul,
      bicomplexProj_sqrt, map_pow, ← Multicomplex.projPerplex_real_coe,
      Multicomplex.projPerplex_mplexNorm, norm_zero, ofReal_zero, zero_pow two_ne_zero, μB, νB,
      ← ofReal_pow]
    change foxWrightNormFactor (hpC p μ) _ (hpC p ν) _ 0 / (Complex.sqrt (foxWrightNormFactor
      (hpC p μ) _ (hpC p ν) _ 0) * _) ≠ 0
    rw [hN0, Complex.sqrt_one, one_mul]; exact one_div_ne_zero (hsqrt_ne Z p)
  · have hp (p : Fin 2) : Continuous fun W ↦ foxWrightCoherentState (bpμ p μB) (hpM p M)
        (bpμ p νB) (hpM p N) (bicomplexProj p W) := by
      rw [show bpμ p μB = hpC p μ from bicomplexProj_hypVec p μ,
        show bpμ p νB = hpC p ν from bicomplexProj_hypVec p ν]
      exact (continuous_foxWrightCoherentState (posP hμ p) (posP hν p) (posP hM p) (posP hN p)
        (delta_pos_of_upsilon_gt hΥ p)).comp (continuous_bicomplexProj p)
    exact (hp 0).prodMk (hp 1)

/-- Bicomplex polar point $z(r_1, r_2, \theta_1, \theta_2) = \sqrt{r_1} e^{i\theta_1} e_1 +
\sqrt{r_2} e^{i\theta_2} e_2$. -/
def bicomplexPolar (r₁ r₂ θ₁ θ₂ : ℝ) : Bicomplex :=
  ofIdem (polarComplex r₁ θ₁) (polarComplex r₂ θ₂)

@[simp] theorem bicomplexProj_polar (p : Fin 2) (r₁ r₂ θ₁ θ₂ : ℝ) :
    bicomplexProj p (bicomplexPolar r₁ r₂ θ₁ θ₂) =
      polarComplex (if p = 0 then r₁ else r₂) (if p = 0 then θ₁ else θ₂) := by
  fin_cases p <;> simp [bicomplexPolar]

/-- Bicomplex discrete Fox–$H$ radial weight (`\label{eq:c4sf}`, lines 653–655). -/
def bicomplexFoxWrightDiscreteWeight {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (r₁ r₂ : ℝ) : Bicomplex :=
  ofIdem (foxWrightDiscreteWeight (fun i ↦ (bicomplexProj 0 (μ i)).re) (hpM 0 M)
      (fun j ↦ (bicomplexProj 0 (ν j)).re) (hpM 0 N) r₁)
    (foxWrightDiscreteWeight (fun i ↦ (bicomplexProj 1 (μ i)).re) (hpM 1 M)
      (fun j ↦ (bicomplexProj 1 (ν j)).re) (hpM 1 N) r₂)

@[simp] theorem bicomplexProj_discreteWeight (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (r₁ r₂ : ℝ) :
    bicomplexProj p (bicomplexFoxWrightDiscreteWeight μ M ν N r₁ r₂) =
      (foxWrightDiscreteWeight (fun i ↦ (bicomplexProj p (μ i)).re)
        (fun i ↦ hyperbolicProj p (M i)) (fun j ↦ (bicomplexProj p (ν j)).re)
        (fun j ↦ hyperbolicProj p (N j)) (if p = 0 then r₁ else r₂) : ℂ) := by
  fin_cases p <;> simp [bicomplexFoxWrightDiscreteWeight]

/-- Bicomplex annihilation operator $\mathcal{U}_- \Psi$. -/
def bicomplexAnnihilationApply {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (Ψ : BicomplexFockSpace) :
    BicomplexFockSpace :=
  (annihilationApply (bpμ 0 μ) (hpM 0 M) (bpμ 0 ν) (hpM 0 N) Ψ.1,
    annihilationApply (bpμ 1 μ) (hpM 1 M) (bpμ 1 ν) (hpM 1 N) Ψ.2)

/-- Bicomplex creation operator $\mathcal{U}_+ \Psi$. -/
def bicomplexCreationApply {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (Ψ : BicomplexFockSpace) :
    BicomplexFockSpace :=
  (creationApply (bpμ 0 μ) (hpM 0 M) (bpμ 0 ν) (hpM 0 N) Ψ.1,
    creationApply (bpμ 1 μ) (hpM 1 M) (bpμ 1 ν) (hpM 1 N) Ψ.2)

@[simp] theorem bicomplexFockProj_annihilation (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic)
    (Ψ : BicomplexFockSpace) :
    bicomplexFockProj p (bicomplexAnnihilationApply μ M ν N Ψ) =
      annihilationApply (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j))
        (bicomplexFockProj p Ψ) := by fin_cases p <;> simp [bicomplexAnnihilationApply]

@[simp] theorem bicomplexFockProj_creation (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic)
    (Ψ : BicomplexFockSpace) :
    bicomplexFockProj p (bicomplexCreationApply μ M ν N Ψ) =
      creationApply (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j))
        (bicomplexFockProj p Ψ) := by fin_cases p <;> simp [bicomplexCreationApply]

/-- `Bicomplex`-homogeneity of $\mathcal{U}_-$ and $\mathcal{U}_+$ (`main.tex` line 521). -/
theorem bicomplexLadder_smul {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (Z : Bicomplex) (Ψ : BicomplexFockSpace) :
    bicomplexAnnihilationApply μ M ν N (Z •_b Ψ) = Z •_b bicomplexAnnihilationApply μ M ν N Ψ ∧
      bicomplexCreationApply μ M ν N (Z •_b Ψ) = Z •_b bicomplexCreationApply μ M ν N Ψ :=
  ⟨by apply bicomplexFock_ext <;> simp [annihilationApply_smul],
   by apply bicomplexFock_ext <;> simp [creationApply_smul]⟩

end Papers.arxiv_2602_23764
