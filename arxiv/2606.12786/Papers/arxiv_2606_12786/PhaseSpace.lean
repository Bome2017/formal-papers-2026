module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Jiamin He, "Well-posedness and
   Stability of Thermoelastic Suspension Bridges with Cattaneo Heat Conduction: The Role of
   Viscoelastic Memory", arXiv:2606.12786, https://arxiv.org/abs/2606.12786. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12786.Defs

/-!
# Memoryless Phase Space $\mathcal{H}_1$

This module constructs the eight-component complex energy Hilbert space $\mathcal{H}_1$ for the
memoryless ($\delta = 0$) thermoelastic suspension bridge model (`arXiv:2606.12786`, Section 2):
$$\mathcal{H}_1 = H_*^1 \times L_*^2 \times H_*^1 \times L_*^2 \times H_0^1 \times L^2 \times
  L^2 \times L^2,$$
endowed with the exact physical energy inner product, norm-squared decomposition, component
dominance bounds, Hilbert completeness, and a concrete nontrivial witness on $(0, \pi)$.

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`),
  Section 2 (phase space $\mathcal{H}_1$, energy inner product, and norm, L170–185).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_12786

open scoped H1ZeroGrad H1ZeroMeanGrad

section PhaseSpace1

/-- The memoryless thermoelastic suspension bridge phase space
$\mathcal{H}_1 = H_*^1 \times L_*^2 \times H_*^1 \times L_*^2 \times H_0^1 \times L^2 \times
L^2 \times L^2$. -/
@[ext]
structure MemorylessPhaseSpace (p : BridgeParameters) where
  /-- Vertical displacement `u ∈ H_*^1(0, L; ℂ)` of the main cable. -/
  u : H1ZeroMeanGrad p.L
  /-- Vertical velocity `v ∈ L_*^2(0, L; ℂ)` of the main cable. -/
  v : zeroMeanL2Submodule 0 p.L
  /-- Transverse displacement `φ ∈ H_*^1(0, L; ℂ)` of the bridge deck beam. -/
  φ : H1ZeroMeanGrad p.L
  /-- Transverse velocity `Φ ∈ L_*^2(0, L; ℂ)` of the bridge deck beam. -/
  Φ : zeroMeanL2Submodule 0 p.L
  /-- Cross-section rotation angle `ψ ∈ H_0^1(0, L; ℂ)` of the bridge deck beam. -/
  ψ : H1ZeroGrad p.L
  /-- Angular velocity `Ψ ∈ L^2(0, L; ℂ)` of the bridge deck cross-section. -/
  Ψ : L2Interval p.L
  /-- Temperature deviation `θ ∈ L^2(0, L; ℂ)` relative to ambient temperature. -/
  θ : L2Interval p.L
  /-- Heat flux `q ∈ L^2(0, L; ℂ)` in the Cattaneo heat conduction law. -/
  q : L2Interval p.L

namespace MemorylessPhaseSpace

section Algebraic

variable {p : BridgeParameters}

end Algebraic
end MemorylessPhaseSpace

/-- Scoped additive commutative group structure on `MemorylessPhaseSpace p`. -/
scoped instance MemorylessPhaseSpace.instAddCommGroup {p : BridgeParameters} :
    AddCommGroup (MemorylessPhaseSpace p) where
  add x y := ⟨x.u + y.u, x.v + y.v, x.φ + y.φ, x.Φ + y.Φ,
    x.ψ + y.ψ, x.Ψ + y.Ψ, x.θ + y.θ, x.q + y.q⟩
  add_assoc a b c := MemorylessPhaseSpace.ext (add_assoc a.u b.u c.u) (add_assoc a.v b.v c.v)
    (add_assoc a.φ b.φ c.φ) (add_assoc a.Φ b.Φ c.Φ) (add_assoc a.ψ b.ψ c.ψ)
    (add_assoc a.Ψ b.Ψ c.Ψ) (add_assoc a.θ b.θ c.θ) (add_assoc a.q b.q c.q)
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  zero_add a := MemorylessPhaseSpace.ext (zero_add a.u) (zero_add a.v) (zero_add a.φ)
    (zero_add a.Φ) (zero_add a.ψ) (zero_add a.Ψ) (zero_add a.θ) (zero_add a.q)
  add_zero a := MemorylessPhaseSpace.ext (add_zero a.u) (add_zero a.v) (add_zero a.φ)
    (add_zero a.Φ) (add_zero a.ψ) (add_zero a.Ψ) (add_zero a.θ) (add_zero a.q)
  nsmul n x := ⟨n • x.u, n • x.v, n • x.φ, n • x.Φ, n • x.ψ, n • x.Ψ, n • x.θ, n • x.q⟩
  nsmul_zero x := MemorylessPhaseSpace.ext (zero_nsmul x.u) (zero_nsmul x.v) (zero_nsmul x.φ)
    (zero_nsmul x.Φ) (zero_nsmul x.ψ) (zero_nsmul x.Ψ) (zero_nsmul x.θ) (zero_nsmul x.q)
  nsmul_succ n x := MemorylessPhaseSpace.ext (succ_nsmul x.u n) (succ_nsmul x.v n)
    (succ_nsmul x.φ n) (succ_nsmul x.Φ n) (succ_nsmul x.ψ n) (succ_nsmul x.Ψ n)
    (succ_nsmul x.θ n) (succ_nsmul x.q n)
  neg x := ⟨-x.u, -x.v, -x.φ, -x.Φ, -x.ψ, -x.Ψ, -x.θ, -x.q⟩
  sub x y := ⟨x.u - y.u, x.v - y.v, x.φ - y.φ, x.Φ - y.Φ,
    x.ψ - y.ψ, x.Ψ - y.Ψ, x.θ - y.θ, x.q - y.q⟩
  sub_eq_add_neg a b := MemorylessPhaseSpace.ext (sub_eq_add_neg a.u b.u)
    (sub_eq_add_neg a.v b.v) (sub_eq_add_neg a.φ b.φ) (sub_eq_add_neg a.Φ b.Φ)
    (sub_eq_add_neg a.ψ b.ψ) (sub_eq_add_neg a.Ψ b.Ψ) (sub_eq_add_neg a.θ b.θ)
    (sub_eq_add_neg a.q b.q)
  zsmul n x := ⟨n • x.u, n • x.v, n • x.φ, n • x.Φ, n • x.ψ, n • x.Ψ, n • x.θ, n • x.q⟩
  zsmul_zero' x := MemorylessPhaseSpace.ext (zero_zsmul x.u) (zero_zsmul x.v) (zero_zsmul x.φ)
    (zero_zsmul x.Φ) (zero_zsmul x.ψ) (zero_zsmul x.Ψ) (zero_zsmul x.θ) (zero_zsmul x.q)
  zsmul_succ' n x := MemorylessPhaseSpace.ext (SubNegMonoid.zsmul_succ' n x.u)
    (SubNegMonoid.zsmul_succ' n x.v) (SubNegMonoid.zsmul_succ' n x.φ)
    (SubNegMonoid.zsmul_succ' n x.Φ) (SubNegMonoid.zsmul_succ' n x.ψ)
    (SubNegMonoid.zsmul_succ' n x.Ψ) (SubNegMonoid.zsmul_succ' n x.θ)
    (SubNegMonoid.zsmul_succ' n x.q)
  zsmul_neg' n x := MemorylessPhaseSpace.ext (SubNegMonoid.zsmul_neg' n x.u)
    (SubNegMonoid.zsmul_neg' n x.v) (SubNegMonoid.zsmul_neg' n x.φ)
    (SubNegMonoid.zsmul_neg' n x.Φ) (SubNegMonoid.zsmul_neg' n x.ψ)
    (SubNegMonoid.zsmul_neg' n x.Ψ) (SubNegMonoid.zsmul_neg' n x.θ)
    (SubNegMonoid.zsmul_neg' n x.q)
  neg_add_cancel a := MemorylessPhaseSpace.ext (neg_add_cancel a.u) (neg_add_cancel a.v)
    (neg_add_cancel a.φ) (neg_add_cancel a.Φ) (neg_add_cancel a.ψ) (neg_add_cancel a.Ψ)
    (neg_add_cancel a.θ) (neg_add_cancel a.q)
  add_comm a b := MemorylessPhaseSpace.ext (add_comm a.u b.u) (add_comm a.v b.v)
    (add_comm a.φ b.φ) (add_comm a.Φ b.Φ) (add_comm a.ψ b.ψ) (add_comm a.Ψ b.Ψ)
    (add_comm a.θ b.θ) (add_comm a.q b.q)

/-- Scoped complex vector space structure on `MemorylessPhaseSpace p`. -/
scoped instance MemorylessPhaseSpace.instModule {p : BridgeParameters} :
    Module ℂ (MemorylessPhaseSpace p) where
  smul c x := ⟨c • x.u, c • x.v, c • x.φ, c • x.Φ, c • x.ψ, c • x.Ψ, c • x.θ, c • x.q⟩
  one_smul x := MemorylessPhaseSpace.ext (one_smul ℂ x.u) (one_smul ℂ x.v) (one_smul ℂ x.φ)
    (one_smul ℂ x.Φ) (one_smul ℂ x.ψ) (one_smul ℂ x.Ψ) (one_smul ℂ x.θ) (one_smul ℂ x.q)
  mul_smul c d x := MemorylessPhaseSpace.ext (mul_smul c d x.u) (mul_smul c d x.v)
    (mul_smul c d x.φ) (mul_smul c d x.Φ) (mul_smul c d x.ψ) (mul_smul c d x.Ψ)
    (mul_smul c d x.θ) (mul_smul c d x.q)
  smul_zero c := MemorylessPhaseSpace.ext (smul_zero c) (smul_zero c) (smul_zero c) (smul_zero c)
    (smul_zero c) (smul_zero c) (smul_zero c) (smul_zero c)
  smul_add c x y := MemorylessPhaseSpace.ext (smul_add c x.u y.u) (smul_add c x.v y.v)
    (smul_add c x.φ y.φ) (smul_add c x.Φ y.Φ) (smul_add c x.ψ y.ψ) (smul_add c x.Ψ y.Ψ)
    (smul_add c x.θ y.θ) (smul_add c x.q y.q)
  add_smul c d x := MemorylessPhaseSpace.ext (add_smul c d x.u) (add_smul c d x.v)
    (add_smul c d x.φ) (add_smul c d x.Φ) (add_smul c d x.ψ) (add_smul c d x.Ψ)
    (add_smul c d x.θ) (add_smul c d x.q)
  zero_smul x := MemorylessPhaseSpace.ext (zero_smul ℂ x.u) (zero_smul ℂ x.v)
    (zero_smul ℂ x.φ) (zero_smul ℂ x.Φ) (zero_smul ℂ x.ψ) (zero_smul ℂ x.Ψ)
    (zero_smul ℂ x.θ) (zero_smul ℂ x.q)

namespace MemorylessPhaseSpace
section Algebraic
variable {p : BridgeParameters}

@[simp] theorem zero_u : (0 : MemorylessPhaseSpace p).u = 0 := rfl
@[simp] theorem zero_v : (0 : MemorylessPhaseSpace p).v = 0 := rfl
@[simp] theorem zero_φ : (0 : MemorylessPhaseSpace p).φ = 0 := rfl
@[simp] theorem zero_Φ : (0 : MemorylessPhaseSpace p).Φ = 0 := rfl
@[simp] theorem zero_ψ : (0 : MemorylessPhaseSpace p).ψ = 0 := rfl
@[simp] theorem zero_Ψ : (0 : MemorylessPhaseSpace p).Ψ = 0 := rfl
@[simp] theorem zero_θ : (0 : MemorylessPhaseSpace p).θ = 0 := rfl
@[simp] theorem zero_q : (0 : MemorylessPhaseSpace p).q = 0 := rfl

@[simp] theorem add_u (x y : MemorylessPhaseSpace p) : (x + y).u = x.u + y.u := rfl
@[simp] theorem add_v (x y : MemorylessPhaseSpace p) : (x + y).v = x.v + y.v := rfl
@[simp] theorem add_φ (x y : MemorylessPhaseSpace p) : (x + y).φ = x.φ + y.φ := rfl
@[simp] theorem add_Φ (x y : MemorylessPhaseSpace p) : (x + y).Φ = x.Φ + y.Φ := rfl
@[simp] theorem add_ψ (x y : MemorylessPhaseSpace p) : (x + y).ψ = x.ψ + y.ψ := rfl
@[simp] theorem add_Ψ (x y : MemorylessPhaseSpace p) : (x + y).Ψ = x.Ψ + y.Ψ := rfl
@[simp] theorem add_θ (x y : MemorylessPhaseSpace p) : (x + y).θ = x.θ + y.θ := rfl
@[simp] theorem add_q (x y : MemorylessPhaseSpace p) : (x + y).q = x.q + y.q := rfl

@[simp] theorem neg_u (x : MemorylessPhaseSpace p) : (-x).u = -x.u := rfl
@[simp] theorem neg_v (x : MemorylessPhaseSpace p) : (-x).v = -x.v := rfl
@[simp] theorem neg_φ (x : MemorylessPhaseSpace p) : (-x).φ = -x.φ := rfl
@[simp] theorem neg_Φ (x : MemorylessPhaseSpace p) : (-x).Φ = -x.Φ := rfl
@[simp] theorem neg_ψ (x : MemorylessPhaseSpace p) : (-x).ψ = -x.ψ := rfl
@[simp] theorem neg_Ψ (x : MemorylessPhaseSpace p) : (-x).Ψ = -x.Ψ := rfl
@[simp] theorem neg_θ (x : MemorylessPhaseSpace p) : (-x).θ = -x.θ := rfl
@[simp] theorem neg_q (x : MemorylessPhaseSpace p) : (-x).q = -x.q := rfl

@[simp] theorem sub_u (x y : MemorylessPhaseSpace p) : (x - y).u = x.u - y.u := rfl
@[simp] theorem sub_v (x y : MemorylessPhaseSpace p) : (x - y).v = x.v - y.v := rfl
@[simp] theorem sub_φ (x y : MemorylessPhaseSpace p) : (x - y).φ = x.φ - y.φ := rfl
@[simp] theorem sub_Φ (x y : MemorylessPhaseSpace p) : (x - y).Φ = x.Φ - y.Φ := rfl
@[simp] theorem sub_ψ (x y : MemorylessPhaseSpace p) : (x - y).ψ = x.ψ - y.ψ := rfl
@[simp] theorem sub_Ψ (x y : MemorylessPhaseSpace p) : (x - y).Ψ = x.Ψ - y.Ψ := rfl
@[simp] theorem sub_θ (x y : MemorylessPhaseSpace p) : (x - y).θ = x.θ - y.θ := rfl
@[simp] theorem sub_q (x y : MemorylessPhaseSpace p) : (x - y).q = x.q - y.q := rfl

@[simp] theorem smul_u (c : ℂ) (x : MemorylessPhaseSpace p) : (c • x).u = c • x.u := rfl
@[simp] theorem smul_v (c : ℂ) (x : MemorylessPhaseSpace p) : (c • x).v = c • x.v := rfl
@[simp] theorem smul_φ (c : ℂ) (x : MemorylessPhaseSpace p) : (c • x).φ = c • x.φ := rfl
@[simp] theorem smul_Φ (c : ℂ) (x : MemorylessPhaseSpace p) : (c • x).Φ = c • x.Φ := rfl
@[simp] theorem smul_ψ (c : ℂ) (x : MemorylessPhaseSpace p) : (c • x).ψ = c • x.ψ := rfl
@[simp] theorem smul_Ψ (c : ℂ) (x : MemorylessPhaseSpace p) : (c • x).Ψ = c • x.Ψ := rfl
@[simp] theorem smul_θ (c : ℂ) (x : MemorylessPhaseSpace p) : (c • x).θ = c • x.θ := rfl
@[simp] theorem smul_q (c : ℂ) (x : MemorylessPhaseSpace p) : (c • x).q = c • x.q := rfl

end Algebraic

section InnerProduct

variable {p : BridgeParameters}

/-- The physical energy inner product on $\mathcal{H}_1$ (`MemorylessPhaseSpace p`):
$$\langle U_1, U_2 \rangle_{\mathcal{H}_1} = \rho\langle v_1, v_2\rangle + \alpha\langle u_{1x},
u_{2x}\rangle + \rho_1\langle \Phi_1, \Phi_2\rangle + \rho_2\langle \Psi_1, \Psi_2\rangle
+ b\langle \psi_{1x}, \psi_{2x}\rangle + \beta\langle \varphi_1 - u_1, \varphi_2 - u_2\rangle
+ \kappa\langle \varphi_{1x} + \psi_1, \varphi_{2x} + \psi_2\rangle
+ \rho_3\langle \theta_1, \theta_2\rangle + \tau\langle q_1, q_2\rangle.$$ -/
def energyInner (p : BridgeParameters) (x y : MemorylessPhaseSpace p) : ℂ :=
  (p.ρ : ℂ) * ⟪(x.v : L2Interval p.L), (y.v : L2Interval p.L)⟫_ℂ +
  (p.α : ℂ) * ⟪x.u.deriv, y.u.deriv⟫_ℂ +
  (p.ρ₁ : ℂ) * ⟪(x.Φ : L2Interval p.L), (y.Φ : L2Interval p.L)⟫_ℂ +
  (p.ρ₂ : ℂ) * ⟪x.Ψ, y.Ψ⟫_ℂ +
  (p.b : ℂ) * ⟪x.ψ.deriv, y.ψ.deriv⟫_ℂ +
  (p.β : ℂ) * ⟪x.φ.val - x.u.val, y.φ.val - y.u.val⟫_ℂ +
  (p.κ : ℂ) * ⟪x.φ.deriv + x.ψ.val, y.φ.deriv + y.ψ.val⟫_ℂ +
  (p.ρ₃ : ℂ) * ⟪x.θ, y.θ⟫_ℂ +
  (p.τ : ℂ) * ⟪x.q, y.q⟫_ℂ

theorem energyInner_def (p : BridgeParameters) (x y : MemorylessPhaseSpace p) :
    energyInner p x y =
      (p.ρ : ℂ) * ⟪(x.v : L2Interval p.L), (y.v : L2Interval p.L)⟫_ℂ +
      (p.α : ℂ) * ⟪x.u.deriv, y.u.deriv⟫_ℂ +
      (p.ρ₁ : ℂ) * ⟪(x.Φ : L2Interval p.L), (y.Φ : L2Interval p.L)⟫_ℂ +
      (p.ρ₂ : ℂ) * ⟪x.Ψ, y.Ψ⟫_ℂ +
      (p.b : ℂ) * ⟪x.ψ.deriv, y.ψ.deriv⟫_ℂ +
      (p.β : ℂ) * ⟪x.φ.val - x.u.val, y.φ.val - y.u.val⟫_ℂ +
      (p.κ : ℂ) * ⟪x.φ.deriv + x.ψ.val, y.φ.deriv + y.ψ.val⟫_ℂ +
      (p.ρ₃ : ℂ) * ⟪x.θ, y.θ⟫_ℂ +
      (p.τ : ℂ) * ⟪x.q, y.q⟫_ℂ := by rfl

theorem energyInner_self_re (p : BridgeParameters) (x : MemorylessPhaseSpace p) :
    RCLike.re (energyInner p x x) =
      p.ρ * ‖(x.v : L2Interval p.L)‖ ^ 2 +
      p.α * ‖x.u.deriv‖ ^ 2 +
      p.ρ₁ * ‖(x.Φ : L2Interval p.L)‖ ^ 2 +
      p.ρ₂ * ‖x.Ψ‖ ^ 2 +
      p.b * ‖x.ψ.deriv‖ ^ 2 +
      p.β * ‖x.φ.val - x.u.val‖ ^ 2 +
      p.κ * ‖x.φ.deriv + x.ψ.val‖ ^ 2 +
      p.ρ₃ * ‖x.θ‖ ^ 2 +
      p.τ * ‖x.q‖ ^ 2 := by
  rw [energyInner_def, RCLike.re_to_complex]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  simp only [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Core inner-product data on `MemorylessPhaseSpace p`. -/
@[expose, instance_reducible]
def core (p : BridgeParameters) : InnerProductSpace.Core ℂ (MemorylessPhaseSpace p) where
  inner := energyInner p
  conj_inner_symm x y := by
    simp only [energyInner_def, map_add, map_mul, Complex.conj_ofReal, inner_conj_symm]
  re_inner_nonneg x := by
    rw [energyInner_self_re]
    have hρ := p.hρ.le; have hα := p.hα.le; have hρ₁ := p.hρ₁.le
    have hρ₂ := p.hρ₂.le; have hb := p.hb.le; have hβ := p.hβ.le
    have hκ := p.hκ.le; have hρ₃ := p.hρ₃.le; have hτ := p.hτ.le
    positivity
  definite x hx := by
    have hre : RCLike.re (energyInner p x x) = 0 := by rw [hx, map_zero]
    rw [energyInner_self_re] at hre
    have hv_nn : 0 ≤ p.ρ * ‖(x.v : L2Interval p.L)‖ ^ 2 := by positivity [p.hρ.le]
    have hu_nn : 0 ≤ p.α * ‖x.u.deriv‖ ^ 2 := by positivity [p.hα.le]
    have hΦ_nn : 0 ≤ p.ρ₁ * ‖(x.Φ : L2Interval p.L)‖ ^ 2 := by positivity [p.hρ₁.le]
    have hΨ_nn : 0 ≤ p.ρ₂ * ‖x.Ψ‖ ^ 2 := by positivity [p.hρ₂.le]
    have hψ_nn : 0 ≤ p.b * ‖x.ψ.deriv‖ ^ 2 := by positivity [p.hb.le]
    have hβ_nn : 0 ≤ p.β * ‖x.φ.val - x.u.val‖ ^ 2 := by positivity [p.hβ.le]
    have hκ_nn : 0 ≤ p.κ * ‖x.φ.deriv + x.ψ.val‖ ^ 2 := by positivity [p.hκ.le]
    have hθ_nn : 0 ≤ p.ρ₃ * ‖x.θ‖ ^ 2 := by positivity [p.hρ₃.le]
    have hτ_nn : 0 ≤ p.τ * ‖x.q‖ ^ 2 := by positivity [p.hτ.le]
    have hv0 : (x.v : L2Interval p.L) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show p.ρ * ‖(x.v : L2Interval p.L)‖ ^ 2 = 0 by linarith)).resolve_left
        p.hρ.ne'))
    have hu0 : x.u.deriv = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show p.α * ‖x.u.deriv‖ ^ 2 = 0 by linarith)).resolve_left p.hα.ne'))
    have hΦ0 : (x.Φ : L2Interval p.L) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show p.ρ₁ * ‖(x.Φ : L2Interval p.L)‖ ^ 2 = 0 by linarith)).resolve_left
        p.hρ₁.ne'))
    have hΨ0 : x.Ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show p.ρ₂ * ‖x.Ψ‖ ^ 2 = 0 by linarith)).resolve_left p.hρ₂.ne'))
    have hψ0 : x.ψ.deriv = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show p.b * ‖x.ψ.deriv‖ ^ 2 = 0 by linarith)).resolve_left p.hb.ne'))
    have hφψ0 : x.φ.deriv + x.ψ.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show p.κ * ‖x.φ.deriv + x.ψ.val‖ ^ 2 = 0 by linarith)).resolve_left
        p.hκ.ne'))
    have hθ0 : x.θ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show p.ρ₃ * ‖x.θ‖ ^ 2 = 0 by linarith)).resolve_left p.hρ₃.ne'))
    have hq0 : x.q = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show p.τ * ‖x.q‖ ^ 2 = 0 by linarith)).resolve_left p.hτ.ne'))
    have hx_u : x.u = 0 :=
      H1ZeroMeanGrad.deriv_injective p.hL (hu0.trans H1ZeroMeanGrad.deriv_zero.symm)
    have hx_ψ : x.ψ = 0 :=
      H1ZeroGrad.deriv_injective p.hL (hψ0.trans H1ZeroGrad.deriv_zero.symm)
    have hx_φ : x.φ = 0 := H1ZeroMeanGrad.deriv_injective p.hL (by
      rw [hx_ψ, H1ZeroGrad.val_zero, add_zero] at hφψ0
      exact hφψ0.trans H1ZeroMeanGrad.deriv_zero.symm)
    exact MemorylessPhaseSpace.ext hx_u (Subtype.ext hv0) hx_φ (Subtype.ext hΦ0)
      hx_ψ hΨ0 hθ0 hq0
  add_left x y z := by
    have h1 : (x + y).φ.val - (x + y).u.val = (x.φ.val - x.u.val) + (y.φ.val - y.u.val) := by
      rw [add_φ, add_u, H1ZeroMeanGrad.val_add, H1ZeroMeanGrad.val_add]; abel
    have h2 : (x + y).φ.deriv + (x + y).ψ.val = (x.φ.deriv + x.ψ.val) + (y.φ.deriv + y.ψ.val) := by
      rw [add_φ, add_ψ, H1ZeroMeanGrad.deriv_add, H1ZeroGrad.val_add]; abel
    change energyInner p (x + y) z = energyInner p x z + energyInner p y z
    rw [energyInner_def, energyInner_def, energyInner_def, h1, h2]
    simp only [add_v, add_u, add_Φ, add_Ψ, add_ψ, add_θ, add_q,
      Submodule.coe_add, H1ZeroMeanGrad.deriv_add, H1ZeroGrad.deriv_add, inner_add_left]
    ring
  smul_left x y c := by
    have h1 : (c • x).φ.val - (c • x).u.val = c • (x.φ.val - x.u.val) := by
      rw [smul_φ, smul_u, H1ZeroMeanGrad.val_smul, H1ZeroMeanGrad.val_smul, smul_sub]
    have h2 : (c • x).φ.deriv + (c • x).ψ.val = c • (x.φ.deriv + x.ψ.val) := by
      rw [smul_φ, smul_ψ, H1ZeroMeanGrad.deriv_smul, H1ZeroGrad.val_smul, smul_add]
    change energyInner p (c • x) y = starRingEnd ℂ c * energyInner p x y
    rw [energyInner_def, energyInner_def, h1, h2]
    simp only [smul_v, smul_u, smul_Φ, smul_Ψ, smul_ψ, smul_θ, smul_q,
      SetLike.val_smul, H1ZeroMeanGrad.deriv_smul, H1ZeroGrad.deriv_smul, inner_smul_left]
    ring

end InnerProduct
end MemorylessPhaseSpace

/-- Normed additive commutative group structure on `MemorylessPhaseSpace p`. -/
scoped instance MemorylessPhaseSpace.toNormedAddCommGroup (p : BridgeParameters) :
    NormedAddCommGroup (MemorylessPhaseSpace p) :=
  (MemorylessPhaseSpace.core p).toNormedAddCommGroup

/-- Complex inner product space structure on `MemorylessPhaseSpace p`. -/
scoped instance MemorylessPhaseSpace.toInnerProductSpace (p : BridgeParameters) :
    InnerProductSpace ℂ (MemorylessPhaseSpace p) :=
  InnerProductSpace.ofCore (MemorylessPhaseSpace.core p).toCore

namespace MemorylessPhaseSpace
section InnerProduct

variable {p : BridgeParameters}

theorem inner_eq (p : BridgeParameters) (x y : MemorylessPhaseSpace p) :
    ⟪x, y⟫_ℂ = energyInner p x y := by rfl

theorem norm_sq_eq (p : BridgeParameters) (x : MemorylessPhaseSpace p) :
    ‖x‖ ^ 2 =
      p.ρ * ‖(x.v : L2Interval p.L)‖ ^ 2 +
      p.α * ‖x.u.deriv‖ ^ 2 +
      p.ρ₁ * ‖(x.Φ : L2Interval p.L)‖ ^ 2 +
      p.ρ₂ * ‖x.Ψ‖ ^ 2 +
      p.b * ‖x.ψ.deriv‖ ^ 2 +
      p.β * ‖x.φ.val - x.u.val‖ ^ 2 +
      p.κ * ‖x.φ.deriv + x.ψ.val‖ ^ 2 +
      p.ρ₃ * ‖x.θ‖ ^ 2 +
      p.τ * ‖x.q‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq, energyInner_self_re]

private lemma energy_terms_nonneg (x : MemorylessPhaseSpace p) :
    0 ≤ p.ρ * ‖(x.v : L2Interval p.L)‖ ^ 2 ∧
    0 ≤ p.α * ‖x.u.deriv‖ ^ 2 ∧
    0 ≤ p.ρ₁ * ‖(x.Φ : L2Interval p.L)‖ ^ 2 ∧
    0 ≤ p.ρ₂ * ‖x.Ψ‖ ^ 2 ∧
    0 ≤ p.b * ‖x.ψ.deriv‖ ^ 2 ∧
    0 ≤ p.β * ‖x.φ.val - x.u.val‖ ^ 2 ∧
    0 ≤ p.κ * ‖x.φ.deriv + x.ψ.val‖ ^ 2 ∧
    0 ≤ p.ρ₃ * ‖x.θ‖ ^ 2 ∧
    0 ≤ p.τ * ‖x.q‖ ^ 2 :=
  ⟨mul_nonneg p.hρ.le (sq_nonneg _), mul_nonneg p.hα.le (sq_nonneg _),
   mul_nonneg p.hρ₁.le (sq_nonneg _), mul_nonneg p.hρ₂.le (sq_nonneg _),
   mul_nonneg p.hb.le (sq_nonneg _), mul_nonneg p.hβ.le (sq_nonneg _),
   mul_nonneg p.hκ.le (sq_nonneg _), mul_nonneg p.hρ₃.le (sq_nonneg _),
   mul_nonneg p.hτ.le (sq_nonneg _)⟩

/-- Energy dominance bound for `v` in `MemorylessPhaseSpace p`. -/
theorem norm_v_sq_le (x : MemorylessPhaseSpace p) :
    p.ρ * ‖(x.v : L2Interval p.L)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith

/-- Energy dominance bound for `u_x` in `MemorylessPhaseSpace p`. -/
theorem norm_u_deriv_sq_le (x : MemorylessPhaseSpace p) :
    p.α * ‖x.u.deriv‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith

/-- Energy dominance bound for `Φ` in `MemorylessPhaseSpace p`. -/
theorem norm_Φ_sq_le (x : MemorylessPhaseSpace p) :
    p.ρ₁ * ‖(x.Φ : L2Interval p.L)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith

/-- Energy dominance bound for `Ψ` in `MemorylessPhaseSpace p`. -/
theorem norm_Ψ_sq_le (x : MemorylessPhaseSpace p) :
    p.ρ₂ * ‖x.Ψ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith

/-- Energy dominance bound for `ψ_x` in `MemorylessPhaseSpace p`. -/
theorem norm_ψ_deriv_sq_le (x : MemorylessPhaseSpace p) :
    p.b * ‖x.ψ.deriv‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith

/-- Energy dominance bound for `φ - u` in `MemorylessPhaseSpace p`. -/
theorem norm_φ_sub_u_sq_le (x : MemorylessPhaseSpace p) :
    p.β * ‖x.φ.val - x.u.val‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith

/-- Energy dominance bound for `φ_x + ψ` in `MemorylessPhaseSpace p`. -/
theorem norm_φ_deriv_add_ψ_sq_le (x : MemorylessPhaseSpace p) :
    p.κ * ‖x.φ.deriv + x.ψ.val‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith

/-- Energy dominance bound for `θ` in `MemorylessPhaseSpace p`. -/
theorem norm_θ_sq_le (x : MemorylessPhaseSpace p) :
    p.ρ₃ * ‖x.θ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith

/-- Energy dominance bound for `q` in `MemorylessPhaseSpace p`. -/
theorem norm_q_sq_le (x : MemorylessPhaseSpace p) :
    p.τ * ‖x.q‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := energy_terms_nonneg x; rw [norm_sq_eq]; linarith

private lemma norm_sq_le_sq_mul {r a N : ℝ} (hr : 0 < r) (h : r * a ^ 2 ≤ N ^ 2)
    (hN : 0 ≤ N) : a ≤ (Real.sqrt r)⁻¹ * N := by
  have h1 : a ^ 2 ≤ ((Real.sqrt r)⁻¹ * N) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hr.le]
    exact (le_inv_mul_iff₀ hr).mpr h
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1

/-- Bounds on `‖φ_x‖²` in terms of `‖x‖²` on `MemorylessPhaseSpace p`. -/
theorem norm_φ_deriv_sq_le (x : MemorylessPhaseSpace p) :
    ‖x.φ.deriv‖ ^ 2 ≤ (2 / p.κ + 2 * p.L ^ 2 / p.b) * ‖x‖ ^ 2 := by
  have hLf : Fact (0 < p.L) := ⟨p.hL⟩
  have htri : ‖x.φ.deriv‖ ≤ ‖x.φ.deriv + x.ψ.val‖ + ‖x.ψ.val‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (x.φ.deriv + x.ψ.val) x.ψ.val
  have hψ : ‖x.ψ.val‖ ≤ p.L * ‖x.ψ.deriv‖ := by
    simpa only [H1ZeroGrad.norm_eq_norm_deriv] using H1ZeroGrad.norm_val_le x.ψ
  have hsq : ‖x.φ.deriv‖ ^ 2 ≤ 2 * ‖x.φ.deriv + x.ψ.val‖ ^ 2 + 2 * p.L ^ 2 * ‖x.ψ.deriv‖ ^ 2 := by
    have h1 : (‖x.φ.deriv + x.ψ.val‖ + ‖x.ψ.val‖) ^ 2 ≤
        2 * ‖x.φ.deriv + x.ψ.val‖ ^ 2 + 2 * ‖x.ψ.val‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x.φ.deriv + x.ψ.val‖ - ‖x.ψ.val‖)]
    have h2 : ‖x.ψ.val‖ ^ 2 ≤ p.L ^ 2 * ‖x.ψ.deriv‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hψ 2
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2]
  have hκ_le : ‖x.φ.deriv + x.ψ.val‖ ^ 2 ≤ (1 / p.κ) * ‖x‖ ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ p.hκ, mul_comm]; exact norm_φ_deriv_add_ψ_sq_le x
  have hb_le : ‖x.ψ.deriv‖ ^ 2 ≤ (1 / p.b) * ‖x‖ ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ p.hb, mul_comm]; exact norm_ψ_deriv_sq_le x
  have h1 : 2 * ‖x.φ.deriv + x.ψ.val‖ ^ 2 ≤ (2 / p.κ) * ‖x‖ ^ 2 := by
    calc 2 * ‖x.φ.deriv + x.ψ.val‖ ^ 2 ≤ 2 * ((1 / p.κ) * ‖x‖ ^ 2) := by gcongr
      _ = (2 / p.κ) * ‖x‖ ^ 2 := by ring
  have h2 : 2 * p.L ^ 2 * ‖x.ψ.deriv‖ ^ 2 ≤ (2 * p.L ^ 2 / p.b) * ‖x‖ ^ 2 := by
    calc 2 * p.L ^ 2 * ‖x.ψ.deriv‖ ^ 2 ≤ 2 * p.L ^ 2 * ((1 / p.b) * ‖x‖ ^ 2) := by gcongr
      _ = (2 * p.L ^ 2 / p.b) * ‖x‖ ^ 2 := by ring
  linarith

/-- Linear component norm bounds on `MemorylessPhaseSpace p`. -/
theorem norm_v_le (x : MemorylessPhaseSpace p) :
    ‖(x.v : L2Interval p.L)‖ ≤ (Real.sqrt p.ρ)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hρ (norm_v_sq_le x) (norm_nonneg _)

/-- Linear component norm bound for `u_x` on `MemorylessPhaseSpace p`. -/
theorem norm_u_deriv_le (x : MemorylessPhaseSpace p) :
    ‖x.u.deriv‖ ≤ (Real.sqrt p.α)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hα (norm_u_deriv_sq_le x) (norm_nonneg _)

/-- Linear component norm bound for `Φ` on `MemorylessPhaseSpace p`. -/
theorem norm_Φ_le (x : MemorylessPhaseSpace p) :
    ‖(x.Φ : L2Interval p.L)‖ ≤ (Real.sqrt p.ρ₁)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hρ₁ (norm_Φ_sq_le x) (norm_nonneg _)

/-- Linear component norm bound for `Ψ` on `MemorylessPhaseSpace p`. -/
theorem norm_Ψ_le (x : MemorylessPhaseSpace p) :
    ‖x.Ψ‖ ≤ (Real.sqrt p.ρ₂)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hρ₂ (norm_Ψ_sq_le x) (norm_nonneg _)

/-- Linear component norm bound for `ψ_x` on `MemorylessPhaseSpace p`. -/
theorem norm_ψ_deriv_le (x : MemorylessPhaseSpace p) :
    ‖x.ψ.deriv‖ ≤ (Real.sqrt p.b)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hb (norm_ψ_deriv_sq_le x) (norm_nonneg _)

/-- Linear component norm bound for `φ - u` on `MemorylessPhaseSpace p`. -/
theorem norm_φ_sub_u_le (x : MemorylessPhaseSpace p) :
    ‖x.φ.val - x.u.val‖ ≤ (Real.sqrt p.β)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hβ (norm_φ_sub_u_sq_le x) (norm_nonneg _)

/-- Linear component norm bound for `φ_x + ψ` on `MemorylessPhaseSpace p`. -/
theorem norm_φ_deriv_add_ψ_le (x : MemorylessPhaseSpace p) :
    ‖x.φ.deriv + x.ψ.val‖ ≤ (Real.sqrt p.κ)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hκ (norm_φ_deriv_add_ψ_sq_le x) (norm_nonneg _)

/-- Linear component norm bound for `θ` on `MemorylessPhaseSpace p`. -/
theorem norm_θ_le (x : MemorylessPhaseSpace p) :
    ‖x.θ‖ ≤ (Real.sqrt p.ρ₃)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hρ₃ (norm_θ_sq_le x) (norm_nonneg _)

/-- Linear component norm bound for `q` on `MemorylessPhaseSpace p`. -/
theorem norm_q_le (x : MemorylessPhaseSpace p) :
    ‖x.q‖ ≤ (Real.sqrt p.τ)⁻¹ * ‖x‖ :=
  norm_sq_le_sq_mul p.hτ (norm_q_sq_le x) (norm_nonneg _)

/-- Linear component norm bound for `φ_x` on `MemorylessPhaseSpace p`. -/
theorem norm_φ_deriv_le (x : MemorylessPhaseSpace p) :
    ‖x.φ.deriv‖ ≤ Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / p.b) * ‖x‖ := by
  have hC : 0 < 2 / p.κ + 2 * p.L ^ 2 / p.b := by positivity [p.hκ, p.hL, p.hb]
  have hsq : ‖x.φ.deriv‖ ^ 2 ≤ (Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / p.b) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC.le]
    exact norm_φ_deriv_sq_le x
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Linear component norm bound for `u.val` via Poincaré–Wirtinger. -/
theorem norm_u_val_le (x : MemorylessPhaseSpace p) :
    ‖x.u.val‖ ≤ p.L * (Real.sqrt p.α)⁻¹ * ‖x‖ := by
  have hLf : Fact (0 < p.L) := ⟨p.hL⟩
  calc ‖x.u.val‖ ≤ p.L * ‖x.u.deriv‖ := by
        simpa only [H1ZeroMeanGrad.norm_eq_norm_deriv] using H1ZeroMeanGrad.norm_val_le x.u
    _ ≤ p.L * ((Real.sqrt p.α)⁻¹ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_u_deriv_le x) p.hL.le
    _ = p.L * (Real.sqrt p.α)⁻¹ * ‖x‖ := by ring

/-- Linear component norm bound for `φ.val` via Poincaré–Wirtinger. -/
theorem norm_φ_val_le (x : MemorylessPhaseSpace p) :
    ‖x.φ.val‖ ≤ p.L * Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / p.b) * ‖x‖ := by
  have hLf : Fact (0 < p.L) := ⟨p.hL⟩
  calc ‖x.φ.val‖ ≤ p.L * ‖x.φ.deriv‖ := by
        simpa only [H1ZeroMeanGrad.norm_eq_norm_deriv] using H1ZeroMeanGrad.norm_val_le x.φ
    _ ≤ p.L * (Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / p.b) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_φ_deriv_le x) p.hL.le
    _ = p.L * Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / p.b) * ‖x‖ := by ring

/-- Linear component norm bound for `ψ.val` via Poincaré. -/
theorem norm_ψ_val_le (x : MemorylessPhaseSpace p) :
    ‖x.ψ.val‖ ≤ p.L * (Real.sqrt p.b)⁻¹ * ‖x‖ := by
  have hLf : Fact (0 < p.L) := ⟨p.hL⟩
  calc ‖x.ψ.val‖ ≤ p.L * ‖x.ψ.deriv‖ := by
        simpa only [H1ZeroGrad.norm_eq_norm_deriv] using H1ZeroGrad.norm_val_le x.ψ
    _ ≤ p.L * ((Real.sqrt p.b)⁻¹ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_ψ_deriv_le x) p.hL.le
    _ = p.L * (Real.sqrt p.b)⁻¹ * ‖x‖ := by ring

/-- Upper bound for `‖x‖ ^ 2` in terms of component `H^1`/`L^2` norms. -/
theorem norm_sq_le_components (x : MemorylessPhaseSpace p) :
    ‖x‖ ^ 2 ≤
      p.ρ * ‖(x.v : L2Interval p.L)‖ ^ 2 +
      (p.α + 2 * p.β * p.L ^ 2) * ‖x.u.deriv‖ ^ 2 +
      p.ρ₁ * ‖(x.Φ : L2Interval p.L)‖ ^ 2 +
      p.ρ₂ * ‖x.Ψ‖ ^ 2 +
      (p.b + 2 * p.κ * p.L ^ 2) * ‖x.ψ.deriv‖ ^ 2 +
      (2 * p.κ + 2 * p.β * p.L ^ 2) * ‖x.φ.deriv‖ ^ 2 +
      p.ρ₃ * ‖x.θ‖ ^ 2 +
      p.τ * ‖x.q‖ ^ 2 := by
  have hLf : Fact (0 < p.L) := ⟨p.hL⟩
  have hu : ‖x.u.val‖ ≤ p.L * ‖x.u.deriv‖ := by
    simpa only [H1ZeroMeanGrad.norm_eq_norm_deriv] using H1ZeroMeanGrad.norm_val_le x.u
  have hφ : ‖x.φ.val‖ ≤ p.L * ‖x.φ.deriv‖ := by
    simpa only [H1ZeroMeanGrad.norm_eq_norm_deriv] using H1ZeroMeanGrad.norm_val_le x.φ
  have hψ : ‖x.ψ.val‖ ≤ p.L * ‖x.ψ.deriv‖ := by
    simpa only [H1ZeroGrad.norm_eq_norm_deriv] using H1ZeroGrad.norm_val_le x.ψ
  have hdiff : ‖x.φ.val - x.u.val‖ ^ 2 ≤
      2 * p.L ^ 2 * ‖x.φ.deriv‖ ^ 2 + 2 * p.L ^ 2 * ‖x.u.deriv‖ ^ 2 := by
    have h1 : ‖x.φ.val - x.u.val‖ ^ 2 ≤ 2 * ‖x.φ.val‖ ^ 2 + 2 * ‖x.u.val‖ ^ 2 := by
      have ht := norm_sub_le x.φ.val x.u.val
      nlinarith [sq_nonneg (‖x.φ.val‖ - ‖x.u.val‖), norm_nonneg (x.φ.val - x.u.val)]
    have hφ2 : ‖x.φ.val‖ ^ 2 ≤ p.L ^ 2 * ‖x.φ.deriv‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hφ 2
    have hu2 : ‖x.u.val‖ ^ 2 ≤ p.L ^ 2 * ‖x.u.deriv‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hu 2
    nlinarith
  have hsum : ‖x.φ.deriv + x.ψ.val‖ ^ 2 ≤
      2 * ‖x.φ.deriv‖ ^ 2 + 2 * p.L ^ 2 * ‖x.ψ.deriv‖ ^ 2 := by
    have h1 : ‖x.φ.deriv + x.ψ.val‖ ^ 2 ≤ 2 * ‖x.φ.deriv‖ ^ 2 + 2 * ‖x.ψ.val‖ ^ 2 := by
      have ht := norm_add_le x.φ.deriv x.ψ.val
      nlinarith [sq_nonneg (‖x.φ.deriv‖ - ‖x.ψ.val‖), norm_nonneg (x.φ.deriv + x.ψ.val)]
    have hψ2 : ‖x.ψ.val‖ ^ 2 ≤ p.L ^ 2 * ‖x.ψ.deriv‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hψ 2
    nlinarith
  rw [norm_sq_eq]
  have hβ0 := p.hβ.le
  have hκ0 := p.hκ.le
  nlinarith [mul_le_mul_of_nonneg_left hdiff hβ0, mul_le_mul_of_nonneg_left hsum hκ0]

private lemma cauchySeq_of_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E →+ F) {C : ℝ} (hC : 0 < C) (hf : ∀ x, ‖f x‖ ≤ C * ‖x‖) {s : ℕ → E}
    (hs : CauchySeq s) : CauchySeq (fun n ↦ f (s n)) := by
  rw [Metric.cauchySeq_iff] at hs ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hs (ε / C) (div_pos hε hC)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  calc ‖f (s m - s n)‖ ≤ C * ‖s m - s n‖ := hf _
    _ = C * dist (s m) (s n) := by rw [dist_eq_norm]
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN m hm n hn) hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private theorem completeSpace_aux (p : BridgeParameters) :
    CompleteSpace (MemorylessPhaseSpace p) := by
  have hLf : Fact (0 < p.L) := ⟨p.hL⟩
  refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
  have hs_v : CauchySeq (fun n ↦ (s n).v) := cauchySeq_of_norm_le
    { toFun := MemorylessPhaseSpace.v, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (inv_pos.mpr (Real.sqrt_pos.mpr p.hρ)) norm_v_le hs
  have hs_u : CauchySeq (fun n ↦ (s n).u) := cauchySeq_of_norm_le
    { toFun := MemorylessPhaseSpace.u, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (inv_pos.mpr (Real.sqrt_pos.mpr p.hα))
    (fun x ↦ by rw [H1ZeroMeanGrad.norm_eq_norm_deriv]; exact norm_u_deriv_le x) hs
  have hs_Φ : CauchySeq (fun n ↦ (s n).Φ) := cauchySeq_of_norm_le
    { toFun := MemorylessPhaseSpace.Φ, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (inv_pos.mpr (Real.sqrt_pos.mpr p.hρ₁)) norm_Φ_le hs
  have hs_Ψ : CauchySeq (fun n ↦ (s n).Ψ) := cauchySeq_of_norm_le
    { toFun := MemorylessPhaseSpace.Ψ, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (inv_pos.mpr (Real.sqrt_pos.mpr p.hρ₂)) norm_Ψ_le hs
  have hs_ψ : CauchySeq (fun n ↦ (s n).ψ) := cauchySeq_of_norm_le
    { toFun := MemorylessPhaseSpace.ψ, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (inv_pos.mpr (Real.sqrt_pos.mpr p.hb))
    (fun x ↦ by rw [H1ZeroGrad.norm_eq_norm_deriv]; exact norm_ψ_deriv_le x) hs
  let Cφ : ℝ := 2 / p.κ + 2 * p.L ^ 2 / p.b
  have hCφ : 0 < Cφ := by positivity [p.hκ, p.hL, p.hb]
  have hs_φ : CauchySeq (fun n ↦ (s n).φ) := cauchySeq_of_norm_le
    { toFun := MemorylessPhaseSpace.φ, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (Real.sqrt_pos.mpr hCφ)
    (fun x ↦ by rw [H1ZeroMeanGrad.norm_eq_norm_deriv]; exact norm_φ_deriv_le x) hs
  have hs_θ : CauchySeq (fun n ↦ (s n).θ) := cauchySeq_of_norm_le
    { toFun := MemorylessPhaseSpace.θ, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (inv_pos.mpr (Real.sqrt_pos.mpr p.hρ₃)) norm_θ_le hs
  have hs_q : CauchySeq (fun n ↦ (s n).q) := cauchySeq_of_norm_le
    { toFun := MemorylessPhaseSpace.q, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (inv_pos.mpr (Real.sqrt_pos.mpr p.hτ)) norm_q_le hs
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hs_u
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hs_v
  obtain ⟨φ, hφ⟩ := cauchySeq_tendsto_of_complete hs_φ
  obtain ⟨Φ, hΦ⟩ := cauchySeq_tendsto_of_complete hs_Φ
  obtain ⟨ψ, hψ⟩ := cauchySeq_tendsto_of_complete hs_ψ
  obtain ⟨Ψ, hΨ⟩ := cauchySeq_tendsto_of_complete hs_Ψ
  obtain ⟨θ, hθ⟩ := cauchySeq_tendsto_of_complete hs_θ
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hs_q
  let lim : MemorylessPhaseSpace p := ⟨u, v, φ, Φ, ψ, Ψ, θ, q⟩
  refine ⟨lim, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu hv hφ hΦ hψ hΨ hθ hq
  have hsq_tend : Tendsto (fun n ↦ ‖s n - lim‖ ^ 2) atTop (𝓝 0) := by
    have hbound : Tendsto (fun n ↦
        p.ρ * ‖((s n).v - v : L2Interval p.L)‖ ^ 2 +
        (p.α + 2 * p.β * p.L ^ 2) * ‖(s n).u - u‖ ^ 2 +
        p.ρ₁ * ‖((s n).Φ - Φ : L2Interval p.L)‖ ^ 2 +
        p.ρ₂ * ‖(s n).Ψ - Ψ‖ ^ 2 +
        (p.b + 2 * p.κ * p.L ^ 2) * ‖(s n).ψ - ψ‖ ^ 2 +
        (2 * p.κ + 2 * p.β * p.L ^ 2) * ‖(s n).φ - φ‖ ^ 2 +
        p.ρ₃ * ‖(s n).θ - θ‖ ^ 2 +
        p.τ * ‖(s n).q - q‖ ^ 2) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) =
          p.ρ * 0 ^ 2 + (p.α + 2 * p.β * p.L ^ 2) * 0 ^ 2 + p.ρ₁ * 0 ^ 2 + p.ρ₂ * 0 ^ 2 +
          (p.b + 2 * p.κ * p.L ^ 2) * 0 ^ 2 + (2 * p.κ + 2 * p.β * p.L ^ 2) * 0 ^ 2 +
          p.ρ₃ * 0 ^ 2 + p.τ * 0 ^ 2 := by ring
      conv_rhs => rw [h0]
      exact (((((((((hv.pow 2).const_mul p.ρ).add
        ((hu.pow 2).const_mul _)).add
        ((hΦ.pow 2).const_mul p.ρ₁)).add
        ((hΨ.pow 2).const_mul p.ρ₂)).add
        ((hψ.pow 2).const_mul _)).add
        ((hφ.pow 2).const_mul _)).add
        ((hθ.pow 2).const_mul p.ρ₃)).add
        ((hq.pow 2).const_mul p.τ))
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hbound
    have hcomp := norm_sq_le_components (s n - lim)
    simp only [sub_v, sub_u, sub_Φ, sub_Ψ, sub_ψ, sub_φ, sub_θ, sub_q, Submodule.coe_sub,
      ← H1ZeroMeanGrad.norm_eq_norm_deriv, ← H1ZeroGrad.norm_eq_norm_deriv] at hcomp
    exact hcomp
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖s n - lim‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

end InnerProduct

end MemorylessPhaseSpace

scoped instance MemorylessPhaseSpace.instCompleteSpace (p : BridgeParameters) :
    CompleteSpace (MemorylessPhaseSpace p) :=
  MemorylessPhaseSpace.completeSpace_aux p

end PhaseSpace1

open scoped MemorylessPhaseSpace

/-! ### Non-Vacuity Witness on `(0, π)` -/

section NonVacuity

/-- Explicit nonzero vector in `MemorylessPhaseSpace BridgeParameters.unitEqualSpeeds` constructed
from the constant function `1` in the `q`-coordinate on `(0, π)`. -/
theorem nonempty_nontrivial_memorylessPhaseSpace :
    Nontrivial (MemorylessPhaseSpace BridgeParameters.unitEqualSpeeds) := by
  let q₁ : L2Interval BridgeParameters.unitEqualSpeeds.L :=
    Lp.const 2 (volume.restrict (Ioo 0 BridgeParameters.unitEqualSpeeds.L)) (1 : ℂ)
  let x₁ : MemorylessPhaseSpace BridgeParameters.unitEqualSpeeds := ⟨0, 0, 0, 0, 0, 0, 0, q₁⟩
  refine ⟨⟨x₁, 0, fun h ↦ ?_⟩⟩
  have hq : q₁ = 0 := congrArg MemorylessPhaseSpace.q h
  have hae : (q₁ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 BridgeParameters.unitEqualSpeeds.L)]
      fun _ ↦ 1 :=
    Lp.coeFn_const 2 (volume.restrict (Ioo 0 BridgeParameters.unitEqualSpeeds.L)) (1 : ℂ)
  have hae0 : (q₁ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 BridgeParameters.unitEqualSpeeds.L)] 0 :=
    hq ▸ Lp.coeFn_zero ℂ 2 _
  have h01 : (fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[volume.restrict (Ioo 0 BridgeParameters.unitEqualSpeeds.L)]
      0 :=
    hae.symm.trans hae0
  rw [Filter.EventuallyEq, ae_iff] at h01
  have hsub : {a : ℝ | ¬ (1 : ℂ) = (0 : ℝ → ℂ) a} = Set.univ := by ext; simp
  rw [hsub, Measure.restrict_apply_univ, Real.volume_Ioo] at h01
  have hpos : (0 : ENNReal) < ENNReal.ofReal (BridgeParameters.unitEqualSpeeds.L - 0) :=
    ENNReal.ofReal_pos.mpr (by simpa using BridgeParameters.unitEqualSpeeds.hL)
  rw [h01] at hpos
  exact lt_irrefl 0 hpos

end NonVacuity

end Papers.arxiv_2606_12786

end
