module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankur Singha, Jacob Finkenrath, Karl
   Jansen, Vipul Arora, Shinichi Nakajima, "Multilevel Plaquette-Space Sampling for Lattice
   Gauge Theories with Local Constraint Solves", arXiv:2609.35722 (v1),
   https://arxiv.org/abs/2609.35722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35722.Defs

/-!
# Lattice Bianchi Identities, Toroidal Surface Closure, and Compact $U(1)$ Defects

This module formalizes the local and global lattice Bianchi identities on periodic $d$-dimensional
hypercubic tori for non-abelian and abelian gauge groups, together with the compact $U(1)$ integer
closure relations, three-cube monopole currents, two-dimensional topological charge, and
principal-branch seam-crossing localization from `arXiv:2609.35722v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35722.bianchiCubeProduct`,
  `Papers.arxiv_2609_35722.bianchiCubeProduct_eq_one`: ordered six-face boundary product
  $\mathcal{B}_{\mu\nu\rho}(x)$ and non-abelian cube Bianchi identity
  $\mathcal{B}_{\mu\nu\rho}(x) = 1$.
- `Papers.arxiv_2609_35722.planeSurfaceProduct`,
  `Papers.arxiv_2609_35722.planeSurfaceProduct_eq_holonomy_commutator`: comb-transported surface
  product on a periodic $(\mu, \nu)$ two-torus slice and its holonomy-commutator identity
  $\Omega_\mu \Omega_\nu \Omega_\mu^{-1} \Omega_\nu^{-1}$.
- `Papers.arxiv_2609_35722.wrapField`, `Papers.arxiv_2609_35722.liftField`,
  `Papers.arxiv_2609_35722.monopoleCurrent`, `Papers.arxiv_2609_35722.topologicalCharge2D`:
  wrapped plaquette angles, integer lifts, monopole currents $m_c = -\mathrm{d}k$, topological
  charge $Q = -\sum_x k_{01}(x)$, and seam-crossing localization.

## Source correspondence

- `main/01b_background.tex` (`eq:bianchi_surface`, `eq:global_closure_2d`, `fig:gauge_bianchi`c)
- `appendix/02_gauge_transport_bianchi.tex` (`app:bianchi`, `eq:app_transported_plaq`,
  `eq:app_bianchi_identity`, `eq:bianchi_general`, `eq:u1_global_closure`, `eq:bianchi_u1`)
- `appendix/11_monopoles.tex` (`app:monopoles`, `eq:monopole`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35722

open BigOperators Complex

/-! ### Non-Abelian Elementary Three-Cube Bianchi Identity -/

/-- Far-face plaquette $P_{\nu\rho}(x + \hat\mu)$ parallel transported along link $\mu$ to `x`. -/
def transportedPlaquetteMu {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν ρ : Fin d) : G :=
  parallelTransport U x μ (plaquette U (shift x μ) ν ρ)

theorem transportedPlaquetteMu_def {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν ρ : Fin d) :
    transportedPlaquetteMu U x μ ν ρ =
      parallelTransport U x μ (plaquette U (shift x μ) ν ρ) := by rfl

/-- Far-face plaquette $P_{\mu\rho}(x + \hat\nu)$ parallel transported along link $\nu$ to `x`. -/
def transportedPlaquetteNu {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν ρ : Fin d) : G :=
  parallelTransport U x ν (plaquette U (shift x ν) μ ρ)

theorem transportedPlaquetteNu_def {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν ρ : Fin d) :
    transportedPlaquetteNu U x μ ν ρ =
      parallelTransport U x ν (plaquette U (shift x ν) μ ρ) := by rfl

/-- Far-face plaquette $P_{\mu\nu}(x + \hat\rho)$ parallel transported along link $\rho$ to `x`. -/
def transportedPlaquetteRho {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν ρ : Fin d) : G :=
  parallelTransport U x ρ (plaquette U (shift x ρ) μ ν)

theorem transportedPlaquetteRho_def {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν ρ : Fin d) :
    transportedPlaquetteRho U x μ ν ρ =
      parallelTransport U x ρ (plaquette U (shift x ρ) μ ν) := by rfl

@[simp, grind =] theorem transportedPlaquetteMu_gaugeTransform {d : ℕ} {L : Fin d → ℕ}
    {G : Type*} [Group G] (g : TorusSite d L → G) (U : LinkField d L G) (x : TorusSite d L)
    (μ ν ρ : Fin d) :
    transportedPlaquetteMu (gaugeTransform g U) x μ ν ρ =
      g x * transportedPlaquetteMu U x μ ν ρ * (g x)⁻¹ := by
  rw [transportedPlaquetteMu_def, plaquette_gaugeTransform, parallelTransport_gaugeTransform,
    ← transportedPlaquetteMu_def]

@[simp, grind =] theorem transportedPlaquetteNu_gaugeTransform {d : ℕ} {L : Fin d → ℕ}
    {G : Type*} [Group G] (g : TorusSite d L → G) (U : LinkField d L G) (x : TorusSite d L)
    (μ ν ρ : Fin d) :
    transportedPlaquetteNu (gaugeTransform g U) x μ ν ρ =
      g x * transportedPlaquetteNu U x μ ν ρ * (g x)⁻¹ := by
  rw [transportedPlaquetteNu_def, plaquette_gaugeTransform, parallelTransport_gaugeTransform,
    ← transportedPlaquetteNu_def]

@[simp, grind =] theorem transportedPlaquetteRho_gaugeTransform {d : ℕ} {L : Fin d → ℕ}
    {G : Type*} [Group G] (g : TorusSite d L → G) (U : LinkField d L G) (x : TorusSite d L)
    (μ ν ρ : Fin d) :
    transportedPlaquetteRho (gaugeTransform g U) x μ ν ρ =
      g x * transportedPlaquetteRho U x μ ν ρ * (g x)⁻¹ := by
  rw [transportedPlaquetteRho_def, plaquette_gaugeTransform, parallelTransport_gaugeTransform,
    ← transportedPlaquetteRho_def]

/-- Ordered six-face boundary product $\mathcal{B}_{\mu\nu\rho}(x)$ around the elementary
three-cube at `x` spanned by directions `μ`, `ν`, and `ρ`. -/
def bianchiCubeProduct {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν ρ : Fin d) : G :=
  plaquette U x μ ρ * transportedPlaquetteRho U x μ ν ρ * (plaquette U x ν ρ)⁻¹ *
    (transportedPlaquetteNu U x μ ν ρ)⁻¹ * (plaquette U x μ ν)⁻¹ *
    transportedPlaquetteMu U x μ ν ρ

theorem bianchiCubeProduct_def {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν ρ : Fin d) :
    bianchiCubeProduct U x μ ν ρ =
      plaquette U x μ ρ * transportedPlaquetteRho U x μ ν ρ * (plaquette U x ν ρ)⁻¹ *
        (transportedPlaquetteNu U x μ ν ρ)⁻¹ * (plaquette U x μ ν)⁻¹ *
        transportedPlaquetteMu U x μ ν ρ := by rfl

/-- Gauge covariance of the six-face Bianchi boundary product in the common frame at `x`. -/
theorem bianchiCubeProduct_gaugeTransform {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (g : TorusSite d L → G) (U : LinkField d L G) (x : TorusSite d L) (μ ν ρ : Fin d) :
    bianchiCubeProduct (gaugeTransform g U) x μ ν ρ =
      g x * bianchiCubeProduct U x μ ν ρ * (g x)⁻¹ := by
  rw [bianchiCubeProduct_def, plaquette_gaugeTransform, transportedPlaquetteRho_gaugeTransform,
    plaquette_gaugeTransform, transportedPlaquetteNu_gaugeTransform, plaquette_gaugeTransform,
    transportedPlaquetteMu_gaugeTransform, bianchiCubeProduct_def]
  group

/-- Adjacent link cancellation in the first two faces $P_{\mu\rho}(x)
\widetilde{P}_{\mu\nu}^{(\rho)}(x)$, cancelling $U_\rho(x)^{-1} U_\rho(x)$ and
$U_\mu(x+\hat\rho)^{-1} U_\mu(x+\hat\rho)$. -/
theorem plaquette_mul_transportedPlaquetteRho {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν ρ : Fin d) :
    plaquette U x μ ρ * transportedPlaquetteRho U x μ ν ρ =
      U x μ * U (shift x μ) ρ * U (shift (shift x μ) ρ) ν *
        (U (shift (shift x ν) ρ) μ)⁻¹ * (U (shift x ρ) ν)⁻¹ * (U x ρ)⁻¹ := by
  rw [transportedPlaquetteRho_def, parallelTransport_def, plaquette_def, plaquette_def,
    shift_comm x ρ μ, shift_comm x ρ ν]
  group

/-- Non-abelian elementary three-cube Bianchi identity: for any group `G` (without commutativity),
every link on the boundary of the cube occurs once with each orientation in surface order and
cancels to the identity $\mathcal{B}_{\mu\nu\rho}(x) = 1$. -/
@[simp, grind =]
theorem bianchiCubeProduct_eq_one {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν ρ : Fin d) :
    bianchiCubeProduct U x μ ν ρ = 1 := by
  rw [bianchiCubeProduct_def, plaquette_mul_transportedPlaquetteRho,
    transportedPlaquetteNu_def, transportedPlaquetteMu_def, parallelTransport_def,
    parallelTransport_def]
  simp only [plaquette_def, shift_comm x ν μ]
  group

/-- Non-abelian three-cube Bianchi identity indexed by strictly ordered cube triples
`c : CubeIdx d`. -/
theorem bianchiCubeProduct_cubeIdx_eq_one {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (c : CubeIdx d) :
    bianchiCubeProduct U x c.1.1 c.1.2.1 c.1.2.2 = 1 :=
  bianchiCubeProduct_eq_one U x c.1.1 c.1.2.1 c.1.2.2

/-- Abelian specialization of the elementary three-cube Bianchi identity, where parallel transports
drop out and the six untransported plaquettes cancel directly. -/
theorem plaquette_cube_mul_eq_one_of_comm {d : ℕ} {L : Fin d → ℕ} {G : Type*} [CommGroup G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν ρ : Fin d) :
    plaquette U x μ ρ * plaquette U (shift x ρ) μ ν * (plaquette U x ν ρ)⁻¹ *
      (plaquette U (shift x ν) μ ρ)⁻¹ * (plaquette U x μ ν)⁻¹ *
      plaquette U (shift x μ) ν ρ = 1 := by
  have h := bianchiCubeProduct_eq_one U x μ ν ρ
  rwa [bianchiCubeProduct_def, transportedPlaquetteRho_def, transportedPlaquetteNu_def,
    transportedPlaquetteMu_def, parallelTransport_of_comm, parallelTransport_of_comm,
    parallelTransport_of_comm] at h

/-! ### Non-Abelian Global Two-Torus Surface Closure -/

private lemma shift_shiftNat_comm {d : ℕ} {L : Fin d → ℕ}
    (x : TorusSite d L) (μ ν : Fin d) :
    ∀ k : ℕ, shiftNat (shift x μ) ν k = shift (shiftNat x ν k) μ
  | 0 => by simp
  | k + 1 => by rw [shiftNat_succ, shift_shiftNat_comm x μ ν k, shift_comm, ← shiftNat_succ]

/-- Lattice site $x_0 + i\hat\mu + j\hat\nu$ in the $(\mu, \nu)$ coordinate plane passing through
base point `x₀`. -/
def planeSite {d : ℕ} {L : Fin d → ℕ} (x₀ : TorusSite d L) (μ ν : Fin d) (i j : ℕ) :
    TorusSite d L :=
  shiftNat (shiftNat x₀ μ i) ν j

theorem planeSite_def {d : ℕ} {L : Fin d → ℕ} (x₀ : TorusSite d L) (μ ν : Fin d) (i j : ℕ) :
    planeSite x₀ μ ν i j = shiftNat (shiftNat x₀ μ i) ν j := by rfl

@[simp, grind =] theorem planeSite_zero_right {d : ℕ} {L : Fin d → ℕ}
    (x₀ : TorusSite d L) (μ ν : Fin d) (i : ℕ) :
    planeSite x₀ μ ν i 0 = shiftNat x₀ μ i := by simp [planeSite]

@[simp, grind =] theorem planeSite_zero_left {d : ℕ} {L : Fin d → ℕ}
    (x₀ : TorusSite d L) (μ ν : Fin d) (j : ℕ) :
    planeSite x₀ μ ν 0 j = shiftNat x₀ ν j := by simp [planeSite]

@[simp, grind =] theorem planeSite_succ_right {d : ℕ} {L : Fin d → ℕ}
    (x₀ : TorusSite d L) (μ ν : Fin d) (i j : ℕ) :
    planeSite x₀ μ ν i (j + 1) = shift (planeSite x₀ μ ν i j) ν := by simp [planeSite]

@[simp, grind =] theorem planeSite_succ_left {d : ℕ} {L : Fin d → ℕ}
    (x₀ : TorusSite d L) (μ ν : Fin d) (i j : ℕ) :
    planeSite x₀ μ ν (i + 1) j = shift (planeSite x₀ μ ν i j) μ := by
  simp [planeSite, shift_shiftNat_comm]

@[simp, grind =] theorem planeSite_period_right {d : ℕ} {L : Fin d → ℕ}
    (x₀ : TorusSite d L) (μ ν : Fin d) (i : ℕ) :
    planeSite x₀ μ ν i (L ν) = shiftNat x₀ μ i := by simp [planeSite]

@[simp, grind =] theorem planeSite_period_left {d : ℕ} {L : Fin d → ℕ}
    (x₀ : TorusSite d L) (μ ν : Fin d) (j : ℕ) :
    planeSite x₀ μ ν (L μ) j = shiftNat x₀ ν j := by simp [planeSite]

/-- Ordered comb-path link product from `x₀` to `planeSite x₀ μ ν i j`, walking `i` steps along
`μ` to `shiftNat x₀ μ i` followed by `j` steps along `ν`. -/
def combPathProduct {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Monoid G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i j : ℕ) : G :=
  lineProduct U x₀ μ i * lineProduct U (shiftNat x₀ μ i) ν j

theorem combPathProduct_def {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Monoid G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i j : ℕ) :
    combPathProduct U x₀ μ ν i j =
      lineProduct U x₀ μ i * lineProduct U (shiftNat x₀ μ i) ν j := by rfl

theorem combPathProduct_gaugeTransform {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (g : TorusSite d L → G) (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i j : ℕ) :
    combPathProduct (gaugeTransform g U) x₀ μ ν i j =
      g x₀ * combPathProduct U x₀ μ ν i j * (g (planeSite x₀ μ ν i j))⁻¹ := by
  rw [combPathProduct_def, lineProduct_gaugeTransform, lineProduct_gaugeTransform, ← planeSite_def,
    combPathProduct_def]
  group

/-- Plaquette at `planeSite x₀ μ ν i j` parallel transported to the common base point `x₀` along
the comb path (first down column `i` along `ν`, then left along `μ`). -/
def combTransportedPlaquette {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i j : ℕ) : G :=
  combPathProduct U x₀ μ ν i j * plaquette U (planeSite x₀ μ ν i j) μ ν *
    (combPathProduct U x₀ μ ν i j)⁻¹

theorem combTransportedPlaquette_def {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i j : ℕ) :
    combTransportedPlaquette U x₀ μ ν i j =
      combPathProduct U x₀ μ ν i j * plaquette U (planeSite x₀ μ ν i j) μ ν *
        (combPathProduct U x₀ μ ν i j)⁻¹ := by rfl

@[simp, grind =] theorem combTransportedPlaquette_gaugeTransform {d : ℕ} {L : Fin d → ℕ}
    {G : Type*} [Group G] (g : TorusSite d L → G) (U : LinkField d L G) (x₀ : TorusSite d L)
    (μ ν : Fin d) (i j : ℕ) :
    combTransportedPlaquette (gaugeTransform g U) x₀ μ ν i j =
      g x₀ * combTransportedPlaquette U x₀ μ ν i j * (g x₀)⁻¹ := by
  rw [combTransportedPlaquette_def, combPathProduct_gaugeTransform, plaquette_gaugeTransform,
    combTransportedPlaquette_def]
  group

theorem combTransportedPlaquette_of_comm {d : ℕ} {L : Fin d → ℕ} {G : Type*} [CommGroup G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i j : ℕ) :
    combTransportedPlaquette U x₀ μ ν i j = plaquette U (planeSite x₀ μ ν i j) μ ν := by
  rw [combTransportedPlaquette_def, mul_right_comm, mul_inv_cancel, one_mul]

/-- Ordered left-to-right product of the first `k` comb-transported plaquettes in column `i`. -/
def columnStripProduct {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i : ℕ) : ℕ → G
  | 0 => 1
  | j + 1 => columnStripProduct U x₀ μ ν i j * combTransportedPlaquette U x₀ μ ν i j

@[simp, grind =] theorem columnStripProduct_zero {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i : ℕ) :
    columnStripProduct U x₀ μ ν i 0 = 1 := by rfl

@[simp, grind =] theorem columnStripProduct_succ {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i j : ℕ) :
    columnStripProduct U x₀ μ ν i (j + 1) =
      columnStripProduct U x₀ μ ν i j * combTransportedPlaquette U x₀ μ ν i j := by rfl

/-- Ordered reverse-column product over columns $i = m - 1, \dots, 0$ of full vertical strips of
height `L ν`. -/
def planeSurfaceAux {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) : ℕ → G
  | 0 => 1
  | i + 1 => columnStripProduct U x₀ μ ν i (L ν) * planeSurfaceAux U x₀ μ ν i

/-- Ordered surface product $\overrightarrow{\prod}_{p \in \Lambda} T_{p \to x_0}[P_p]$ over the
periodic $(\mu, \nu)$ two-torus slice through `x₀`, multiplying vertical strips $j = 0, \dots,
L_\nu - 1$ from left to right and columns $i = L_\mu - 1, \dots, 0$ in reverse order. -/
def planeSurfaceProduct {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) : G :=
  planeSurfaceAux U x₀ μ ν (L μ)

theorem planeSurfaceProduct_def {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) :
    planeSurfaceProduct U x₀ μ ν = planeSurfaceAux U x₀ μ ν (L μ) := by rfl

private lemma columnStripProduct_gaugeTransform {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (g : TorusSite d L → G) (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i : ℕ) :
    ∀ k : ℕ, columnStripProduct (gaugeTransform g U) x₀ μ ν i k =
      g x₀ * columnStripProduct U x₀ μ ν i k * (g x₀)⁻¹
  | 0 => by simp
  | k + 1 => by
    rw [columnStripProduct_succ, columnStripProduct_gaugeTransform g U x₀ μ ν i k,
      combTransportedPlaquette_gaugeTransform, columnStripProduct_succ]
    group

private lemma planeSurfaceAux_gaugeTransform {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (g : TorusSite d L → G) (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) :
    ∀ m : ℕ, planeSurfaceAux (gaugeTransform g U) x₀ μ ν m =
      g x₀ * planeSurfaceAux U x₀ μ ν m * (g x₀)⁻¹
  | 0 => by simp [planeSurfaceAux]
  | m + 1 => by
    simp only [planeSurfaceAux, columnStripProduct_gaugeTransform,
      planeSurfaceAux_gaugeTransform g U x₀ μ ν m]
    group

@[simp, grind =]
theorem planeSurfaceProduct_gaugeTransform {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (g : TorusSite d L → G) (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) :
    planeSurfaceProduct (gaugeTransform g U) x₀ μ ν =
      g x₀ * planeSurfaceProduct U x₀ μ ν * (g x₀)⁻¹ :=
  planeSurfaceAux_gaugeTransform g U x₀ μ ν (L μ)

private def verticalRung {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i j : ℕ) : G :=
  lineProduct U (shiftNat x₀ μ i) ν j * U (planeSite x₀ μ ν i j) μ *
    (lineProduct U (shiftNat x₀ μ (i + 1)) ν j)⁻¹

private lemma combTransportedPlaquette_eq_conj_rung {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i j : ℕ) :
    combTransportedPlaquette U x₀ μ ν i j =
      lineProduct U x₀ μ i *
        (verticalRung U x₀ μ ν i j * (verticalRung U x₀ μ ν i (j + 1))⁻¹) *
        (lineProduct U x₀ μ i)⁻¹ := by
  have h1 : lineProduct U (shiftNat x₀ μ i) ν (j + 1) =
      lineProduct U (shiftNat x₀ μ i) ν j * U (planeSite x₀ μ ν i j) ν := by
    rw [lineProduct_succ, ← planeSite_def]
  have h2 : lineProduct U (shiftNat x₀ μ (i + 1)) ν (j + 1) =
      lineProduct U (shiftNat x₀ μ (i + 1)) ν j * U (shift (planeSite x₀ μ ν i j) μ) ν := by
    rw [lineProduct_succ, ← planeSite_def, planeSite_succ_left]
  rw [combTransportedPlaquette_def, combPathProduct_def, plaquette_def, verticalRung,
    verticalRung, h1, h2, planeSite_succ_right]; group

private lemma columnStripProduct_eq_conj_rung {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i : ℕ) :
    ∀ k : ℕ, columnStripProduct U x₀ μ ν i k = lineProduct U x₀ μ i *
      (verticalRung U x₀ μ ν i 0 * (verticalRung U x₀ μ ν i k)⁻¹) * (lineProduct U x₀ μ i)⁻¹
  | 0 => by simp
  | k + 1 => by
    rw [columnStripProduct_succ, columnStripProduct_eq_conj_rung U x₀ μ ν i k,
      combTransportedPlaquette_eq_conj_rung]; group

private def transportedHolonomyNu {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i : ℕ) : G :=
  lineProduct U x₀ μ i * holonomy U (shiftNat x₀ μ i) ν * (lineProduct U x₀ μ i)⁻¹

private lemma columnStripProduct_period {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i : ℕ) :
    columnStripProduct U x₀ μ ν i (L ν) =
      transportedHolonomyNu U x₀ μ ν (i + 1) * (transportedHolonomyNu U x₀ μ ν i)⁻¹ := by
  rw [columnStripProduct_eq_conj_rung, verticalRung, verticalRung, lineProduct_zero,
    lineProduct_zero, planeSite_zero_right, planeSite_period_right, ← holonomy_def, ← holonomy_def,
    transportedHolonomyNu, transportedHolonomyNu, lineProduct_succ]; group

private lemma planeSurfaceAux_eq {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) :
    ∀ m : ℕ, planeSurfaceAux U x₀ μ ν m =
      transportedHolonomyNu U x₀ μ ν m * (transportedHolonomyNu U x₀ μ ν 0)⁻¹
  | 0 => by simp [planeSurfaceAux]
  | m + 1 => by
    rw [planeSurfaceAux, columnStripProduct_period, planeSurfaceAux_eq U x₀ μ ν m]; group

/-- Non-abelian global two-torus closure: for any group `G`, the comb-transported surface product
over the periodic $(\mu, \nu)$ two-torus slice equals the commutator of the wrapping holonomies
$\Omega_\mu(x_0) \Omega_\nu(x_0) \Omega_\mu(x_0)^{-1} \Omega_\nu(x_0)^{-1}$. -/
theorem planeSurfaceProduct_eq_holonomy_commutator {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) :
    planeSurfaceProduct U x₀ μ ν =
      holonomy U x₀ μ * holonomy U x₀ ν * (holonomy U x₀ μ)⁻¹ * (holonomy U x₀ ν)⁻¹ := by
  rw [planeSurfaceProduct_def, planeSurfaceAux_eq, transportedHolonomyNu, transportedHolonomyNu,
    ← holonomy_def, shiftNat_period, lineProduct_zero, shiftNat_zero]; group

private lemma columnStripProduct_of_comm {d : ℕ} {L : Fin d → ℕ} {G : Type*} [CommGroup G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) (i : ℕ) :
    ∀ k : ℕ, columnStripProduct U x₀ μ ν i k =
      ∏ j ∈ Finset.range k, plaquette U (planeSite x₀ μ ν i j) μ ν
  | 0 => by rw [columnStripProduct_zero, Finset.prod_range_zero]
  | k + 1 => by rw [columnStripProduct_succ, columnStripProduct_of_comm U x₀ μ ν i k,
      combTransportedPlaquette_of_comm, Finset.prod_range_succ]

private lemma planeSurfaceAux_of_comm {d : ℕ} {L : Fin d → ℕ} {G : Type*} [CommGroup G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) :
    ∀ m : ℕ, planeSurfaceAux U x₀ μ ν m =
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range (L ν), plaquette U (planeSite x₀ μ ν i j) μ ν
  | 0 => by rw [planeSurfaceAux, Finset.prod_range_zero]
  | m + 1 => by rw [planeSurfaceAux, columnStripProduct_of_comm, planeSurfaceAux_of_comm U x₀ μ ν m,
      Finset.prod_range_succ, mul_comm]

/-- Abelian global two-torus closure over `Finset.range`: for any commutative group `G`, the
product of all plaquettes across a periodic $(\mu, \nu)$ grid equals `1`. -/
theorem prod_range_plaquette_planeSite_eq_one {d : ℕ} {L : Fin d → ℕ} {G : Type*} [CommGroup G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ ν : Fin d) :
    (∏ i ∈ Finset.range (L μ), ∏ j ∈ Finset.range (L ν),
      plaquette U (planeSite x₀ μ ν i j) μ ν) = 1 := by
  rw [← planeSurfaceAux_of_comm, ← planeSurfaceProduct_def,
    planeSurfaceProduct_eq_holonomy_commutator, mul_right_comm (holonomy U x₀ μ), mul_inv_cancel,
    one_mul, mul_inv_cancel]

private def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun a := ⟨ZMod.val a, ZMod.val_lt a⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv a := ZMod.natCast_zmod_val a

private lemma prod_range_add_natCast_eq_prod_zmod {M : Type*} [CommMonoid M]
    (n : ℕ) [NeZero n] (c : ZMod n) (g : ZMod n → M) :
    (∏ i ∈ Finset.range n, g (c + (i : ZMod n))) = ∏ a : ZMod n, g a := by
  rw [← Fin.prod_univ_eq_prod_range]
  exact (Equiv.prod_comp (finEquivZMod n) fun a ↦ g (c + a)).trans
    (Equiv.prod_comp (Equiv.addLeft c) g)

/-- Abelian global two-torus closure indexed over `ZMod (L μ) × ZMod (L ν)` for distinct coordinate
directions `μ ≠ ν`. -/
theorem prod_zmod_plaquette_plane_eq_one {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [CommGroup G] (U : LinkField d L G) (x₀ : TorusSite d L) {μ ν : Fin d}
    (hμν : μ ≠ ν) :
    (∏ a : ZMod (L μ), ∏ b : ZMod (L ν),
      plaquette U (Function.update (Function.update x₀ μ a) ν b) μ ν) = 1 := by
  have hsite : ∀ i j : ℕ, planeSite x₀ μ ν i j =
      Function.update (Function.update x₀ μ (x₀ μ + (i : ZMod (L μ)))) ν
        (x₀ ν + (j : ZMod (L ν))) := fun i j ↦ by
    rw [planeSite_def, shiftNat_def, shiftNat_def, Function.update_of_ne hμν.symm]
  have hprod := prod_range_plaquette_planeSite_eq_one U x₀ μ ν
  simp only [hsite] at hprod
  have hinner : ∀ i : ℕ,
      (∏ j ∈ Finset.range (L ν),
        plaquette U (Function.update (Function.update x₀ μ (x₀ μ + (i : ZMod (L μ)))) ν
          (x₀ ν + (j : ZMod (L ν)))) μ ν) =
      ∏ b : ZMod (L ν),
        plaquette U (Function.update (Function.update x₀ μ (x₀ μ + (i : ZMod (L μ)))) ν b) μ ν :=
    fun i ↦ prod_range_add_natCast_eq_prod_zmod (L ν) (x₀ ν) fun b ↦
      plaquette U (Function.update (Function.update x₀ μ (x₀ μ + (i : ZMod (L μ)))) ν b) μ ν
  simp only [hinner] at hprod
  rwa [prod_range_add_natCast_eq_prod_zmod (L μ) (x₀ μ) fun a ↦
    ∏ b : ZMod (L ν), plaquette U (Function.update (Function.update x₀ μ a) ν b) μ ν] at hprod

private lemma lineProduct_single_slice {d : ℕ} {L : Fin d → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G] (U : LinkField d L G) (μ : Fin d) (g : G)
    (h0 : U 0 μ = g) (hne : ∀ x : TorusSite d L, x μ ≠ 0 → U x μ = 1) :
    ∀ {k : ℕ}, 0 < k → k ≤ L μ → lineProduct U 0 μ k = g
  | 0, hk0, _ => absurd hk0 (lt_irrefl 0)
  | 1, _, _ => by simp [h0]
  | k + 2, _, hkL => by
    have hk_lt : k + 1 < L μ := Nat.lt_of_succ_le hkL
    rw [lineProduct_succ, lineProduct_single_slice U μ g h0 hne (Nat.succ_pos k) (le_of_lt hk_lt)]
    have hval : ((shiftNat (0 : TorusSite d L) μ (k + 1)) μ).val = k + 1 := by
      rw [shiftNat_def, Function.update_self, Pi.zero_apply, zero_add]
      exact ZMod.val_natCast_of_lt hk_lt
    have hnz : (shiftNat (0 : TorusSite d L) μ (k + 1)) μ ≠ 0 := fun hz ↦ by
      rw [hz, ZMod.val_zero] at hval; omega
    rw [hne _ hnz, mul_one]

/-- Non-triviality of the global two-torus closure in $SU(2)$: on every two-dimensional periodic
lattice `L : Fin 2 → ℕ`, there exists an $SU(2)$ link field whose ordered surface product equals
$-I_2 \neq 1$, realized as the commutator of non-commuting Pauli holonomies. -/
theorem exists_su2_planeSurfaceProduct_eq_neg_one (L : Fin 2 → ℕ) [∀ α, NeZero (L α)] :
    ∃ U : LinkField 2 L TauCeti.SU2,
      ((planeSurfaceProduct U 0 0 1 : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 ∧
        planeSurfaceProduct U 0 0 1 ≠ 1 := by
  let σ1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else I
  let σ3 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then I else -I) else 0
  have hσ1 : σ1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by simp [σ1, Matrix.det_fin_two]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ1, Matrix.mul_apply, Fin.sum_univ_two]
  have hσ3 : σ3 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by simp [σ3, Matrix.det_fin_two]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ3, Matrix.mul_apply]
  let g₁ : TauCeti.SU2 := ⟨σ1, hσ1⟩; let g₃ : TauCeti.SU2 := ⟨σ3, hσ3⟩
  let U : LinkField 2 L TauCeti.SU2 := fun x μ ↦
    if μ = 0 then (if x 0 = 0 then g₁ else 1) else (if x 1 = 0 then g₃ else 1)
  have hΩ0 : holonomy U 0 0 = g₁ := holonomy_def U 0 0 ▸
    lineProduct_single_slice U 0 g₁ (by simp [U]) (fun x hx ↦ by simp [U, hx]) (NeZero.pos _) le_rfl
  have hΩ1 : holonomy U 0 1 = g₃ := holonomy_def U 0 1 ▸
    lineProduct_single_slice U 1 g₃ (by simp [U]) (fun x hx ↦ by simp [U, hx]) (NeZero.pos _) le_rfl
  have hmat_eq : ((planeSurfaceProduct U 0 0 1 : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    rw [planeSurfaceProduct_eq_holonomy_commutator, hΩ0, hΩ1]
    have hinv1 : (g₁⁻¹ : TauCeti.SU2).1 = star σ1 := rfl
    have hinv3 : (g₃⁻¹ : TauCeti.SU2).1 = star σ3 := rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g₁, g₃, σ1, σ3, hinv1, hinv3, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨U, hmat_eq, fun h1 ↦ ?_⟩
  have hentry := congrFun (congrFun hmat_eq 0) 0; rw [h1] at hentry
  have hre := congrArg Complex.re hentry; norm_num at hre

/-! ### Compact $U(1)$ Integer Closure, Cube Monopole Currents, and Lift Coboundaries -/

/-- Unwrapped plaquette angle 2-cochain $\varphi_{\mu\nu}(x)$ induced by link angles `θ`. -/
def plaquetteAngleField {d : ℕ} {L : Fin d → ℕ}
    (θ : TorusSite d L → Fin d → ℝ) : TorusSite d L → FaceIdx d → ℝ :=
  fun x f ↦ plaquetteAngle θ x f.1.1 f.1.2

theorem plaquetteAngleField_def {d : ℕ} {L : Fin d → ℕ}
    (θ : TorusSite d L → Fin d → ℝ) :
    plaquetteAngleField θ = fun x f ↦ plaquetteAngle θ x f.1.1 f.1.2 := by rfl

@[simp, grind =]
theorem plaquetteAngleField_apply {d : ℕ} {L : Fin d → ℕ}
    (θ : TorusSite d L → Fin d → ℝ) (x : TorusSite d L) (f : FaceIdx d) :
    plaquetteAngleField θ x f = plaquetteAngle θ x f.1.1 f.1.2 := by rfl

/-- Exact unwrapped three-cube Bianchi identity $(\mathrm{d}\varphi)_c(x) = 0$ for the plaquette
angles induced by any real link-angle field `θ`. -/
@[simp, grind =]
theorem cubeCoboundary_plaquetteAngleField {d : ℕ} {L : Fin d → ℕ}
    (θ : TorusSite d L → Fin d → ℝ) (x : TorusSite d L) (c : CubeIdx d) :
    cubeCoboundary (plaquetteAngleField θ) x c = 0 := by
  rw [cubeCoboundary_def]
  simp only [plaquetteAngleField_apply, plaquetteAngle_def,
    shift_comm x c.1.2.1 c.1.1, shift_comm x c.1.2.2 c.1.1, shift_comm x c.1.2.2 c.1.2.1]
  ring

/-- Exact unwrapped global two-torus closure $\sum_{p \in \Lambda} \varphi_p = 0$ on every
coordinate plane `f : FaceIdx d` for the plaquette angles induced by any link-angle field `θ`. -/
@[simp, grind =]
theorem planeFluxSum_plaquetteAngleField {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    (θ : TorusSite d L → Fin d → ℝ) (x₀ : TorusSite d L) (f : FaceIdx d) :
    planeFluxSum (plaquetteAngleField θ) x₀ f = 0 := by
  have hμν : f.1.1 ≠ f.1.2 := ne_of_lt f.2
  let y : ZMod (L f.1.1) → ZMod (L f.1.2) → TorusSite d L :=
    fun a b ↦ Function.update (Function.update x₀ f.1.1 a) f.1.2 b
  have hshift1 : ∀ a b, shift (y a b) f.1.1 = y (a + 1) b := fun a b ↦ by
    simp [y, shift_def, Function.update_of_ne hμν, Function.update_comm hμν.symm]
  have hshift2 : ∀ a b, shift (y a b) f.1.2 = y a (b + 1) := fun a b ↦ by simp [y, shift_def]
  have hterm : ∀ a b, plaquetteAngleField θ (y a b) f =
      (θ (y a b) f.1.1 - θ (y a (b + 1)) f.1.1) +
        (θ (y (a + 1) b) f.1.2 - θ (y a b) f.1.2) := fun a b ↦ by
    rw [plaquetteAngleField_apply, plaquetteAngle_def, hshift1, hshift2]
    ring
  rw [planeFluxSum_def]
  change (∑ a : ZMod (L f.1.1), ∑ b : ZMod (L f.1.2), plaquetteAngleField θ (y a b) f) = 0
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hb : ∀ a, (∑ b : ZMod (L f.1.2), θ (y a (b + 1)) f.1.1) =
      ∑ b : ZMod (L f.1.2), θ (y a b) f.1.1 := fun a ↦
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (L f.1.2))) (fun b ↦ θ (y a b) f.1.1)
  have ha : ∀ b, (∑ a : ZMod (L f.1.1), θ (y (a + 1) b) f.1.2) =
      ∑ a : ZMod (L f.1.1), θ (y a b) f.1.2 := fun b ↦
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (L f.1.1))) (fun a ↦ θ (y a b) f.1.2)
  rw [Finset.sum_comm (f := fun a b ↦ θ (y (a + 1) b) f.1.2),
    Finset.sum_comm (f := fun a b ↦ θ (y a b) f.1.2)]
  simp [hb, ha]

/-- Explicit coordinate-sum form of the unwrapped two-torus closure for `plaquetteAngle`. -/
theorem sum_zmod_plaquetteAngle_eq_zero {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    (θ : TorusSite d L → Fin d → ℝ) (x₀ : TorusSite d L) (f : FaceIdx d) :
    (∑ a : ZMod (L f.1.1), ∑ b : ZMod (L f.1.2),
      plaquetteAngle θ (Function.update (Function.update x₀ f.1.1 a) f.1.2 b) f.1.1 f.1.2) = 0 := by
  simpa [planeFluxSum_def] using planeFluxSum_plaquetteAngleField θ x₀ f

/-- Pointwise principal-branch wrapping $\mathrm{wrap}(\varphi) \in (-\pi, \pi]$ of a real
plaquette angle field `φ`. -/
noncomputable def wrapField {d : ℕ} {L : Fin d → ℕ}
    (φ : TorusSite d L → FaceIdx d → ℝ) : TorusSite d L → FaceIdx d → ℝ :=
  fun x f ↦ wrapAngle (φ x f)

theorem wrapField_def {d : ℕ} {L : Fin d → ℕ} (φ : TorusSite d L → FaceIdx d → ℝ) :
    wrapField φ = fun x f ↦ wrapAngle (φ x f) := by rfl

@[simp, grind =] theorem wrapField_apply {d : ℕ} {L : Fin d → ℕ}
    (φ : TorusSite d L → FaceIdx d → ℝ) (x : TorusSite d L) (f : FaceIdx d) :
    wrapField φ x f = wrapAngle (φ x f) := by rfl

theorem wrapField_mem_Ioc {d : ℕ} {L : Fin d → ℕ}
    (φ : TorusSite d L → FaceIdx d → ℝ) (x : TorusSite d L) (f : FaceIdx d) :
    wrapField φ x f ∈ Set.Ioc (-Real.pi) Real.pi := wrapAngle_mem_Ioc (φ x f)

/-- Pointwise integer lift $k_p = (\varphi_p - \mathrm{wrap}(\varphi_p)) / (2\pi) \in \mathbb{Z}$
of a real plaquette angle field `φ`. -/
noncomputable def liftField {d : ℕ} {L : Fin d → ℕ}
    (φ : TorusSite d L → FaceIdx d → ℝ) : TorusSite d L → FaceIdx d → ℤ :=
  fun x f ↦ angleLift (φ x f)

theorem liftField_def {d : ℕ} {L : Fin d → ℕ} (φ : TorusSite d L → FaceIdx d → ℝ) :
    liftField φ = fun x f ↦ angleLift (φ x f) := by rfl

@[simp, grind =] theorem liftField_apply {d : ℕ} {L : Fin d → ℕ}
    (φ : TorusSite d L → FaceIdx d → ℝ) (x : TorusSite d L) (f : FaceIdx d) :
    liftField φ x f = angleLift (φ x f) := by rfl

/-- Integer magnetic monopole current $m_c(x) = -(\mathrm{d}k)_c(x) \in \mathbb{Z}$ on the
three-cube `(x, c)` read off from the coboundary of the integer lifts of `φ`. -/
noncomputable def monopoleCurrent {d : ℕ} {L : Fin d → ℕ}
    (φ : TorusSite d L → FaceIdx d → ℝ) (x : TorusSite d L) (c : CubeIdx d) : ℤ :=
  -cubeCoboundary (liftField φ) x c

theorem monopoleCurrent_def {d : ℕ} {L : Fin d → ℕ}
    (φ : TorusSite d L → FaceIdx d → ℝ) (x : TorusSite d L) (c : CubeIdx d) :
    monopoleCurrent φ x c = -cubeCoboundary (liftField φ) x c := by rfl

/-- Exact coboundary decomposition relating the wrapped coboundary, the integer-lift coboundary,
and the unwrapped coboundary of any real 2-cochain `φ`. -/
theorem cubeCoboundary_wrapField_add_liftField {d : ℕ} {L : Fin d → ℕ}
    (φ : TorusSite d L → FaceIdx d → ℝ) (x : TorusSite d L) (c : CubeIdx d) :
    cubeCoboundary (wrapField φ) x c +
      ((cubeCoboundary (liftField φ) x c : ℤ) : ℝ) * (2 * Real.pi) = cubeCoboundary φ x c := by
  have hdecomp : ∀ y f, wrapAngle (φ y f) = φ y f - (angleLift (φ y f) : ℝ) * (2 * Real.pi) :=
    fun y f ↦ eq_sub_of_add_eq (wrapAngle_add_two_pi_mul_angleLift (φ y f))
  simp only [cubeCoboundary_def, wrapField_apply, liftField_apply, hdecomp,
    Int.cast_add, Int.cast_sub]
  ring

/-- Whenever an unwrapped 2-cochain `φ` is closed on cube `(x, c)`, the wrapped coboundary equals
$-2\pi\,(\mathrm{d}k)_c(x) = 2\pi\,m_c(x)$. -/
theorem cubeCoboundary_wrapField_of_eq_zero {d : ℕ} {L : Fin d → ℕ}
    {φ : TorusSite d L → FaceIdx d → ℝ} {x : TorusSite d L} {c : CubeIdx d}
    (hφ : cubeCoboundary φ x c = 0) :
    cubeCoboundary (wrapField φ) x c =
      -((cubeCoboundary (liftField φ) x c : ℤ) : ℝ) * (2 * Real.pi) := by
  linear_combination cubeCoboundary_wrapField_add_liftField φ x c + hφ

/-- Normalized monopole-current identity $(2\pi)^{-1} \mathrm{d}(\mathrm{wrap}\,\varphi) =
-\mathrm{d}k = m_c$ on any cube where $\mathrm{d}\varphi = 0$. -/
theorem inv_two_pi_mul_cubeCoboundary_wrapField {d : ℕ} {L : Fin d → ℕ}
    {φ : TorusSite d L → FaceIdx d → ℝ} {x : TorusSite d L} {c : CubeIdx d}
    (hφ : cubeCoboundary φ x c = 0) :
    (2 * Real.pi)⁻¹ * cubeCoboundary (wrapField φ) x c =
      -((cubeCoboundary (liftField φ) x c : ℤ) : ℝ) := by
  rw [cubeCoboundary_wrapField_of_eq_zero hφ]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

theorem cubeCoboundary_wrapField_eq_two_pi_mul_monopoleCurrent {d : ℕ} {L : Fin d → ℕ}
    {φ : TorusSite d L → FaceIdx d → ℝ} {x : TorusSite d L} {c : CubeIdx d}
    (hφ : cubeCoboundary φ x c = 0) :
    cubeCoboundary (wrapField φ) x c = 2 * Real.pi * (monopoleCurrent φ x c : ℝ) := by
  rw [cubeCoboundary_wrapField_of_eq_zero hφ, monopoleCurrent_def, Int.cast_neg]; ring

/-- Compact $U(1)$ integer Bianchi relation on link-derived plaquettes: wrapping the plaquette
angles of any link field `θ` yields $\mathrm{d}(\mathrm{wrap}\,\varphi)_c(x) = 2\pi\,m_c(x)$ with
$m_c(x) \in \mathbb{Z}$. -/
theorem cubeCoboundary_wrapField_plaquetteAngleField {d : ℕ} {L : Fin d → ℕ}
    (θ : TorusSite d L → Fin d → ℝ) (x : TorusSite d L) (c : CubeIdx d) :
    cubeCoboundary (wrapField (plaquetteAngleField θ)) x c =
      2 * Real.pi * (monopoleCurrent (plaquetteAngleField θ) x c : ℝ) :=
  cubeCoboundary_wrapField_eq_two_pi_mul_monopoleCurrent (cubeCoboundary_plaquetteAngleField θ x c)

/-- Exact plane-flux decomposition relating the wrapped plane sum, the integer-lift plane sum, and
the unwrapped plane sum on any coordinate two-torus slice. -/
theorem planeFluxSum_wrapField_add_liftField {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    (φ : TorusSite d L → FaceIdx d → ℝ) (x₀ : TorusSite d L) (f : FaceIdx d) :
    planeFluxSum (wrapField φ) x₀ f +
      ((planeFluxSum (liftField φ) x₀ f : ℤ) : ℝ) * (2 * Real.pi) = planeFluxSum φ x₀ f := by
  simp only [planeFluxSum_def, wrapField_apply, liftField_apply, Int.cast_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, wrapAngle_add_two_pi_mul_angleLift]

/-- Whenever an unwrapped 2-cochain `φ` has zero flux across plane `f`, its wrapped plane sum is an
integer multiple $-( \sum_\Lambda k_p ) \cdot 2\pi$ of $2\pi$. -/
theorem planeFluxSum_wrapField_of_eq_zero {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {φ : TorusSite d L → FaceIdx d → ℝ} {x₀ : TorusSite d L} {f : FaceIdx d}
    (hφ : planeFluxSum φ x₀ f = 0) :
    planeFluxSum (wrapField φ) x₀ f =
      -((planeFluxSum (liftField φ) x₀ f : ℤ) : ℝ) * (2 * Real.pi) := by
  linear_combination planeFluxSum_wrapField_add_liftField φ x₀ f + hφ

/-- The unique strictly ordered coordinate plane $(0, 1)$ in dimension $d = 2$. -/
def face01 : FaceIdx 2 := ⟨(0, 1), by decide⟩

theorem face01_def : face01 = (⟨(0, 1), by decide⟩ : FaceIdx 2) := by rfl

/-- Two-dimensional topological charge $Q = -\sum_x k_{01}(x) \in \mathbb{Z}$ read off from the
integer lifts of the $(0, 1)$-plane plaquette angles. -/
noncomputable def topologicalCharge2D {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    (φ : TorusSite 2 L → FaceIdx 2 → ℝ) : ℤ :=
  -∑ x : TorusSite 2 L, angleLift (φ x face01)

theorem topologicalCharge2D_def {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    (φ : TorusSite 2 L → FaceIdx 2 → ℝ) :
    topologicalCharge2D φ = -∑ x : TorusSite 2 L, angleLift (φ x face01) := by rfl

private def torus2ProdEquiv {L : Fin 2 → ℕ} (x₀ : TorusSite 2 L) :
    ZMod (L 0) × ZMod (L 1) ≃ TorusSite 2 L where
  toFun p := Function.update (Function.update x₀ 0 p.1) 1 p.2
  invFun x := (x 0, x 1)
  left_inv p := by simp
  right_inv x := by ext i; fin_cases i <;> simp

private lemma planeFluxSum_two_eq_sum_univ {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    {A : Type*} [AddCommMonoid A] (φ : TorusSite 2 L → FaceIdx 2 → A) (x₀ : TorusSite 2 L) :
    planeFluxSum φ x₀ face01 = ∑ x : TorusSite 2 L, φ x face01 := by
  rw [planeFluxSum_def, face01_def]
  change (∑ a : ZMod (L 0), ∑ b : ZMod (L 1), φ (torus2ProdEquiv x₀ (a, b)) face01) =
    ∑ x : TorusSite 2 L, φ x face01
  rw [← Fintype.sum_prod_type', Equiv.sum_comp (torus2ProdEquiv x₀) (fun x ↦ φ x face01)]

/-- Two-dimensional compact $U(1)$ global closure for any unwrapped field `φ` with zero total sum:
$\sum_x \mathrm{wrap}(\varphi_{01}(x)) = -(\sum_x k_{01}(x)) \cdot 2\pi = 2\pi Q$. -/
theorem sum_wrapAngle_face01_of_sum_eq_zero {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    {φ : TorusSite 2 L → FaceIdx 2 → ℝ} (hφ : (∑ x : TorusSite 2 L, φ x face01) = 0) :
    (∑ x : TorusSite 2 L, wrapAngle (φ x face01)) =
      -((∑ x : TorusSite 2 L, angleLift (φ x face01) : ℤ) : ℝ) * (2 * Real.pi) := by
  have hsum : (∑ x : TorusSite 2 L, wrapAngle (φ x face01)) +
      ((∑ x : TorusSite 2 L, angleLift (φ x face01) : ℤ) : ℝ) * (2 * Real.pi) =
      ∑ x : TorusSite 2 L, φ x face01 := by
    simp only [Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      wrapAngle_add_two_pi_mul_angleLift]
  linear_combination hsum + hφ

/-- Normalized two-dimensional topological charge identity
$Q = (2\pi)^{-1} \sum_x \mathrm{wrap}(\varphi_{01}(x)) = -\sum_x k_{01}(x)$. -/
theorem inv_two_pi_mul_sum_wrapAngle_eq_topologicalCharge2D {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    {φ : TorusSite 2 L → FaceIdx 2 → ℝ} (hφ : (∑ x : TorusSite 2 L, φ x face01) = 0) :
    (2 * Real.pi)⁻¹ * (∑ x : TorusSite 2 L, wrapAngle (φ x face01)) =
      (topologicalCharge2D φ : ℝ) := by
  rw [sum_wrapAngle_face01_of_sum_eq_zero hφ, topologicalCharge2D_def, Int.cast_neg]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

/-- Link-derived two-dimensional $U(1)$ plaquettes automatically satisfy
$\sum_x \mathrm{wrap}(\varphi_{01}(x)) = 2\pi Q$ with $Q = -\sum_x k_{01}(x) \in \mathbb{Z}$. -/
theorem sum_wrapAngle_plaquetteAngleField_two {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    (θ : TorusSite 2 L → Fin 2 → ℝ) :
    (∑ x : TorusSite 2 L, wrapAngle (plaquetteAngleField θ x face01)) =
      2 * Real.pi * (topologicalCharge2D (plaquetteAngleField θ) : ℝ) := by
  have h0 : (∑ x : TorusSite 2 L, plaquetteAngleField θ x face01) = 0 := by
    rw [← planeFluxSum_two_eq_sum_univ (plaquetteAngleField θ) 0]
    exact planeFluxSum_plaquetteAngleField θ 0 face01
  rw [sum_wrapAngle_face01_of_sum_eq_zero h0, topologicalCharge2D_def, Int.cast_neg]; ring

/-! ### Principal-Branch Seam Crossing Localization -/

/-- Any plaquette whose unwrapped angle lies in $(-\pi, \pi]$ has zero integer lift $k_p = 0$. -/
theorem liftField_eq_zero_iff {d : ℕ} {L : Fin d → ℕ}
    {φ : TorusSite d L → FaceIdx d → ℝ} {x : TorusSite d L} {f : FaceIdx d} :
    liftField φ x f = 0 ↔ φ x f ∈ Set.Ioc (-Real.pi) Real.pi := angleLift_eq_zero_iff

theorem liftField_eq_zero_of_mem_Ioc {d : ℕ} {L : Fin d → ℕ}
    {φ : TorusSite d L → FaceIdx d → ℝ} {x : TorusSite d L} {f : FaceIdx d}
    (hφ : φ x f ∈ Set.Ioc (-Real.pi) Real.pi) : liftField φ x f = 0 :=
  angleLift_eq_zero_iff.mpr hφ

/-- Signed incidence weight of plaquette `p` on the oriented boundary of three-cube `(x, c)`. -/
def cubeBoundaryWeight {d : ℕ} {L : Fin d → ℕ}
    (x : TorusSite d L) (c : CubeIdx d) (p : TorusSite d L × FaceIdx d) : ℤ :=
  let fνρ : FaceIdx d := ⟨(c.1.2.1, c.1.2.2), c.2.2⟩
  let fμρ : FaceIdx d := ⟨(c.1.1, c.1.2.2), lt_trans c.2.1 c.2.2⟩
  let fμν : FaceIdx d := ⟨(c.1.1, c.1.2.1), c.2.1⟩
  (if p = (shift x c.1.1, fνρ) then 1 else 0) - (if p = (x, fνρ) then 1 else 0) -
    ((if p = (shift x c.1.2.1, fμρ) then 1 else 0) - (if p = (x, fμρ) then 1 else 0)) +
    ((if p = (shift x c.1.2.2, fμν) then 1 else 0) - (if p = (x, fμν) then 1 else 0))

private lemma cubeCoboundary_eq_sum_cubeBoundaryWeight {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    (ψ : TorusSite d L → FaceIdx d → ℤ) (x : TorusSite d L) (c : CubeIdx d) :
    cubeCoboundary ψ x c =
      ∑ p : TorusSite d L × FaceIdx d, cubeBoundaryWeight x c p * ψ p.1 p.2 := by
  simp only [cubeBoundaryWeight, sub_mul, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    cubeCoboundary_def]

/-- Finite set of plaquettes whose unwrapped angle leaves the principal branch $(-\pi, \pi]$. -/
noncomputable def seamCrossingFaces {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    (φ : TorusSite d L → FaceIdx d → ℝ) : Finset (TorusSite d L × FaceIdx d) := by
  classical
  exact Finset.univ.filter fun p ↦ φ p.1 p.2 ∉ Set.Ioc (-Real.pi) Real.pi

@[simp, grind =] theorem mem_seamCrossingFaces {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {φ : TorusSite d L → FaceIdx d → ℝ} {p : TorusSite d L × FaceIdx d} :
    p ∈ seamCrossingFaces φ ↔ φ p.1 p.2 ∉ Set.Ioc (-Real.pi) Real.pi := by
  classical
  simp [seamCrossingFaces]

/-- If all plaquettes in `F` lie in $(-\pi, \pi]$, every seam-crossing plaquette lies outside `F`,
and `monopoleCurrent φ x c` sums solely over `seamCrossingFaces φ`. -/
theorem monopoleCurrent_eq_sum_seamCrossingFaces {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    (φ : TorusSite d L → FaceIdx d → ℝ) (x : TorusSite d L) (c : CubeIdx d)
    (F : Finset (TorusSite d L × FaceIdx d))
    (hF : ∀ p ∈ F, φ p.1 p.2 ∈ Set.Ioc (-Real.pi) Real.pi) :
    seamCrossingFaces φ ⊆ Finset.univ \ F ∧
      monopoleCurrent φ x c =
        -∑ p ∈ seamCrossingFaces φ, cubeBoundaryWeight x c p * liftField φ p.1 p.2 := by
  refine ⟨fun p hp ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, fun hpF ↦
    (mem_seamCrossingFaces.mp hp) (hF p hpF)⟩, ?_⟩
  classical
  rw [monopoleCurrent_def, cubeCoboundary_eq_sum_cubeBoundaryWeight, seamCrossingFaces]
  congr 1
  symm
  exact Finset.sum_filter_of_ne fun p _ hne hp_mem ↦
    hne (by rw [liftField_eq_zero_of_mem_Ioc hp_mem, mul_zero])

/-- Seam-crossing localization over `Finset.univ \ F` for three-cube monopole currents. -/
theorem monopoleCurrent_eq_sum_sdiff_of_mem_Ioc {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    (φ : TorusSite d L → FaceIdx d → ℝ) (x : TorusSite d L) (c : CubeIdx d)
    (F : Finset (TorusSite d L × FaceIdx d))
    (hF : ∀ p ∈ F, φ p.1 p.2 ∈ Set.Ioc (-Real.pi) Real.pi) :
    monopoleCurrent φ x c =
      -∑ p ∈ Finset.univ \ F, cubeBoundaryWeight x c p * liftField φ p.1 p.2 := by
  obtain ⟨hsub, heq⟩ := monopoleCurrent_eq_sum_seamCrossingFaces φ x c F hF
  rw [heq]; congr 1
  exact Finset.sum_subset hsub fun p _ hp ↦ by
    rw [liftField_eq_zero_of_mem_Ioc (not_not.mp (mt mem_seamCrossingFaces.mpr hp)), mul_zero]

/-- If every plaquette on the lattice lies in $(-\pi, \pi]$, all monopole currents vanish. -/
theorem monopoleCurrent_eq_zero_of_forall_mem_Ioc {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {φ : TorusSite d L → FaceIdx d → ℝ}
    (hφ : ∀ x f, φ x f ∈ Set.Ioc (-Real.pi) Real.pi) (x : TorusSite d L) (c : CubeIdx d) :
    monopoleCurrent φ x c = 0 := by
  rw [monopoleCurrent_eq_sum_sdiff_of_mem_Ioc φ x c Finset.univ (fun p _ ↦ hφ p.1 p.2)]; simp

/-- Finite set of two-torus sites whose unwrapped $(0, 1)$-plaquette angle leaves $(-\pi, \pi]$. -/
noncomputable def seamCrossingSites2D {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    (φ : TorusSite 2 L → FaceIdx 2 → ℝ) : Finset (TorusSite 2 L) := by
  classical
  exact Finset.univ.filter fun x ↦ φ x face01 ∉ Set.Ioc (-Real.pi) Real.pi

@[simp, grind =] theorem mem_seamCrossingSites2D {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    {φ : TorusSite 2 L → FaceIdx 2 → ℝ} {x : TorusSite 2 L} :
    x ∈ seamCrossingSites2D φ ↔ φ x face01 ∉ Set.Ioc (-Real.pi) Real.pi := by
  classical
  simp [seamCrossingSites2D]

/-- If all plaquettes in `F` lie in $(-\pi, \pi]$, every seam-crossing site lies outside `F`, and
`topologicalCharge2D φ` sums solely over `seamCrossingSites2D φ`. -/
theorem topologicalCharge2D_eq_sum_seamCrossingSites2D {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    (φ : TorusSite 2 L → FaceIdx 2 → ℝ) (F : Finset (TorusSite 2 L))
    (hF : ∀ x ∈ F, φ x face01 ∈ Set.Ioc (-Real.pi) Real.pi) :
    seamCrossingSites2D φ ⊆ Finset.univ \ F ∧
      topologicalCharge2D φ = -∑ x ∈ seamCrossingSites2D φ, liftField φ x face01 := by
  refine ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxF ↦
    (mem_seamCrossingSites2D.mp hx) (hF x hxF)⟩, ?_⟩
  classical
  rw [topologicalCharge2D_def, seamCrossingSites2D]
  congr 1; symm
  exact Finset.sum_filter_of_ne fun x _ hne hx_mem ↦ hne (angleLift_eq_zero_iff.mpr hx_mem)

/-- Seam-crossing localization over `Finset.univ \ F` for two-dimensional topological charge. -/
theorem topologicalCharge2D_eq_sum_sdiff_of_mem_Ioc {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    (φ : TorusSite 2 L → FaceIdx 2 → ℝ) (F : Finset (TorusSite 2 L))
    (hF : ∀ x ∈ F, φ x face01 ∈ Set.Ioc (-Real.pi) Real.pi) :
    topologicalCharge2D φ = -∑ x ∈ Finset.univ \ F, liftField φ x face01 := by
  obtain ⟨hsub, heq⟩ := topologicalCharge2D_eq_sum_seamCrossingSites2D φ F hF
  rw [heq]; congr 1
  exact Finset.sum_subset hsub fun x _ hx ↦
    liftField_eq_zero_of_mem_Ioc (not_not.mp (mt mem_seamCrossingSites2D.mpr hx))

/-- If all two-dimensional plaquette angles lie in $(-\pi, \pi]$, the topological charge $Q$
vanishes identically. -/
theorem topologicalCharge2D_eq_zero_of_forall_mem_Ioc {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    {φ : TorusSite 2 L → FaceIdx 2 → ℝ} (hφ : ∀ x, φ x face01 ∈ Set.Ioc (-Real.pi) Real.pi) :
    topologicalCharge2D φ = 0 := by
  rw [topologicalCharge2D_eq_sum_sdiff_of_mem_Ioc φ Finset.univ (fun x _ ↦ hφ x)]; simp

/-- Non-vacuity of seam-crossing topological charge generation: on the $2 \times 2$ torus, setting
the three free plaquettes to $2\pi/3 \in (-\pi, \pi]$ forces the single determined plaquette to
$-2\pi \notin (-\pi, \pi]$, crossing the branch seam and producing topological charge $Q = 1$. -/
theorem exists_seam_crossing_topologicalCharge2D_eq_one :
    ∃ φ : TorusSite 2 (fun _ ↦ 2) → FaceIdx 2 → ℝ,
      (∑ x : TorusSite 2 (fun _ ↦ 2), φ x face01) = 0 ∧
        (∀ x : TorusSite 2 (fun _ ↦ 2), x ≠ 0 → φ x face01 ∈ Set.Ioc (-Real.pi) Real.pi) ∧
        φ 0 face01 ∉ Set.Ioc (-Real.pi) Real.pi ∧ topologicalCharge2D φ = 1 := by
  let φ : TorusSite 2 (fun _ ↦ 2) → FaceIdx 2 → ℝ := fun x _ ↦
    if x = 0 then -(2 * Real.pi) else 2 * Real.pi / 3
  have hcard : (Finset.univ.erase (0 : TorusSite 2 (fun _ ↦ 2))).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_torusSite,
      latticeVolume_def]; simp
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : TorusSite 2 (fun _ ↦ 2)))]
    have hrest : ∀ x ∈ Finset.univ.erase (0 : TorusSite 2 (fun _ ↦ 2)),
        φ x face01 = 2 * Real.pi / 3 := fun x hx ↦ by simp [φ, Finset.ne_of_mem_erase hx]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, hcard]; simp [φ]; ring
  · intro x hx; simp only [φ, hx, ↓reduceIte, Set.mem_Ioc]
    constructor <;> linarith [Real.pi_pos]
  · simp only [φ, ↓reduceIte, Set.mem_Ioc, not_and_or, not_lt]; left; linarith [Real.pi_pos]
  · have hsdiff : Finset.univ \ (Finset.univ.erase (0 : TorusSite 2 (fun _ ↦ 2))) = {0} := by
      ext x; simp
    rw [topologicalCharge2D_eq_sum_sdiff_of_mem_Ioc φ (Finset.univ.erase 0) (fun x hx ↦ by
      simp only [φ, Finset.ne_of_mem_erase hx, ↓reduceIte, Set.mem_Ioc]
      constructor <;> linarith [Real.pi_pos]), hsdiff, Finset.sum_singleton, liftField_apply]
    have h0 : angleLift (-(2 * Real.pi)) = -1 := by
      have h := wrapAngle_add_two_pi_mul_angleLift (-(2 * Real.pi))
      have hw := wrapAngle_mem_Ioc (-(2 * Real.pi))
      have hlt1 : (-2 : ℝ) < (angleLift (-(2 * Real.pi)) : ℝ) := by nlinarith [Real.pi_pos, hw.2]
      have hlt2 : (angleLift (-(2 * Real.pi)) : ℝ) < 0 := by nlinarith [Real.pi_pos, hw.1]
      have hz1 : (-2 : ℤ) < angleLift (-(2 * Real.pi)) := by exact_mod_cast hlt1
      have hz2 : angleLift (-(2 * Real.pi)) < 0 := by exact_mod_cast hlt2
      omega
    simp [φ, h0]

end Papers.arxiv_2609_35722
