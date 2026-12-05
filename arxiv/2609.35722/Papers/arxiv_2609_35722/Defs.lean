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

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Measure.WithDensity
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.SU2.Basic

/-!
# Periodic Lattice Gauge Fields, Parallel Transport, and the Wilson Action

This module formalizes the foundational lattice gauge theory carriers, gauge symmetries, parallel
transport, and Boltzmann distributions on periodic $d$-dimensional hypercubic tori from
`arXiv:2609.35722v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35722.TorusSite`: periodic lattice sites.
- `Papers.arxiv_2609_35722.LinkField`: oriented link variables $U_\mu(x) \in G$.
- `Papers.arxiv_2609_35722.plaquette`: elementary plaquette $P_{\mu\nu}(x)$.
- `Papers.arxiv_2609_35722.gaugeTransform`: local gauge action on link fields.
- `Papers.arxiv_2609_35722.parallelTransport`: parallel transport $T_\mu[W]$.
- `Papers.arxiv_2609_35722.wilsonAction`, `Papers.arxiv_2609_35722.boltzmannMeasure`: unitary
  matrix Wilson action and normalized Haar-Boltzmann target distribution.
- `Papers.arxiv_2609_35722.plaquetteAngle`, `Papers.arxiv_2609_35722.wrapAngle`,
  `Papers.arxiv_2609_35722.angleLift`: compact $U(1)$ unwrapped/wrapped plaquette angles and
  integer lifts on $(-\pi, \pi]$.

## Source correspondence

- `main/01b_background.tex` (`sec:bg.lgt`, `eq:plq`, `eq:action`, `eq:gauge`, `fig:gauge`a–b)
- `appendix/02_gauge_transport_bianchi.tex` (`app:parallel_transport`, `eq:local_matrix_transform`,
  `eq:transport`, `eq:transported_transform`, `eq:plq_angle`)
- `appendix/09_reference_values.tex` (`app:reference`, shifted $U(1)$ action)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35722

open MeasureTheory BigOperators Complex

/-! ### Periodic Hypercubic Torus Geometry -/

/-- A site on a periodic $d$-dimensional hypercubic lattice with extents `L : Fin d → ℕ`,
represented canonically as $\prod_{\mu : \mathrm{Fin}\,d} \mathbb{Z}/L_\mu\mathbb{Z}$. -/
abbrev TorusSite (d : ℕ) (L : Fin d → ℕ) : Type := ∀ μ : Fin d, ZMod (L μ)

/-- Total lattice site count $V = \prod_{\mu=0}^{d-1} L_\mu$. -/
def latticeVolume (d : ℕ) (L : Fin d → ℕ) : ℕ := ∏ μ : Fin d, L μ

theorem latticeVolume_def (d : ℕ) (L : Fin d → ℕ) :
    latticeVolume d L = ∏ μ : Fin d, L μ := by rfl

theorem card_torusSite (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (TorusSite d L) = latticeVolume d L := by
  simp [TorusSite, latticeVolume]

theorem latticeVolume_pos (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    0 < latticeVolume d L := by
  rw [← card_torusSite]
  exact Fintype.card_pos

/-- Unit forward lattice shift $x + \hat\mu$ along coordinate direction `μ`. -/
def shift {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) : TorusSite d L :=
  Function.update x μ (x μ + 1)

theorem shift_def {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) :
    shift x μ = Function.update x μ (x μ + 1) := by rfl

/-- Unit backward lattice shift $x - \hat\mu$ along coordinate direction `μ`. -/
def shiftInv {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) : TorusSite d L :=
  Function.update x μ (x μ - 1)

theorem shiftInv_def {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) :
    shiftInv x μ = Function.update x μ (x μ - 1) := by rfl

@[simp, grind =]
theorem shift_apply_self {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) :
    shift x μ μ = x μ + 1 := by
  simp [shift]

@[simp, grind =]
theorem shift_apply_of_ne {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) {μ ν : Fin d}
    (h : ν ≠ μ) : shift x μ ν = x ν := by
  simp [shift, h]

@[simp, grind =]
theorem shiftInv_shift {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) :
    shiftInv (shift x μ) μ = x := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp [shift, shiftInv]
  · simp [shift, shiftInv, h]

@[simp, grind =]
theorem shift_shiftInv {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) :
    shift (shiftInv x μ) μ = x := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp [shift, shiftInv]
  · simp [shift, shiftInv, h]

/-- Forward shift along `μ` as a permutation of `TorusSite d L`. -/
def shiftEquiv (d : ℕ) (L : Fin d → ℕ) (μ : Fin d) : Equiv.Perm (TorusSite d L) where
  toFun x := shift x μ
  invFun x := shiftInv x μ
  left_inv x := shiftInv_shift x μ
  right_inv x := shift_shiftInv x μ

@[simp, grind =]
theorem shiftEquiv_apply {d : ℕ} {L : Fin d → ℕ} (μ : Fin d) (x : TorusSite d L) :
    shiftEquiv d L μ x = shift x μ := by rfl

@[simp, grind =]
theorem shiftEquiv_symm_apply {d : ℕ} {L : Fin d → ℕ} (μ : Fin d) (x : TorusSite d L) :
    (shiftEquiv d L μ).symm x = shiftInv x μ := by rfl

/-- Shifts along any two directions commute: $(x + \hat\mu) + \hat\nu = (x + \hat\nu) + \hat\mu$. -/
theorem shift_comm {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ ν : Fin d) :
    shift (shift x μ) ν = shift (shift x ν) μ := by
  ext α
  by_cases hαμ : α = μ <;> by_cases hαν : α = ν
  · subst hαμ; subst hαν; rfl
  · subst hαμ; simp [shift, hαν, Ne.symm hαν]
  · subst hαν; simp [shift, hαμ]
  · simp [shift, hαμ, hαν]

/-- Iterated shift $x + k\hat\mu$ by `k : ℕ` steps along direction `μ`. -/
def shiftNat {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) (k : ℕ) : TorusSite d L :=
  Function.update x μ (x μ + (k : ZMod (L μ)))

theorem shiftNat_def {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) (k : ℕ) :
    shiftNat x μ k = Function.update x μ (x μ + (k : ZMod (L μ))) := by rfl

@[simp, grind =]
theorem shiftNat_zero {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) :
    shiftNat x μ 0 = x := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp [shiftNat]
  · simp [shiftNat, h]

@[simp, grind =]
theorem shiftNat_succ {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) (k : ℕ) :
    shiftNat x μ (k + 1) = shift (shiftNat x μ k) μ := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp [shiftNat, shift, add_assoc]
  · simp [shiftNat, shift, h]

@[simp, grind =]
theorem shiftNat_period {d : ℕ} {L : Fin d → ℕ} (x : TorusSite d L) (μ : Fin d) :
    shiftNat x μ (L μ) = x := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp [shiftNat]
  · simp [shiftNat, h]

/-! ### Oriented Face and Cube Index Carriers -/

/-- Strictly ordered coordinate plane indices $(\mu, \nu)$ with $\mu < \nu$, of cardinality
$\binom{d}{2}$. -/
abbrev FaceIdx (d : ℕ) : Type := { p : Fin d × Fin d // p.1 < p.2 }

/-- Strictly ordered coordinate 3-cube indices $(\mu, \nu, \rho)$ with $\mu < \nu < \rho$, of
cardinality $\binom{d}{3}$. -/
abbrev CubeIdx (d : ℕ) : Type := { t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

theorem card_faceIdx (d : ℕ) : Fintype.card (FaceIdx d) = Nat.choose d 2 := by
  induction d with
  | zero =>
    have : IsEmpty (FaceIdx 0) := ⟨fun ⟨⟨μ, _⟩, _⟩ ↦ Fin.elim0 μ⟩
    simp
  | succ d ih =>
    let e : FaceIdx (d + 1) ≃ FaceIdx d ⊕ Fin d :=
      { toFun := fun ⟨⟨μ, ν⟩, h⟩ ↦
          if hν : ν.val < d then
            have hμν : μ.val < ν.val := h
            Sum.inl ⟨(⟨μ.val, lt_trans hμν hν⟩, ⟨ν.val, hν⟩), hμν⟩
          else
            have hμν : μ.val < ν.val := h
            have hνlt : ν.val < d + 1 := ν.isLt
            Sum.inr ⟨μ.val, by omega⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨⟨μ, ν⟩, h⟩ =>
            ⟨(⟨μ.val, Nat.lt_succ_of_lt μ.isLt⟩, ⟨ν.val, Nat.lt_succ_of_lt ν.isLt⟩), h⟩
          | Sum.inr μ =>
            ⟨(⟨μ.val, Nat.lt_succ_of_lt μ.isLt⟩, ⟨d, Nat.lt_succ_self d⟩), μ.isLt⟩
        left_inv := fun ⟨⟨μ, ν⟩, h⟩ ↦ by
          by_cases hν : ν.val < d
          · simp [hν]
          · have hνlt : ν.val < d + 1 := ν.isLt
            have hνval : ν.val = d := by omega
            ext
            · simp [hν]
            · simp [hνval]
        right_inv := fun s ↦ by
          rcases s with ⟨⟨μ, ν⟩, h⟩ | μ
          · simp [ν.isLt]
          · simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-! ### Link Fields, Plaquettes, and Holonomies -/

/-- An oriented lattice gauge link field assigning a group element $U_\mu(x) \in G$ to every site
`x` and positive lattice direction `μ`. -/
abbrev LinkField (d : ℕ) (L : Fin d → ℕ) (G : Type*) : Type _ :=
  TorusSite d L → Fin d → G

/-- Elementary plaquette $P_{\mu\nu}(x)$ around the unit square in the $(\mu, \nu)$ plane at `x`:
$U_\mu(x) U_\nu(x+\hat\mu) U_\mu(x+\hat\nu)^{-1} U_\nu(x)^{-1}$. -/
def plaquette {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν : Fin d) : G :=
  U x μ * U (shift x μ) ν * (U (shift x ν) μ)⁻¹ * (U x ν)⁻¹

theorem plaquette_def {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν : Fin d) :
    plaquette U x μ ν = U x μ * U (shift x μ) ν * (U (shift x ν) μ)⁻¹ * (U x ν)⁻¹ := by rfl

@[simp, grind =]
theorem plaquette_self {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ : Fin d) :
    plaquette U x μ μ = 1 := by
  simp [plaquette]

theorem plaquette_swap {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ ν : Fin d) :
    plaquette U x ν μ = (plaquette U x μ ν)⁻¹ := by
  simp [plaquette, mul_assoc]

@[simp, grind =]
theorem plaquette_one {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (x : TorusSite d L) (μ ν : Fin d) :
    plaquette (1 : LinkField d L G) x μ ν = 1 := by
  simp [plaquette]

/-- A plaquette field assigning a group element to every site and strictly ordered plane
$(\mu, \nu)$ with $\mu < \nu$ ($M = \binom{d}{2} V$ components). -/
abbrev PlaquetteField (d : ℕ) (L : Fin d → ℕ) (G : Type*) : Type _ :=
  TorusSite d L → FaceIdx d → G

/-- Extract the $\binom{d}{2} V$-component plaquette field from a link field `U`. -/
def plaquetteFieldOfLinks {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) : PlaquetteField d L G :=
  fun x f ↦ plaquette U x f.1.1 f.1.2

@[simp, grind =]
theorem plaquetteFieldOfLinks_apply {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (f : FaceIdx d) :
    plaquetteFieldOfLinks U x f = plaquette U x f.1.1 f.1.2 := by rfl

/-- Ordered path product of `k` links along direction `μ` starting at `x`:
$U_\mu(x) U_\mu(x+\hat\mu) \cdots U_\mu(x+(k-1)\hat\mu)$. -/
def lineProduct {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Monoid G]
    (U : LinkField d L G) (x : TorusSite d L) (μ : Fin d) : ℕ → G
  | 0 => 1
  | k + 1 => lineProduct U x μ k * U (shiftNat x μ k) μ

@[simp, grind =]
theorem lineProduct_zero {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Monoid G]
    (U : LinkField d L G) (x : TorusSite d L) (μ : Fin d) :
    lineProduct U x μ 0 = 1 := by rfl

@[simp, grind =]
theorem lineProduct_succ {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Monoid G]
    (U : LinkField d L G) (x : TorusSite d L) (μ : Fin d) (k : ℕ) :
    lineProduct U x μ (k + 1) = lineProduct U x μ k * U (shiftNat x μ k) μ := by rfl

/-- The Polyakov loop (wrapping holonomy) $\Omega_\mu(x_0)$ around the periodic cycle in direction
`μ` based at `x₀`. -/
def holonomy {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Monoid G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ : Fin d) : G :=
  lineProduct U x₀ μ (L μ)

theorem holonomy_def {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Monoid G]
    (U : LinkField d L G) (x₀ : TorusSite d L) (μ : Fin d) :
    holonomy U x₀ μ = lineProduct U x₀ μ (L μ) := by rfl

/-! ### Gauge Symmetry and Parallel Transport -/

/-- Local gauge transformation $U_\mu(x) \mapsto g(x) U_\mu(x) g(x+\hat\mu)^{-1}$. -/
def gaugeTransform {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (g : TorusSite d L → G) (U : LinkField d L G) : LinkField d L G :=
  fun x μ ↦ g x * U x μ * (g (shift x μ))⁻¹

@[simp, grind =]
theorem gaugeTransform_apply {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (g : TorusSite d L → G) (U : LinkField d L G) (x : TorusSite d L) (μ : Fin d) :
    gaugeTransform g U x μ = g x * U x μ * (g (shift x μ))⁻¹ := by rfl

@[simp, grind =]
theorem gaugeTransform_one {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) :
    gaugeTransform 1 U = U := by
  ext x μ; simp

theorem gaugeTransform_mul {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (g₁ g₂ : TorusSite d L → G) (U : LinkField d L G) :
    gaugeTransform (g₁ * g₂) U = gaugeTransform g₁ (gaugeTransform g₂ U) := by
  ext x μ; simp [mul_assoc]

@[simp, grind =]
theorem gaugeTransform_inv_cancel {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (g : TorusSite d L → G) (U : LinkField d L G) :
    gaugeTransform g⁻¹ (gaugeTransform g U) = U := by
  rw [← gaugeTransform_mul, inv_mul_cancel, gaugeTransform_one]

/-- Under a gauge transformation `g`, every plaquette transforms by conjugation at its base site:
$P_{\mu\nu}(x) \mapsto g(x) P_{\mu\nu}(x) g(x)^{-1}$. -/
@[simp, grind =]
theorem plaquette_gaugeTransform {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (g : TorusSite d L → G) (U : LinkField d L G) (x : TorusSite d L) (μ ν : Fin d) :
    plaquette (gaugeTransform g U) x μ ν = g x * plaquette U x μ ν * (g x)⁻¹ := by
  simp only [plaquette, gaugeTransform, shift_comm x ν μ]
  group

/-- For an abelian group `G`, plaquettes are invariant under local gauge transformations. -/
theorem plaquette_gaugeTransform_of_comm {d : ℕ} {L : Fin d → ℕ} {G : Type*} [CommGroup G]
    (g : TorusSite d L → G) (U : LinkField d L G) (x : TorusSite d L) (μ ν : Fin d) :
    plaquette (gaugeTransform g U) x μ ν = plaquette U x μ ν := by
  rw [plaquette_gaugeTransform, mul_right_comm, mul_inv_cancel, one_mul]

/-- Gauge transformation of an ordered line product telescopes all interior site factors:
`lineProduct (gaugeTransform g U) x μ k = g x * lineProduct U x μ k * (g (shiftNat x μ k))⁻¹`. -/
theorem lineProduct_gaugeTransform {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (g : TorusSite d L → G) (U : LinkField d L G) (x : TorusSite d L) (μ : Fin d) :
    ∀ k : ℕ,
      lineProduct (gaugeTransform g U) x μ k =
        g x * lineProduct U x μ k * (g (shiftNat x μ k))⁻¹
  | 0 => by simp
  | k + 1 => by
    rw [lineProduct_succ, lineProduct_gaugeTransform g U x μ k, gaugeTransform_apply,
      ← shiftNat_succ]
    simp [mul_assoc]

/-- Under a gauge transformation `g`, the holonomy $\Omega_\mu(x_0)$ conjugates by `g x₀`. -/
@[simp, grind =]
theorem holonomy_gaugeTransform {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (g : TorusSite d L → G) (U : LinkField d L G) (x₀ : TorusSite d L) (μ : Fin d) :
    holonomy (gaugeTransform g U) x₀ μ = g x₀ * holonomy U x₀ μ * (g x₀)⁻¹ := by
  rw [holonomy_def, lineProduct_gaugeTransform, shiftNat_period, ← holonomy_def]

/-- Parallel transport $T_\mu[W] = U_\mu(x) W U_\mu(x)^{-1}$ of a group/matrix element `W` from
site $x + \hat\mu$ back to the local gauge frame at `x`. -/
def parallelTransport {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ : Fin d) (W : G) : G :=
  U x μ * W * (U x μ)⁻¹

theorem parallelTransport_def {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ : Fin d) (W : G) :
    parallelTransport U x μ W = U x μ * W * (U x μ)⁻¹ := by rfl

@[simp, grind =]
theorem parallelTransport_one {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ : Fin d) :
    parallelTransport U x μ 1 = 1 := by
  simp [parallelTransport]

@[simp, grind =]
theorem parallelTransport_mul {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ : Fin d) (W₁ W₂ : G) :
    parallelTransport U x μ (W₁ * W₂) =
      parallelTransport U x μ W₁ * parallelTransport U x μ W₂ := by
  simp [parallelTransport, mul_assoc]

@[simp, grind =]
theorem parallelTransport_inv {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (U : LinkField d L G) (x : TorusSite d L) (μ : Fin d) (W : G) :
    parallelTransport U x μ W⁻¹ = (parallelTransport U x μ W)⁻¹ := by
  simp [parallelTransport, mul_assoc]

/-- For an abelian group `G`, parallel transport is the identity (`U W U⁻¹ = W`). -/
theorem parallelTransport_of_comm {d : ℕ} {L : Fin d → ℕ} {G : Type*} [CommGroup G]
    (U : LinkField d L G) (x : TorusSite d L) (μ : Fin d) (W : G) :
    parallelTransport U x μ W = W := by
  rw [parallelTransport_def, mul_right_comm, mul_inv_cancel, one_mul]

/-- Gauge covariance of parallel transport: if `W` transforms in the frame at $x + \hat\mu$ as
$g(x+\hat\mu) W g(x+\hat\mu)^{-1}$, then $T_\mu[W]$ transforms in the frame at `x` as
$g(x) T_\mu[W] g(x)^{-1}$. -/
theorem parallelTransport_gaugeTransform {d : ℕ} {L : Fin d → ℕ} {G : Type*} [Group G]
    (g : TorusSite d L → G) (U : LinkField d L G) (x : TorusSite d L) (μ : Fin d) (W : G) :
    parallelTransport (gaugeTransform g U) x μ (g (shift x μ) * W * (g (shift x μ))⁻¹) =
      g x * parallelTransport U x μ W * (g x)⁻¹ := by
  simp only [parallelTransport, gaugeTransform]
  group

/-- Direct multiplication of matrices at distinct sites is not gauge covariant in $SU(2)$: there
exist $g_x, g_y, W_x, W_y \in SU(2)$ such that
$(g_x W_x g_x^{-1})(g_y W_y g_y^{-1}) \neq g_x (W_x W_y) g_x^{-1}$. -/
theorem exists_su2_direct_product_not_gauge_covariant :
    ∃ g_x g_y W_x W_y : TauCeti.SU2,
      (g_x * W_x * g_x⁻¹) * (g_y * W_y * g_y⁻¹) ≠ g_x * (W_x * W_y) * g_x⁻¹ := by
  let σ1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = j then 0 else I
  let σ3 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = j then (if i = 0 then I else -I) else 0
  have hσ1 : σ1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [σ1, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [σ1, Matrix.det_fin_two]
  have hσ3 : σ3 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [σ3, Matrix.mul_apply]
    · simp [σ3, Matrix.det_fin_two]
  refine ⟨1, ⟨σ1, hσ1⟩, 1, ⟨σ3, hσ3⟩, ?_⟩
  intro h
  have hmat := congrArg (fun M : TauCeti.SU2 ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  have hinv : (⟨σ1, hσ1⟩⁻¹ : TauCeti.SU2).1 = star σ1 := rfl
  simp only [Submonoid.coe_mul, one_mul, mul_one, hinv] at hmat
  simp only [σ1, σ3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_ne_self,
    zero_mul, star_def, conj_I, mul_neg, zero_add, neg_neg, neg_mul,
    one_ne_zero, add_zero] at hmat
  have hre := congrArg Complex.im hmat
  norm_num at hre

/-! ### Normalized Haar Measure, Wilson Action, and Boltzmann Distribution -/

section HaarAndBoltzmann

/-- Product normalized Haar probability measure $\prod_{x, \mu} \mathrm{d}U_\mu(x)$ on
`LinkField d L G` for a compact topological group `G`. -/
noncomputable def linkHaarProb (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : Measure (LinkField d L G) :=
  Measure.pi fun _ : TorusSite d L ↦ Measure.pi fun _ : Fin d ↦ TauCeti.haarProb G

theorem linkHaarProb_def (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] :
    linkHaarProb d L G =
      Measure.pi fun _ : TorusSite d L ↦ Measure.pi fun _ : Fin d ↦ TauCeti.haarProb G := by rfl

/-- Product normalized Haar measure `linkHaarProb d L G` is a probability measure. -/
instance instIsProbabilityMeasureLinkHaarProb (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure (linkHaarProb d L G) := by
  rw [linkHaarProb_def]
  infer_instance

/-- Every fixed gauge transformation `g` preserves the product Haar measure on `LinkField d L G`. -/
theorem measurePreserving_gaugeTransform {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (g : TorusSite d L → G) :
    MeasurePreserving (gaugeTransform g) (linkHaarProb d L G) (linkHaarProb d L G) := by
  rw [linkHaarProb_def]
  exact measurePreserving_pi
    (fun _ : TorusSite d L ↦ Measure.pi fun _ : Fin d ↦ TauCeti.haarProb G)
    (fun _ : TorusSite d L ↦ Measure.pi fun _ : Fin d ↦ TauCeti.haarProb G)
    (f := fun x (u : Fin d → G) μ ↦ g x * u μ * (g (shift x μ))⁻¹) fun x ↦
    measurePreserving_pi
      (fun _ : Fin d ↦ TauCeti.haarProb G)
      (fun _ : Fin d ↦ TauCeti.haarProb G)
      (f := fun μ (v : G) ↦ g x * v * (g (shift x μ))⁻¹) fun μ ↦ by
      have hleft := measurePreserving_mul_left (TauCeti.haarProb G) (g x)
      have hright := measurePreserving_mul_right (TauCeti.haarProb G) (g (shift x μ))⁻¹
      simpa [Function.comp_def, mul_assoc] using hright.comp hleft

/-- Matrix Wilson gauge action
$S(U) = -\beta \sum_{x,\, \mu < \nu} \frac{1}{N_c} \mathrm{Re}\,\mathrm{tr}\,P_{\mu\nu}(x)$
for a group `G` equipped with a matrix representation `ρ : G →* Matrix (Fin n) (Fin n) ℂ`. -/
noncomputable def wilsonAction (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] {n : ℕ}
    {G : Type*} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (β : ℝ) (U : LinkField d L G) : ℝ :=
  -β * ∑ x : TorusSite d L, ∑ f : FaceIdx d,
    ((n : ℝ)⁻¹ * (Matrix.trace (ρ (plaquette U x f.1.1 f.1.2))).re)

theorem wilsonAction_def (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] {n : ℕ}
    {G : Type*} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (β : ℝ) (U : LinkField d L G) :
    wilsonAction d L ρ β U =
      -β * ∑ x : TorusSite d L, ∑ f : FaceIdx d,
        ((n : ℝ)⁻¹ * (Matrix.trace (ρ (plaquette U x f.1.1 f.1.2))).re) := by rfl

/-- Canonical matrix inclusion homomorphism of `Matrix.unitaryGroup (Fin n) ℂ`. -/
def unitaryMatrixHom (n : ℕ) : Matrix.unitaryGroup (Fin n) ℂ →* Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.unitaryGroup (Fin n) ℂ).subtype

/-- Continuity of `unitaryMatrixHom n`. -/
theorem continuous_unitaryMatrixHom (n : ℕ) : Continuous (unitaryMatrixHom n) :=
  continuous_subtype_val

/-- Canonical matrix inclusion homomorphism of `TauCeti.SU2`. -/
def su2MatrixHom : TauCeti.SU2 →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype

/-- Continuity of `su2MatrixHom`. -/
theorem continuous_su2MatrixHom : Continuous su2MatrixHom :=
  continuous_subtype_val

private lemma trace_conj_of_hom {n : ℕ} {G : Type*} [Group G]
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (g W : G) :
    Matrix.trace (ρ (g * W * g⁻¹)) = Matrix.trace (ρ W) := by
  rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- The Wilson gauge action is invariant under arbitrary local gauge transformations. -/
@[simp, grind =]
theorem wilsonAction_gaugeTransform (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] {n : ℕ}
    {G : Type*} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (β : ℝ) (g : TorusSite d L → G) (U : LinkField d L G) :
    wilsonAction d L ρ β (gaugeTransform g U) = wilsonAction d L ρ β U := by
  simp only [wilsonAction_def, plaquette_gaugeTransform, trace_conj_of_hom]

/-- Haar-normalized partition function $Z(\beta) = \int e^{-S(U)} \,\mathrm{d}U$. -/
noncomputable def partitionFunction (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] {n : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (β : ℝ) : ℝ :=
  ∫ U : LinkField d L G, Real.exp (-wilsonAction d L ρ β U) ∂linkHaarProb d L G

theorem partitionFunction_def (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] {n : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (β : ℝ) :
    partitionFunction d L ρ β =
      ∫ U : LinkField d L G, Real.exp (-wilsonAction d L ρ β U) ∂linkHaarProb d L G := by rfl

/-- Strict positivity of the partition function $Z(\beta) > 0$ for any continuous representation
`ρ` of a second-countable compact topological group `G`. -/
theorem partitionFunction_pos (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] {n : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ρ : G →* Matrix (Fin n) (Fin n) ℂ} (hρ : Continuous ρ) (β : ℝ) :
    0 < partitionFunction d L ρ β := by
  have hcont_action : Continuous (wilsonAction d L ρ β) := by
    unfold wilsonAction plaquette
    fun_prop
  have hcont : Continuous fun U : LinkField d L G ↦ Real.exp (-wilsonAction d L ρ β U) := by
    fun_prop
  rw [partitionFunction_def]
  exact (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr (by
      have hsupp : Function.support (fun U : LinkField d L G ↦
          Real.exp (-wilsonAction d L ρ β U)) = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
      rw [hsupp, measure_univ]
      exact zero_lt_one)

/-- Normalized Boltzmann target measure
$p(U)\,\mathrm{d}U = Z^{-1} e^{-S(U)} \prod_{x,\mu} \mathrm{d}U_\mu(x)$. -/
noncomputable def boltzmannMeasure (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] {n : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (β : ℝ) : Measure (LinkField d L G) :=
  (linkHaarProb d L G).withDensity fun U ↦
    ENNReal.ofReal (Real.exp (-wilsonAction d L ρ β U) / partitionFunction d L ρ β)

theorem boltzmannMeasure_def (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] {n : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (β : ℝ) :
    boltzmannMeasure d L ρ β = (linkHaarProb d L G).withDensity fun U ↦
      ENNReal.ofReal (Real.exp (-wilsonAction d L ρ β U) / partitionFunction d L ρ β) := by rfl

/-- The normalized Boltzmann distribution is invariant under local gauge transformations. -/
theorem measurePreserving_gaugeTransform_boltzmann (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ρ : G →* Matrix (Fin n) (Fin n) ℂ} (hρ : Continuous ρ) (β : ℝ) (g : TorusSite d L → G) :
    MeasurePreserving (gaugeTransform g)
      (boltzmannMeasure d L ρ β) (boltzmannMeasure d L ρ β) := by
  have hmp := measurePreserving_gaugeTransform (d := d) (L := L) g
  have hcont_action : Continuous (wilsonAction d L ρ β) := by
    unfold wilsonAction plaquette
    fun_prop
  let dens : LinkField d L G → ENNReal := fun U ↦
    ENNReal.ofReal (Real.exp (-wilsonAction d L ρ β U) / partitionFunction d L ρ β)
  have hmeas_dens : Measurable dens := by
    have hcont_dens : Continuous fun U : LinkField d L G ↦
        Real.exp (-wilsonAction d L ρ β U) / partitionFunction d L ρ β := by
      fun_prop
    exact ENNReal.measurable_ofReal.comp hcont_dens.measurable
  refine ⟨hmp.measurable, ?_⟩
  have hcomp : dens ∘ gaugeTransform g = dens := by
    ext U; simp [dens, wilsonAction_gaugeTransform]
  rw [boltzmannMeasure_def, ← show ((linkHaarProb d L G).withDensity dens) = _ from rfl,
    ← hcomp, Measure.map_withDensity_comp hmp.measurable hmeas_dens, hmp.map_eq, hcomp]

end HaarAndBoltzmann

/-! ### Compact $U(1)$ Angle Representation, Wrapping on $(-\pi, \pi]$, and Integer Lifts -/

/-- Oriented unwrapped plaquette angle
$\varphi_{\mu\nu}(x) = \theta_\mu(x) + \theta_\nu(x+\hat\mu)
  - \theta_\mu(x+\hat\nu) - \theta_\nu(x)$. -/
def plaquetteAngle {d : ℕ} {L : Fin d → ℕ}
    (θ : TorusSite d L → Fin d → ℝ) (x : TorusSite d L) (μ ν : Fin d) : ℝ :=
  θ x μ + θ (shift x μ) ν - θ (shift x ν) μ - θ x ν

theorem plaquetteAngle_def {d : ℕ} {L : Fin d → ℕ}
    (θ : TorusSite d L → Fin d → ℝ) (x : TorusSite d L) (μ ν : Fin d) :
    plaquetteAngle θ x μ ν =
      θ x μ + θ (shift x μ) ν - θ (shift x ν) μ - θ x ν := by rfl

/-- Exponentiating link angles $U_\mu(x) = e^{i\theta_\mu(x)} \in \mathrm{Circle}$ maps
`plaquetteAngle` to the group plaquette $P_{\mu\nu}(x) = e^{i\varphi_{\mu\nu}(x)}$. -/
theorem circle_exp_plaquetteAngle {d : ℕ} {L : Fin d → ℕ}
    (θ : TorusSite d L → Fin d → ℝ) (x : TorusSite d L) (μ ν : Fin d) :
    Circle.exp (plaquetteAngle θ x μ ν) =
      plaquette (fun y α ↦ Circle.exp (θ y α)) x μ ν := by
  simp [plaquetteAngle, plaquette, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, mul_assoc]

/-- Compact $U(1)$ Wilson action $S(\varphi) = -\beta \sum_{x,\, \mu < \nu} \cos \varphi_p$. -/
noncomputable def u1WilsonAction (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (φ : TorusSite d L → FaceIdx d → ℝ) : ℝ :=
  -β * ∑ x : TorusSite d L, ∑ f : FaceIdx d, Real.cos (φ x f)

theorem u1WilsonAction_def (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (φ : TorusSite d L → FaceIdx d → ℝ) :
    u1WilsonAction d L β φ = -β * ∑ x : TorusSite d L, ∑ f : FaceIdx d, Real.cos (φ x f) := by rfl

/-- Shifted $U(1)$ Wilson action $\beta \sum_{x,\, \mu < \nu} (1 - \cos \varphi_{\mu\nu}(x))$,
which equals `u1WilsonAction d L β φ + β * (d.choose 2 * V)`. -/
noncomputable def u1ShiftedAction (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (φ : TorusSite d L → FaceIdx d → ℝ) : ℝ :=
  β * ∑ x : TorusSite d L, ∑ f : FaceIdx d, (1 - Real.cos (φ x f))

theorem u1ShiftedAction_eq_add_const (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (φ : TorusSite d L → FaceIdx d → ℝ) :
    u1ShiftedAction d L β φ =
      u1WilsonAction d L β φ + β * ((Nat.choose d 2 * latticeVolume d L : ℕ) : ℝ) := by
  simp only [u1ShiftedAction, u1WilsonAction_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, card_faceIdx, card_torusSite, nsmul_eq_mul, Nat.cast_mul]
  ring

/-- Principal-branch angle wrapping $\mathrm{wrap}(\varphi) \in (-\pi, \pi]$ reducing an unwrapped
angle modulo $2\pi$. -/
noncomputable def wrapAngle (φ : ℝ) : ℝ :=
  toIocMod (by positivity : 0 < 2 * Real.pi) (-Real.pi) φ

theorem wrapAngle_def (φ : ℝ) :
    wrapAngle φ = toIocMod (by positivity : 0 < 2 * Real.pi) (-Real.pi) φ := by rfl

/-- The integer lift $k = (\varphi - \mathrm{wrap}(\varphi)) / (2\pi) \in \mathbb{Z}$ of an
unwrapped angle `φ`. -/
noncomputable def angleLift (φ : ℝ) : ℤ :=
  toIocDiv (by positivity : 0 < 2 * Real.pi) (-Real.pi) φ

theorem angleLift_def (φ : ℝ) :
    angleLift φ = toIocDiv (by positivity : 0 < 2 * Real.pi) (-Real.pi) φ := by rfl

/-- Every wrapped angle lies strictly in the principal branch $(-\pi, \pi]$. -/
theorem wrapAngle_mem_Ioc (φ : ℝ) : wrapAngle φ ∈ Set.Ioc (-Real.pi) Real.pi := by
  have h := toIocMod_mem_Ioc (by positivity : 0 < 2 * Real.pi) (-Real.pi) φ
  rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h

/-- Fundamental decomposition $\varphi = \mathrm{wrap}(\varphi) + 2\pi k$. -/
@[simp, grind =]
theorem wrapAngle_add_two_pi_mul_angleLift (φ : ℝ) :
    wrapAngle φ + (angleLift φ : ℝ) * (2 * Real.pi) = φ := by
  simp [wrapAngle, angleLift]

theorem sub_wrapAngle_eq_two_pi_mul_angleLift (φ : ℝ) :
    φ - wrapAngle φ = (angleLift φ : ℝ) * (2 * Real.pi) := by
  linear_combination -(wrapAngle_add_two_pi_mul_angleLift φ)

@[simp, grind =]
theorem cos_wrapAngle (φ : ℝ) : Real.cos (wrapAngle φ) = Real.cos φ := by
  conv_rhs => rw [← wrapAngle_add_two_pi_mul_angleLift φ]
  simpa [mul_comm] using (Real.cos_add_int_mul_two_pi (wrapAngle φ) (angleLift φ)).symm

/-- An unwrapped angle has zero integer lift if and only if it already lies in $(-\pi, \pi]$. -/
@[simp, grind =]
theorem angleLift_eq_zero_iff {φ : ℝ} :
    angleLift φ = 0 ↔ φ ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [angleLift_def, toIocDiv_eq_iff]
  simp [show -Real.pi + 2 * Real.pi = Real.pi by ring]

@[simp, grind =]
theorem wrapAngle_eq_self_of_mem_Ioc {φ : ℝ} (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    wrapAngle φ = φ := by
  have hk : angleLift φ = 0 := angleLift_eq_zero_iff.mpr hφ
  have h := wrapAngle_add_two_pi_mul_angleLift φ
  rw [hk, Int.cast_zero, zero_mul, add_zero] at h
  exact h

/-- Oriented 3-cube coboundary $(\mathrm{d}\varphi)_{\mu\nu\rho}(x) =
  \partial_\mu \varphi_{\nu\rho}(x) - \partial_\nu \varphi_{\mu\rho}(x)
  + \partial_\rho \varphi_{\mu\nu}(x)$ on an additive commutative group `A`. -/
def cubeCoboundary {d : ℕ} {L : Fin d → ℕ} {A : Type*} [AddCommGroup A]
    (φ : TorusSite d L → FaceIdx d → A) (x : TorusSite d L) (c : CubeIdx d) : A :=
  let fνρ : FaceIdx d := ⟨(c.1.2.1, c.1.2.2), c.2.2⟩
  let fμρ : FaceIdx d := ⟨(c.1.1, c.1.2.2), lt_trans c.2.1 c.2.2⟩
  let fμν : FaceIdx d := ⟨(c.1.1, c.1.2.1), c.2.1⟩
  (φ (shift x c.1.1) fνρ - φ x fνρ) -
    (φ (shift x c.1.2.1) fμρ - φ x fμρ) +
    (φ (shift x c.1.2.2) fμν - φ x fμν)

theorem cubeCoboundary_def {d : ℕ} {L : Fin d → ℕ} {A : Type*} [AddCommGroup A]
    (φ : TorusSite d L → FaceIdx d → A) (x : TorusSite d L) (c : CubeIdx d) :
    cubeCoboundary φ x c =
      (φ (shift x c.1.1) ⟨(c.1.2.1, c.1.2.2), c.2.2⟩ - φ x ⟨(c.1.2.1, c.1.2.2), c.2.2⟩) -
        (φ (shift x c.1.2.1) ⟨(c.1.1, c.1.2.2), lt_trans c.2.1 c.2.2⟩ -
          φ x ⟨(c.1.1, c.1.2.2), lt_trans c.2.1 c.2.2⟩) +
        (φ (shift x c.1.2.2) ⟨(c.1.1, c.1.2.1), c.2.1⟩ -
          φ x ⟨(c.1.1, c.1.2.1), c.2.1⟩) := by rfl

/-- Sum of 2-cochain face values over the two-torus slice in plane `f` passing through `x₀`. -/
def planeFluxSum {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] {A : Type*} [AddCommMonoid A]
    (φ : TorusSite d L → FaceIdx d → A) (x₀ : TorusSite d L) (f : FaceIdx d) : A :=
  ∑ a : ZMod (L f.1.1), ∑ b : ZMod (L f.1.2),
    φ (Function.update (Function.update x₀ f.1.1 a) f.1.2 b) f

theorem planeFluxSum_def {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] {A : Type*} [AddCommMonoid A]
    (φ : TorusSite d L → FaceIdx d → A) (x₀ : TorusSite d L) (f : FaceIdx d) :
    planeFluxSum φ x₀ f =
      ∑ a : ZMod (L f.1.1), ∑ b : ZMod (L f.1.2),
        φ (Function.update (Function.update x₀ f.1.1 a) f.1.2 b) f := by rfl

end Papers.arxiv_2609_35722
