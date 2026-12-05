module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang,
   "Visibility-Region Coupling in XL-MIMO AGV Fleets: Triple-Role Modeling and Masked
   Beamforming", arXiv:2607.11781 (v1), https://arxiv.org/abs/2607.11781. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# VR-Coupled Near-Field Channel Model and Triple-Role AGV Coupling

This module formalizes **Section II-A** and **Section II-B** ("System Model and Triple-Role
Coupling", Equations (1)–(6)) of Changhao He and Xiaojuan Zhang, *"Visibility-Region Coupling in
XL-MIMO AGV Fleets: Triple-Role Modeling and Masked Beamforming"* (`arXiv:2607.11781v1`).
Section II-C (received signal, SINR, achievable rate, and transmit-power budget, Equations (7)–(8))
is formalized in `Papers.«arxiv-2607.11781».SignalModel`.

A modular extremely large-scale MIMO (XL-MIMO) base station (BS) with `M = S * M_s` antennas,
partitioned into `S` sub-arrays (`Fin S`) of `M_s` elements each (`Fin M_s`), serves `K`
single-antenna automated guided vehicles (AGVs, `Fin K`) on the downlink. Each AGV simultaneously
acts as:
1. a communication **user** receiving downlink data symbols via its beamformer,
2. a metallic **scatterer** generating dynamic NLoS reflection paths for neighboring AGVs, and
3. a physical **blocker** shadowing dominant sub-array propagation paths to neighboring AGVs.

## Main declarations

- `IsBinaryIndicator`: predicate asserting that a `{0, 1}`-valued indicator matrix takes values in
  `{0, 1}`.
- `visibilityRegion`: the visibility region `𝒱_k = {s : δ_{k,s} = 1}` of AGV `k` (Section II-A).
- `subarrayAntennas`: the antenna index set `ℳ_s = {s} × Fin M_s` of sub-array `s`.
- `embedSubarray` / `extractSubarray`: canonical block embedding and extraction between a single
  sub-array `EuclideanSpace ℂ (Fin M_s)` and the full modular array
  `EuclideanSpace ℂ (Fin S × Fin M_s)`.
- `nearFieldSteeringVec`: spherical-wavefront near-field array response `a_s(p_k)` (Equation (3)).
- `ricianSubarrayChannel`: near-field Rician sub-array channel `h_{k,s}` (Equation (2)).
- `aggregateChannel`: VR-weighted aggregate channel `h_k = ∑_{s=1}^S δ_{k,s} h_{k,s}`
  (Equation (1)).
- `containerNLoS`, `agvScatteringNLoS`, `tripleRoleNLoS`: decomposition of the NLoS channel into
  static container reflections and dynamic AGV-body scattering (Equation (4)).
- `coupledVRIndicator`, `coupledVisibilityRegion`: fleet-coupled VR indicator
  `δ_{k,s} = δ_{k,s}^C ∏_{j ≠ k} (1 - b_{k,s,j})` and resulting coupled VR map `𝒱_k`
  (Equations (5)–(6)).
-/

public section

namespace Papers.arxiv_2607_11781

open scoped Real InnerProductSpace ComplexConjugate
open Finset

/-! ## Section II-A: Modular Array Geometry and Visibility Regions -/

/-- A real-valued indicator family on `α → β` is binary if every entry belongs to `{0, 1}`. -/
def IsBinaryIndicator {α β : Type*} (δ : α → β → ℝ) : Prop :=
  ∀ a b, δ a b = 0 ∨ δ a b = 1

@[simp]
theorem isBinaryIndicator_iff {α β : Type*} {δ : α → β → ℝ} :
    IsBinaryIndicator δ ↔ ∀ a b, δ a b = 0 ∨ δ a b = 1 :=
  Iff.rfl

theorem IsBinaryIndicator.nonneg {α β : Type*} {δ : α → β → ℝ}
    (hδ : IsBinaryIndicator δ) (a : α) (b : β) : 0 ≤ δ a b := by
  rcases hδ a b with h | h <;> linarith

theorem IsBinaryIndicator.le_one {α β : Type*} {δ : α → β → ℝ}
    (hδ : IsBinaryIndicator δ) (a : α) (b : β) : δ a b ≤ 1 := by
  rcases hδ a b with h | h <;> linarith

theorem IsBinaryIndicator.sq_eq_self {α β : Type*} {δ : α → β → ℝ}
    (hδ : IsBinaryIndicator δ) (a : α) (b : β) : (δ a b) ^ 2 = δ a b := by
  rcases hδ a b with h | h <;> simp [h]

theorem IsBinaryIndicator.eq_zero_iff_ne_one {α β : Type*} {δ : α → β → ℝ}
    (hδ : IsBinaryIndicator δ) (a : α) (b : β) : δ a b = 0 ↔ δ a b ≠ 1 := by
  rcases hδ a b with h | h <;> simp [h]

theorem IsBinaryIndicator.eq_one_iff_ne_zero {α β : Type*} {δ : α → β → ℝ}
    (hδ : IsBinaryIndicator δ) (a : α) (b : β) : δ a b = 1 ↔ δ a b ≠ 0 := by
  rcases hδ a b with h | h <;> simp [h]

/-- The visibility region `𝒱_k = {s : δ_{k,s} = 1}` of AGV `k` (Section II-A). -/
noncomputable def visibilityRegion {K S : ℕ} (δ : Fin K → Fin S → ℝ) (k : Fin K) :
    Finset (Fin S) :=
  univ.filter fun s => δ k s = 1

@[simp]
theorem mem_visibilityRegion {K S : ℕ} (δ : Fin K → Fin S → ℝ) (k : Fin K) (s : Fin S) :
    s ∈ visibilityRegion δ k ↔ δ k s = 1 := by
  simp [visibilityRegion]

theorem notMem_visibilityRegion_iff_eq_zero {K S : ℕ} {δ : Fin K → Fin S → ℝ}
    (hδ : IsBinaryIndicator δ) (k : Fin K) (s : Fin S) :
    s ∉ visibilityRegion δ k ↔ δ k s = 0 := by
  rw [mem_visibilityRegion, ← ne_eq, ← hδ.eq_zero_iff_ne_one]

/-- The antenna element index set `ℳ_s = {(s, m) : m ∈ Fin M_s}` belonging to sub-array `s`. -/
def subarrayAntennas {S M_s : ℕ} (s : Fin S) : Finset (Fin S × Fin M_s) :=
  univ.filter fun sm => sm.1 = s

@[simp]
theorem mem_subarrayAntennas {S M_s : ℕ} (s : Fin S) (sm : Fin S × Fin M_s) :
    sm ∈ subarrayAntennas s ↔ sm.1 = s := by
  simp [subarrayAntennas]

@[simp]
theorem card_subarrayAntennas {S M_s : ℕ} (s : Fin S) :
    (subarrayAntennas (M_s := M_s) s).card = M_s := by
  have hbij : subarrayAntennas (M_s := M_s) s =
      univ.map ⟨fun m : Fin M_s => (s, m), fun a b h => Prod.mk.inj h |>.2⟩ := by
    ext ⟨s', m⟩
    simp only [mem_subarrayAntennas, mem_map, mem_univ, true_and]
    constructor
    · intro h
      exact ⟨m, by rw [h]; rfl⟩
    · rintro ⟨a, ha⟩
      exact (Prod.mk.inj ha).1.symm
  rw [hbij, card_map, card_fin]

theorem disjoint_subarrayAntennas {S M_s : ℕ} {s₁ s₂ : Fin S} (hne : s₁ ≠ s₂) :
    Disjoint (subarrayAntennas (M_s := M_s) s₁) (subarrayAntennas (M_s := M_s) s₂) := by
  rw [Finset.disjoint_left]
  intro sm h₁ h₂
  rw [mem_subarrayAntennas] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

/-- Embed a sub-array vector `v ∈ ℂ^{M_s}` into the `s`-th sub-array block of the full modular
array `ℂ^{S × M_s}`. -/
noncomputable def embedSubarray {S M_s : ℕ} (s : Fin S)
    (v : EuclideanSpace ℂ (Fin M_s)) : EuclideanSpace ℂ (Fin S × Fin M_s) :=
  WithLp.toLp 2 fun sm : Fin S × Fin M_s => if sm.1 = s then v sm.2 else 0

@[simp]
theorem embedSubarray_apply {S M_s : ℕ} (s : Fin S)
    (v : EuclideanSpace ℂ (Fin M_s)) (sm : Fin S × Fin M_s) :
    embedSubarray s v sm = if sm.1 = s then v sm.2 else 0 :=
  by rfl

theorem embedSubarray_apply_same {S M_s : ℕ} (s : Fin S)
    (v : EuclideanSpace ℂ (Fin M_s)) (m : Fin M_s) :
    embedSubarray s v (s, m) = v m := by
  simp [embedSubarray]

theorem embedSubarray_apply_ne {S M_s : ℕ} {s s' : Fin S} (hne : s' ≠ s)
    (v : EuclideanSpace ℂ (Fin M_s)) (m : Fin M_s) :
    embedSubarray s v (s', m) = 0 := by
  simp [embedSubarray, hne]

/-- Extract the `s`-th sub-array block `ℂ^{M_s}` from a full-array vector in `ℂ^{S × M_s}`. -/
noncomputable def extractSubarray {S M_s : ℕ} (s : Fin S)
    (w : EuclideanSpace ℂ (Fin S × Fin M_s)) : EuclideanSpace ℂ (Fin M_s) :=
  WithLp.toLp 2 fun m : Fin M_s => w (s, m)

@[simp]
theorem extractSubarray_apply {S M_s : ℕ} (s : Fin S)
    (w : EuclideanSpace ℂ (Fin S × Fin M_s)) (m : Fin M_s) :
    extractSubarray s w m = w (s, m) :=
  by rfl

@[simp]
theorem extractSubarray_embedSubarray_same {S M_s : ℕ} (s : Fin S)
    (v : EuclideanSpace ℂ (Fin M_s)) :
    extractSubarray s (embedSubarray s v) = v := by
  ext m
  simp

/-! ## Section II-A: Near-Field Steering Vector, Rician Channel, and Aggregate Channel -/

/-- **Equation (3)** (`\label{eq:steering}`): Near-field spherical-wavefront steering vector
`[a_s(p_k)]_m = exp(-j (2π / λ) (‖p_k - u_{s,m}‖ - ‖p_k - u_{s,0}‖))`
for AGV position `p ∈ ℝ³`, sub-array element positions `u_s : Fin M_s → ℝ³`,
sub-array phase-reference center `u_s0 ∈ ℝ³`, and carrier wavelength `wavelength : ℝ`. -/
noncomputable def nearFieldSteeringVec {M_s : ℕ}
    (u_s : Fin M_s → EuclideanSpace ℝ (Fin 3))
    (u_s0 : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin M_s) :=
  WithLp.toLp 2 fun m : Fin M_s =>
    Complex.exp (-Complex.I * ((2 * Real.pi / wavelength *
      (‖p - u_s m‖ - ‖p - u_s0‖) : ℝ) : ℂ))

theorem nearFieldSteeringVec_apply {M_s : ℕ}
    (u_s : Fin M_s → EuclideanSpace ℝ (Fin 3))
    (u_s0 : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (m : Fin M_s) :
    nearFieldSteeringVec u_s u_s0 wavelength p m =
      Complex.exp (-Complex.I * ((2 * Real.pi / wavelength *
        (‖p - u_s m‖ - ‖p - u_s0‖) : ℝ) : ℂ)) :=
  by rfl

/-- Each entry of the near-field steering vector (Equation (3)) has unit complex modulus. -/
@[simp]
theorem norm_nearFieldSteeringVec_apply {M_s : ℕ}
    (u_s : Fin M_s → EuclideanSpace ℝ (Fin 3))
    (u_s0 : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (m : Fin M_s) :
    ‖nearFieldSteeringVec u_s u_s0 wavelength p m‖ = 1 := by
  rw [nearFieldSteeringVec_apply]
  have hrew : -Complex.I * ((2 * Real.pi / wavelength *
      (‖p - u_s m‖ - ‖p - u_s0‖) : ℝ) : ℂ) =
      ((-(2 * Real.pi / wavelength * (‖p - u_s m‖ - ‖p - u_s0‖)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I _

/-- At any antenna element coinciding with the phase-reference center `u_{s,0}`, the steering
vector entry equals `1`. -/
theorem nearFieldSteeringVec_apply_of_eq_ref {M_s : ℕ}
    (u_s : Fin M_s → EuclideanSpace ℝ (Fin 3))
    (u_s0 : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) {m : Fin M_s} (hm : u_s m = u_s0) :
    nearFieldSteeringVec u_s u_s0 wavelength p m = 1 := by
  simp [nearFieldSteeringVec_apply, hm]

/-- The squared Euclidean norm of the near-field steering vector `a_s(p_k)` equals the number of
sub-array elements `M_s`. -/
theorem norm_sq_nearFieldSteeringVec {M_s : ℕ}
    (u_s : Fin M_s → EuclideanSpace ℝ (Fin 3))
    (u_s0 : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ‖nearFieldSteeringVec u_s u_s0 wavelength p‖ ^ 2 = (M_s : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  change (∑ m : Fin M_s, ‖nearFieldSteeringVec u_s u_s0 wavelength p m‖ ^ 2) = (M_s : ℝ)
  simp

/-- **Equation (2)** (`\label{eq:rician}`): Near-field Rician channel vector for sub-array `s` and
AGV `k`:
`h_{k,s} = √β_{k,s} (√(κ_{k,s} / (κ_{k,s} + 1)) a_s(p_k) + √(1 / (κ_{k,s} + 1)) h_{k,s}^{NLoS})`. -/
noncomputable def ricianSubarrayChannel {M_s : ℕ}
    (β_ks κ_ks : ℝ)
    (a_ks h_nlos : EuclideanSpace ℂ (Fin M_s)) : EuclideanSpace ℂ (Fin M_s) :=
  ((√β_ks : ℝ) : ℂ) •
    ((((√(κ_ks / (κ_ks + 1)) : ℝ) : ℂ) • a_ks) +
     (((√(1 / (κ_ks + 1)) : ℝ) : ℂ) • h_nlos))

theorem ricianSubarrayChannel_def {M_s : ℕ}
    (β_ks κ_ks : ℝ)
    (a_ks h_nlos : EuclideanSpace ℂ (Fin M_s)) :
    ricianSubarrayChannel β_ks κ_ks a_ks h_nlos =
      ((√β_ks : ℝ) : ℂ) •
        ((((√(κ_ks / (κ_ks + 1)) : ℝ) : ℂ) • a_ks) +
         (((√(1 / (κ_ks + 1)) : ℝ) : ℂ) • h_nlos)) :=
  by rfl

@[simp]
theorem ricianSubarrayChannel_apply {M_s : ℕ}
    (β_ks κ_ks : ℝ)
    (a_ks h_nlos : EuclideanSpace ℂ (Fin M_s)) (m : Fin M_s) :
    ricianSubarrayChannel β_ks κ_ks a_ks h_nlos m =
      ((√β_ks : ℝ) : ℂ) *
        ((((√(κ_ks / (κ_ks + 1)) : ℝ) : ℂ) * a_ks m) +
         (((√(1 / (κ_ks + 1)) : ℝ) : ℂ) * h_nlos m)) :=
  by rfl

/-- The Rician LoS and NLoS power-splitting weights sum in quadrature to `1` whenever `κ ≥ 0`. -/
theorem rician_weights_sq_sum_eq_one {κ : ℝ} (hκ : 0 ≤ κ) :
    (√(κ / (κ + 1))) ^ 2 + (√(1 / (κ + 1))) ^ 2 = 1 := by
  have hpos : 0 < κ + 1 := by linarith
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

/-- When the Rician factor vanishes (`κ_{k,s} = 0`), the Rician channel (Equation (2)) reduces to
the pure NLoS channel `√β_{k,s} h_{k,s}^{NLoS}`. -/
@[simp]
theorem ricianSubarrayChannel_zero_kappa {M_s : ℕ}
    (β_ks : ℝ) (a_ks h_nlos : EuclideanSpace ℂ (Fin M_s)) :
    ricianSubarrayChannel β_ks 0 a_ks h_nlos = ((√β_ks : ℝ) : ℂ) • h_nlos := by
  simp [ricianSubarrayChannel]

/-- When the path gain vanishes (`β_{k,s} = 0`), the Rician sub-array channel is zero. -/
@[simp]
theorem ricianSubarrayChannel_zero_beta {M_s : ℕ}
    (κ_ks : ℝ) (a_ks h_nlos : EuclideanSpace ℂ (Fin M_s)) :
    ricianSubarrayChannel 0 κ_ks a_ks h_nlos = 0 := by
  simp [ricianSubarrayChannel]

/-- **Equation (1)**: Aggregate VR-weighted near-field channel
`h_k = ∑_{s=1}^S δ_{k,s} h_{k,s}` in `EuclideanSpace ℂ (Fin S × Fin M_s)`, where each sub-array
block `h_{k,s} ∈ ℂ^{M_s}` is embedded into its corresponding antenna block `ℳ_s`. -/
noncomputable def aggregateChannel {K S M_s : ℕ}
    (δ : Fin K → Fin S → ℝ)
    (h_sub : Fin K → Fin S → EuclideanSpace ℂ (Fin M_s))
    (k : Fin K) : EuclideanSpace ℂ (Fin S × Fin M_s) :=
  WithLp.toLp 2 fun sm : Fin S × Fin M_s => ((δ k sm.1 : ℝ) : ℂ) * h_sub k sm.1 sm.2

/-- Evaluating the aggregate channel `h_k` at antenna `(s, m)` yields `δ_{k,s} [h_{k,s}]_m`. -/
@[simp]
theorem aggregateChannel_apply {K S M_s : ℕ}
    (δ : Fin K → Fin S → ℝ)
    (h_sub : Fin K → Fin S → EuclideanSpace ℂ (Fin M_s))
    (k : Fin K) (sm : Fin S × Fin M_s) :
    aggregateChannel δ h_sub k sm = ((δ k sm.1 : ℝ) : ℂ) * h_sub k sm.1 sm.2 :=
  by rfl

/-- The aggregate channel `h_k` equals the sum over all sub-arrays `s` of `δ_{k,s}` times the
embedded sub-array channel `embedSubarray s (h_sub k s)` (Equation (1)). -/
theorem aggregateChannel_eq_sum_subarrays {K S M_s : ℕ}
    (δ : Fin K → Fin S → ℝ)
    (h_sub : Fin K → Fin S → EuclideanSpace ℂ (Fin M_s))
    (k : Fin K) :
    aggregateChannel δ h_sub k =
      ∑ s : Fin S, ((δ k s : ℝ) : ℂ) • embedSubarray s (h_sub k s) := by
  apply WithLp.ofLp_injective
  ext ⟨s, m⟩
  rw [aggregateChannel_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single s]
  · simp [embedSubarray]
  · intro s' _ hs'
    simp [embedSubarray, Ne.symm hs']
  · intro hs
    exact False.elim (hs (mem_univ s))

/-- Under binary VR indicators `δ_{k,s} ∈ {0, 1}`, the aggregate channel sum in Equation (1)
reduces to the sum over the visibility region `𝒱_k = {s : δ_{k,s} = 1}`. -/
theorem aggregateChannel_eq_sum_visibilityRegion {K S M_s : ℕ}
    {δ : Fin K → Fin S → ℝ} (hδ : IsBinaryIndicator δ)
    (h_sub : Fin K → Fin S → EuclideanSpace ℂ (Fin M_s)) (k : Fin K) :
    aggregateChannel δ h_sub k =
      ∑ s ∈ visibilityRegion δ k, embedSubarray s (h_sub k s) := by
  apply WithLp.ofLp_injective
  ext ⟨s, m⟩
  rw [aggregateChannel_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rcases hδ k s with h0 | h1
  · simp only [h0, Complex.ofReal_zero, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro s' hs'
    rw [mem_visibilityRegion] at hs'
    have hne : s ≠ s' := by
      intro hEq
      subst hEq
      linarith
    simp [embedSubarray, hne]
  · simp only [h1, Complex.ofReal_one, one_mul]
    symm
    rw [Finset.sum_eq_single s]
    · simp [embedSubarray]
    · intro s' _ hs'
      simp [embedSubarray, Ne.symm hs']
    · intro hs
      exfalso
      apply hs
      rwa [mem_visibilityRegion]

/-! ## Section II-B: Triple-Role VR Coupling (Static/Dynamic NLoS and VR Blocking) -/

/-- Static container-reflection component of the NLoS channel (first sum in **Equation (4)**,
`\label{eq:nlos}`): `∑_{ℓ=1}^{L_{k,s}^C} g_{k,s,ℓ}^C a_s(q_{k,s,ℓ}^C)`. -/
noncomputable def containerNLoS {M_s : ℕ}
    (u_s : Fin M_s → EuclideanSpace ℝ (Fin 3))
    (u_s0 : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (L_C : ℕ)
    (g_C : Fin L_C → ℂ)
    (q_C : Fin L_C → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin M_s) :=
  ∑ ℓ : Fin L_C, g_C ℓ • nearFieldSteeringVec u_s u_s0 wavelength (q_C ℓ)

theorem containerNLoS_def {M_s : ℕ}
    (u_s : Fin M_s → EuclideanSpace ℝ (Fin 3))
    (u_s0 : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (L_C : ℕ)
    (g_C : Fin L_C → ℂ)
    (q_C : Fin L_C → EuclideanSpace ℝ (Fin 3)) :
    containerNLoS u_s u_s0 wavelength L_C g_C q_C =
      ∑ ℓ : Fin L_C, g_C ℓ • nearFieldSteeringVec u_s u_s0 wavelength (q_C ℓ) :=
  by rfl

/-- Dynamic AGV-body scattering component of the NLoS channel (second sum in **Equation (4)**,
`\label{eq:nlos}`): `∑_{j ≠ k} ∑_{ℓ=1}^{L_{k,s,j}^A} g_{k,s,j,ℓ}^A a_s(q_{k,s,j,ℓ}^A)`. -/
noncomputable def agvScatteringNLoS {K M_s : ℕ}
    (u_s : Fin M_s → EuclideanSpace ℝ (Fin 3))
    (u_s0 : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (k : Fin K)
    (L_A : Fin K → ℕ)
    (g_A : (j : Fin K) → Fin (L_A j) → ℂ)
    (q_A : (j : Fin K) → Fin (L_A j) → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℂ (Fin M_s) :=
  ∑ j ∈ univ.erase k,
    ∑ ℓ : Fin (L_A j), g_A j ℓ • nearFieldSteeringVec u_s u_s0 wavelength (q_A j ℓ)

theorem agvScatteringNLoS_def {K M_s : ℕ}
    (u_s : Fin M_s → EuclideanSpace ℝ (Fin 3))
    (u_s0 : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (k : Fin K)
    (L_A : Fin K → ℕ)
    (g_A : (j : Fin K) → Fin (L_A j) → ℂ)
    (q_A : (j : Fin K) → Fin (L_A j) → EuclideanSpace ℝ (Fin 3)) :
    agvScatteringNLoS u_s u_s0 wavelength k L_A g_A q_A =
      ∑ j ∈ univ.erase k,
        ∑ ℓ : Fin (L_A j), g_A j ℓ • nearFieldSteeringVec u_s u_s0 wavelength (q_A j ℓ) :=
  by rfl

/-- **Equation (4)** (`\label{eq:nlos}`): Total NLoS sub-array channel `h_{k,s}^{NLoS}` combining
static container reflections and dynamic AGV-body scattering. -/
noncomputable def tripleRoleNLoS {K M_s : ℕ}
    (u_s : Fin M_s → EuclideanSpace ℝ (Fin 3))
    (u_s0 : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (k : Fin K)
    (L_C : ℕ)
    (g_C : Fin L_C → ℂ)
    (q_C : Fin L_C → EuclideanSpace ℝ (Fin 3))
    (L_A : Fin K → ℕ)
    (g_A : (j : Fin K) → Fin (L_A j) → ℂ)
    (q_A : (j : Fin K) → Fin (L_A j) → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℂ (Fin M_s) :=
  containerNLoS u_s u_s0 wavelength L_C g_C q_C +
    agvScatteringNLoS u_s u_s0 wavelength k L_A g_A q_A

theorem tripleRoleNLoS_def {K M_s : ℕ}
    (u_s : Fin M_s → EuclideanSpace ℝ (Fin 3))
    (u_s0 : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (k : Fin K)
    (L_C : ℕ)
    (g_C : Fin L_C → ℂ)
    (q_C : Fin L_C → EuclideanSpace ℝ (Fin 3))
    (L_A : Fin K → ℕ)
    (g_A : (j : Fin K) → Fin (L_A j) → ℂ)
    (q_A : (j : Fin K) → Fin (L_A j) → EuclideanSpace ℝ (Fin 3)) :
    tripleRoleNLoS u_s u_s0 wavelength k L_C g_C q_C L_A g_A q_A =
      containerNLoS u_s u_s0 wavelength L_C g_C q_C +
        agvScatteringNLoS u_s u_s0 wavelength k L_A g_A q_A :=
  by rfl

/-- As noted after Equation (4) (Section II-B, line 196), AGV-induced scattering paths disappear
when `L_{k,s,j}^A = 0` for all neighboring AGVs `j ≠ k`, reducing `h_{k,s}^{NLoS}` to the
static container reflection term. -/
theorem agvScatteringNLoS_eq_zero_of_no_paths {K M_s : ℕ}
    (u_s : Fin M_s → EuclideanSpace ℝ (Fin 3))
    (u_s0 : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (k : Fin K)
    (L_A : Fin K → ℕ)
    (hL : ∀ j ≠ k, L_A j = 0)
    (g_A : (j : Fin K) → Fin (L_A j) → ℂ)
    (q_A : (j : Fin K) → Fin (L_A j) → EuclideanSpace ℝ (Fin 3)) :
    agvScatteringNLoS u_s u_s0 wavelength k L_A g_A q_A = 0 := by
  unfold agvScatteringNLoS
  apply Finset.sum_eq_zero
  intro j hj
  have hjk : j ≠ k := (mem_erase.mp hj).1
  have h0 : L_A j = 0 := hL j hjk
  apply Finset.sum_eq_zero
  intro ℓ _
  exact Fin.elim0 (h0 ▸ ℓ)

theorem tripleRoleNLoS_eq_containerNLoS_of_no_agv_paths {K M_s : ℕ}
    (u_s : Fin M_s → EuclideanSpace ℝ (Fin 3))
    (u_s0 : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (k : Fin K)
    (L_C : ℕ)
    (g_C : Fin L_C → ℂ)
    (q_C : Fin L_C → EuclideanSpace ℝ (Fin 3))
    (L_A : Fin K → ℕ)
    (hL : ∀ j ≠ k, L_A j = 0)
    (g_A : (j : Fin K) → Fin (L_A j) → ℂ)
    (q_A : (j : Fin K) → Fin (L_A j) → EuclideanSpace ℝ (Fin 3)) :
    tripleRoleNLoS u_s u_s0 wavelength k L_C g_C q_C L_A g_A q_A =
      containerNLoS u_s u_s0 wavelength L_C g_C q_C := by
  rw [tripleRoleNLoS, agvScatteringNLoS_eq_zero_of_no_paths _ _ _ _ _ hL, add_zero]

/-- **Equation (5)** (`\label{eq:blocking}`): Coupled visibility-region indicator under AGV
blocking:
`δ_{k,s} = δ_{k,s}^C · ∏_{j ≠ k} (1 - b_{k,s,j})`,
where `δ_{k,s}^C ∈ {0, 1}` is the container-only VR indicator and `b_{k,s,j} ∈ {0, 1}` indicates
whether AGV `j` blocks the dominant path between sub-array `s` and AGV `k`. -/
def coupledVRIndicator {K S : ℕ}
    (δ_C : Fin K → Fin S → ℝ)
    (b : Fin K → Fin S → Fin K → ℝ)
    (k : Fin K) (s : Fin S) : ℝ :=
  δ_C k s * ∏ j ∈ univ.erase k, (1 - b k s j)

theorem coupledVRIndicator_def {K S : ℕ}
    (δ_C : Fin K → Fin S → ℝ)
    (b : Fin K → Fin S → Fin K → ℝ)
    (k : Fin K) (s : Fin S) :
    coupledVRIndicator δ_C b k s = δ_C k s * ∏ j ∈ univ.erase k, (1 - b k s j) :=
  by rfl

/-- **Equation (6)** (`\label{eq:vr-coupled}`): Fleet-coupled visibility region
`𝒱_k = {s : δ_{k,s} = 1}` induced by container VR indicators `δ_C` and inter-AGV blocking `b`. -/
noncomputable def coupledVisibilityRegion {K S : ℕ}
    (δ_C : Fin K → Fin S → ℝ)
    (b : Fin K → Fin S → Fin K → ℝ)
    (k : Fin K) : Finset (Fin S) :=
  visibilityRegion (coupledVRIndicator δ_C b) k

theorem coupledVisibilityRegion_def {K S : ℕ}
    (δ_C : Fin K → Fin S → ℝ)
    (b : Fin K → Fin S → Fin K → ℝ)
    (k : Fin K) :
    coupledVisibilityRegion δ_C b k = visibilityRegion (coupledVRIndicator δ_C b) k :=
  by rfl

@[simp]
theorem mem_coupledVisibilityRegion {K S : ℕ}
    (δ_C : Fin K → Fin S → ℝ)
    (b : Fin K → Fin S → Fin K → ℝ)
    (k : Fin K) (s : Fin S) :
    s ∈ coupledVisibilityRegion δ_C b k ↔ coupledVRIndicator δ_C b k s = 1 :=
  mem_visibilityRegion _ _ _

/-- If the container VR indicator `δ_C` and the inter-AGV blocking indicators `b k s j` are binary
(`∈ {0, 1}`), then the coupled VR indicator `δ_{k,s}` (Equation (5)) is also binary (`∈ {0, 1}`). -/
theorem isBinaryIndicator_coupledVRIndicator {K S : ℕ}
    {δ_C : Fin K → Fin S → ℝ}
    {b : Fin K → Fin S → Fin K → ℝ}
    (hδC : IsBinaryIndicator δ_C)
    (hb : ∀ k s j, b k s j = 0 ∨ b k s j = 1) :
    IsBinaryIndicator (coupledVRIndicator δ_C b) := by
  intro k s
  unfold coupledVRIndicator
  have hprod : (∏ j ∈ univ.erase k, (1 - b k s j)) = 0 ∨
      (∏ j ∈ univ.erase k, (1 - b k s j)) = 1 := by
    induction (univ.erase k) using Finset.induction_on with
    | empty =>
      right
      simp
    | @insert j t hj ih =>
      rw [Finset.prod_insert hj]
      rcases hb k s j with h | h <;> rcases ih with ih | ih <;> simp [h, ih]
  rcases hδC k s with hc | hc <;> rcases hprod with hp | hp <;> simp [hc, hp]

/-- Exact characterization of visibility under the blocking model (Equation (5)): for binary
indicators `δ_C` and `b`, sub-array `s` is visible to AGV `k` (`δ_{k,s} = 1`) if and only if it is
visible under the static container topology (`δ_{k,s}^C = 1`) and unblocked by every other AGV
(`∀ j ≠ k, b_{k,s,j} = 0`). -/
theorem coupledVRIndicator_eq_one_iff {K S : ℕ}
    {δ_C : Fin K → Fin S → ℝ}
    {b : Fin K → Fin S → Fin K → ℝ}
    (hδC : IsBinaryIndicator δ_C)
    (hb : ∀ k s j, b k s j = 0 ∨ b k s j = 1)
    (k : Fin K) (s : Fin S) :
    coupledVRIndicator δ_C b k s = 1 ↔
      δ_C k s = 1 ∧ ∀ j ≠ k, b k s j = 0 := by
  unfold coupledVRIndicator
  constructor
  · intro h
    have hc1 : δ_C k s = 1 := by
      rcases hδC k s with hc0 | hc1
      · rw [hc0, zero_mul] at h
        norm_num at h
      · exact hc1
    refine ⟨hc1, ?_⟩
    intro j hjk
    rcases hb k s j with hbj0 | hbj1
    · exact hbj0
    · exfalso
      have hjmem : j ∈ univ.erase k := mem_erase.mpr ⟨hjk, mem_univ j⟩
      have hprod0 : ∏ i ∈ univ.erase k, (1 - b k s i) = 0 :=
        Finset.prod_eq_zero hjmem (by simp [hbj1])
      rw [hprod0, mul_zero] at h
      norm_num at h
  · rintro ⟨hc1, hno⟩
    rw [hc1, one_mul]
    apply Finset.prod_eq_one
    intro j hj
    have hjk : j ≠ k := (mem_erase.mp hj).1
    simp [hno j hjk]

/-- Exact characterization of blockage under Equation (5): for binary indicators `δ_C` and `b`,
`δ_{k,s} = 0` if and only if sub-array `s` is blocked by containers (`δ_{k,s}^C = 0`) or by at
least one neighboring AGV (`∃ j ≠ k, b_{k,s,j} = 1`). -/
theorem coupledVRIndicator_eq_zero_iff {K S : ℕ}
    {δ_C : Fin K → Fin S → ℝ}
    {b : Fin K → Fin S → Fin K → ℝ}
    (hδC : IsBinaryIndicator δ_C)
    (hb : ∀ k s j, b k s j = 0 ∨ b k s j = 1)
    (k : Fin K) (s : Fin S) :
    coupledVRIndicator δ_C b k s = 0 ↔
      δ_C k s = 0 ∨ ∃ j ≠ k, b k s j = 1 := by
  have hbin := isBinaryIndicator_coupledVRIndicator hδC hb
  rw [hbin.eq_zero_iff_ne_one, ne_eq, coupledVRIndicator_eq_one_iff hδC hb, not_and_or]
  push Not
  rw [← hδC.eq_zero_iff_ne_one]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨j, hjk, hbj⟩
    rcases hb k s j with h0 | h1
    · exact False.elim (hbj h0)
    · exact ⟨j, hjk, h1⟩
  · rintro ⟨j, hjk, h1⟩
    exact ⟨j, hjk, by linarith⟩

/-- Inter-AGV blocking never enlarges visibility: `0 ≤ δ_{k,s} ≤ δ_{k,s}^C`. -/
theorem coupledVRIndicator_le_container {K S : ℕ}
    {δ_C : Fin K → Fin S → ℝ}
    {b : Fin K → Fin S → Fin K → ℝ}
    (hδC : IsBinaryIndicator δ_C)
    (hb : ∀ k s j, b k s j = 0 ∨ b k s j = 1)
    (k : Fin K) (s : Fin S) :
    coupledVRIndicator δ_C b k s ≤ δ_C k s := by
  have hbin := isBinaryIndicator_coupledVRIndicator hδC hb
  rcases hbin k s with h0 | h1
  · rw [h0]
    exact hδC.nonneg k s
  · rw [h1]
    have hc1 := ((coupledVRIndicator_eq_one_iff hδC hb k s).mp h1).1
    linarith

/-- Consequently, the fleet-coupled visibility region `𝒱_k` is always a subset of the static
container-only visibility region `𝒱_k^C = {s : δ_{k,s}^C = 1}`. -/
theorem coupledVisibilityRegion_subset_container {K S : ℕ}
    {δ_C : Fin K → Fin S → ℝ}
    {b : Fin K → Fin S → Fin K → ℝ}
    (hδC : IsBinaryIndicator δ_C)
    (hb : ∀ k s j, b k s j = 0 ∨ b k s j = 1)
    (k : Fin K) :
    coupledVisibilityRegion δ_C b k ⊆ visibilityRegion δ_C k := by
  intro s hs
  rw [coupledVisibilityRegion, mem_visibilityRegion,
    coupledVRIndicator_eq_one_iff hδC hb] at hs
  rw [mem_visibilityRegion]
  exact hs.1

/-- When no neighboring AGV blocks sub-array `s` for AGV `k` (`∀ j ≠ k, b_{k,s,j} = 0`), the
coupled VR indicator coincides with the static container-only indicator `δ_{k,s}^C`. -/
theorem coupledVRIndicator_eq_container_of_no_blocking {K S : ℕ}
    (δ_C : Fin K → Fin S → ℝ)
    (b : Fin K → Fin S → Fin K → ℝ)
    (k : Fin K) (s : Fin S)
    (hno : ∀ j ≠ k, b k s j = 0) :
    coupledVRIndicator δ_C b k s = δ_C k s := by
  unfold coupledVRIndicator
  have hprod : ∏ j ∈ univ.erase k, (1 - b k s j) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp [hno j (mem_erase.mp hj).1]
  rw [hprod, mul_one]

end Papers.arxiv_2607_11781
