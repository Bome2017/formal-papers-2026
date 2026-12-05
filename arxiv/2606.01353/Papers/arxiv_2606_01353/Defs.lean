module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Low-Subpacketization MIMO Coded Caching with Flexible Stream
   Allocation", arXiv:2606.01353 (v2), https://arxiv.org/abs/2606.01353. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MIMO Coded Caching System Model and Operating-Point Definitions

This module formalizes the system model (Section II) and core operating-point, subpacketization,
channel-genericity, and linear coded-caching scheme definitions (Section III) of
`arXiv:2606.01353v2`.

## Main declarations

- `Papers.arxiv_2606_01353.mimoReceivedSignal`: Complex MIMO broadcast channel output
  $\mathbf{y}_k(\mathcal{X}) = \mathbf{H}_k(\mathcal{X})\mathbf{x}(\mathcal{X}) +
  \mathbf{z}_k(\mathcal{X})$.
- `Papers.arxiv_2606_01353.receiveCombine`: Linear receive beamforming combiner
  $\mathbf{U}_k(\mathcal{X})^{\mathrm{H}} \mathbf{y}_k(\mathcal{X}) \in \mathbb{C}^\beta$.
- `Papers.arxiv_2606_01353.transmissionTime`, `totalDeliveryTime`, `symmetricRate`: Per-subset
  delivery duration $T(\mathcal{X}) = (\Theta R(\mathcal{X}))^{-1}$, total delivery duration
  $T_{\mathrm{total}}$, and symmetric delivery rate $R_{\mathrm{sym}} = K / T_{\mathrm{total}}$.
- `Papers.arxiv_2606_01353.IsLinearlyDecodablePoint`, `IsDivisibleOperatingPoint`,
  `IsFeasibleOperatingPoint`, `feasibleOperatingPoints`: Spatial dimension constraints, integer
  divisibility conditions, and finite feasible operating-point set $\mathcal{B}$.
- `Papers.arxiv_2606_01353.proposedSubpacketization`, `perTransmissionDoF`: Subpacketization
  level $\Theta(\Omega, \beta) = \beta \binom{K / (\Omega - t)}{t / (\Omega - t)}$ and
  per-transmission degrees of freedom $\Omega \times \beta$.
- `Papers.arxiv_2606_01353.IsGenericMimoChannel`: Full-row-rank general-position predicate for
  MIMO channel realizations $\mathbf{H}_k \in \mathbb{C}^{G \times L}$.
- `Papers.arxiv_2606_01353.LinearMimoCachingScheme`: Constructive linearly decodable MIMO coded
  caching scheme with uncoded cache placement, $\Omega$-user multicast scheduling, linear MIMO
  precoding and receive combining, cached side-information cancellation, $\beta$ uncached streams
  per active user per transmission, and full file recovery.

## Source correspondence

- Section II (`SystemModel_l.tex:1-18`): `mimoReceivedSignal` (eq. 1), `receiveCombine`,
  `transmissionTime`, `totalDeliveryTime`, `symmetricRate`.
- Section III (`Virtual_Decomposition_BC_MIMO.tex:18-38, 122-139, 281-284`):
  `IsLinearlyDecodablePoint` (`eq:ld_condition_clean_n`), `IsDivisibleOperatingPoint`
  (`eq:integer_conditions_n`), `proposedSubpacketization` (`eq:subpacketization_main`),
  `perTransmissionDoF`, `feasibleOperatingPoints`.
-/

public section

namespace Papers.arxiv_2606_01353

open scoped BigOperators Matrix

/-! ### Section II: MIMO Broadcast Channel and Symmetric Delivery Rate -/

/-- Received signal vector $\mathbf{y}_k(\mathcal{X}) = \mathbf{H}_k(\mathcal{X})\mathbf{x} +
\mathbf{z}_k(\mathcal{X}) \in \mathbb{C}^G$ at a $G$-antenna user served by an $L$-antenna base
station over complex channel matrix `H`. -/
noncomputable def mimoReceivedSignal {G L : ℕ} (H : Matrix (Fin G) (Fin L) ℂ)
    (x : Fin L → ℂ) (z : Fin G → ℂ) : Fin G → ℂ :=
  H *ᵥ x + z

lemma mimoReceivedSignal_def {G L : ℕ} (H : Matrix (Fin G) (Fin L) ℂ)
    (x : Fin L → ℂ) (z : Fin G → ℂ) :
    mimoReceivedSignal H x z = H *ᵥ x + z := by
  rfl

@[simp]
lemma mimoReceivedSignal_apply {G L : ℕ} (H : Matrix (Fin G) (Fin L) ℂ)
    (x : Fin L → ℂ) (z : Fin G → ℂ) (g : Fin G) :
    mimoReceivedSignal H x z g = (H *ᵥ x) g + z g := by
  rfl

@[simp]
lemma mimoReceivedSignal_zero_noise {G L : ℕ} (H : Matrix (Fin G) (Fin L) ℂ)
    (x : Fin L → ℂ) :
    mimoReceivedSignal H x 0 = H *ᵥ x := by
  simp [mimoReceivedSignal]

/-- Post-combining output $\mathbf{U}_k(\mathcal{X})^{\mathrm{H}} \mathbf{y}_k(\mathcal{X}) \in
\mathbb{C}^\beta$ produced when a user applies linear receive beamforming matrix
`U : Matrix (Fin G) (Fin β) ℂ` to extract $\beta$ spatial streams. -/
noncomputable def receiveCombine {G β : ℕ} (U : Matrix (Fin G) (Fin β) ℂ)
    (y : Fin G → ℂ) : Fin β → ℂ :=
  Uᴴ *ᵥ y

lemma receiveCombine_def {G β : ℕ} (U : Matrix (Fin G) (Fin β) ℂ) (y : Fin G → ℂ) :
    receiveCombine U y = Uᴴ *ᵥ y := by
  rfl

@[simp]
lemma receiveCombine_zero {G β : ℕ} (U : Matrix (Fin G) (Fin β) ℂ) :
    receiveCombine U 0 = 0 := by
  simp [receiveCombine]

@[simp]
lemma receiveCombine_add {G β : ℕ} (U : Matrix (Fin G) (Fin β) ℂ)
    (y₁ y₂ : Fin G → ℂ) :
    receiveCombine U (y₁ + y₂) = receiveCombine U y₁ + receiveCombine U y₂ := by
  simp [receiveCombine, Matrix.mulVec_add]

@[simp]
lemma receiveCombine_sub {G β : ℕ} (U : Matrix (Fin G) (Fin β) ℂ)
    (y₁ y₂ : Fin G → ℂ) :
    receiveCombine U (y₁ - y₂) = receiveCombine U y₁ - receiveCombine U y₂ := by
  simp [receiveCombine, Matrix.mulVec_sub]

/-- Linear receive combining separates the noiseless effective channel term
$(\mathbf{U}^{\mathrm{H}} \mathbf{H})\mathbf{x}$ from the projected noise term
$\mathbf{U}^{\mathrm{H}} \mathbf{z}$. -/
theorem receiveCombine_mimoReceivedSignal {G L β : ℕ} (U : Matrix (Fin G) (Fin β) ℂ)
    (H : Matrix (Fin G) (Fin L) ℂ) (x : Fin L → ℂ) (z : Fin G → ℂ) :
    receiveCombine U (mimoReceivedSignal H x z) = (Uᴴ * H) *ᵥ x + receiveCombine U z := by
  simp [mimoReceivedSignal, receiveCombine, Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-- Transmission time $T(\mathcal{X}) = (\Theta R(\mathcal{X}))^{-1}$ (in seconds) required to
deliver subpackets of size $1 / \Theta$ file at achievable max-min rate $R$ (files per second). -/
noncomputable def transmissionTime (Θ : ℕ) (R : ℝ) : ℝ :=
  1 / ((Θ : ℝ) * R)

lemma transmissionTime_def (Θ : ℕ) (R : ℝ) :
    transmissionTime Θ R = 1 / ((Θ : ℝ) * R) := by
  rfl

/-- Total delivery duration $T_{\mathrm{total}} = \sum_{\mathcal{X} \in \mathsf{X}}
T(\mathcal{X})$ across a finite schedule `S` of multicast transmissions. -/
noncomputable def totalDeliveryTime {ι : Type*} (S : Finset ι) (Θ : ℕ) (R : ι → ℝ) : ℝ :=
  ∑ s ∈ S, transmissionTime Θ (R s)

lemma totalDeliveryTime_def {ι : Type*} (S : Finset ι) (Θ : ℕ) (R : ι → ℝ) :
    totalDeliveryTime S Θ R = ∑ s ∈ S, transmissionTime Θ (R s) := by
  rfl

@[simp]
lemma totalDeliveryTime_empty {ι : Type*} (Θ : ℕ) (R : ι → ℝ) :
    totalDeliveryTime (∅ : Finset ι) Θ R = 0 := by
  simp [totalDeliveryTime]

/-- Symmetric delivery rate $R_{\mathrm{sym}} = K / T_{\mathrm{total}}$ (files per second) when
serving $K$ users over schedule `S`. -/
noncomputable def symmetricRate {ι : Type*} (K : ℕ) (S : Finset ι) (Θ : ℕ) (R : ι → ℝ) : ℝ :=
  (K : ℝ) / totalDeliveryTime S Θ R

lemma symmetricRate_def {ι : Type*} (K : ℕ) (S : Finset ι) (Θ : ℕ) (R : ι → ℝ) :
    symmetricRate K S Θ R = (K : ℝ) / totalDeliveryTime S Θ R := by
  rfl

/-- Positivity of `transmissionTime Θ R` under positive subpacketization and positive rate. -/
theorem transmissionTime_pos {Θ : ℕ} {R : ℝ} (hΘ : 1 ≤ Θ) (hR : 0 < R) :
    0 < transmissionTime Θ R := by
  have hΘ' : (0 : ℝ) < Θ := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hΘ
  unfold transmissionTime
  positivity

/-- Positivity of `totalDeliveryTime S Θ R` over a nonempty schedule of positive-rate
transmissions. -/
theorem totalDeliveryTime_pos {ι : Type*} {S : Finset ι} {Θ : ℕ} {R : ι → ℝ}
    (hS : S.Nonempty) (hΘ : 1 ≤ Θ) (hR : ∀ s ∈ S, 0 < R s) :
    0 < totalDeliveryTime S Θ R := by
  unfold totalDeliveryTime
  exact Finset.sum_pos (fun s hs ↦ transmissionTime_pos hΘ (hR s hs)) hS

/-- Positivity of `symmetricRate K S Θ R` when $K \ge 1$, the schedule is nonempty,
$\Theta \ge 1$, and all per-transmission rates are positive. -/
theorem symmetricRate_pos {ι : Type*} {K : ℕ} {S : Finset ι} {Θ : ℕ} {R : ι → ℝ}
    (hK : 1 ≤ K) (hS : S.Nonempty) (hΘ : 1 ≤ Θ) (hR : ∀ s ∈ S, 0 < R s) :
    0 < symmetricRate K S Θ R := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK
  exact div_pos hK' (totalDeliveryTime_pos hS hΘ hR)

/-- Closed-form symmetric rate $R_{\mathrm{sym}} = K \Theta r / |\mathsf{X}|$ when every scheduled
transmission achieves a common positive rate $r > 0$. -/
theorem symmetricRate_const {ι : Type*} {K : ℕ} {S : Finset ι} {Θ : ℕ} {r : ℝ}
    (hS : S.Nonempty) (hΘ : 1 ≤ Θ) (hr : 0 < r) :
    symmetricRate K S Θ (fun _ ↦ r) = (K : ℝ) * (Θ : ℝ) * r / (S.card : ℝ) := by
  have hΘ' : (Θ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hΘ))
  have hr' : r ≠ 0 := ne_of_gt hr
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simp only [symmetricRate, totalDeliveryTime, transmissionTime, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-! ### Section III: Operating-Point Feasibility, Subpacketization, and DoF -/

/-- Spatial multiplexing and linear decodability constraints (`eq:ld_condition_clean_n`) for a
pair of positive integers $(\Omega, \beta)$:
$t + 1 \le \Omega \le t + L$, $\beta \le G$, and $(\Omega - t)\beta \le L$. -/
def IsLinearlyDecodablePoint (t L G Ω β : ℕ) : Prop :=
  1 ≤ Ω ∧ 1 ≤ β ∧ t + 1 ≤ Ω ∧ Ω ≤ t + L ∧ β ≤ G ∧ (Ω - t) * β ≤ L

@[simp]
lemma isLinearlyDecodablePoint_iff (t L G Ω β : ℕ) :
    IsLinearlyDecodablePoint t L G Ω β ↔
      1 ≤ Ω ∧ 1 ≤ β ∧ t + 1 ≤ Ω ∧ Ω ≤ t + L ∧ β ≤ G ∧ (Ω - t) * β ≤ L :=
  Iff.rfl

/-- Integer divisibility conditions (`eq:integer_conditions_n`) for user-subset size $\Omega$:
$\Omega \ge t + 1$ together with $K / (\Omega - t) \in \mathbb{Z}_+$ and
$t / (\Omega - t) \in \mathbb{Z}_+$. -/
def IsDivisibleOperatingPoint (K t Ω : ℕ) : Prop :=
  t + 1 ≤ Ω ∧ (Ω - t) ∣ K ∧ (Ω - t) ∣ t ∧ 1 ≤ K / (Ω - t) ∧ 1 ≤ t / (Ω - t)

@[simp]
lemma isDivisibleOperatingPoint_iff (K t Ω : ℕ) :
    IsDivisibleOperatingPoint K t Ω ↔
      t + 1 ≤ Ω ∧ (Ω - t) ∣ K ∧ (Ω - t) ∣ t ∧ 1 ≤ K / (Ω - t) ∧ 1 ≤ t / (Ω - t) :=
  Iff.rfl

/-- Exact equivalence between `IsDivisibleOperatingPoint K t Ω` and the rational integrality
conditions $\frac{K}{\Omega - t} \in \mathbb{Z}_+$ and $\frac{t}{\Omega - t} \in \mathbb{Z}_+$ of
(`eq:integer_conditions_n`). -/
theorem isDivisibleOperatingPoint_iff_rat (K t Ω : ℕ) (hΩ : t + 1 ≤ Ω) :
    IsDivisibleOperatingPoint K t Ω ↔
      (∃ P : ℕ, 1 ≤ P ∧ (K : ℚ) / ((Ω : ℚ) - (t : ℚ)) = P) ∧
      (∃ s : ℕ, 1 ≤ s ∧ (t : ℚ) / ((Ω : ℚ) - (t : ℚ)) = s) := by
  set Δ : ℕ := Ω - t with hΔ_def
  have hΔ_pos : 0 < Δ := by omega
  have hΔ_q : ((Ω : ℚ) - (t : ℚ)) = (Δ : ℚ) := by
    rw [hΔ_def]
    exact_mod_cast (Nat.cast_sub (by omega : t ≤ Ω)).symm
  have hΔ_ne : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ_pos.ne'
  constructor
  · rintro ⟨_, ⟨P, hKP⟩, ⟨s, hts⟩, hP, hs⟩
    rw [← hΔ_def] at hKP hts hP hs
    rw [hKP, Nat.mul_div_cancel_left P hΔ_pos] at hP
    rw [hts, Nat.mul_div_cancel_left s hΔ_pos] at hs
    refine ⟨⟨P, hP, ?_⟩, ⟨s, hs, ?_⟩⟩
    · rw [hΔ_q, hKP, Nat.cast_mul, mul_div_cancel_left₀ _ hΔ_ne]
    · rw [hΔ_q, hts, Nat.cast_mul, mul_div_cancel_left₀ _ hΔ_ne]
  · rintro ⟨⟨P, hP, hKP⟩, ⟨s, hs, hts⟩⟩
    rw [hΔ_q, div_eq_iff hΔ_ne] at hKP hts
    have hK_eq : K = Δ * P := by
      have : (K : ℚ) = ((Δ * P : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have ht_eq : t = Δ * s := by
      have : (t : ℚ) = ((Δ * s : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    refine ⟨hΩ, ?_, ?_, ?_, ?_⟩
    · rw [← hΔ_def]; exact ⟨P, hK_eq⟩
    · rw [← hΔ_def]; exact ⟨s, ht_eq⟩
    · rw [← hΔ_def, hK_eq, Nat.mul_div_cancel_left P hΔ_pos]; exact hP
    · rw [← hΔ_def, ht_eq, Nat.mul_div_cancel_left s hΔ_pos]; exact hs

/-- Under the standing assumption $K \ge t + 1$, the integer conditions $\Omega - t \mid K$ and
$\Omega - t \mid t$ with $\Omega \ge t + 1$ imply $t / (\Omega - t) + 1 \le K / (\Omega - t)$ and
hence $\Omega \le K$. -/
theorem omega_le_users_of_dvd {K t Ω : ℕ} (hKt : t + 1 ≤ K) (hΩ : t + 1 ≤ Ω)
    (hK_div : (Ω - t) ∣ K) (ht_div : (Ω - t) ∣ t) :
    t / (Ω - t) + 1 ≤ K / (Ω - t) ∧ Ω ≤ K := by
  set Δ : ℕ := Ω - t with hΔ_def
  have hΔ : 0 < Δ := by omega
  rcases hK_div with ⟨P, hKP⟩
  rcases ht_div with ⟨s, hts⟩
  have hK_div_eq : K / Δ = P := by rw [hKP, Nat.mul_div_cancel_left P hΔ]
  have ht_div_eq : t / Δ = s := by rw [hts, Nat.mul_div_cancel_left s hΔ]
  rw [hK_div_eq, ht_div_eq]
  have hsP : s < P := by
    by_contra hle
    push Not at hle
    have : Δ * P ≤ Δ * s := Nat.mul_le_mul_left Δ hle
    omega
  refine ⟨by omega, ?_⟩
  have hPs : s + 1 ≤ P := by omega
  calc
    Ω = Δ * s + Δ := by omega
    _ = Δ * (s + 1) := by ring
    _ ≤ Δ * P := Nat.mul_le_mul_left Δ hPs
    _ = K := hKP.symm

/-- Joint feasibility predicate for an operating point $(\Omega, \beta) \in \mathcal{B}$ satisfying
both (`eq:ld_condition_clean_n`) and (`eq:integer_conditions_n`) of Theorem 1. -/
def IsFeasibleOperatingPoint (K t L G Ω β : ℕ) : Prop :=
  IsLinearlyDecodablePoint t L G Ω β ∧ IsDivisibleOperatingPoint K t Ω

@[simp]
lemma isFeasibleOperatingPoint_iff (K t L G Ω β : ℕ) :
    IsFeasibleOperatingPoint K t L G Ω β ↔
      IsLinearlyDecodablePoint t L G Ω β ∧ IsDivisibleOperatingPoint K t Ω :=
  Iff.rfl

/-- Finite set $\mathcal{B}$ of all feasible $(\Omega, \beta)$ operating points satisfying
(`eq:ld_condition_clean_n`) and (`eq:integer_conditions_n`). -/
def feasibleOperatingPoints (K t L G : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (t + 1) (t + L) ×ˢ Finset.Icc 1 G).filter fun p ↦
    (p.1 - t) * p.2 ≤ L ∧ (p.1 - t) ∣ K ∧ (p.1 - t) ∣ t ∧
      1 ≤ K / (p.1 - t) ∧ 1 ≤ t / (p.1 - t)

lemma feasibleOperatingPoints_def (K t L G : ℕ) :
    feasibleOperatingPoints K t L G =
      (Finset.Icc (t + 1) (t + L) ×ˢ Finset.Icc 1 G).filter fun p ↦
        (p.1 - t) * p.2 ≤ L ∧ (p.1 - t) ∣ K ∧ (p.1 - t) ∣ t ∧
          1 ≤ K / (p.1 - t) ∧ 1 ≤ t / (p.1 - t) := by
  rfl

@[simp]
theorem mem_feasibleOperatingPoints_iff {K t L G : ℕ} {p : ℕ × ℕ} :
    p ∈ feasibleOperatingPoints K t L G ↔ IsFeasibleOperatingPoint K t L G p.1 p.2 := by
  simp only [feasibleOperatingPoints, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    IsFeasibleOperatingPoint, IsLinearlyDecodablePoint, IsDivisibleOperatingPoint]
  omega

/-- Subpacketization level
$\Theta(\Omega, \beta) = \beta \binom{K / (\Omega - t)}{t / (\Omega - t)}$ achieved by the virtual
broadcast-channel decomposition scheme (`eq:subpacketization_main`). -/
def proposedSubpacketization (K t Ω β : ℕ) : ℕ :=
  β * (K / (Ω - t)).choose (t / (Ω - t))

lemma proposedSubpacketization_def (K t Ω β : ℕ) :
    proposedSubpacketization K t Ω β = β * (K / (Ω - t)).choose (t / (Ω - t)) := by
  rfl

/-- Per-transmission degrees of freedom $\mathrm{DoF}(\Omega, \beta) = \Omega \times \beta$ when
$\Omega$ users each decode $\beta$ parallel streams. -/
def perTransmissionDoF (Ω β : ℕ) : ℕ :=
  Ω * β

@[simp]
lemma perTransmissionDoF_apply (Ω β : ℕ) :
    perTransmissionDoF Ω β = Ω * β := by
  rfl

/-- Under $K \ge t + 1$ and the divisibility assumptions of Theorem 1 with $\beta \ge 1$, the
subpacketization level $\Theta(\Omega, \beta)$ is strictly positive. -/
theorem proposedSubpacketization_pos {K t Ω β : ℕ} (hKt : t + 1 ≤ K) (hΩ : t + 1 ≤ Ω)
    (hβ : 1 ≤ β) (hK_div : (Ω - t) ∣ K) (ht_div : (Ω - t) ∣ t) :
    1 ≤ proposedSubpacketization K t Ω β := by
  have hle := (omega_le_users_of_dvd hKt hΩ hK_div ht_div).1
  have hchoose : 0 < (K / (Ω - t)).choose (t / (Ω - t)) :=
    Nat.choose_pos (by omega)
  unfold proposedSubpacketization
  exact le_trans hβ (Nat.le_mul_of_pos_right β hchoose)

/-! ### Generic MIMO Channels and Constructive Linear MIMO Coded Caching Schemes -/

/-- A $K$-user $G \times L$ complex MIMO channel family `H` is in general position
(`IsGenericMimoChannel`) when every collection of $m \le L$ distinct `(user, antenna)` rows across
the network is $\mathbb{C}$-linearly independent in $\mathbb{C}^L$. For i.i.d. continuous fading
channels (such as the unit-variance complex Gaussian model in Section II), this property holds
almost surely, and it holds deterministically for Vandermonde channel matrices. -/
def IsGenericMimoChannel {K : ℕ} (G L : ℕ) (H : Fin K → Matrix (Fin G) (Fin L) ℂ) : Prop :=
  ∀ (m : ℕ), m ≤ L → ∀ r : Fin m ↪ Fin K × Fin G,
    LinearIndependent ℂ (fun i : Fin m ↦ fun l : Fin L ↦ H (r i).1 (r i).2 l)

lemma isGenericMimoChannel_def {K : ℕ} (G L : ℕ) (H : Fin K → Matrix (Fin G) (Fin L) ℂ) :
    IsGenericMimoChannel G L H ↔
      ∀ (m : ℕ), m ≤ L → ∀ r : Fin m ↪ Fin K × Fin G,
        LinearIndependent ℂ (fun i : Fin m ↦ fun l : Fin L ↦ H (r i).1 (r i).2 l) :=
  Iff.rfl

/-- A constructive linearly decodable MIMO coded caching scheme for a $K$-user broadcast channel
with $L$ transmit antennas, $G$ receive antennas per user, library size $N$, global caching gain
$t = KM / N$, active multicast size $\Omega$, per-user stream count $\beta$, and subpacketization
level $\Theta$:

1. **Request-independent cache placement**: each user $k$ caches a subset `cachedSubpackets k` of
   subpacket indices `(n, θ)` satisfying the cache-size bound $|\mathcal{C}_k| \cdot K \le
   t N \Theta$ (i.e. at most $M = tN/K$ files of $\Theta$ subpackets).
2. **Multicast schedule and stream allocation**: a nonempty finite schedule `Index` of
   transmissions, each serving an active user set `activeUsers s` of exact cardinality $\Omega$ and
   assigning each active user $\beta$ distinct uncached subpacket indices
   `deliveredSubpacket s k hk : Fin β ↪ Fin Θ`, yielding $\Omega \times \beta$ distinct uncached
   streams per transmission.
3. **Linear MIMO beamforming and side-information cancellation**: on every generic channel
   realization `H`, applying the receive combiner `receiveBeamformer s H k hk` to the noisy MIMO
   received vector (`mimoReceivedSignal`) and subtracting `cacheCancellation` (which depends solely
   on user $k$'s cached symbols) yields the $\beta$ desired uncached symbols plus projected
   receiver noise, with zero intra-group or inter-group interference.
4. **Complete file recovery**: every subpacket of any user's requested file is either cached
   locally or linearly decoded during some scheduled transmission. -/
structure LinearMimoCachingScheme (K t L G N Ω β Θ : ℕ) where
  /-- Finite index type labeling the scheduled multicast transmissions $\mathcal{X} \in
  \mathsf{X}$. -/
  Index : Type
  /-- Finiteness of the transmission schedule. -/
  fintypeIndex : Fintype Index
  /-- Nonemptiness of the transmission schedule. -/
  nonemptyIndex : Nonempty Index
  /-- Positivity of the subpacketization level $\Theta \ge 1$. -/
  subpacketization_pos : 1 ≤ Θ
  /-- Request-independent uncoded cache placement assigning each user $k$ its cached `(file,
  subpacket)` pairs. -/
  cachedSubpackets : Fin K → Finset (Fin N × Fin Θ)
  /-- Per-user cache capacity constraint $|\mathcal{C}_k| \le \frac{t}{K} N \Theta = M \Theta$. -/
  cache_memory_le : ∀ k : Fin K, (cachedSubpackets k).card * K ≤ t * N * Θ
  /-- Subset $\mathcal{X}(s) \subseteq [K]$ of users simultaneously served in transmission `s`. -/
  activeUsers : Index → Finset (Fin K)
  /-- Every scheduled transmission simultaneously serves $\Omega$ users. -/
  card_activeUsers : ∀ s : Index, (activeUsers s).card = Ω
  /-- Injection selecting the $\beta$ distinct subpackets delivered to active user $k$ in
  transmission `s`. -/
  deliveredSubpacket : ∀ (s : Index) (k : Fin K), k ∈ activeUsers s → Fin β ↪ Fin Θ
  /-- Every delivered stream carries an uncached subpacket for the target user. -/
  deliveredSubpacket_not_cached :
    ∀ (s : Index) (k : Fin K) (hk : k ∈ activeUsers s) (n : Fin N) (q : Fin β),
      (n, deliveredSubpacket s k hk q) ∉ cachedSubpackets k
  /-- Base-station transmit signal $\mathbf{x}(s) \in \mathbb{C}^L$ formed for demand `d`, channel
  `H`, and library `W`. -/
  transmitSignal :
    Index → (Fin K → Fin N) → (Fin K → Matrix (Fin G) (Fin L) ℂ) →
      (Fin N → Fin Θ → ℂ) → (Fin L → ℂ)
  /-- Linear receive beamforming matrix $\mathbf{U}_k(s) \in \mathbb{C}^{G \times \beta}$ applied
  by each active user $k$. -/
  receiveBeamformer :
    ∀ (s : Index), (Fin K → Matrix (Fin G) (Fin L) ℂ) →
      ∀ (k : Fin K), k ∈ activeUsers s → Matrix (Fin G) (Fin β) ℂ
  /-- Linear side-information cancellation map computed exclusively from user $k$'s local cache
  contents. -/
  cacheCancellation :
    ∀ (s : Index), (Fin K → Fin N) → (Fin K → Matrix (Fin G) (Fin L) ℂ) →
      ∀ (k : Fin K), k ∈ activeUsers s → (cachedSubpackets k → ℂ) → (Fin β → ℂ)
  /-- Linear decodability over the MIMO broadcast channel: on every generic channel `H`, receive
  combining minus cached side-information cancellation isolates the $\beta$ desired uncached
  symbols plus projected additive noise, completely eliminating intra-group and inter-group
  interference. -/
  linear_decodable :
    ∀ (H : Fin K → Matrix (Fin G) (Fin L) ℂ), IsGenericMimoChannel G L H →
      ∀ (s : Index) (d : Fin K → Fin N) (W : Fin N → Fin Θ → ℂ) (z : Fin K → Fin G → ℂ)
        (k : Fin K) (hk : k ∈ activeUsers s),
        receiveCombine (receiveBeamformer s H k hk)
            (mimoReceivedSignal (H k) (transmitSignal s d H W) (z k)) -
          cacheCancellation s d H k hk (fun c ↦ W c.1.1 c.1.2) =
        (fun q ↦ W (d k) (deliveredSubpacket s k hk q)) +
          receiveCombine (receiveBeamformer s H k hk) (z k)
  /-- Full file recovery across placement and delivery: every subpacket of any requested file is
  either cached at user $k$ or delivered on one of user $k$'s decoded streams. -/
  full_file_recovery :
    ∀ (k : Fin K) (n : Fin N) (θ : Fin Θ),
      (n, θ) ∈ cachedSubpackets k ∨
        ∃ (s : Index) (hk : k ∈ activeUsers s) (q : Fin β),
          deliveredSubpacket s k hk q = θ

attribute [instance] LinearMimoCachingScheme.fintypeIndex
attribute [instance] LinearMimoCachingScheme.nonemptyIndex

/-- Total number of distinct `(active user, stream)` pairs simultaneously served in each
transmission `s` of a `LinearMimoCachingScheme` equals $\Omega \times \beta =
\mathrm{perTransmissionDoF}\;\Omega\;\beta$. -/
theorem LinearMimoCachingScheme.card_simultaneousStreams
    {K t L G N Ω β Θ : ℕ} (scheme : LinearMimoCachingScheme K t L G N Ω β Θ) (s : scheme.Index) :
    Fintype.card ((scheme.activeUsers s) × Fin β) = perTransmissionDoF Ω β := by
  simp [Fintype.card_prod, scheme.card_activeUsers s, perTransmissionDoF]

/-- Noiseless linear recovery: when receiver noise vanishes ($z = 0$) on a generic MIMO channel,
every active user $k$ in transmission `s` recovers its $\beta$ desired uncached subpackets of
requested file $W_{d_k}$ directly via linear receive combining and cached cancellation. -/
theorem LinearMimoCachingScheme.noiseless_stream_recovery
    {K t L G N Ω β Θ : ℕ} (scheme : LinearMimoCachingScheme K t L G N Ω β Θ)
    {H : Fin K → Matrix (Fin G) (Fin L) ℂ} (hH : IsGenericMimoChannel G L H)
    (s : scheme.Index) (d : Fin K → Fin N) (W : Fin N → Fin Θ → ℂ)
    (k : Fin K) (hk : k ∈ scheme.activeUsers s) :
    receiveCombine (scheme.receiveBeamformer s H k hk)
        ((H k) *ᵥ (scheme.transmitSignal s d H W)) -
      scheme.cacheCancellation s d H k hk (fun c ↦ W c.1.1 c.1.2) =
    fun q ↦ W (d k) (scheme.deliveredSubpacket s k hk q) := by
  simpa using scheme.linear_decodable H hH s d W 0 k hk

end Papers.arxiv_2606_01353
