module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2609_37584.BoundedNeumannEstimates

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Theorem 6.4: Boundary-Initiated Shear-Band Formation on Mixed Dirichlet--Neumann Domains

This module proves Theorem 6.4 (`\label{thm:bounded_neumann}`) and its concrete ball witness for
Heiner Olbermann and Hidde Schönberger, *Formation of shear bands through discrete localized
plastic increments*, `arXiv:2609.37584v1` (2026-09-29), Section 6.2 (lines 1796--1975), under
standard Lean axioms.

## Main declarations

* `BoundedDomains.partialShearBand_boundedNeumann_eq`,
  `BoundedDomains.partialShearBand_boundedNeumann`: **Theorem 6.4 (`\label{thm:bounded_neumann}`)**
  characterizing the permissible cascade sets `𝒜_k(p)` for all `1 ≤ k ≤ α L`.
* `BoundedDomains.partialShearBand_boundedNeumann_witness_ball`: concrete non-degenerate
  instantiation of Theorem 6.4 on the doubly symmetric ball `O = B_R(0)` (`R = max 20 (2 / α) + 1`,
  `μ = σ_c = γ₀ = δ = 1`, `k = 1, 2`).

## Source correspondence

Corresponds to `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, 2026-09-29), Section 6.2
(lines 1796--1975):
* Band plasticity, stress unfolding (`\eqref{eq:9}`), and argmin characterization:
  `BoundedNeumannEstimates.lean`.
* Theorem 6.4 (`\label{thm:bounded_neumann}`): `partialShearBand_boundedNeumann` and
  `partialShearBand_boundedNeumann_eq`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.BoundedDomains

open Papers.arxiv_2609_37584.AntiPlaneShear
open Papers.arxiv_2609_37584.ShearBand.FullSpace
open Papers.arxiv_2609_37584.ShearBand.HalfSpace
open TauCeti

/-! ### Theorem 6.4 (`\label{thm:bounded_neumann}`) and concrete ball witness -/

section Theorem62AndWitness

private lemma odd_smul_e₁_mem_smul_halfSpaceLattice (δ : ℝ) (j : ℕ) :
    ((2 * (j : ℝ) + 1) * δ) • e₁ ∈ δ • halfSpaceLattice := by
  refine ⟨!₂[2 * (j : ℝ) + 1, 0], ⟨j, 0, by simp⟩, ?_⟩
  ext i; fin_cases i
  · simp [mul_comm]
  · simp

private lemma inner_ballPlasticIncrement_disjoint {Ω : Opens Plane} {y₁ y₂ ν₁ ν₂ : Plane}
    {γ₁ γ₂ δ : ℝ} (hball₂ : ball y₂ δ ⊆ (Ω : Set Plane))
    (hdisj : Disjoint (ball y₂ δ) (ball y₁ δ)) :
    ⟪(ballPlasticIncrement y₁ ν₁ γ₁ δ : AntiPlanePlasticity Ω),
      ballPlasticIncrement y₂ ν₂ γ₂ δ⟫_ℝ = 0 := by
  rw [inner_ballPlasticIncrement_eq hball₂]
  have hzero : (fun x ↦ ⟪(ballPlasticIncrement y₁ ν₁ γ₁ δ : AntiPlanePlasticity Ω) x, ν₂⟫_ℝ)
      =ᵐ[volume.restrict (ball y₂ δ)] fun _ ↦ 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hball₂
        (ballPlasticIncrement_coeFn (Ω := Ω) y₁ ν₁ γ₁ δ),
      ae_restrict_mem measurableSet_ball] with x hx hx2
    rw [hx, indicator_of_notMem (Set.disjoint_left.mp hdisj hx2), inner_zero_left]
  rw [integral_congr_ae hzero, integral_zero, mul_zero]

private lemma boundedNeumannBand_ne_initial {O : Opens Plane} {γ₀ δ : ℝ} (hγ₀ : 0 < γ₀)
    (hδ : 0 < δ) (h3δ : ((3 * δ) • e₁ : Plane) ∈ omegaDelta (halfBoundedOpen O) δ)
    {k : ℕ} (hk : 1 ≤ k) :
    boundedNeumannBand O γ₀ δ (k + 1) ≠ ballPlasticIncrement (δ • e₁) e₂ γ₀ δ := by
  intro heq
  let Ω := halfBoundedOpen O
  let q₃ : AntiPlanePlasticity Ω := ballPlasticIncrement ((3 * δ) • e₁) e₂ 1 δ
  have hball₃ : ball ((3 * δ) • e₁) δ ⊆ (Ω : Set Plane) := ball_subset_of_mem_omegaDelta h3δ
  have h3_lat : ((3 * δ) • e₁ : Plane) ∈ δ • halfSpaceLattice := by
    have h3eq : ((2 * ((1 : ℕ) : ℝ) + 1) * δ) • e₁ = (3 * δ) • e₁ := by congr 1; norm_num
    exact h3eq ▸ odd_smul_e₁_mem_smul_halfSpaceLattice δ 1
  have h1_lat : (δ • e₁ : Plane) ∈ δ • halfSpaceLattice := by
    simpa using odd_smul_e₁_mem_smul_halfSpaceLattice δ 0
  have hne31 : ((3 * δ) • e₁ : Plane) ≠ δ • e₁ := by
    intro h; have h0 := congrArg (fun v : Plane ↦ v 0) h
    simp only [PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one] at h0; linarith
  have hrhs : ⟪(ballPlasticIncrement (δ • e₁) e₂ γ₀ δ : AntiPlanePlasticity Ω), q₃⟫_ℝ = 0 :=
    inner_ballPlasticIncrement_disjoint hball₃
      (disjoint_ball_of_mem_smul_halfSpaceLattice hδ h3_lat h1_lat hne31)
  have he2_sq : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_e₂, one_pow]
  have hlhs : ⟪boundedNeumannBand O γ₀ δ (k + 1), q₃⟫_ℝ =
      γ₀ * volume.real (ball (0 : Plane) δ) := by
    rw [boundedNeumannBand_def, sum_inner]
    rw [Finset.sum_eq_single 1]
    · have h3eq : ((2 * ((1 : ℕ) : ℝ) + 1) * δ) • e₁ = (3 * δ) • e₁ := by congr 1; norm_num
      rw [h3eq, inner_ballPlasticIncrement_eq hball₃, one_mul]
      have hae : (fun x ↦ ⟪(ballPlasticIncrement ((3 * δ) • e₁) e₂ γ₀ δ :
            AntiPlanePlasticity Ω) x, e₂⟫_ℝ) =ᵐ[volume.restrict (ball ((3 * δ) • e₁) δ)]
          fun _ ↦ γ₀ := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hball₃
            (ballPlasticIncrement_coeFn (Ω := Ω) ((3 * δ) • e₁) e₂ γ₀ δ),
          ae_restrict_mem measurableSet_ball] with x hx hxb
        rw [hx, indicator_of_mem hxb, inner_smul_left, RCLike.conj_to_real, he2_sq, mul_one]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real_def,
        Measure.addHaar_ball_center volume _ δ, ← Measure.real_def]; ring
    · intro j _ hj1
      have hnej : ((3 * δ) • e₁ : Plane) ≠ ((2 * (j : ℝ) + 1) * δ) • e₁ := by
        intro h; apply hj1
        have h0 := congrArg (fun v : Plane ↦ v 0) h
        simp only [PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one] at h0
        have hjR : (j : ℝ) = ((1 : ℕ) : ℝ) := by
          rw [Nat.cast_one]; exact mul_right_cancel₀ hδ.ne' (by linarith)
        exact Nat.cast_injective hjR
      exact inner_ballPlasticIncrement_disjoint hball₃
        (disjoint_ball_of_mem_smul_halfSpaceLattice hδ h3_lat
          (odd_smul_e₁_mem_smul_halfSpaceLattice δ j) hnej)
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  have hvol_pos : 0 < volume.real (ball (0 : Plane) δ) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 hδ).ne' measure_ball_lt_top.ne
  have hcon := congrArg (fun u ↦ ⟪u, q₃⟫_ℝ) heq
  rw [hlhs, hrhs] at hcon
  linarith [mul_pos hγ₀ hvol_pos]

/-- Equality strengthening of **Theorem 6.4 (`\label{thm:bounded_neumann}`)**: for `α =
boundedNeumannAlpha > 0` and every `1 ≤ k ≤ α L`, the permissible cascade set `𝒜_k(p)` equals
`{p, boundedNeumannBand O γ₀ δ (k + 1)}` with `boundedNeumannBand O γ₀ δ (k + 1) ≠ p`. -/
theorem partialShearBand_boundedNeumann_eq :
    ∃ α : ℝ, 0 < α ∧
      ∀ (O : Opens Plane) (hO : Bornology.IsBounded (O : Set Plane))
        (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane)),
        reflX₂ ⁻¹' (O : Set Plane) = (O : Set Plane) →
        ∀ (μ σ_c γ₀ γ δ : ℝ), 0 < μ → 0 < σ_c → 0 < γ₀ → (hδ : 0 < δ) →
        (δ • e₁ : Plane) ∈ (O : Set Plane) →
        γ = σ_c / μ +
          γ₀ * (antiPlaneJ0 (halfBoundedNeumann O hO hO₁) μ
              (ballPlasticIncrement ((3 * δ) • e₁) e₂ 1 δ) /
              (μ * volume.real (ball (0 : Plane) δ)) -
            ⟪neumannUpdateGrad O hO δ hδ e₂ (δ • e₁) ((3 * δ) • e₁), e₂⟫_ℝ) →
        γ₀ ≤ γ →
        let Ω := halfBoundedOpen O
        let hΩ := isBounded_halfBoundedOpen hO
        let L := Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ
        let p := ballPlasticIncrement (Ω := Ω) (δ • e₁) e₂ γ₀ δ
        let I := antiPlaneIncrements Ω halfSpaceLattice γ₀ δ
        ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ α * L →
          antiPlaneAcal (halfBoundedNeumann O hO hO₁) μ σ_c
              (linearShearW1p Ω hΩ γ) I p k =
            {p, boundedNeumannBand O γ₀ δ (k + 1)} ∧
            boundedNeumannBand O γ₀ δ (k + 1) ≠ p := by
  refine ⟨boundedNeumannAlpha, boundedNeumannAlpha_pos, ?_⟩
  intro O hO hO₁ hO₂ μ σ_c γ₀ γ δ hμ _hσ hγ₀ hδ hδe₁ hγ_eq hγ Ω hΩ L p I
  let D := halfBoundedNeumann O hO hO₁
  let g := linearShearW1p Ω hΩ γ
  have hBcal : ∀ m : ℕ, (m : ℝ) ≤ boundedNeumannAlpha * L →
      antiPlaneBcal D μ σ_c g I p m = {boundedNeumannBand O γ₀ δ (m + 1)} := by
    intro m
    induction m with
    | zero =>
      intro _; rw [antiPlaneBcal_zero, zero_add, boundedNeumannBand_one]
    | succ m ih =>
      intro hmL
      have hm_le : (m : ℝ) ≤ boundedNeumannAlpha * L :=
        le_trans (by exact_mod_cast Nat.le_succ m) hmL
      have ihm := ih hm_le
      have hm1_pos : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      obtain ⟨_, _, hxm_mem, _⟩ := margin_of_le_alpha_boundedNeumann hO hδ hδe₁ hm1_pos hmL
      have hqm_ne : (ballPlasticIncrement (Ω := Ω) (((2 * ((m + 1 : ℕ) : ℝ) + 1) * δ) • e₁)
          e₂ γ₀ δ) ≠ 0 :=
        ballPlasticIncrement_ne_zero hδ (ball_subset_of_mem_omegaDelta hxm_mem) hγ₀.ne'
          (by intro h; have := congrArg norm h; simp [norm_e₂] at this)
      ext r
      rw [mem_antiPlaneBcal_succ_iff, ihm, mem_singleton_iff]
      constructor
      · rintro ⟨p', rfl, q, hq, hq0, rfl⟩
        rcases m with _ | m'
        · rw [zero_add] at hq ⊢
          have h1L : ((1 : ℕ) : ℝ) ≤
              boundedNeumannAlpha * (Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ) := by
            simpa using hmL
          rw [argmin_boundedNeumannBand_eq_one hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ hγ_eq h1L] at hq
          rcases hq with rfl | rfl
          · exact absurd rfl hq0
          · have h1eq : (((2 * ((1 : ℕ) : ℝ) + 1) * δ) • e₁ : Plane) = (3 * δ) • e₁ := by
              congr 1; norm_num
            rw [boundedNeumannBand_succ O γ₀ δ 1, boundedNeumannBand_one, h1eq]
        · rw [argmin_boundedNeumannBand_eq_ge_two hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ hγ_eq
            (by omega) hmL] at hq
          rw [mem_singleton_iff.mp hq, ← boundedNeumannBand_succ]
      · rintro rfl
        refine ⟨boundedNeumannBand O γ₀ δ (m + 1), rfl,
          ballPlasticIncrement (((2 * ((m + 1 : ℕ) : ℝ) + 1) * δ) • e₁) e₂ γ₀ δ, ?_, hqm_ne,
          boundedNeumannBand_succ O γ₀ δ (m + 1)⟩
        rcases m with _ | m'
        · have h1L : ((1 : ℕ) : ℝ) ≤
              boundedNeumannAlpha * (Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ) := by
            simpa using hmL
          rw [zero_add,
            argmin_boundedNeumannBand_eq_one hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ hγ_eq h1L]
          exact Or.inr (by congr 2; norm_num)
        · rw [argmin_boundedNeumannBand_eq_ge_two hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ hγ_eq
            (by omega) hmL]
          exact rfl
  have hAcal : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ boundedNeumannAlpha * L →
      antiPlaneAcal D μ σ_c g I p k = {p, boundedNeumannBand O γ₀ δ (k + 1)} := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h1L
      have h1L' : ((1 : ℕ) : ℝ) ≤
          boundedNeumannAlpha * (Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ) := by
        simpa using h1L
      have h1_min : (0 : AntiPlanePlasticity Ω) ∈
          antiPlaneArgmin (antiPlaneEnergyChange D μ σ_c g I p) := by
        have h := argmin_boundedNeumannBand_eq_one hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ hγ_eq h1L'
        rw [boundedNeumannBand_one] at h; rw [h]; exact Or.inl rfl
      ext r
      rw [mem_antiPlaneAcal_succ_iff, hBcal 1 h1L, mem_antiPlaneAcal_zero]
      simp only [mem_singleton_iff, mem_insert_iff]
      constructor
      · rintro (rfl | ⟨rfl, _⟩)
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact Or.inr ⟨rfl, h1_min⟩
        · exact Or.inl rfl
    | succ k hk ih =>
      intro hk1L
      have hkL : (k : ℝ) ≤ boundedNeumannAlpha * L :=
        le_trans (by exact_mod_cast Nat.le_succ k) hk1L
      have h1L' : ((1 : ℕ) : ℝ) ≤
          boundedNeumannAlpha * (Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ) := by
        rw [Nat.cast_one]
        exact le_trans (by exact_mod_cast hk : (1 : ℝ) ≤ k) hkL
      have h1_min : (0 : AntiPlanePlasticity Ω) ∈
          antiPlaneArgmin (antiPlaneEnergyChange D μ σ_c g I p) := by
        have h := argmin_boundedNeumannBand_eq_one hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ hγ_eq h1L'
        rw [boundedNeumannBand_one] at h; rw [h]; exact Or.inl rfl
      have h0_not_min : (0 : AntiPlanePlasticity Ω) ∉
          antiPlaneArgmin
            (antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ (k + 1))) := by
        rw [argmin_boundedNeumannBand_eq_ge_two hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ hγ_eq
            (by omega) hk1L,
          mem_singleton_iff]
        obtain ⟨_, _, hxk_mem, _⟩ :=
          margin_of_le_alpha_boundedNeumann hO hδ hδe₁ (by omega) hk1L
        exact (ballPlasticIncrement_ne_zero hδ (ball_subset_of_mem_omegaDelta hxk_mem) hγ₀.ne'
          (by intro h; have := congrArg norm h; simp [norm_e₂] at this)).symm
      ext r
      rw [mem_antiPlaneAcal_succ_iff, hBcal (k + 1) hk1L, ih hkL]
      simp only [mem_singleton_iff, mem_insert_iff]
      constructor
      · rintro (rfl | ⟨rfl | rfl, h0⟩)
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact absurd h0 h0_not_min
      · rintro (rfl | rfl)
        · exact Or.inr ⟨Or.inl rfl, h1_min⟩
        · exact Or.inl rfl
  intro k hk hkL
  have h1L' : ((1 : ℕ) : ℝ) ≤
      boundedNeumannAlpha * (Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ) := by
    rw [Nat.cast_one]
    exact le_trans (by exact_mod_cast hk : (1 : ℝ) ≤ k) hkL
  obtain ⟨_, _, h3δ_mem, _⟩ := margin_of_le_alpha_boundedNeumann hO hδ hδe₁ le_rfl h1L'
  have h3eq : ((2 * ((1 : ℕ) : ℝ) + 1) * δ) • e₁ = (3 * δ) • e₁ := by congr 1; norm_num
  rw [h3eq] at h3δ_mem
  exact ⟨hAcal k hk hkL, boundedNeumannBand_ne_initial hγ₀ hδ h3δ_mem hk⟩

/-- **Theorem 6.4 (`\label{thm:bounded_neumann}`)**: On a doubly symmetric bounded open domain
`O ⊂ ℝ²` with `δ e₁ ∈ O` and `Ω = O ∩ ℝ²₊` under mixed Dirichlet--Neumann boundary conditions
(Dirichlet on `∂Ω ∩ ℝ²₊`, Neumann on `∂Ω ∩ {x₁ = 0}`), there exists a universal constant `α > 0`
(independent of `μ, σ_c, γ₀, γ, δ, O`) such that under the boundary-initiation loading
`\eqref{eq:stabilityinit2}` with `γ₀ ≤ γ` and initial plasticity `p = γ₀ e₂ 1_{B_δ(δ e₁)}`,
every step `1 ≤ k ≤ α L` (`L = dist(δ e₁, ∂O) / δ`) satisfies
`{p} ⊂ 𝒜_k(p) ⊆ {p} ∪ {boundedNeumannBand O γ₀ δ (k + 1)}`. -/
theorem partialShearBand_boundedNeumann :
    ∃ α : ℝ, 0 < α ∧
      ∀ (O : Opens Plane) (hO : Bornology.IsBounded (O : Set Plane))
        (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane)),
        reflX₂ ⁻¹' (O : Set Plane) = (O : Set Plane) →
        ∀ (μ σ_c γ₀ γ δ : ℝ), 0 < μ → 0 < σ_c → 0 < γ₀ → (hδ : 0 < δ) →
        (δ • e₁ : Plane) ∈ (O : Set Plane) →
        γ = σ_c / μ +
          γ₀ * (antiPlaneJ0 (halfBoundedNeumann O hO hO₁) μ
              (ballPlasticIncrement ((3 * δ) • e₁) e₂ 1 δ) /
              (μ * volume.real (ball (0 : Plane) δ)) -
            ⟪neumannUpdateGrad O hO δ hδ e₂ (δ • e₁) ((3 * δ) • e₁), e₂⟫_ℝ) →
        γ₀ ≤ γ →
        let Ω := halfBoundedOpen O
        let hΩ := isBounded_halfBoundedOpen hO
        let L := Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ
        let p := ballPlasticIncrement (Ω := Ω) (δ • e₁) e₂ γ₀ δ
        let I := antiPlaneIncrements Ω halfSpaceLattice γ₀ δ
        ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ α * L →
          {p} ⊂ antiPlaneAcal (halfBoundedNeumann O hO hO₁) μ σ_c
              (linearShearW1p Ω hΩ γ) I p k ∧
            antiPlaneAcal (halfBoundedNeumann O hO hO₁) μ σ_c
              (linearShearW1p Ω hΩ γ) I p k ⊆
              {p} ∪ {boundedNeumannBand O γ₀ δ (k + 1)} := by
  obtain ⟨α, hα, hthm⟩ := partialShearBand_boundedNeumann_eq
  refine ⟨α, hα, fun O hO hO₁ hO₂ μ σ_c γ₀ γ δ hμ hσ hγ₀ hδ hδe₁ hγ_eq hγ k hk hkL ↦ ?_⟩
  obtain ⟨heq, hne⟩ := hthm O hO hO₁ hO₂ μ σ_c γ₀ γ δ hμ hσ hγ₀ hδ hδe₁ hγ_eq hγ k hk hkL
  rw [heq, singleton_union]
  refine ⟨⟨by intro x hx; exact Or.inl hx, ?_⟩, Subset.rfl⟩
  intro hsub
  exact hne (mem_singleton_iff.mp (hsub (Or.inr rfl)))

/-- **Concrete non-degenerate ball witness for Theorem 6.4**: instantiates
`partialShearBand_boundedNeumann` on the doubly symmetric ball `O = B_R(0)` (`R = max 20 (2/α) + 1`,
`μ = σ_c = γ₀ = δ = 1`), verifying `L = R - 1 ≥ 2 / α`, `γ₀ ≤ γ`, and nontrivial cascade
propagation for `k = 1` and `k = 2`. -/
theorem partialShearBand_boundedNeumann_witness_ball :
    ∃ α : ℝ, 0 < α ∧
      let R : ℝ := max 20 (2 / α) + 1
      let O : Opens Plane := ⟨ball (0 : Plane) R, isOpen_ball⟩
      let hO : Bornology.IsBounded (O : Set Plane) := isBounded_ball
      ∃ hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane),
        reflX₂ ⁻¹' (O : Set Plane) = (O : Set Plane) ∧
        ((1 : ℝ) • e₁ : Plane) ∈ (O : Set Plane) ∧
        let L := Metric.infDist ((1 : ℝ) • e₁) (frontier (O : Set Plane)) / 1
        let γ := (1 : ℝ) / 1 +
          1 * (antiPlaneJ0 (halfBoundedNeumann O hO hO₁) 1
              (ballPlasticIncrement ((3 * 1 : ℝ) • e₁) e₂ 1 1) /
              (1 * volume.real (ball (0 : Plane) 1)) -
            ⟪neumannUpdateGrad O hO 1 one_pos e₂ ((1 : ℝ) • e₁) ((3 * 1 : ℝ) • e₁), e₂⟫_ℝ)
        let Ω := halfBoundedOpen O
        let hΩ := isBounded_halfBoundedOpen hO
        let p := ballPlasticIncrement (Ω := Ω) ((1 : ℝ) • e₁) e₂ 1 1
        let I := antiPlaneIncrements Ω halfSpaceLattice 1 1
        2 / α ≤ L ∧ (1 : ℝ) ≤ γ ∧
        ∀ k : ℕ, k = 1 ∨ k = 2 →
          {p} ⊂ antiPlaneAcal (halfBoundedNeumann O hO hO₁) 1 1
              (linearShearW1p Ω hΩ γ) I p k ∧
            antiPlaneAcal (halfBoundedNeumann O hO hO₁) 1 1
              (linearShearW1p Ω hΩ γ) I p k ⊆
              {p} ∪ {boundedNeumannBand O 1 1 (k + 1)} := by
  obtain ⟨α, hα, hthm⟩ := partialShearBand_boundedNeumann
  refine ⟨α, hα, ?_⟩
  let R : ℝ := max 20 (2 / α) + 1
  let O : Opens Plane := ⟨ball (0 : Plane) R, isOpen_ball⟩
  let hO : Bornology.IsBounded (O : Set Plane) := isBounded_ball
  have hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane) := by ext x; simp [O]
  have hO₂ : reflX₂ ⁻¹' (O : Set Plane) = (O : Set Plane) := by ext x; simp [O]
  have hR21 : 21 ≤ R := by dsimp only [R]; linarith [le_max_left (20 : ℝ) (2 / α)]
  have hR_pos : 0 < R := by linarith
  have h1O : ((1 : ℝ) • e₁ : Plane) ∈ (O : Set Plane) := by
    change (1 : ℝ) • e₁ ∈ ball (0 : Plane) R
    rw [mem_ball_zero_iff, one_smul, norm_e₁]; linarith
  have hd1 : Metric.infDist ((1 : ℝ) • e₁) (frontier (O : Set Plane)) = R - 1 := by
    have h := infDist_frontier_ball hR_pos (x := (1 : ℝ) • e₁) (by rw [one_smul, norm_e₁]; linarith)
    change Metric.infDist ((1 : ℝ) • e₁) (frontier (ball (0 : Plane) R)) = R - 1
    rw [h, one_smul, norm_e₁]
  have hd3 : Metric.infDist ((3 * 1 : ℝ) • e₁) (frontier (O : Set Plane)) = R - 3 := by
    have h := infDist_frontier_ball hR_pos (x := (3 * 1 : ℝ) • e₁) (by
      rw [mul_one, norm_smul, norm_e₁, mul_one, Real.norm_of_nonneg (by norm_num)]; linarith)
    change Metric.infDist ((3 * 1 : ℝ) • e₁) (frontier (ball (0 : Plane) R)) = R - 3
    rw [h, mul_one, norm_smul, norm_e₁, mul_one, Real.norm_of_nonneg (by norm_num)]
  have h3_mem : ((3 * 1 : ℝ) • e₁ : Plane) ∈ omegaDelta (halfBoundedOpen O) 1 := by
    have h3Ω : ((3 * 1 : ℝ) • e₁ : Plane) ∈ (halfBoundedOpen O : Set Plane) :=
      ⟨by change (3 * 1 : ℝ) • e₁ ∈ ball (0 : Plane) R
          rw [mem_ball_zero_iff, mul_one, norm_smul, norm_e₁, mul_one,
            Real.norm_of_nonneg (by norm_num)]; linarith,
       by rw [mem_halfSpaceOpen_iff, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one]
          norm_num⟩
    exact (mem_omegaDelta_halfBoundedOpen_iff hO h3Ω).mpr
      ⟨by simp only [PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one]; norm_num,
       by rw [hd3]; linarith⟩
  let L := Metric.infDist ((1 : ℝ) • e₁) (frontier (O : Set Plane)) / 1
  have hL_ge : 2 / α ≤ L := by
    dsimp only [L]; rw [hd1, div_one]; dsimp only [R]
    linarith [le_max_right (20 : ℝ) (2 / α)]
  let γ := (1 : ℝ) / 1 +
    1 * (antiPlaneJ0 (halfBoundedNeumann O hO hO₁) 1
        (ballPlasticIncrement ((3 * 1 : ℝ) • e₁) e₂ 1 1) /
        (1 * volume.real (ball (0 : Plane) 1)) -
      ⟪neumannUpdateGrad O hO 1 one_pos e₂ ((1 : ℝ) • e₁) ((3 * 1 : ℝ) • e₁), e₂⟫_ℝ)
  have hγ_ge : (1 : ℝ) ≤ γ := by
    have happrox := loading_parameter_approx_boundedNeumann hO hO₁ one_pos one_pos one_pos h1O
      (γ := γ) (σ_c := 1) rfl (d₁ := 20) (d₃ := 18) (by norm_num) (by norm_num) h3_mem
      (by rw [hd1]; linarith) (by rw [hd3]; linarith)
    have hlo := (abs_le.mp happrox).1
    norm_num at hlo
    linarith
  refine ⟨hO₁, hO₂, h1O, hL_ge, hγ_ge, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  have hk2 : (k : ℝ) ≤ 2 := by rcases hk with rfl | rfl <;> norm_num
  have hkL : (k : ℝ) ≤ α * L := by
    have hmul := mul_le_mul_of_nonneg_left hL_ge hα.le
    rw [mul_div_cancel₀ _ hα.ne'] at hmul
    exact hk2.trans hmul
  exact hthm O hO hO₁ hO₂ 1 1 1 γ 1 one_pos one_pos one_pos one_pos h1O rfl hγ_ge k hk1 hkL

end Theorem62AndWitness

end Papers.arxiv_2609_37584.BoundedDomains

end
