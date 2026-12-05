module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.OneCellFactorization
public import Papers.arxiv_2608_10612.PartitionLimitRatios
public import Papers.arxiv_2608_10612.CorrelationCluster

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Gibbs Limit Prefactors, Dressed Temperature, and Conjecture 4

Formalization of the dressed inverse temperature `(6.5)`, boundary condition `(6.2)`, Open
Conjecture 4 (`\label{conj:deri}`), shifted-temperature partition ratio `(6.30)` for `C_{Nkl}`,
strict positivity `0 < A₀`, printed `(5.22)` prefactor convergence, and the `(5.20)`/`(6.31)`
prefactor erratum of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern
Exposition* (`arXiv:2608.10612v1`, Section 6) under standard Lean axioms. Full `D_{Nkl}`
asymptotics, `(6.32)`–`(6.37)`, and Theorem 6.1 (`\label{Thm:limit}`) follow in
`GibbsLimitTheorem.lean`, `ShiftedPartitionLimit.lean`, `OneCellExpBound.lean`,
`OneCellDerivativeIdentities.lean`, `OneCellDerivativeBounds.lean`, `OneCellCompactness.lean`,
and `OneCellGibbsLimit.lean`.

## Main declarations

* `Papers.«arxiv-2608.10612».dressedTempInv`,
  `Papers.«arxiv-2608.10612».one_sub_b_div_C_mul_deriv_pos`,
  `Papers.«arxiv-2608.10612».dressedTempInv_pos`: dressed inverse temperature `A₀` in
  `(6.5)`/`(6.31)` and automatic strict positivity `0 < A₀` from convexity and the Morrey
  pair-sum lower bound.
* `Papers.«arxiv-2608.10612».SatisfiesCorrelationBoundary`,
  `Papers.«arxiv-2608.10612».DiffXBoundedConjecture`: decay boundary condition `(6.2)` and
  Open Conjecture 4 (`\label{conj:deri}`).
* `Papers.«arxiv-2608.10612».kineticFluctV`, `Papers.«arxiv-2608.10612».configEnergyW`,
  `Papers.«arxiv-2608.10612».gibbsLocalPhi_of_oneCell_coords`: limiting kinetic fluctuation and
  interaction energies matching `gibbsLocalPhi`.
* `Papers.«arxiv-2608.10612».tendstoUniformlyOn_shifted_partition_ratio`,
  `Papers.«arxiv-2608.10612».tendstoUniformlyOn_phiNl_prefactor`,
  `Papers.«arxiv-2608.10612».errata_5_20_6_31_prefactor_factor`: uniform convergence of the
  shifted `C_{Nkl}` ratio `(6.30)` and printed `(5.22)` prefactor, plus the `(5.20)` vs `(6.31)`
  prefactor discrepancy witness.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 6, lines 1663–1755,
  2360–2398, and 2520–2522):
  - `(6.2)`, `(6.5)`: `dressedTempInv`, `SatisfiesCorrelationBoundary`, `dressedTempInv_pos`.
  - `(6.30)`–`(6.31)`: `tendstoUniformlyOn_shifted_partition_ratio`,
    `tendstoUniformlyOn_phiNl_prefactor`.
  - `\label{conj:deri}` (lines 2520–2522): `DiffXBoundedConjecture`.

## Formalization notes

* Equations `(5.20)` and `(5.22)` drop `C_{N,k₀,l}(B')^{k₀ - k₁}` and replace `C_{N,k₀,0}^{n-k₀}`
  by `C_{N,k₀,l}^{n-k₀}`, so the printed prefactor of `g_{Nkl}` in `(5.22)` converges to
  `(B₀ / π)^{3l/2} exp (-A₀ (V_l + W_l)) ρ₀^l` rather than `(A₀ / π)^{3l/2}`
  (`tendstoUniformlyOn_phiNl_prefactor`, `errata_5_20_6_31_prefactor_factor`).
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Dressed Temperature `(6.5)`, Boundary Condition `(6.2)`, and Conjecture 4 -/

/-- Dressed inverse-temperature parameter `A = B₀ * (1 - (B₀ / C₀) * C_b)` in `(6.5)`/`(6.31)`. -/
def dressedTempInv (B₀ C₀ C_b : ℝ) : ℝ := B₀ * (1 - (B₀ / C₀) * C_b)

theorem dressedTempInv_def (B₀ C₀ C_b : ℝ) :
    dressedTempInv B₀ C₀ C_b = B₀ * (1 - (B₀ / C₀) * C_b) := by
  unfold dressedTempInv; rfl

/-- Asymptotic independence boundary condition `(6.2)`: `g_l(ξ₁, …, ξ_{l-1}) → 1` whenever all
pairwise separations in `(0, ξ₁, …, ξ_{l-1})` diverge to `+∞` (and `g₁ ≡ 1` when `m = 0`). -/
def SatisfiesCorrelationBoundary {m : ℕ} (g : (Fin m → Space3) → ℝ) : Prop :=
  if m = 0 then ∀ ξ, g ξ = 1
  else
    Tendsto g
      (Filter.comap
        (fun ξ : Fin m → Space3 ↦
          ⨅ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2},
            ‖extXi ξ p.1.1 - extXi ξ p.1.2‖)
        atTop)
      (𝓝 1)

theorem satisfiesCorrelationBoundary_iff {m : ℕ} (g : (Fin m → Space3) → ℝ) :
    SatisfiesCorrelationBoundary g ↔
      if m = 0 then ∀ ξ, g ξ = 1
      else
        Tendsto g
          (Filter.comap
            (fun ξ : Fin m → Space3 ↦
              ⨅ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2},
                ‖extXi ξ p.1.1 - extXi ξ p.1.2‖)
            atTop)
          (𝓝 1) := Iff.rfl

theorem satisfiesCorrelationBoundary_zero (g : (Fin 0 → Space3) → ℝ) :
    SatisfiesCorrelationBoundary g ↔ ∀ ξ, g ξ = 1 := by
  simp [SatisfiesCorrelationBoundary]

theorem satisfiesCorrelationBoundary_of_pos {m : ℕ} (hm : 1 ≤ m)
    (g : (Fin m → Space3) → ℝ) :
    SatisfiesCorrelationBoundary g ↔
      Tendsto g
        (Filter.comap
          (fun ξ : Fin m → Space3 ↦
            ⨅ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2},
              ‖extXi ξ p.1.1 - extXi ξ p.1.2‖)
          atTop)
        (𝓝 1) := by
  simp [SatisfiesCorrelationBoundary, Nat.ne_of_gt hm]

/-- Constant-`1` witness for `SatisfiesCorrelationBoundary` across every particle count `m`. -/
theorem satisfiesCorrelationBoundary_const_one (m : ℕ) :
    SatisfiesCorrelationBoundary (fun _ : Fin m → Space3 ↦ (1 : ℝ)) := by
  by_cases hm : m = 0
  · subst hm; simp [SatisfiesCorrelationBoundary]
  · simp only [SatisfiesCorrelationBoundary, hm, ↓reduceIte]; exact tendsto_const_nhds

/-- Non-constant decaying witness for `SatisfiesCorrelationBoundary` when `m ≥ 1`. -/
theorem satisfiesCorrelationBoundary_exp_decay {m : ℕ} (hm : 1 ≤ m) :
    SatisfiesCorrelationBoundary (fun ξ : Fin m → Space3 ↦
      1 + Real.exp (- ⨅ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2},
        ‖extXi ξ p.1.1 - extXi ξ p.1.2‖)) := by
  rw [satisfiesCorrelationBoundary_of_pos hm]
  let sepFn : (Fin m → Space3) → ℝ := fun ξ ↦
    ⨅ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ‖extXi ξ p.1.1 - extXi ξ p.1.2‖
  have h1 : Tendsto (fun r : ℝ ↦ 1 + Real.exp (-r)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
  rw [add_zero] at h1
  exact h1.comp Filter.tendsto_comap

/-- Non-vacuity negation witness showing `m = 0` rejects non-unit constants. -/
theorem not_satisfiesCorrelationBoundary_zero_const_zero :
    ¬ SatisfiesCorrelationBoundary (fun _ : Fin 0 → Space3 ↦ (0 : ℝ)) := by
  rw [satisfiesCorrelationBoundary_zero]
  intro h; have := h 0; norm_num at this

/-- Open Conjecture 4 (`\label{conj:deri}`, lines 2520–2522): under the hypotheses of Theorem 6.1,
the spatial derivatives `∇_x g_{Nkl}(x, ξ_1, …, ξ_{l-1}; ρ, b)` exist and are uniformly bounded on
compact interior sets `Gx ⊆ interior R`, bounded relative sets `Gξ`, and neighborhoods of `(ρ₀, B₀)`
with `0 < ρ` and `0 ≤ b`. -/
def DiffXBoundedConjecture (φ : ℕ → ℕ) (k : ℝ) (l : ℕ) (K D : ℝ) (Φ : ℝ → ℝ)
    (R : Set Space3) (ρ₀ B₀ δ : ℝ) : Prop :=
  ∀ (Gx : Set Space3) (Gξ : Set (Fin l → Space3)),
    IsCompact Gx → Gx ⊆ interior R → IsBounded Gξ →
    ∃ M ≥ 0, ∀ᶠ m in atTop,
      ∀ x ∈ Gx, ∀ ξ ∈ Gξ, ∀ ρ b : ℝ, 0 < ρ → 0 ≤ b → |ρ - ρ₀| ≤ δ → |b - B₀| ≤ δ →
        let εm := (ρ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
        DifferentiableAt ℝ (fun x' ↦ g_Nkl (φ m) k l K εm Φ R x' ξ b) x ∧
          ‖fderiv ℝ (fun x' ↦ g_Nkl (φ m) k l K εm Φ R x' ξ b) x‖ ≤ M

theorem diffXBoundedConjecture_iff (φ : ℕ → ℕ) (k : ℝ) (l : ℕ) (K D : ℝ) (Φ : ℝ → ℝ)
    (R : Set Space3) (ρ₀ B₀ δ : ℝ) :
    DiffXBoundedConjecture φ k l K D Φ R ρ₀ B₀ δ ↔
      ∀ (Gx : Set Space3) (Gξ : Set (Fin l → Space3)),
        IsCompact Gx → Gx ⊆ interior R → IsBounded Gξ →
        ∃ M ≥ 0, ∀ᶠ m in atTop,
          ∀ x ∈ Gx, ∀ ξ ∈ Gξ, ∀ ρ b : ℝ, 0 < ρ → 0 ≤ b → |ρ - ρ₀| ≤ δ → |b - B₀| ≤ δ →
            let εm := (ρ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
            DifferentiableAt ℝ (fun x' ↦ g_Nkl (φ m) k l K εm Φ R x' ξ b) x ∧
              ‖fderiv ℝ (fun x' ↦ g_Nkl (φ m) k l K εm Φ R x' ξ b) x‖ ≤ M := Iff.rfl

/-- Unconditional `0`-axiom witness for `DiffXBoundedConjecture` in the uncoupled (`K = 0`)
regime, where `W_Nl_cross = 0` makes `g_Nkl` spatially constant. -/
theorem diffXBoundedConjecture_zero_coupling (φ : ℕ → ℕ) (k : ℝ) (l : ℕ) (D : ℝ) (Φ : ℝ → ℝ)
    (R : Set Space3) (ρ₀ B₀ δ : ℝ) :
    DiffXBoundedConjecture φ k l 0 D Φ R ρ₀ B₀ δ := by
  intro _ _ _ _ _
  refine ⟨0, le_rfl, Eventually.of_forall fun m x _ ξ _ ρ b _ _ _ _ ↦ ?_⟩
  dsimp only
  let εm : ℝ := (ρ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
  have hconst : (fun x' : Space3 ↦ g_Nkl (φ m) k l 0 εm Φ R x' ξ b) =
      fun _ ↦ g_Nkl (φ m) k l 0 εm Φ R 0 ξ b := by
    ext x'
    simp only [g_Nkl_def, gamma_Nkl_def, D_Nkl_pow_def, W_Nl_cross_def, zero_mul, mul_zero]
  rw [hconst]
  exact ⟨differentiableAt_const _, by simp⟩

/-- Concrete non-degenerate `K = 0` witness for `DiffXBoundedConjecture` on `Metric.ball 0 1`
with `l = 1`, `φ m = m + 3`, `ρ₀ = 1`, `B₀ = 1`, `δ = 1 / 2`. -/
theorem diffXBoundedConjecture_nonvacuous_witness :
    DiffXBoundedConjecture (fun m ↦ m + 3) (4 : ℝ) 1 0 1 (fun _ ↦ 0)
      (Metric.ball (0 : Space3) 1) 1 1 (1 / 2) :=
  diffXBoundedConjecture_zero_coupling _ _ _ _ _ _ _ _ _

/-! ### 2. Uniform Asymptotics `(6.30)`–`(6.31)`, Bound `(6.4)`, and Theorem 6.1 -/

/-- Limiting kinetic fluctuation sum `V_l(u, v) = ∑_{j=0}^{l-1} ‖u - ubar + v_j‖²`. -/
def kineticFluctV (l : ℕ) (ubar u : Space3) (v : Fin l → Space3) : ℝ :=
  ∑ j : Fin l, ‖u - ubar + v j‖ ^ 2

theorem kineticFluctV_def (l : ℕ) (ubar u : Space3) (v : Fin l → Space3) :
    kineticFluctV l ubar u v = ∑ j : Fin l, ‖u - ubar + v j‖ ^ 2 := by
  unfold kineticFluctV; rfl

/-- Relative configuration interaction energy `W_l(ξ) = K ∑_{j≠k} Φ(‖ξ_j - ξ_k‖)`. -/
def configEnergyW (l : ℕ) (K : ℝ) (Φ : ℝ → ℝ) (ξ : Fin l → Space3) : ℝ :=
  K * ∑ j : Fin l, ∑ k ∈ Finset.univ.erase j, Φ ‖ξ j - ξ k‖

theorem configEnergyW_def (l : ℕ) (K : ℝ) (Φ : ℝ → ℝ) (ξ : Fin l → Space3) :
    configEnergyW l K Φ ξ = K * ∑ j : Fin l, ∑ k ∈ Finset.univ.erase j, Φ ‖ξ j - ξ k‖ := by
  unfold configEnergyW; rfl

/-- Equivalence between `configEnergyW` / `kineticFluctV` with `ξ 0 = 0, v 0 = 0` and the
`gibbsLocalPhi` exponent when `m = l - 1`. -/
theorem gibbsLocalPhi_of_oneCell_coords {l : ℕ} (hl : 1 ≤ l) (K : ℝ) (Φ : ℝ → ℝ)
    (ρ A : ℝ) (ubar u : Space3) {ξ v : Fin l → Space3} (hξ0 : ξ ⟨0, hl⟩ = 0)
    (hv0 : v ⟨0, hl⟩ = 0) (g : (Fin (l - 1) → Space3) → ℝ) :
    let ξ' : Fin (l - 1) → Space3 := fun i ↦ ξ ⟨i.1 + 1, by omega⟩
    let v' : Fin (l - 1) → Space3 := fun i ↦ v ⟨i.1 + 1, by omega⟩
    gibbsLocalPhi K Φ ρ A ubar g u ξ' v' =
      (A / Real.pi) ^ (3 * (l : ℝ) / 2) *
        Real.exp (-A * (kineticFluctV l ubar u v + configEnergyW l K Φ ξ)) * ρ ^ l * g ξ' := by
  intro ξ' v'
  let e : Fin ((l - 1) + 1) ≃ Fin l := finCongr (Nat.sub_add_cancel hl)
  have hext : ∀ j : Fin ((l - 1) + 1), extXi ξ' j = ξ (e j) := by
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rw [extXi_zero]; exact (congrArg ξ (Fin.ext rfl)).trans hξ0 |>.symm
    · rw [extXi_succ]; exact congrArg ξ (Fin.ext (by simp [e]))
  have hv_sum : ‖u - ubar‖ ^ 2 + ∑ i : Fin (l - 1), ‖u + v' i - ubar‖ ^ 2 =
      kineticFluctV l ubar u v := by
    rw [kineticFluctV_def, ← e.sum_comp, Fin.sum_univ_succ]
    have h0 : u - ubar + v (e 0) = u - ubar := by
      have he0 : e 0 = ⟨0, hl⟩ := Fin.ext rfl
      rw [he0, hv0, add_zero]
    rw [h0]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hei : e i.succ = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [e])
    rw [hei, show u + v' i - ubar = u - ubar + v ⟨i.1 + 1, by omega⟩ by dsimp [v']; abel]
  have hW_sum : K * ∑ j : Fin ((l - 1) + 1),
        ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ' j - extXi ξ' k‖ =
      configEnergyW l K Φ ξ := by
    rw [configEnergyW_def]; congr 1
    rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_bij (fun k _ ↦ e k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_erase] at hk ⊢; exact ⟨e.injective.ne hk.1, Finset.mem_univ _⟩
    · intro k₁ _ k₂ _ hk; exact e.injective hk
    · intro b hb; rw [Finset.mem_erase] at hb
      refine ⟨e.symm b, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
      intro h; apply hb.1; simpa using congrArg e h
    · intro k _; rw [hext j, hext k]
  rw [gibbsLocalPhi_def, hv_sum, hW_sum, Nat.sub_add_cancel hl, mul_add]

private lemma V_Nl_eq_V_l_add (N l : ℕ) (ubar u : Space3) (v : Fin l → Space3) :
    (∑ j : Fin l, ‖u - ubar + v j‖ ^ 2) +
      ((N - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (u - ubar + v j)‖ ^ 2 =
      kineticFluctV l ubar u v + ((N - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (u - ubar + v j)‖ ^ 2 := by
  rw [kineticFluctV_def]

private lemma oneCell_kinetic_boundedOn {l : ℕ} (ubar : Space3)
    {Kset : Set (Space3 × (Fin l → Space3) × (Fin l → Space3))} (hK : IsBounded Kset) :
    ∃ M_V ≥ 0, ∀ p ∈ Kset, kineticFluctV l ubar p.1 p.2.2 ≤ M_V ∧
      ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ^ 2 ≤ (l : ℝ) * M_V := by
  obtain ⟨R₀, hR₀⟩ := hK.subset_closedBall (0 : Space3 × (Fin l → Space3) × (Fin l → Space3))
  let R₁ : ℝ := max R₀ 0
  let M_V : ℝ := (l : ℝ) * (2 * R₁ + ‖ubar‖) ^ 2
  refine ⟨M_V, by positivity, fun p hp ↦ ?_⟩
  have hnorm : ‖p‖ ≤ R₁ := (mem_closedBall_zero_iff.mp (hR₀ hp)).trans (le_max_left _ _)
  have hu : ‖p.1‖ ≤ R₁ := (norm_fst_le p).trans hnorm
  have hv : ∀ j : Fin l, ‖p.2.2 j‖ ≤ R₁ := fun j ↦
    (norm_le_pi_norm p.2.2 j).trans ((norm_snd_le p.2).trans ((norm_snd_le p).trans hnorm))
  have hterm : ∀ j : Fin l, ‖p.1 - ubar + p.2.2 j‖ ≤ 2 * R₁ + ‖ubar‖ := fun j ↦
    calc ‖p.1 - ubar + p.2.2 j‖
        ≤ ‖p.1 - ubar‖ + ‖p.2.2 j‖ := norm_add_le _ _
      _ ≤ (‖p.1‖ + ‖ubar‖) + R₁ := add_le_add (norm_sub_le _ _) (hv j)
      _ ≤ (R₁ + ‖ubar‖) + R₁ := by gcongr
      _ = 2 * R₁ + ‖ubar‖ := by ring
  have hV : kineticFluctV l ubar p.1 p.2.2 ≤ M_V := by
    rw [kineticFluctV_def]
    calc ∑ j : Fin l, ‖p.1 - ubar + p.2.2 j‖ ^ 2
        ≤ ∑ _j : Fin l, (2 * R₁ + ‖ubar‖) ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hterm j) 2
      _ = M_V := by simp [M_V]
  have hsum : ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ^ 2 ≤ (l : ℝ) * M_V := by
    have htri : ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ≤ (l : ℝ) * (2 * R₁ + ‖ubar‖) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp; ring))
    calc ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ^ 2
        ≤ ((l : ℝ) * (2 * R₁ + ‖ubar‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = (l : ℝ) * M_V := by dsimp [M_V]; ring
  exact ⟨hV, hsum⟩

private lemma tendsto_finset_sum_gl {α ι : Type*} {l : Filter ι}
    {f : α → ι → ℝ} {b : α → ℝ} (s : Finset α) (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (b a))) :
    Tendsto (fun x ↦ ∑ a ∈ s, f a x) l (𝓝 (∑ a ∈ s, b a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma configEnergyW_boundedOn_of_compact_injective {l : ℕ} (K : ℝ) {Φ : ℝ → ℝ}
    (hΦc : ContinuousOn Φ (Ioi 0))
    {Kset : Set (Space3 × (Fin l → Space3) × (Fin l → Space3))} (hKc : IsCompact Kset)
    (hinj : ∀ p ∈ Kset, Function.Injective p.2.1) :
    ∃ M_W ≥ 0, ∀ p ∈ Kset, |configEnergyW l K Φ p.2.1| ≤ M_W := by
  rcases Kset.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ h ↦ absurd h (Set.notMem_empty _)⟩
  have hcont : ContinuousOn (fun p : Space3 × (Fin l → Space3) × (Fin l → Space3) ↦
      |configEnergyW l K Φ p.2.1|) Kset := by
    intro p hp
    refine ContinuousWithinAt.abs (ContinuousWithinAt.mul continuousWithinAt_const ?_)
    change Tendsto (fun q : Space3 × (Fin l → Space3) × (Fin l → Space3) ↦
        ∑ j : Fin l, ∑ k ∈ Finset.univ.erase j, Φ ‖q.2.1 j - q.2.1 k‖)
      (𝓝[Kset] p) (𝓝 _)
    refine tendsto_finset_sum_gl _ fun j _ ↦ tendsto_finset_sum_gl _ fun k hk ↦ ?_
    have hne_jk : p.2.1 j - p.2.1 k ≠ 0 := sub_ne_zero.mpr fun h ↦
      (Finset.mem_erase.mp hk).1 (hinj p hp h).symm
    have hpos : ‖p.2.1 j - p.2.1 k‖ ∈ Ioi (0 : ℝ) := norm_pos_iff.mpr hne_jk
    have hcomp : Continuous (fun q : Space3 × (Fin l → Space3) × (Fin l → Space3) ↦
        ‖q.2.1 j - q.2.1 k‖) :=
      ((continuous_apply j).comp (continuous_fst.comp continuous_snd)).sub
        ((continuous_apply k).comp (continuous_fst.comp continuous_snd)) |>.norm
    exact ContinuousWithinAt.comp
      (f := fun q : Space3 × (Fin l → Space3) × (Fin l → Space3) ↦ ‖q.2.1 j - q.2.1 k‖)
      (hΦc ‖p.2.1 j - p.2.1 k‖ hpos) hcomp.continuousAt.continuousWithinAt fun q hq ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hk).1 (hinj q hq h).symm)
  obtain ⟨p₀, _, hp₀⟩ := hKc.exists_isMaxOn hne hcont
  exact ⟨|configEnergyW l K Φ p₀.2.1|, abs_nonneg _, fun p hp ↦ hp₀ hp⟩

private lemma tendstoUniformlyOn_one_sub_rpow_exp {α : Type*} {Z : Set α} {u : ℕ → α → ℝ}
    {u₀ : α → ℝ} {k : ℝ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M_u : ℝ} (hM_u : ∀ m, ∀ z ∈ Z, |u m z| ≤ M_u)
    (hu : TendstoUniformlyOn u u₀ atTop Z) :
    TendstoUniformlyOn
      (fun m z ↦ (posPart (1 - (u m z) / (3 * (φ m : ℝ) / 2))) ^ (3 * (φ m : ℝ) / 2 - k))
      (fun z ↦ Real.exp (-u₀ z)) atTop Z := by
  let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · exact tendstoUniformlyOn_empty
  have hMu_nn : 0 ≤ M_u := by
    obtain ⟨z₀, hz₀⟩ := hZ_ne; exact (abs_nonneg _).trans (hM_u 0 z₀ hz₀)
  have hu₀_bd : ∀ z ∈ Z, |u₀ z| ≤ M_u := fun z hz ↦
    le_of_tendsto (hu.tendsto_at hz).abs (Eventually.of_forall fun m ↦ hM_u m z hz)
  have hlog_err : ∀ t : ℝ, |t| ≤ 1 / 2 → |Real.log (1 - t) + t| ≤ 2 * t ^ 2 := fun t ht ↦ by
    have ht1 : 0 < 1 - t := by linarith [(abs_le.mp ht).2]
    have hlog_le := Real.log_le_sub_one_of_pos ht1
    have hinv_le := Real.log_le_sub_one_of_pos (inv_pos.mpr ht1)
    rw [Real.log_inv] at hinv_le
    have hup : Real.log (1 - t) + t ≤ 0 := by linarith
    have hlow : -2 * t ^ 2 ≤ Real.log (1 - t) + t := by
      have h1 : Real.log (1 - t) ≥ -(1 - t)⁻¹ + 1 := by linarith
      have h2 : (1 - t)⁻¹ - 1 - t = t ^ 2 / (1 - t) := by field_simp [ht1.ne']; ring
      have h3 : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by
        rw [div_le_iff₀ ht1]; nlinarith [(abs_le.mp ht).2, sq_nonneg t]
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have harg_unif : TendstoUniformlyOn
      (fun m z ↦ (n m - k) * Real.log (1 - u m z / n m))
      (fun z ↦ -u₀ z) atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    let K₀ : ℝ := max (4 * M_u ^ 2) (|k| * M_u) + 1
    have hK0 : 0 < K₀ := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε / 2) (half_pos hε),
      hn_lim.eventually_gt_atTop (max (max (2 * M_u + 1) (|k| + 1)) (4 * K₀ / ε))]
      with m hm hn z hz
    have hn_pos : 0 < n m := by
      have : 2 * M_u + 1 ≤ max (max (2 * M_u + 1) (|k| + 1)) (4 * K₀ / ε) :=
        (le_max_left _ _).trans (le_max_left _ _)
      linarith
    have hm_t : |u m z / n m| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
      have : 2 * M_u + 1 < n m :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hn
      linarith [hM_u m z hz]
    have herr1 := hlog_err (u m z / n m) hm_t
    have herr2 : |(n m - k) * Real.log (1 - u m z / n m) + (1 - k / n m) * u m z| ≤
        2 * |n m - k| * (u m z / n m) ^ 2 := by
      have hid : (n m - k) * Real.log (1 - u m z / n m) + (1 - k / n m) * u m z =
          (n m - k) * (Real.log (1 - u m z / n m) + u m z / n m) := by
        field_simp [hn_pos.ne']
      rw [hid, abs_mul]
      calc |n m - k| * |Real.log (1 - u m z / n m) + u m z / n m|
          ≤ |n m - k| * (2 * (u m z / n m) ^ 2) :=
            mul_le_mul_of_nonneg_left herr1 (abs_nonneg _)
        _ = 2 * |n m - k| * (u m z / n m) ^ 2 := by ring
    have hnk_le : |n m - k| ≤ 2 * n m := by
      have : |k| + 1 < n m := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hn
      rw [abs_sub_le_iff]; constructor <;> linarith [le_abs_self k, neg_le_abs k]
    have hquad : 2 * |n m - k| * (u m z / n m) ^ 2 ≤ 4 * M_u ^ 2 / n m := by
      have hu2 : (u m z) ^ 2 ≤ M_u ^ 2 := by
        rw [← sq_abs (u m z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_u m z hz) 2
      calc 2 * |n m - k| * (u m z / n m) ^ 2
          ≤ 2 * (2 * n m) * (M_u ^ 2 / (n m) ^ 2) := by
            rw [div_pow]; gcongr
        _ = 4 * M_u ^ 2 / n m := by field_simp [hn_pos.ne']; ring
    have htail : |k / n m * u m z| ≤ |k| * M_u / n m := by
      rw [abs_mul, abs_div, abs_of_pos hn_pos, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hM_u m z hz) (abs_nonneg _))
        hn_pos.le
    have hnum_lt : (4 * M_u ^ 2 + |k| * M_u) / n m < ε / 2 := by
      have h4 : 4 * K₀ / ε < n m := lt_of_le_of_lt (le_max_right _ _) hn
      have hK_bd : 4 * M_u ^ 2 + |k| * M_u ≤ 2 * K₀ := by
        dsimp [K₀]
        linarith [le_max_left (4 * M_u ^ 2) (|k| * M_u), le_max_right (4 * M_u ^ 2) (|k| * M_u)]
      calc (4 * M_u ^ 2 + |k| * M_u) / n m
          ≤ (2 * K₀) / n m := div_le_div_of_nonneg_right hK_bd hn_pos.le
        _ < (2 * K₀) / (4 * K₀ / ε) := by gcongr
        _ = ε / 2 := by field_simp [hK0.ne', hε.ne']; norm_num
    have hu_diff : |u₀ z - u m z| < ε / 2 := by simpa [Real.dist_eq] using hm z hz
    let A_err : ℝ := (n m - k) * Real.log (1 - u m z / n m) + (1 - k / n m) * u m z
    have hsum_eq : -u₀ z - (n m - k) * Real.log (1 - u m z / n m) =
        (-A_err - (k / n m * u m z)) - (u₀ z - u m z) := by
      dsimp [A_err]; ring
    rw [Real.dist_eq, hsum_eq]
    have htri : |(-A_err - (k / n m * u m z)) - (u₀ z - u m z)| ≤
        |A_err| + |k / n m * u m z| + |u₀ z - u m z| := by
      calc |(-A_err - (k / n m * u m z)) - (u₀ z - u m z)|
          ≤ |-A_err - (k / n m * u m z)| + |u₀ z - u m z| := abs_sub _ _
        _ ≤ (|-A_err| + |k / n m * u m z|) + |u₀ z - u m z| := by gcongr; exact abs_sub _ _
        _ = |A_err| + |k / n m * u m z| + |u₀ z - u m z| := by rw [abs_neg]
    have herr2' : |A_err| ≤ 4 * M_u ^ 2 / n m := herr2.trans hquad
    have hsum_bd : |A_err| + |k / n m * u m z| ≤ (4 * M_u ^ 2 + |k| * M_u) / n m := by
      rw [add_div]; exact add_le_add herr2' htail
    linarith
  have hexp_unif : TendstoUniformlyOn
      (fun m z ↦ Real.exp ((n m - k) * Real.log (1 - u m z / n m)))
      (fun z ↦ Real.exp (-u₀ z)) atTop Z := by
    let R_u : ℝ := M_u + 1
    have hunif_exp := (isCompact_Icc (a := -R_u) (b := R_u)).uniformContinuousOn_of_continuous
      Real.continuous_exp.continuousOn
    rw [Metric.tendstoUniformlyOn_iff] at harg_unif ⊢; intro ε hε
    obtain ⟨δ_e, hδ_e, hδ_eb⟩ := Metric.uniformContinuousOn_iff.mp hunif_exp ε hε
    filter_upwards [harg_unif (min 1 δ_e) (lt_min zero_lt_one hδ_e)] with m hm z hz
    have h1 := hm z hz
    rw [Real.dist_eq] at h1 ⊢
    have hu0_m : |-u₀ z| ≤ M_u := by rw [abs_neg]; exact hu₀_bd z hz
    have hlt := abs_lt.mp (h1.trans_le (min_le_left _ _))
    have hm1 : (n m - k) * Real.log (1 - u m z / n m) ∈ Icc (-R_u) R_u :=
      ⟨by linarith [(abs_le.mp hu0_m).1], by linarith [(abs_le.mp hu0_m).2]⟩
    have hm2 : -u₀ z ∈ Icc (-R_u) R_u :=
      ⟨by linarith [(abs_le.mp hu0_m).1], by linarith [(abs_le.mp hu0_m).2]⟩
    exact hδ_eb _ hm2 _ hm1 (h1.trans_le (min_le_right _ _))
  rw [Metric.tendstoUniformlyOn_iff] at hexp_unif ⊢; intro ε hε
  filter_upwards [hexp_unif ε hε, hn_lim.eventually_gt_atTop (max 0 (2 * M_u))] with m hm hn z hz
  have hn_pos : 0 < n m := lt_of_le_of_lt (le_max_left _ _) hn
  have hm_lt : 2 * M_u < n m := lt_of_le_of_lt (le_max_right _ _) hn
  have h1sub : 0 < 1 - u m z / n m := by
    rw [sub_pos, div_lt_one hn_pos]
    exact lt_of_le_of_lt (le_trans (le_abs_self _) (hM_u m z hz)) (by linarith)
  rw [posPart_of_nonneg h1sub.le, Real.rpow_def_of_pos h1sub, mul_comm]
  exact hm z hz

private lemma tendstoUniformlyOn_V_Nl {l : ℕ} (ubar : Space3) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    {Kset : Set (Space3 × (Fin l → Space3) × (Fin l → Space3))} (hK : IsBounded Kset) :
    TendstoUniformlyOn
      (fun m (p : Space3 × (Fin l → Space3) × (Fin l → Space3)) ↦
        (∑ j : Fin l, ‖p.1 - ubar + p.2.2 j‖ ^ 2) +
          ((φ m - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ^ 2)
      (fun p ↦ kineticFluctV l ubar p.1 p.2.2) atTop Kset := by
  obtain ⟨M_V, hMV_nn, hMV⟩ := oneCell_kinetic_boundedOn ubar hK
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hnl : Tendsto (fun m ↦ ((φ m - l : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat l).comp hφ)
  filter_upwards [hnl.eventually_gt_atTop ((l : ℝ) * M_V / ε)] with m hm p hp
  have hpos : 0 < ((φ m - l : ℕ) : ℝ) := lt_of_le_of_lt (by positivity) hm
  rw [V_Nl_eq_V_l_add, Real.dist_eq, sub_add_cancel_left, abs_neg,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (sq_nonneg _)), inv_mul_eq_div,
    div_lt_iff₀ hpos]
  calc ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ^ 2
      ≤ (l : ℝ) * M_V := (hMV p hp).2
    _ < ε * ((φ m - l : ℕ) : ℝ) := by
        rw [← div_lt_iff₀' hε]; exact hm

/-- Uniform convergence `(6.30)` of the shifted-temperature partition ratio
`(C_{N k₀ l}(ρ₀, B') / C_{N k₀ l}(ρ₀, B₀)) ^ (n - k₀)` in `(5.22)` to
`exp (B₀² (W_l + V_l) / C(ρ₀, B₀) * ∂_b C(ρ₀, B₀))`. -/
theorem tendstoUniformlyOn_shifted_partition_ratio {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ) {K D ρ₀ B₀ C_b : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hB₀ : 0 < B₀)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀) (ubar : Space3)
    {Kset : Set (Space3 × (Fin l → Space3) × (Fin l → Space3))} (hKset : IsBounded Kset)
    {M_W : ℝ} (hMW : ∀ p ∈ Kset, |configEnergyW l K Φ p.2.1| ≤ M_W) :
    let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
    let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
    let V_Nl (m : ℕ) (p : Space3 × (Fin l → Space3) × (Fin l → Space3)) : ℝ :=
      (∑ j : Fin l, ‖p.1 - ubar + p.2.2 j‖ ^ 2) +
        ((φ m - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ^ 2
    let B' (m : ℕ) (p : Space3 × (Fin l → Space3) × (Fin l → Space3)) : ℝ :=
      B₀ / (1 - (B₀ / n m) * configEnergyW l K Φ p.2.1 - (B₀ / n m) * V_Nl m p)
    TendstoUniformlyOn
      (fun m p ↦
        (C_Nkl (φ m) (5 / 2) l K (εm m) Φ R (B' m p) /
          C_Nkl (φ m) (5 / 2) l K (εm m) Φ R B₀) ^ (n m - 5 / 2))
      (fun p ↦ Real.exp (B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2) /
        C ρ₀ B₀ * C_b))
      atTop Kset := by
  intro n εm V_Nl B'
  rcases (Kset : Set (Space3 × (Fin l → Space3) × (Fin l → Space3))).eq_empty_or_nonempty with
    rfl | ⟨p₀, hp₀⟩
  · exact tendstoUniformlyOn_empty
  have hC_eq : ∀ m b, C_Nkl (φ m) (5 / 2) l K (εm m) Φ R b =
      C_Nkl_rho (φ m) (5 / 2) l K D Φ R ρ₀ b := fun m b ↦ (C_Nkl_rho_def ..).symm
  simp_rw [hC_eq]
  obtain ⟨M_V, hMV_nn, hMV⟩ := oneCell_kinetic_boundedOn ubar hKset
  have hMW_nn : 0 ≤ M_W := (abs_nonneg (configEnergyW l K Φ p₀.2.1)).trans (hMW p₀ hp₀)
  let M_tot : ℝ := M_W + M_V + (l : ℝ) * M_V
  have hM_tot : ∀ m, ∀ p ∈ Kset, |configEnergyW l K Φ p.2.1 + V_Nl m p| ≤ M_tot := fun m p hp ↦ by
    have hV1 : 0 ≤ kineticFluctV l ubar p.1 p.2.2 := by
      rw [kineticFluctV_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hV2 : 0 ≤ ((φ m - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ^ 2 := by
      positivity
    have hV_le : |V_Nl m p| ≤ M_V + (l : ℝ) * M_V := by
      dsimp [V_Nl]; rw [V_Nl_eq_V_l_add, abs_of_nonneg (add_nonneg hV1 hV2)]
      rcases eq_or_lt_of_le (Nat.zero_le (φ m - l)) with h0 | hpos
      · have : ((φ m - l : ℕ) : ℝ) = 0 := by rw [← h0, Nat.cast_zero]
        rw [this, inv_zero, zero_mul, add_zero]
        linarith [(hMV p hp).1, mul_nonneg (Nat.cast_nonneg l) hMV_nn]
      · have hge1 : (1 : ℝ) ≤ ((φ m - l : ℕ) : ℝ) := by exact_mod_cast hpos
        have hinv : ((φ m - l : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
        have h1 : ((φ m - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ^ 2 ≤
            1 * ((l : ℝ) * M_V) := mul_le_mul hinv (hMV p hp).2 (sq_nonneg _) zero_le_one
        linarith [(hMV p hp).1]
    exact (abs_add_le _ _).trans (add_le_add (hMW p hp) hV_le) |>.trans_eq (by dsimp [M_tot]; ring)
  have hS_unif : TendstoUniformlyOn (fun m p ↦ configEnergyW l K Φ p.2.1 + V_Nl m p)
      (fun p ↦ configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2) atTop Kset := by
    have hconst : TendstoUniformlyOn (fun (_ : ℕ) p ↦ configEnergyW l K Φ p.2.1)
        (fun p ↦ configEnergyW l K Φ p.2.1) atTop Kset :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
        Eventually.of_forall fun _ _ _ ↦ by simpa using hε
    exact hconst.add (tendstoUniformlyOn_V_Nl ubar hφ hKset)
  have hb'_lim : TendstoUniformlyOn (fun m p ↦ n m * (B' m p - B₀))
      (fun p ↦ B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2))
      atTop Kset := by
    have hn_lim : Tendsto n atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
        (by norm_num)
    rw [Metric.tendstoUniformlyOn_iff] at hS_unif ⊢; intro ε hε
    let L_b : ℝ := 2 * B₀ ^ 3 * M_tot ^ 2 + 1
    have hLb : 0 < L_b := by positivity
    filter_upwards [hS_unif (ε / (2 * B₀ ^ 2)) (by positivity),
      hn_lim.eventually_gt_atTop (max (2 * B₀ * M_tot + 1) (2 * L_b / ε))] with m hm hn p hp
    have hn_pos : 0 < n m := by
      have : 2 * B₀ * M_tot + 1 ≤ max (2 * B₀ * M_tot + 1) (2 * L_b / ε) := le_max_left _ _
      linarith [mul_nonneg hB₀.le (by positivity : 0 ≤ M_tot)]
    have hS_bd := hM_tot m p hp
    have hden_pos : 1 / 2 < 1 - (B₀ / n m) * (configEnergyW l K Φ p.2.1 + V_Nl m p) := by
      have hgt : 2 * B₀ * M_tot + 1 < n m := lt_of_le_of_lt (le_max_left _ _) hn
      have hdiv : (B₀ / n m) * |configEnergyW l K Φ p.2.1 + V_Nl m p| ≤ B₀ * M_tot / n m := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hS_bd hB₀.le) hn_pos.le
      have hlt2 : B₀ * M_tot / n m < 1 / 2 := by
        rw [div_lt_iff₀ hn_pos]; linarith
      linarith [le_abs_self (configEnergyW l K Φ p.2.1 + V_Nl m p),
        mul_le_mul_of_nonneg_left (le_abs_self (configEnergyW l K Φ p.2.1 + V_Nl m p))
          (div_nonneg hB₀.le hn_pos.le)]
    let u : ℝ := (B₀ / n m) * (configEnergyW l K Φ p.2.1 + V_Nl m p)
    have hdu : 1 - u ≠ 0 := by dsimp [u]; linarith
    have hB'_eq : n m * (B' m p - B₀) =
        B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + V_Nl m p) / (1 - u) := by
      have hden_eq : 1 - (B₀ / n m) * configEnergyW l K Φ p.2.1 - (B₀ / n m) * V_Nl m p =
          1 - u := by dsimp [u]; ring
      have hfrac : B₀ / (1 - u) - B₀ = B₀ * u / (1 - u) := by field_simp [hdu]; ring
      dsimp [B']; rw [hden_eq, hfrac]; dsimp [u]; field_simp [hn_pos.ne']
    have herr_inv : |B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + V_Nl m p) / (1 - u) -
        B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + V_Nl m p)| ≤ L_b / n m := by
      have hfrac : B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + V_Nl m p) / (1 - u) -
          B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + V_Nl m p) =
          B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + V_Nl m p) * u / (1 - u) := by
        field_simp [hdu]; ring
      have hid : B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + V_Nl m p) / (1 - u) -
          B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + V_Nl m p) =
          B₀ ^ 3 * (configEnergyW l K Φ p.2.1 + V_Nl m p) ^ 2 / (n m * (1 - u)) := by
        rw [hfrac]; dsimp [u]; field_simp [hn_pos.ne']
      rw [hid, abs_div, abs_of_pos (mul_pos hn_pos (by linarith))]
      have hnum : |B₀ ^ 3 * (configEnergyW l K Φ p.2.1 + V_Nl m p) ^ 2| ≤ B₀ ^ 3 * M_tot ^ 2 := by
        rw [abs_mul, abs_of_pos (pow_pos hB₀ 3), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hS_bd 2)
          (pow_pos hB₀ 3).le
      calc |B₀ ^ 3 * (configEnergyW l K Φ p.2.1 + V_Nl m p) ^ 2| / (n m * (1 - u))
          ≤ (B₀ ^ 3 * M_tot ^ 2) / (n m * (1 / 2)) :=
            div_le_div₀ (by positivity) hnum (by positivity)
              (mul_le_mul_of_nonneg_left hden_pos.le hn_pos.le)
        _ = 2 * B₀ ^ 3 * M_tot ^ 2 / n m := by ring
        _ ≤ L_b / n m := div_le_div_of_nonneg_right (by dsimp [L_b]; linarith) hn_pos.le
    have hL_lt : L_b / n m < ε / 2 := by
      have : 2 * L_b / ε < n m := lt_of_le_of_lt (le_max_right _ _) hn
      rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hε] at this; linarith
    have hm_diff : |B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2) -
        B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + V_Nl m p)| < ε / 2 := by
      have hm1 : |(configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2) -
          (configEnergyW l K Φ p.2.1 + V_Nl m p)| < ε / (2 * B₀ ^ 2) := by
        simpa [Real.dist_eq] using hm p hp
      rw [← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hB₀)]
      calc B₀ ^ 2 * |(configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2) -
            (configEnergyW l K Φ p.2.1 + V_Nl m p)|
          < B₀ ^ 2 * (ε / (2 * B₀ ^ 2)) := mul_lt_mul_of_pos_left hm1 (sq_pos_of_pos hB₀)
        _ = ε / 2 := by field_simp [hB₀.ne']
    rw [Real.dist_eq, hB'_eq, abs_sub_comm]
    have htri := abs_sub_le (B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + V_Nl m p) / (1 - u))
      (B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + V_Nl m p))
      (B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2))
    rw [abs_sub_comm (B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + V_Nl m p)) _] at htri
    linarith
  have hM_β : ∀ p ∈ Kset,
      |B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2)| ≤
        B₀ ^ 2 * (M_W + M_V) := fun p hp ↦ by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hB₀)]
    have hV0 : 0 ≤ kineticFluctV l ubar p.1 p.2.2 := by
      rw [kineticFluctV_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans
        (add_le_add (hMW p hp) (by rw [abs_of_nonneg hV0]; exact (hMV p hp).1)))
      (sq_pos_of_pos hB₀).le
  exact tendstoUniformlyOn_C_Nkl_ratio_pow_of_n_sub hΦ (5 / 2) l hK hD hρ₀ hB₀ hR_pos hφ hlim
    hC_pos hCb hM_β hb'_lim

private lemma tendstoUniformlyOn_const_gl {α : Type*} {Z : Set α} (g : α → ℝ) :
    TendstoUniformlyOn (fun (_ : ℕ) z ↦ g z) g atTop Z :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε

private lemma tendstoUniformlyOn_mul_bounded {α : Type*} {Z : Set α} {f₁ f₂ : ℕ → α → ℝ}
    {g₁ g₂ : α → ℝ} {M₁ M₂ : ℝ} (hM₁ : ∀ z ∈ Z, |g₁ z| ≤ M₁)
    (hM₂ : ∀ᶠ m in atTop, ∀ z ∈ Z, |f₂ m z| ≤ M₂)
    (hf₁ : TendstoUniformlyOn f₁ g₁ atTop Z) (hf₂ : TendstoUniformlyOn f₂ g₂ atTop Z) :
    TendstoUniformlyOn (fun m z ↦ f₁ m z * f₂ m z) (fun z ↦ g₁ z * g₂ z) atTop Z := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact tendstoUniformlyOn_empty
  have hM1_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ z₀ hz₀)
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp hM₂
  have hM2_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hm₂ m₂ le_rfl z₀ hz₀)
  rw [Metric.tendstoUniformlyOn_iff] at hf₁ hf₂ ⊢; intro ε hε
  let B₁ : ℝ := M₁ + 1; let B₂ : ℝ := M₂ + 1
  filter_upwards [hf₁ (ε / (2 * B₂)) (by positivity), hf₂ (ε / (2 * B₁)) (by positivity),
    hM₂] with m hm1 hm2 hfb z hz
  have h1 : |g₁ z - f₁ m z| < ε / (2 * B₂) := by simpa [Real.dist_eq] using hm1 z hz
  have h2 : |g₂ z - f₂ m z| < ε / (2 * B₁) := by simpa [Real.dist_eq] using hm2 z hz
  have hid : g₁ z * g₂ z - f₁ m z * f₂ m z =
      g₁ z * (g₂ z - f₂ m z) + (g₁ z - f₁ m z) * f₂ m z := by ring
  rw [Real.dist_eq, hid]
  have ha1 : |g₁ z * (g₂ z - f₂ m z)| < ε / 2 := by
    rw [abs_mul]
    calc |g₁ z| * |g₂ z - f₂ m z|
        ≤ M₁ * |g₂ z - f₂ m z| := mul_le_mul_of_nonneg_right (hM₁ z hz) (abs_nonneg _)
      _ ≤ B₁ * |g₂ z - f₂ m z| :=
          mul_le_mul_of_nonneg_right (by dsimp [B₁]; linarith) (abs_nonneg _)
      _ < B₁ * (ε / (2 * B₁)) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : B₁ ≠ 0)]
  have ha2 : |(g₁ z - f₁ m z) * f₂ m z| < ε / 2 := by
    rw [abs_mul]
    calc |g₁ z - f₁ m z| * |f₂ m z|
        ≤ |g₁ z - f₁ m z| * M₂ := mul_le_mul_of_nonneg_left (hfb z hz) (abs_nonneg _)
      _ ≤ |g₁ z - f₁ m z| * B₂ := mul_le_mul_of_nonneg_left (by dsimp [B₂]; linarith) (abs_nonneg _)
      _ < (ε / (2 * B₂)) * B₂ := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : B₂ ≠ 0)]
  exact (abs_add_le _ _).trans_lt (add_lt_add ha1 ha2) |>.trans_eq (add_halves ε)

private lemma tendstoUniformlyOn_const_seq_mul {α : Type*} {Z : Set α} {c : ℕ → ℝ} {c₀ : ℝ}
    {f : ℕ → α → ℝ} {g : α → ℝ} {M : ℝ} (hM : ∀ z ∈ Z, |g z| ≤ M)
    (hc : Tendsto c atTop (𝓝 c₀)) (hf : TendstoUniformlyOn f g atTop Z) :
    TendstoUniformlyOn (fun m z ↦ c m * f m z) (fun z ↦ c₀ * g z) atTop Z := by
  have hc_unif : TendstoUniformlyOn (fun m (_ : α) ↦ c m) (fun _ ↦ c₀) atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hc ε hε] with m hm _ _; simpa [dist_comm] using hm
  have hc_bd : ∀ z ∈ Z, |(fun _ : α ↦ c₀) z| ≤ |c₀| := fun _ _ ↦ le_rfl
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hf 1 zero_lt_one)
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact tendstoUniformlyOn_empty
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM z₀ hz₀)
  have hf_bd : ∀ᶠ m in atTop, ∀ z ∈ Z, |f m z| ≤ M + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf 1 zero_lt_one] with m hm z hz
    have h1 : |f m z - g z| < 1 := by
      rw [abs_sub_comm]; simpa [Real.dist_eq] using hm z hz
    have hsub := abs_sub_le (f m z) (g z) 0
    simp only [sub_zero] at hsub
    linarith [hsub, (abs_lt.mp h1).2, hM z hz]
  exact tendstoUniformlyOn_mul_bounded hc_bd hf_bd hc_unif hf

/-- Automatic strict positivity `0 < 1 - (B₀ / C(ρ₀, B₀)) * ∂_b C(ρ₀, B₀)` from the a priori
Morrey lower bound `C_{N,0,l}^{n} ≤ (1 + 2 b K L / 3) * C_{N,1,l}^{n-1}` and convexity of `C`. -/
theorem one_sub_b_div_C_mul_deriv_pos {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ) {K D ρ₀ B₀ C_b : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hB₀ : 0 < B₀)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀) :
    0 < 1 - (B₀ / C ρ₀ B₀) * C_b := by
  obtain ⟨L, hL_nn, hL⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
  have hC_cont := C_limit_continuousOn hΦ hK hD hR_pos hφ hlim
  have hb_cont : ContinuousAt (C ρ₀) B₀ := by
    have hmem : Set.Ioi (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∈ 𝓝 (ρ₀, B₀) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Ioi_mem_nhds hρ₀) (Ici_mem_nhds hB₀)
    have hca : ContinuousAt (fun p : ℝ × ℝ ↦ C p.1 p.2) (ρ₀, B₀) :=
      (hC_cont.continuousWithinAt
        (Set.mk_mem_prod (Set.mem_Ioi.mpr hρ₀) (Set.mem_Ici.mpr hB₀.le))).continuousAt hmem
    exact hca.comp (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.continuousAt_iff.mp hb_cont (C ρ₀ B₀ / 2) (half_pos hC_pos)
  let b₁ : ℝ := B₀ + min 1 (δ₁ / 2)
  have hb₁_gt : B₀ < b₁ := by dsimp [b₁]; linarith [lt_min zero_lt_one (half_pos hδ₁)]
  have hK_sub : ({ρ₀} : Set ℝ) ×ˢ Icc B₀ b₁ ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 := fun p hp ↦
    ⟨by rw [mem_singleton_iff.mp hp.1]; exact hρ₀, hB₀.le.trans hp.2.1⟩
  have hK_unif := hlim ({ρ₀} ×ˢ Icc B₀ b₁) hK_sub (isCompact_singleton.prod isCompact_Icc)
  have hC_ge_half : ∀ t ∈ Icc B₀ b₁, C ρ₀ B₀ / 2 ≤ C ρ₀ t := fun t ht ↦ by
    have hdt : dist t B₀ < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have ht_le : t ≤ B₀ + δ₁ / 2 := ht.2.trans (by dsimp [b₁]; linarith [min_le_right 1 (δ₁ / 2)])
      linarith
    have hlt := abs_lt.mp (by simpa [Real.dist_eq] using hδ₁_sub hdt)
    linarith
  have hCm_pos : ∀ᶠ m in atTop, ∀ t ∈ Icc B₀ b₁, 0 < C_Nkl_rho (φ m) 0 l K D Φ R ρ₀ t := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hK_unif (C ρ₀ B₀ / 4) (by positivity)]
      with m hm t ht
    have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hm (ρ₀, t) ⟨mem_singleton ρ₀, ht⟩)
    linarith [hC_ge_half t ht]
  let c : ℝ := (2 / 3 : ℝ) * K * L
  have hc_nn : 0 ≤ c := by positivity
  have hmono : ∀ᶠ m in atTop, ∀ t ∈ Icc B₀ b₁,
      C_Nkl_rho (φ m) 0 l K D Φ R ρ₀ t / (1 + c * t) ≤
        C_Nkl_rho (φ m) 0 l K D Φ R ρ₀ B₀ / (1 + c * B₀) := by
    filter_upwards [hCm_pos, hφ.eventually_ge_atTop 2] with m hm_pos hm2
    let N := φ m
    let n : ℝ := 3 * (N : ℝ) / 2
    let ε := (ρ₀ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)
    have hm1 : 1 ≤ N := by dsimp [N]; omega
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm2
    have hN_pos : (0 : ℝ) < N := by linarith
    have hn_pos : 0 < n := by dsimp [n]; linarith
    have hε : 0 < ε := Real.rpow_pos_of_pos (div_pos (mul_pos hρ₀ hR_pos) (mul_pos hN_pos hD)) _
    have hnp : 1 < n - 0 := by dsimp [n]; linarith
    let g : ℝ → ℝ := fun t ↦ C_Nkl_rho N 0 l K D Φ R ρ₀ t / (1 + c * t)
    have hg_cont : ContinuousOn g (Icc B₀ b₁) := by
      have hCc : ContinuousOn (C_Nkl_rho N 0 l K D Φ R ρ₀) (Icc B₀ b₁) :=
        (C_Nkl_rho_joint_continuousOn (N := N) (k := 0) hΦ hm1 (by linarith) hK hD hR_pos
          (l := l)).comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
          hK_sub ⟨mem_singleton ρ₀, ht⟩
      exact hCc.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun t ht ↦ (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg hc_nn (hB₀.le.trans ht.1))).ne'
    have hfC_eq : C_Nkl_rho N 0 l K D Φ R ρ₀ = C_Nkl N 0 l K ε Φ R :=
      funext fun _ ↦ C_Nkl_rho_def ..
    have hg_anti : AntitoneOn g (Icc B₀ b₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc B₀ b₁) hg_cont ?_ fun t ht ↦ ?_
      · intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := hB₀.trans ht.1
        have hC_t : 0 < C_Nkl N 0 l K ε Φ R t := by
          rw [← C_Nkl_rho_def]; exact hm_pos t (Set.Ioo_subset_Icc_self ht)
        have hd_C := hfC_eq ▸ hasDerivAt_C_Nkl hΦ hm1 hnp hK hε ht_pos hR_pos hC_t
        have hden_ne : (1 + c * t) ≠ 0 :=
          (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc_nn ht_pos.le)).ne'
        have hd_den : HasDerivAt (fun x : ℝ ↦ 1 + c * x) c t :=
          ((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul c)).congr_deriv
            (by simp)
        exact (hd_C.div hd_den hden_ne).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have ht_pos : 0 < t := hB₀.trans ht.1
        have hC_t : 0 < C_Nkl N 0 l K ε Φ R t := by
          rw [← C_Nkl_rho_def]; exact hm_pos t (Set.Ioo_subset_Icc_self ht)
        have hd_C := hfC_eq ▸ hasDerivAt_C_Nkl hΦ hm1 hnp hK hε ht_pos hR_pos hC_t
        have hd_den : HasDerivAt (fun x : ℝ ↦ 1 + c * x) c t :=
          ((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul c)).congr_deriv
            (by simp)
        have hden_ne : (1 + c * t) ≠ 0 :=
          (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc_nn ht_pos.le)).ne'
        have hd_g : HasDerivAt g _ t := hd_C.div hd_den hden_ne
        rw [hd_g.deriv, ← hd_C.deriv]
        have hsq : C_Nkl_pow N 0 l K ε Φ R t ≤ (1 + c * t) * C_Nkl_pow N 1 l K ε Φ R t := by
          let S : Set (Config3 (N - l)) := Set.pi Set.univ (fun _ : Fin (N - l) ↦ R)
          have h_fin_S := fact_volume_pi_lt_top (N - l) hR_pos
          have hW_lb : ∀ᵐ y ∂(volume.restrict S), -((N : ℝ) * K * L) ≤ W_Nl_free K ε Φ y := by
            filter_upwards [ae_restrict_of_ae (ae_injective_config3 (N - l))] with y hy
            rw [W_Nl_free_def]
            have h1 := mul_le_mul_of_nonneg_left (hL hε (N - l) y hy) hK
            have hmN : ((N - l : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N l
            nlinarith [mul_nonneg hK hL_nn]
          have hW_meas := aestronglyMeasurable_wFree K ε (hasMorreyPairPotential_continuousOn hΦ)
            hε S
          have hint0 := integrableOn_posPart_energy hW_meas hW_lb (by positivity)
            (div_nonneg ht_pos.le hn_pos.le) (p := n - 0) (by linarith) hR_pos
          have hint1 := integrableOn_posPart_energy hW_meas hW_lb (by positivity)
            (div_nonneg ht_pos.le hn_pos.le) (p := n - 1) (by linarith) hR_pos
          have hae : ∀ᵐ y ∂(volume.restrict S),
              posPart (1 - (t / n) * W_Nl_free K ε Φ y) ^ (n - 0) ≤
                (1 + c * t) * posPart (1 - (t / n) * W_Nl_free K ε Φ y) ^ (n - 1) := by
            filter_upwards [hW_lb] with y hy
            let u : ℝ := posPart (1 - (t / n) * W_Nl_free K ε Φ y)
            have hu_le : u ≤ 1 + c * t := by
              dsimp [u, c]; rw [posPart_def]
              have h1 := mul_le_mul_of_nonneg_left hy (div_nonneg ht_pos.le hn_pos.le)
              have hcalc : (t / n) * ((N : ℝ) * K * L) = (2 / 3 : ℝ) * K * L * t := by
                dsimp [n]; field_simp [hN_pos.ne']
              exact max_le (by linarith) (by positivity)
            rcases (posPart_nonneg (1 - (t / n) * W_Nl_free K ε Φ y)).eq_or_lt with hu0 | hu_pos
            · rw [← hu0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero]
            · rw [show (posPart (1 - (t / n) * W_Nl_free K ε Φ y)) = u from rfl,
                show n - 0 = 1 + (n - 1) by ring, Real.rpow_add hu_pos, Real.rpow_one]
              exact mul_le_mul_of_nonneg_right hu_le (Real.rpow_nonneg hu_pos.le _)
          have hint_le := (integral_mono_ae hint0 (hint1.const_mul _) hae).trans_eq
            (integral_const_mul _ _)
          rw [C_Nkl_pow_def, C_Nkl_pow_def]
          exact (mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hR_pos.le _)).trans_eq
            (by ring)
        have hC_pow_pos : 0 < C_Nkl_pow N 0 l K ε Φ R t :=
          (c_nkl_pos_iff_pow_pos (by linarith : 0 < n - 0)).mp hC_t
        have h617 := b_mul_inv_C_Nkl_deriv_eq hΦ hm1 hnp hK hε ht_pos hR_pos hC_t
        have hpow_inv : C_Nkl N 0 l K ε Φ R t ^ (-(n - 0)) =
            (C_Nkl_pow N 0 l K ε Φ R t)⁻¹ := by
          rw [C_Nkl_def, ← Real.rpow_mul (C_Nkl_pow_nonneg ..)]
          dsimp [n]; rw [mul_neg, inv_mul_cancel₀ (by linarith : 3 * (N : ℝ) / 2 - 0 ≠ 0),
            Real.rpow_neg_one]
        have hinv_le : (1 + c * t)⁻¹ ≤
            C_Nkl N 0 l K ε Φ R t ^ (-(n - 0)) * C_Nkl_pow N (0 + 1) l K ε Φ R t := by
          rw [hpow_inv, zero_add]
          rw [inv_mul_eq_div, le_div_iff₀ hC_pow_pos, inv_mul_eq_div, div_le_iff₀ (by positivity)]
          linarith
        have hderiv_le : t * (C_Nkl N 0 l K ε Φ R t)⁻¹ * deriv (C_Nkl N 0 l K ε Φ R) t ≤
            c * t / (1 + c * t) := by
          have h1 : 1 - (1 + c * t)⁻¹ = c * t / (1 + c * t) := by
            field_simp [(by positivity : 1 + c * t ≠ 0)]; ring
          linarith
        have hC_deriv_le : deriv (C_Nkl_rho N 0 l K D Φ R ρ₀) t * (1 + c * t) -
            C_Nkl_rho N 0 l K D Φ R ρ₀ t * c ≤ 0 := by
          rw [hfC_eq]
          have hmul : deriv (C_Nkl N 0 l K ε Φ R) t * (1 + c * t) ≤
              C_Nkl N 0 l K ε Φ R t * c := by
            have hd_t : deriv (C_Nkl N 0 l K ε Φ R) t ≤
                C_Nkl N 0 l K ε Φ R t * (c / (1 + c * t)) := by
              have hdiv_t : (C_Nkl N 0 l K ε Φ R t)⁻¹ * deriv (C_Nkl N 0 l K ε Φ R) t ≤
                  c / (1 + c * t) := by
                have h3 : c * t / (1 + c * t) = t * (c / (1 + c * t)) := by ring
                have h2 : t * ((C_Nkl N 0 l K ε Φ R t)⁻¹ * deriv (C_Nkl N 0 l K ε Φ R) t) ≤
                    t * (c / (1 + c * t)) := by
                  rw [h3] at hderiv_le; simpa only [mul_assoc] using hderiv_le
                exact le_of_mul_le_mul_left h2 ht_pos
              have h3 := mul_le_mul_of_nonneg_left hdiv_t hC_t.le
              rwa [← mul_assoc, mul_inv_cancel₀ hC_t.ne', one_mul] at h3
            calc deriv (C_Nkl N 0 l K ε Φ R) t * (1 + c * t)
                ≤ (C_Nkl N 0 l K ε Φ R t * (c / (1 + c * t))) * (1 + c * t) :=
                  mul_le_mul_of_nonneg_right hd_t (by positivity)
              _ = C_Nkl N 0 l K ε Φ R t * c := by
                  field_simp [(by positivity : 1 + c * t ≠ 0)]
          linarith
        exact div_nonpos_of_nonpos_of_nonneg hC_deriv_le (sq_nonneg _)
    intro t ht
    exact hg_anti ⟨le_rfl, hb₁_gt.le⟩ ht ht.1
  have hC_mono : ∀ t ∈ Icc B₀ b₁, C ρ₀ t / (1 + c * t) ≤ C ρ₀ B₀ / (1 + c * B₀) := by
    intro t ht
    have ht_lim : Tendsto (fun m ↦ C_Nkl_rho (φ m) 0 l K D Φ R ρ₀ t / (1 + c * t)) atTop
        (𝓝 (C ρ₀ t / (1 + c * t))) :=
      (hK_unif.tendsto_at (x := (ρ₀, t)) ⟨mem_singleton ρ₀, ht⟩).div_const _
    have hb_lim : Tendsto (fun m ↦ C_Nkl_rho (φ m) 0 l K D Φ R ρ₀ B₀ / (1 + c * B₀)) atTop
        (𝓝 (C ρ₀ B₀ / (1 + c * B₀))) :=
      (hK_unif.tendsto_at (x := (ρ₀, B₀)) ⟨mem_singleton ρ₀, ⟨le_rfl, hb₁_gt.le⟩⟩).div_const _
    exact le_of_tendsto_of_tendsto ht_lim hb_lim (hmono.mono fun m hm ↦ hm t ht)
  have hslope_le : ∀ t ∈ Ioc B₀ b₁,
      slope (C ρ₀) B₀ t ≤ C ρ₀ B₀ * c / (1 + c * B₀) := fun t ht ↦ by
    have hdt : 0 < t - B₀ := sub_pos.mpr ht.1
    have ht_pos : 0 < t := hB₀.trans ht.1
    have hct := hC_mono t ⟨ht.1.le, ht.2⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hct
    have hdiff : (C ρ₀ t - C ρ₀ B₀) * (1 + c * B₀) ≤ C ρ₀ B₀ * c * (t - B₀) := by linarith
    rw [slope_def_field, div_le_div_iff₀ hdt (by positivity)]
    linarith
  have hslope_lim : Tendsto (slope (C ρ₀) B₀) (𝓝[>] B₀) (𝓝 C_b) :=
    (hasDerivAt_iff_tendsto_slope.mp hCb).mono_left (nhdsWithin_mono B₀ fun _ h ↦ h.ne')
  have hCb_le : C_b ≤ C ρ₀ B₀ * c / (1 + c * B₀) :=
    le_of_tendsto hslope_lim (Filter.eventually_of_mem (Ioc_mem_nhdsGT hb₁_gt) fun t ht ↦
      hslope_le t ht)
  have hfrac_le : (B₀ / C ρ₀ B₀) * C_b ≤ B₀ * c / (1 + c * B₀) := by
    calc (B₀ / C ρ₀ B₀) * C_b
        ≤ (B₀ / C ρ₀ B₀) * (C ρ₀ B₀ * c / (1 + c * B₀)) :=
          mul_le_mul_of_nonneg_left hCb_le (div_nonneg hB₀.le hC_pos.le)
      _ = B₀ * c / (1 + c * B₀) := by field_simp [hC_pos.ne']
  have hinv_pos : 0 < (1 + c * B₀)⁻¹ := inv_pos.mpr (by positivity)
  have hsub_eq : 1 - B₀ * c / (1 + c * B₀) = (1 + c * B₀)⁻¹ := by
    field_simp [(by positivity : 1 + c * B₀ ≠ 0)]; ring
  linarith

/-- Strict positivity of the dressed inverse temperature
`A₀ = B₀ (1 - (B₀ / C₀) ∂_b C)` in `(6.5)`. -/
theorem dressedTempInv_pos {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ) {K D ρ₀ B₀ C_b : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hB₀ : 0 < B₀)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀) :
    0 < dressedTempInv B₀ (C ρ₀ B₀) C_b := by
  rw [dressedTempInv_def]
  exact mul_pos hB₀ (one_sub_b_div_C_mul_deriv_pos hΦ l hK hD hρ₀ hB₀ hR_pos hφ hlim hC_pos hCb)

/-- Uniform convergence of the explicit prefactor of `g_{Nkl}` in the printed `(5.22)` formula
`phiNl_oneCell` to `(B₀ / π)^{3l/2} exp (-A₀ (V_l + W_l)) ρ₀^l` with dressed inverse temperature
`A₀` from `(6.5)`. (See `tendstoUniformlyOn_phiNl_exact_prefactor` and
`errata_5_20_6_31_prefactor_factor` for the `(A₀ / π)^{3l/2}` factor in `(6.31)` vs `(5.17)`.) -/
theorem tendstoUniformlyOn_phiNl_prefactor {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ) {K D ρ₀ B₀ C_b : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (hB₀ : 0 < B₀)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀) (ubar : Space3)
    {Kset : Set (Space3 × (Fin l → Space3) × (Fin l → Space3))} (hKset : IsBounded Kset)
    {M_W : ℝ} (hMW : ∀ p ∈ Kset, |configEnergyW l K Φ p.2.1| ≤ M_W) :
    let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
    let k₀ : ℝ := 5 / 2
    let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
    let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
    let V_Nl (m : ℕ) (p : Space3 × (Fin l → Space3) × (Fin l → Space3)) : ℝ :=
      (∑ j : Fin l, ‖p.1 - ubar + p.2.2 j‖ ^ 2) +
        ((φ m - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ^ 2
    let B' (m : ℕ) (p : Space3 × (Fin l → Space3) × (Fin l → Space3)) : ℝ :=
      B₀ / (1 - (B₀ / n m) * configEnergyW l K Φ p.2.1 - (B₀ / n m) * V_Nl m p)
    let A₀ : ℝ := dressedTempInv B₀ (C ρ₀ B₀) C_b
    TendstoUniformlyOn
      (fun m p ↦
        hatK (φ m) l * (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) *
          (posPart (1 - (B₀ / n m) * configEnergyW l K Φ p.2.1 - (B₀ / n m) * V_Nl m p)) ^
            (n m - k₁) *
          ρ₀ ^ l *
          (C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
            C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀))
      (fun p ↦ (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) *
        Real.exp (-A₀ * (kineticFluctV l ubar p.1 p.2.2 + configEnergyW l K Φ p.2.1)) * ρ₀ ^ l)
      atTop Kset := by
  intro n k₀ k₁ εm V_Nl B' A₀
  rcases (Kset : Set (Space3 × (Fin l → Space3) × (Fin l → Space3))).eq_empty_or_nonempty with
    rfl | ⟨p₀, hp₀⟩
  · exact tendstoUniformlyOn_empty
  obtain ⟨M_V, hMV_nn, hMV⟩ := oneCell_kinetic_boundedOn ubar hKset
  have hMW_nn : 0 ≤ M_W := (abs_nonneg (configEnergyW l K Φ p₀.2.1)).trans (hMW p₀ hp₀)
  let M_tot : ℝ := M_W + M_V + (l : ℝ) * M_V
  let u : ℕ → Space3 × (Fin l → Space3) × (Fin l → Space3) → ℝ :=
    fun m p ↦ B₀ * (configEnergyW l K Φ p.2.1 + V_Nl m p)
  let u₀ : Space3 × (Fin l → Space3) × (Fin l → Space3) → ℝ :=
    fun p ↦ B₀ * (configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2)
  have hMu : ∀ m, ∀ p ∈ Kset, |u m p| ≤ B₀ * M_tot := fun m p hp ↦ by
    have hV1 : 0 ≤ kineticFluctV l ubar p.1 p.2.2 := by
      rw [kineticFluctV_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hV2 : 0 ≤ ((φ m - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ^ 2 := by
      positivity
    have hV_le : |V_Nl m p| ≤ M_V + (l : ℝ) * M_V := by
      dsimp [V_Nl]; rw [V_Nl_eq_V_l_add, abs_of_nonneg (add_nonneg hV1 hV2)]
      rcases eq_or_lt_of_le (Nat.zero_le (φ m - l)) with h0 | hpos
      · have : ((φ m - l : ℕ) : ℝ) = 0 := by rw [← h0, Nat.cast_zero]
        rw [this, inv_zero, zero_mul, add_zero]
        linarith [(hMV p hp).1, mul_nonneg (Nat.cast_nonneg l) hMV_nn]
      · have hge1 : (1 : ℝ) ≤ ((φ m - l : ℕ) : ℝ) := by exact_mod_cast hpos
        have hinv : ((φ m - l : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
        have h1 : ((φ m - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ^ 2 ≤
            1 * ((l : ℝ) * M_V) := mul_le_mul hinv (hMV p hp).2 (sq_nonneg _) zero_le_one
        linarith [(hMV p hp).1]
    dsimp [u]; rw [abs_mul, abs_of_pos hB₀]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hMW p hp) hV_le)
      |>.trans_eq (by dsimp [M_tot]; ring)) hB₀.le
  have hu_unif : TendstoUniformlyOn u u₀ atTop Kset := by
    have hS : TendstoUniformlyOn (fun m p ↦ configEnergyW l K Φ p.2.1 + V_Nl m p)
        (fun p ↦ configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2) atTop Kset :=
      (tendstoUniformlyOn_const_gl _).add (tendstoUniformlyOn_V_Nl ubar hφ hKset)
    rw [Metric.tendstoUniformlyOn_iff] at hS ⊢; intro ε hε
    filter_upwards [hS (ε / B₀) (div_pos hε hB₀)] with m hm p hp
    have h1 := hm p hp; rw [Real.dist_eq] at h1 ⊢
    dsimp [u, u₀]; rw [← mul_sub, abs_mul, abs_of_pos hB₀]
    exact (mul_lt_mul_of_pos_left h1 hB₀).trans_eq (by field_simp [hB₀.ne'])
  have hpow_unif := tendstoUniformlyOn_one_sub_rpow_exp (k := k₁) hφ hMu hu_unif
  have hC_unif := tendstoUniformlyOn_shifted_partition_ratio hΦ l hK hD hρ₀ hB₀ hR_pos hφ hlim
    hC_pos hCb ubar hKset hMW
  let g₁ := fun p : Space3 × (Fin l → Space3) × (Fin l → Space3) ↦ Real.exp (-u₀ p)
  let g₂ := fun p : Space3 × (Fin l → Space3) × (Fin l → Space3) ↦
    Real.exp (B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2) /
      C ρ₀ B₀ * C_b)
  have hM1 : ∀ p ∈ Kset, |g₁ p| ≤ Real.exp (B₀ * M_tot) := fun p hp ↦ by
    dsimp [g₁]; rw [abs_of_pos (Real.exp_pos _)]
    have hbd : |u₀ p| ≤ B₀ * M_tot := le_of_tendsto (hu_unif.tendsto_at hp).abs
      (Eventually.of_forall fun m ↦ hMu m p hp)
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hbd).1])
  have hM2_g : ∀ p ∈ Kset, |g₂ p| ≤
      Real.exp (B₀ ^ 2 * (M_W + M_V) * |C_b| / C ρ₀ B₀) := fun p hp ↦ by
    dsimp [g₂]; rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hV0 : 0 ≤ kineticFluctV l ubar p.1 p.2.2 := by
      rw [kineticFluctV_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum : |configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2| ≤ M_W + M_V :=
      (abs_add_le _ _).trans (add_le_add (hMW p hp) (by rw [abs_of_nonneg hV0]; exact (hMV p hp).1))
    calc B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2) / C ρ₀ B₀ * C_b
        ≤ |B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2) /
            C ρ₀ B₀ * C_b| := le_abs_self _
      _ = B₀ ^ 2 * |configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2| * |C_b| /
            C ρ₀ B₀ := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hB₀), abs_of_pos hC_pos,
            div_mul_eq_mul_div]
      _ ≤ B₀ ^ 2 * (M_W + M_V) * |C_b| / C ρ₀ B₀ := by gcongr
  have hM2_ev : ∀ᶠ m in atTop, ∀ p ∈ Kset,
      |(C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
        C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀)| ≤
        Real.exp (B₀ ^ 2 * (M_W + M_V) * |C_b| / C ρ₀ B₀) + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hC_unif 1 zero_lt_one] with m hm p hp
    have h1 : |((C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
        C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀)) - g₂ p| < 1 := by
      rw [abs_sub_comm]; simpa [Real.dist_eq, g₂, n, k₀, εm, V_Nl, B'] using hm p hp
    have hsub := abs_sub_le ((C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
        C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀)) (g₂ p) 0
    simp only [sub_zero] at hsub
    linarith [hsub, (abs_lt.mp h1).2, hM2_g p hp]
  have hprod_unif : TendstoUniformlyOn
      (fun m p ↦
        (posPart (1 - u m p / n m)) ^ (n m - k₁) *
          (C_Nkl (φ m) k₀ l K (εm m) Φ R (B' m p) /
            C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (n m - k₀))
      (fun p ↦ g₁ p * g₂ p) atTop Kset :=
    tendstoUniformlyOn_mul_bounded hM1 hM2_ev hpow_unif hC_unif
  have hhatK_lim : Tendsto (fun m ↦ hatK (φ m) l * ((B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * ρ₀ ^ l))
      atTop (𝓝 (1 * ((B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) * ρ₀ ^ l))) :=
    ((tendsto_hatK_one l).comp hφ).mul tendsto_const_nhds
  have hMprod : ∀ p ∈ Kset, |g₁ p * g₂ p| ≤
      Real.exp (B₀ * M_tot) * Real.exp (B₀ ^ 2 * (M_W + M_V) * |C_b| / C ρ₀ B₀) := fun p hp ↦ by
    rw [abs_mul]; exact mul_le_mul (hM1 p hp) (hM2_g p hp) (abs_nonneg _) (Real.exp_pos _).le
  have hfinal := tendstoUniformlyOn_const_seq_mul hMprod hhatK_lim hprod_unif
  refine hfinal.congr_right ?_ |>.congr ?_
  · intro p _
    dsimp [g₁, g₂, u₀, A₀, dressedTempInv]
    rw [← Real.exp_add]
    have hexp_eq : -(B₀ * (configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2)) +
        B₀ ^ 2 * (configEnergyW l K Φ p.2.1 + kineticFluctV l ubar p.1 p.2.2) /
          C ρ₀ B₀ * C_b =
        -(B₀ * (1 - B₀ / C ρ₀ B₀ * C_b)) *
          (kineticFluctV l ubar p.1 p.2.2 + configEnergyW l K Φ p.2.1) := by ring
    rw [hexp_eq]; ring
  · filter_upwards with m p _
    dsimp only
    have hu_eq : 1 - u m p / n m =
        1 - (B₀ / n m) * configEnergyW l K Φ p.2.1 - (B₀ / n m) * V_Nl m p := by
      dsimp [u]; ring
    rw [hu_eq]; ring

/-- Erratum witness for `(5.20)` / `(5.22)` vs `(6.31)`: because `(5.20)`/`(5.22)` drop
`C_{N,k₀,l}(B')^{k₀ - k₁}` and replace `C_{N,k₀,0}^{n-k₀}` by `C_{N,k₀,l}^{n-k₀}` (proven in
`OneCellFactorization.kappaNl_oneCell_eq`), the printed prefactor of `g_{Nkl}` in `(5.22)`
converges to `(B₀ / π)^{3l/2} exp (-A₀ (V_l + W_l)) ρ₀^l` with `(B₀ / π)^{3l/2}` rather than
`(A₀ / π)^{3l/2}`, and factoring `D_{N,0,l}^n / C_{N,0,l}^n` out of `phiNl_oneCell` produces an
extra `C₀^{3l/2}` factor when `C₀ ≠ 1`. -/
theorem errata_5_20_6_31_prefactor_factor :
    (∀ (B₀ C₀ C_b A₀ : ℝ) (l : ℕ), 0 < B₀ → 0 < C₀ → C_b ≠ 0 → 1 ≤ l →
      A₀ = dressedTempInv B₀ C₀ C_b → 0 < A₀ →
      (B₀ / Real.pi) ^ (3 * (l : ℝ) / 2) ≠ (A₀ / Real.pi) ^ (3 * (l : ℝ) / 2)) ∧
    ((1 : ℝ) / Real.pi) ^ (3 * ((1 : ℕ) : ℝ) / 2) ≠
      ((dressedTempInv 1 2 (-2)) / Real.pi) ^ (3 * ((1 : ℕ) : ℝ) / 2) := by
  refine ⟨fun B₀ C₀ C_b A₀ l hB₀ hC₀ hCb hl hA hA_pos heq ↦ ?_, fun h ↦ ?_⟩
  · have hpos_exp : 0 < 3 * (l : ℝ) / 2 := by
      have : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl; positivity
    have hinj : B₀ / Real.pi = A₀ / Real.pi := by
      rw [← Real.rpow_rpow_inv (div_nonneg hB₀.le Real.pi_pos.le) hpos_exp.ne',
        ← Real.rpow_rpow_inv (div_nonneg hA_pos.le Real.pi_pos.le) hpos_exp.ne', heq]
    have hBA : B₀ = A₀ := by
      calc B₀ = (B₀ / Real.pi) * Real.pi := by field_simp [Real.pi_pos.ne']
        _ = (A₀ / Real.pi) * Real.pi := by rw [hinj]
        _ = A₀ := by field_simp [Real.pi_pos.ne']
    rw [hA, dressedTempInv_def] at hBA
    have hzero : B₀ ^ 2 / C₀ * C_b = 0 := by linear_combination hBA
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact (div_pos (sq_pos_of_pos hB₀) hC₀).ne' h1
    · exact hCb h2
  · have hval : dressedTempInv 1 2 (-2) = 2 := by rw [dressedTempInv_def]; norm_num
    rw [hval] at h
    have h1 := congrArg (· ^ (2 / 3 : ℝ)) h
    rw [Nat.cast_one, mul_one, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h1
    have h2 : (1 : ℝ) = 2 := by
      calc (1 : ℝ) = (1 / Real.pi) * Real.pi := by field_simp [Real.pi_pos.ne']
        _ = (2 / Real.pi) * Real.pi := by rw [h1]
        _ = 2 := by field_simp [Real.pi_pos.ne']
    norm_num at h2

end Papers.arxiv_2608_10612
