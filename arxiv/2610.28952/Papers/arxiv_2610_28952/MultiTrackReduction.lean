module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustav Jennetten, Bhargav R. Karamched, "On
   the Road Again: How the $N$-Lane TASEP and Local Reservoirs Drive Jamming in Axonal
   Transport", arXiv:2610.28952 (v1), https://arxiv.org/abs/2610.28952v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpinGlassConformalKPZ.TASEPCornerGrowth
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multi-Track TASEP Mean-Field System and Adiabatic Reduction

Formalizes the microscopic $N$-track TASEP coupled to local off-track reservoirs, its Markov
generator and Ehrenfest / mean-field moment equations, the continuum reaction-drift-diffusion PDE
system, the quasi-stationary density bijections $f_0, f_a$ and their closed-form inverses, and the
fast-switching adiabatic reduction to a single nonlinear conservation-diffusion equation.

## Main declarations

- `Papers.arxiv_2610_28952.MultiTrackConfig`, `Papers.arxiv_2610_28952.multiTrackGenerator`:
  discrete configuration space and infinitesimal Markov generator across all five lattice rules.
- `Papers.arxiv_2610_28952.multiTrackGenerator_reservoirOccupancy`,
  `Papers.arxiv_2610_28952.multiTrackGenerator_interiorTrackOccupancy`,
  `Papers.arxiv_2610_28952.meanField_reservoir_drift`: exact Ehrenfest occupancy drift
  identities and isotropic mean-field expectation closure yielding the reaction rate of Eq. (6a).
- `Papers.arxiv_2610_28952.totalDensityFromOffTrack`,
  `Papers.arxiv_2610_28952.totalDensityFromOnTrack`,
  `Papers.arxiv_2610_28952.onTrackFromTotal`, `Papers.arxiv_2610_28952.offTrackFromTotal`:
  quasi-stationary density maps $f_0, f_a$ and closed-form inverses $f_a^{-1}, f_0^{-1}$.
- `Papers.arxiv_2610_28952.IsLeadingOrderTotalSolAt`,
  `Papers.arxiv_2610_28952.multiTrack_adiabatic_pde`,
  `Papers.arxiv_2610_28952.adiabatic_fluctuation_reaction_balance`: equivalence between Eq. (11)
  and Eq. (12), and fast-switching $O(\delta)$ transverse fluctuation inversion.
- `Papers.arxiv_2610_28952.exists_multiTrack_nonconstant_steady_witness`: spatially non-constant
  logistic steady-state solution witnessing all three continuum PDE predicates.

## Source correspondence

- `main_JPCL.tex` (`arXiv:2610.28952v1`), lines 69--130 and Fig. 1
  (`NDIM_TASEP.png`): lattice rules (1)--(5), Ehrenfest equations, and Eqs. (6a)--(12).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_28952

open ProbabilityTheory Set Filter
open scoped Topology

section MicroscopicLattice

/-- Discrete configuration of an $N$-track TASEP on $M$ lattice sites coupled to local
off-track reservoirs: `cfg.1 i` counts particles in the off-track reservoir at site `i`,
and `cfg.2 i j` records binary exclusion occupancy on track `j` at site `i`. -/
abbrev MultiTrackConfig (M N : ℕ) : Type :=
  (Fin M → ℕ) × (Fin M → Fin N → Bool)

/-- Total particle number in a discrete $N$-track TASEP configuration. -/
def multiTrackTotalParticles {M N : ℕ} (cfg : MultiTrackConfig M N) : ℕ :=
  (∑ i : Fin M, cfg.1 i) + ∑ i : Fin M, ∑ j : Fin N, if cfg.2 i j then 1 else 0

lemma multiTrackTotalParticles_def {M N : ℕ} (cfg : MultiTrackConfig M N) :
    multiTrackTotalParticles cfg =
      (∑ i : Fin M, cfg.1 i) + ∑ i : Fin M, ∑ j : Fin N, if cfg.2 i j then 1 else 0 := by rfl

@[simp, grind =]
lemma multiTrackTotalParticles_apply {M N : ℕ} (cfg : MultiTrackConfig M N) :
    multiTrackTotalParticles cfg =
      (∑ i : Fin M, cfg.1 i) + ∑ i : Fin M, ∑ j : Fin N, if cfg.2 i j then 1 else 0 := by rfl

/-- Forward hop rate ($1$ if site $i$ on track $j$ is occupied and site $i+1$ is vacant). -/
def hopRate {M N : ℕ} (cfg : MultiTrackConfig M N) (i : Fin M) (hi : i.1 + 1 < M)
    (j : Fin N) : ℝ :=
  if cfg.2 i j && !cfg.2 ⟨i.1 + 1, hi⟩ j then 1 else 0

lemma hopRate_def {M N : ℕ} (cfg : MultiTrackConfig M N) (i : Fin M) (hi : i.1 + 1 < M)
    (j : Fin N) :
    hopRate cfg i hi j = if cfg.2 i j && !cfg.2 ⟨i.1 + 1, hi⟩ j then 1 else 0 := by rfl

@[simp, grind =]
lemma hopRate_apply {M N : ℕ} (cfg : MultiTrackConfig M N) (i : Fin M) (hi : i.1 + 1 < M)
    (j : Fin N) :
    hopRate cfg i hi j = if cfg.2 i j && !cfg.2 ⟨i.1 + 1, hi⟩ j then 1 else 0 := by rfl

/-- Left-boundary entry rate ($\alpha$ at site $0$ of track $j$ if vacant, else $0$). -/
def entryRate {M N : ℕ} (hM : 0 < M) (α : ℝ) (cfg : MultiTrackConfig M N) (j : Fin N) : ℝ :=
  if !cfg.2 ⟨0, hM⟩ j then α else 0

lemma entryRate_def {M N : ℕ} (hM : 0 < M) (α : ℝ) (cfg : MultiTrackConfig M N) (j : Fin N) :
    entryRate hM α cfg j = if !cfg.2 ⟨0, hM⟩ j then α else 0 := by rfl

@[simp, grind =]
lemma entryRate_apply {M N : ℕ} (hM : 0 < M) (α : ℝ) (cfg : MultiTrackConfig M N) (j : Fin N) :
    entryRate hM α cfg j = if !cfg.2 ⟨0, hM⟩ j then α else 0 := by rfl

/-- Right-boundary exit rate ($\beta$ at site $M-1$ of track $j$ if occupied, else $0$). -/
def exitRate {M N : ℕ} (hM : 0 < M) (β : ℝ) (cfg : MultiTrackConfig M N) (j : Fin N) : ℝ :=
  if cfg.2 ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ j then β else 0

lemma exitRate_def {M N : ℕ} (hM : 0 < M) (β : ℝ) (cfg : MultiTrackConfig M N) (j : Fin N) :
    exitRate hM β cfg j = if cfg.2 ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ j then β else 0 := by rfl

@[simp, grind =]
lemma exitRate_apply {M N : ℕ} (hM : 0 < M) (β : ℝ) (cfg : MultiTrackConfig M N) (j : Fin N) :
    exitRate hM β cfg j = if cfg.2 ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ j then β else 0 := by rfl

/-- Detachment rate ($\omega_D$ from site $i$ of track $j$ into local reservoir $i$). -/
def detachRate {M N : ℕ} (ωD : ℝ) (cfg : MultiTrackConfig M N) (i : Fin M) (j : Fin N) : ℝ :=
  if cfg.2 i j then ωD else 0

lemma detachRate_def {M N : ℕ} (ωD : ℝ) (cfg : MultiTrackConfig M N) (i : Fin M) (j : Fin N) :
    detachRate ωD cfg i j = if cfg.2 i j then ωD else 0 := by rfl

@[simp, grind =]
lemma detachRate_apply {M N : ℕ} (ωD : ℝ) (cfg : MultiTrackConfig M N) (i : Fin M) (j : Fin N) :
    detachRate ωD cfg i j = if cfg.2 i j then ωD else 0 := by rfl

/-- Reattachment rate ($\omega_A n_i^0$ from local reservoir $i$ onto vacant track $j$). -/
def attachRate {M N : ℕ} (ωA : ℝ) (cfg : MultiTrackConfig M N) (i : Fin M) (j : Fin N) : ℝ :=
  if !cfg.2 i j then ωA * (cfg.1 i : ℝ) else 0

lemma attachRate_def {M N : ℕ} (ωA : ℝ) (cfg : MultiTrackConfig M N) (i : Fin M) (j : Fin N) :
    attachRate ωA cfg i j = if !cfg.2 i j then ωA * (cfg.1 i : ℝ) else 0 := by rfl

@[simp, grind =]
lemma attachRate_apply {M N : ℕ} (ωA : ℝ) (cfg : MultiTrackConfig M N) (i : Fin M) (j : Fin N) :
    attachRate ωA cfg i j = if !cfg.2 i j then ωA * (cfg.1 i : ℝ) else 0 := by rfl

/-- Forward hop transition move on track `j` from site `i` to `⟨i.1 + 1, hi⟩`. -/
def hopMove {M N : ℕ} (cfg : MultiTrackConfig M N) (i : Fin M) (hi : i.1 + 1 < M)
    (j : Fin N) : MultiTrackConfig M N :=
  (cfg.1, Function.update (Function.update cfg.2 i (Function.update (cfg.2 i) j false))
    ⟨i.1 + 1, hi⟩ (Function.update (cfg.2 ⟨i.1 + 1, hi⟩) j true))

lemma hopMove_def {M N : ℕ} (cfg : MultiTrackConfig M N) (i : Fin M) (hi : i.1 + 1 < M)
    (j : Fin N) : hopMove cfg i hi j =
      (cfg.1, Function.update (Function.update cfg.2 i (Function.update (cfg.2 i) j false))
        ⟨i.1 + 1, hi⟩ (Function.update (cfg.2 ⟨i.1 + 1, hi⟩) j true)) := by rfl

@[simp, grind =]
lemma hopMove_apply {M N : ℕ} (cfg : MultiTrackConfig M N) (i : Fin M) (hi : i.1 + 1 < M)
    (j : Fin N) : hopMove cfg i hi j =
      (cfg.1, Function.update (Function.update cfg.2 i (Function.update (cfg.2 i) j false))
        ⟨i.1 + 1, hi⟩ (Function.update (cfg.2 ⟨i.1 + 1, hi⟩) j true)) := by rfl

/-- Left-boundary entry move placing a particle into site `0` of track `j`. -/
def entryMove {M N : ℕ} (hM : 0 < M) (cfg : MultiTrackConfig M N) (j : Fin N) :
    MultiTrackConfig M N :=
  (cfg.1, Function.update cfg.2 ⟨0, hM⟩ (Function.update (cfg.2 ⟨0, hM⟩) j true))

lemma entryMove_def {M N : ℕ} (hM : 0 < M) (cfg : MultiTrackConfig M N) (j : Fin N) :
    entryMove hM cfg j =
      (cfg.1, Function.update cfg.2 ⟨0, hM⟩ (Function.update (cfg.2 ⟨0, hM⟩) j true)) := by rfl

@[simp, grind =]
lemma entryMove_apply {M N : ℕ} (hM : 0 < M) (cfg : MultiTrackConfig M N) (j : Fin N) :
    entryMove hM cfg j =
      (cfg.1, Function.update cfg.2 ⟨0, hM⟩ (Function.update (cfg.2 ⟨0, hM⟩) j true)) := by rfl

/-- Right-boundary exit move removing a particle from site `M - 1` of track `j`. -/
def exitMove {M N : ℕ} (hM : 0 < M) (cfg : MultiTrackConfig M N) (j : Fin N) :
    MultiTrackConfig M N :=
  let last : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
  (cfg.1, Function.update cfg.2 last (Function.update (cfg.2 last) j false))

lemma exitMove_def {M N : ℕ} (hM : 0 < M) (cfg : MultiTrackConfig M N) (j : Fin N) :
    exitMove hM cfg j = (cfg.1, Function.update cfg.2 ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
      (Function.update (cfg.2 ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) j false)) := by rfl

@[simp, grind =]
lemma exitMove_apply {M N : ℕ} (hM : 0 < M) (cfg : MultiTrackConfig M N) (j : Fin N) :
    exitMove hM cfg j = (cfg.1, Function.update cfg.2 ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
      (Function.update (cfg.2 ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) j false)) := by rfl

/-- Detachment move transferring a particle from site `i` of track `j` into reservoir `i`. -/
def detachMove {M N : ℕ} (cfg : MultiTrackConfig M N) (i : Fin M) (j : Fin N) :
    MultiTrackConfig M N :=
  (Function.update cfg.1 i (cfg.1 i + 1),
    Function.update cfg.2 i (Function.update (cfg.2 i) j false))

lemma detachMove_def {M N : ℕ} (cfg : MultiTrackConfig M N) (i : Fin M) (j : Fin N) :
    detachMove cfg i j = (Function.update cfg.1 i (cfg.1 i + 1),
      Function.update cfg.2 i (Function.update (cfg.2 i) j false)) := by rfl

@[simp, grind =]
lemma detachMove_apply {M N : ℕ} (cfg : MultiTrackConfig M N) (i : Fin M) (j : Fin N) :
    detachMove cfg i j = (Function.update cfg.1 i (cfg.1 i + 1),
      Function.update cfg.2 i (Function.update (cfg.2 i) j false)) := by rfl

/-- Reattachment move transferring a particle from reservoir `i` onto site `i` of track `j`. -/
def attachMove {M N : ℕ} (cfg : MultiTrackConfig M N) (i : Fin M) (j : Fin N) :
    MultiTrackConfig M N :=
  (Function.update cfg.1 i (cfg.1 i - 1),
    Function.update cfg.2 i (Function.update (cfg.2 i) j true))

lemma attachMove_def {M N : ℕ} (cfg : MultiTrackConfig M N) (i : Fin M) (j : Fin N) :
    attachMove cfg i j = (Function.update cfg.1 i (cfg.1 i - 1),
      Function.update cfg.2 i (Function.update (cfg.2 i) j true)) := by rfl

@[simp, grind =]
lemma attachMove_apply {M N : ℕ} (cfg : MultiTrackConfig M N) (i : Fin M) (j : Fin N) :
    attachMove cfg i j = (Function.update cfg.1 i (cfg.1 i - 1),
      Function.update cfg.2 i (Function.update (cfg.2 i) j true)) := by rfl

private lemma sum_reservoir_update {M : ℕ} (r : Fin M → ℕ) (i : Fin M) (v : ℕ) :
    (∑ k : Fin M, Function.update r i v k) + r i = (∑ k : Fin M, r k) + v := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update r i v) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ r (Finset.mem_univ i), Function.update_self,
    Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _]
  omega

private lemma sum_track_update {M N : ℕ} (g : Fin M → Fin N → Bool) (i : Fin M) (j : Fin N)
    (b : Bool) :
    (∑ k : Fin M, ∑ l : Fin N,
      if Function.update g i (Function.update (g i) j b) k l then 1 else 0) +
        (if g i j then 1 else 0) =
      (∑ k : Fin M, ∑ l : Fin N, if g k l then 1 else 0) + (if b then 1 else 0) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ
      (fun k ↦ ∑ l : Fin N, if g k l then 1 else 0) (Finset.mem_univ i)]
  have herase : (∑ k ∈ Finset.univ.erase i, ∑ l : Fin N,
      if Function.update g i (Function.update (g i) j b) k l then 1 else 0) =
      ∑ k ∈ Finset.univ.erase i, ∑ l : Fin N, if g k l then 1 else 0 :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [herase, Function.update_self, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun l : Fin N ↦ if g i l then 1 else 0)
      (Finset.mem_univ j)]
  have herase2 : (∑ l ∈ Finset.univ.erase j, if Function.update (g i) j b l then 1 else 0) =
      ∑ l ∈ Finset.univ.erase j, if g i l then 1 else 0 :=
    Finset.sum_congr rfl fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [herase2, Function.update_self]
  omega

/-- Forward hopping along a track conserves the total particle number. -/
theorem multiTrackTotalParticles_hopMove {M N : ℕ} (cfg : MultiTrackConfig M N)
    (i : Fin M) (hi : i.1 + 1 < M) (j : Fin N) (hocc : cfg.2 i j = true)
    (hvac : cfg.2 ⟨i.1 + 1, hi⟩ j = false) :
    multiTrackTotalParticles (hopMove cfg i hi j) = multiTrackTotalParticles cfg := by
  simp only [multiTrackTotalParticles_apply, hopMove_apply]
  have hne : (⟨i.1 + 1, hi⟩ : Fin M) ≠ i := by simp [Fin.ext_iff]
  have hs₁ := sum_track_update cfg.2 i j false
  have hs₂ := sum_track_update (Function.update cfg.2 i (Function.update (cfg.2 i) j false))
    ⟨i.1 + 1, hi⟩ j true
  rw [Function.update_of_ne hne, hvac] at hs₂
  rw [hocc] at hs₁
  simp only [Bool.false_eq_true, ↓reduceIte] at hs₁ hs₂
  omega

/-- Detachment into the local off-track reservoir conserves the total particle number. -/
theorem multiTrackTotalParticles_detachMove {M N : ℕ} (cfg : MultiTrackConfig M N)
    (i : Fin M) (j : Fin N) (hocc : cfg.2 i j = true) :
    multiTrackTotalParticles (detachMove cfg i j) = multiTrackTotalParticles cfg := by
  simp only [multiTrackTotalParticles_apply, detachMove_apply]
  have hres := sum_reservoir_update cfg.1 i (cfg.1 i + 1)
  have htr := sum_track_update cfg.2 i j false
  rw [hocc] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr; omega

/-- Reattachment from a nonempty local reservoir onto a vacant site conserves total particles. -/
theorem multiTrackTotalParticles_attachMove {M N : ℕ} (cfg : MultiTrackConfig M N)
    (i : Fin M) (j : Fin N) (hres_pos : 1 ≤ cfg.1 i) (hvac : cfg.2 i j = false) :
    multiTrackTotalParticles (attachMove cfg i j) = multiTrackTotalParticles cfg := by
  simp only [multiTrackTotalParticles_apply, attachMove_apply]
  have hres := sum_reservoir_update cfg.1 i (cfg.1 i - 1)
  have htr := sum_track_update cfg.2 i j true
  rw [hvac] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr; omega

/-- Entry onto a vacant left-boundary site increases the total particle number by $1$. -/
theorem multiTrackTotalParticles_entryMove {M N : ℕ} (hM : 0 < M) (cfg : MultiTrackConfig M N)
    (j : Fin N) (hvac : cfg.2 ⟨0, hM⟩ j = false) :
    multiTrackTotalParticles (entryMove hM cfg j) = multiTrackTotalParticles cfg + 1 := by
  simp only [multiTrackTotalParticles_apply, entryMove_apply]
  have htr := sum_track_update cfg.2 ⟨0, hM⟩ j true
  rw [hvac] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr; omega

/-- Exit from an occupied right-boundary site decreases the total particle number by $1$. -/
theorem multiTrackTotalParticles_exitMove {M N : ℕ} (hM : 0 < M) (cfg : MultiTrackConfig M N)
    (j : Fin N) (hocc : cfg.2 ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ j = true) :
    multiTrackTotalParticles (exitMove hM cfg j) + 1 = multiTrackTotalParticles cfg := by
  simp only [multiTrackTotalParticles_apply, exitMove_apply]
  have htr := sum_track_update cfg.2 ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ j false
  rw [hocc] at htr; simp only [Bool.false_eq_true, ↓reduceIte] at htr; omega

/-- Infinitesimal Markov generator of the discrete $N$-track TASEP coupled to local reservoirs
on $M$ sites, summing `rate * (f (move cfg) - f cfg)` over all five transition rules. -/
def multiTrackGenerator {M N : ℕ} (hM : 0 < M) (α β ωA ωD : ℝ)
    (f : MultiTrackConfig M N → ℝ) (cfg : MultiTrackConfig M N) : ℝ :=
  (∑ k : Fin (M - 1), ∑ j : Fin N,
    hopRate cfg ⟨k.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2)⟩
      (Nat.add_lt_of_lt_sub k.2) j *
      (f (hopMove cfg ⟨k.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2)⟩
        (Nat.add_lt_of_lt_sub k.2) j) - f cfg)) +
    (∑ j : Fin N, entryRate hM α cfg j * (f (entryMove hM cfg j) - f cfg)) +
    (∑ j : Fin N, exitRate hM β cfg j * (f (exitMove hM cfg j) - f cfg)) +
    (∑ i : Fin M, ∑ j : Fin N, detachRate ωD cfg i j * (f (detachMove cfg i j) - f cfg)) +
    (∑ i : Fin M, ∑ j : Fin N, attachRate ωA cfg i j * (f (attachMove cfg i j) - f cfg))

lemma multiTrackGenerator_def {M N : ℕ} (hM : 0 < M) (α β ωA ωD : ℝ)
    (f : MultiTrackConfig M N → ℝ) (cfg : MultiTrackConfig M N) :
    multiTrackGenerator hM α β ωA ωD f cfg =
      (∑ k : Fin (M - 1), ∑ j : Fin N,
        hopRate cfg ⟨k.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2)⟩
          (Nat.add_lt_of_lt_sub k.2) j *
          (f (hopMove cfg ⟨k.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2)⟩
            (Nat.add_lt_of_lt_sub k.2) j) - f cfg)) +
        (∑ j : Fin N, entryRate hM α cfg j * (f (entryMove hM cfg j) - f cfg)) +
        (∑ j : Fin N, exitRate hM β cfg j * (f (exitMove hM cfg j) - f cfg)) +
        (∑ i : Fin M, ∑ j : Fin N, detachRate ωD cfg i j * (f (detachMove cfg i j) - f cfg)) +
        (∑ i : Fin M, ∑ j : Fin N, attachRate ωA cfg i j * (f (attachMove cfg i j) - f cfg)) := by
  rfl

@[simp, grind =]
lemma multiTrackGenerator_apply {M N : ℕ} (hM : 0 < M) (α β ωA ωD : ℝ)
    (f : MultiTrackConfig M N → ℝ) (cfg : MultiTrackConfig M N) :
    multiTrackGenerator hM α β ωA ωD f cfg =
      (∑ k : Fin (M - 1), ∑ j : Fin N,
        hopRate cfg ⟨k.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2)⟩
          (Nat.add_lt_of_lt_sub k.2) j *
          (f (hopMove cfg ⟨k.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2)⟩
            (Nat.add_lt_of_lt_sub k.2) j) - f cfg)) +
        (∑ j : Fin N, entryRate hM α cfg j * (f (entryMove hM cfg j) - f cfg)) +
        (∑ j : Fin N, exitRate hM β cfg j * (f (exitMove hM cfg j) - f cfg)) +
        (∑ i : Fin M, ∑ j : Fin N, detachRate ωD cfg i j * (f (detachMove cfg i j) - f cfg)) +
        (∑ i : Fin M, ∑ j : Fin N, attachRate ωA cfg i j * (f (attachMove cfg i j) - f cfg)) := by
  rfl

/-- Exact Ehrenfest drift of the off-track reservoir occupancy $n_i^0$ at site $i$. -/
theorem multiTrackGenerator_reservoirOccupancy {M N : ℕ} (hM : 0 < M) (α β ωA ωD : ℝ)
    (cfg : MultiTrackConfig M N) (i : Fin M) :
    multiTrackGenerator hM α β ωA ωD (fun c ↦ (c.1 i : ℝ)) cfg =
      -ωA * (cfg.1 i : ℝ) * (∑ j : Fin N, if cfg.2 i j then (0 : ℝ) else 1) +
        ωD * (∑ j : Fin N, if cfg.2 i j then (1 : ℝ) else 0) := by
  rw [multiTrackGenerator_apply]
  have hhop : (∑ k : Fin (M - 1), ∑ j : Fin N,
      hopRate cfg ⟨k.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2)⟩
        (Nat.add_lt_of_lt_sub k.2) j *
        (((hopMove cfg ⟨k.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2)⟩
          (Nat.add_lt_of_lt_sub k.2) j).1 i : ℝ) - (cfg.1 i : ℝ))) = 0 := by simp
  have hentry : (∑ j : Fin N,
      entryRate hM α cfg j * (((entryMove hM cfg j).1 i : ℝ) - (cfg.1 i : ℝ))) = 0 := by simp
  have hexit : (∑ j : Fin N,
      exitRate hM β cfg j * (((exitMove hM cfg j).1 i : ℝ) - (cfg.1 i : ℝ))) = 0 := by simp
  have hdet : (∑ k : Fin M, ∑ j : Fin N,
      detachRate ωD cfg k j * (((detachMove cfg k j).1 i : ℝ) - (cfg.1 i : ℝ))) =
      ωD * ∑ j : Fin N, if cfg.2 i j then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp only [detachMove_apply, Function.update_self, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_left, mul_one, detachRate_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by cases cfg.2 i j <;> simp
    · intro k _ hki
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Function.update_of_ne hki.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hatt : (∑ k : Fin M, ∑ j : Fin N,
      attachRate ωA cfg k j * (((attachMove cfg k j).1 i : ℝ) - (cfg.1 i : ℝ))) =
      -ωA * (cfg.1 i : ℝ) * ∑ j : Fin N, if cfg.2 i j then (0 : ℝ) else 1 := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [attachMove_apply, Function.update_self, attachRate_apply]
      rcases Nat.eq_zero_or_pos (cfg.1 i) with hz | hpos
      · rw [hz]; cases cfg.2 i j <;> simp
      · rw [show ((cfg.1 i - 1 : ℕ) : ℝ) - (cfg.1 i : ℝ) = -1 by
          rw [Nat.cast_sub hpos, Nat.cast_one]; ring]
        cases cfg.2 i j <;> simp
    · intro k _ hki
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Function.update_of_ne hki.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hhop, hentry, hexit, hdet, hatt]; ring

private lemma hopMove_snd_of_track_ne {M N : ℕ} (cfg : MultiTrackConfig M N)
    (a : Fin M) (ha : a.1 + 1 < M) {j l : Fin N} (hl : l ≠ j) (i : Fin M) :
    (hopMove cfg a ha l).2 i j = cfg.2 i j := by
  simp only [hopMove_apply]
  by_cases h1 : i = ⟨a.1 + 1, ha⟩
  · subst h1; simp [Function.update_of_ne hl.symm]
  · rw [Function.update_of_ne h1]
    by_cases h2 : i = a
    · subst h2; simp [Function.update_of_ne hl.symm]
    · rw [Function.update_of_ne h2]

private lemma hopMove_snd_next {M N : ℕ} (cfg : MultiTrackConfig M N)
    (a : Fin M) (ha : a.1 + 1 < M) (j : Fin N) :
    (hopMove cfg a ha j).2 ⟨a.1 + 1, ha⟩ j = true := by simp

private lemma hopMove_snd_self {M N : ℕ} (cfg : MultiTrackConfig M N)
    (a : Fin M) (ha : a.1 + 1 < M) (j : Fin N) :
    (hopMove cfg a ha j).2 a j = false := by
  have hne : a ≠ ⟨a.1 + 1, ha⟩ := by simp [Fin.ext_iff]
  simp [hne]

/-- Exact Ehrenfest drift of an interior on-track occupation indicator $n_i^j$ ($0 < i < M - 1$):
equals incoming hop current minus outgoing hop current plus reattachment minus detachment. -/
theorem multiTrackGenerator_interiorTrackOccupancy {M N : ℕ} (hM : 0 < M) (α β ωA ωD : ℝ)
    (cfg : MultiTrackConfig M N) (i : Fin M) (hi_pos : 0 < i.1) (hi_next : i.1 + 1 < M)
    (j : Fin N) :
    multiTrackGenerator hM α β ωA ωD (fun c ↦ if c.2 i j then (1 : ℝ) else 0) cfg =
      (if cfg.2 ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j && !cfg.2 i j
        then 1 else 0) -
        (if cfg.2 i j && !cfg.2 ⟨i.1 + 1, hi_next⟩ j then 1 else 0) +
        (if !cfg.2 i j then ωA * (cfg.1 i : ℝ) else 0) -
        (if cfg.2 i j then ωD else 0) := by
  rw [multiTrackGenerator_apply]
  set f : MultiTrackConfig M N → ℝ := fun c ↦ if c.2 i j then 1 else 0
  have hi0 : i ≠ ⟨0, hM⟩ := by simp [Fin.ext_iff, hi_pos.ne']
  have hilast : i ≠ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by simp [Fin.ext_iff]; omega
  have hentry : (∑ l : Fin N, entryRate hM α cfg l * (f (entryMove hM cfg l) - f cfg)) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp [f, Function.update_of_ne hi0]
  have hexit : (∑ l : Fin N, exitRate hM β cfg l * (f (exitMove hM cfg l) - f cfg)) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp [f, Function.update_of_ne hilast]
  have hdet : (∑ k : Fin M, ∑ l : Fin N,
      detachRate ωD cfg k l * (f (detachMove cfg k l) - f cfg)) =
      -(if cfg.2 i j then ωD else 0) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [f, detachMove_apply, detachRate_apply, Function.update_self]
        cases cfg.2 i j <;> simp
      · intro l _ hlj; simp [f, Function.update_of_ne hlj.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ ↦ by simp [f, Function.update_of_ne hki.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hatt : (∑ k : Fin M, ∑ l : Fin N,
      attachRate ωA cfg k l * (f (attachMove cfg k l) - f cfg)) =
      if !cfg.2 i j then ωA * (cfg.1 i : ℝ) else 0 := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [f, attachMove_apply, attachRate_apply, Function.update_self]
        cases cfg.2 i j <;> simp
      · intro l _ hlj; simp [f, Function.update_of_ne hlj.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ ↦ by simp [f, Function.update_of_ne hki.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  set hopTerm : Fin (M - 1) → Fin N → ℝ := fun k l ↦
    hopRate cfg ⟨k.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2)⟩
      (Nat.add_lt_of_lt_sub k.2) l *
      (f (hopMove cfg ⟨k.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2)⟩
        (Nat.add_lt_of_lt_sub k.2) l) - f cfg)
  have hhop : (∑ k : Fin (M - 1), ∑ l : Fin N, hopTerm k l) =
      (if cfg.2 ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j && !cfg.2 i j
        then 1 else 0) -
        (if cfg.2 i j && !cfg.2 ⟨i.1 + 1, hi_next⟩ j then 1 else 0) := by
    have hinner : ∀ k : Fin (M - 1), (∑ l : Fin N, hopTerm k l) = hopTerm k j := fun k ↦ by
      rw [Finset.sum_eq_single j]
      · intro l _ hlj; simp only [hopTerm, f, hopMove_snd_of_track_ne cfg _ _ hlj i, sub_self,
          mul_zero]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    simp_rw [hinner]
    let k_prev : Fin (M - 1) := ⟨i.1 - 1, by omega⟩
    let k_curr : Fin (M - 1) := ⟨i.1, by omega⟩
    have hk_ne : k_curr ≠ k_prev := by simp [Fin.ext_iff, k_curr, k_prev]; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k_prev),
      ← Finset.add_sum_erase (Finset.univ.erase k_prev) _
        (Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k_curr⟩)]
    have hrest : (∑ k ∈ (Finset.univ.erase k_prev).erase k_curr, hopTerm k j) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_curr : k ≠ k_curr := (Finset.mem_erase.mp hk).1
      have hk_prev : k ≠ k_prev := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hne1 : i ≠ ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ := by
        simp [Fin.ext_iff] at hk_prev ⊢; dsimp [k_prev] at hk_prev; omega
      have hne2 : i ≠ ⟨k.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.2)⟩ := by
        simp [Fin.ext_iff] at hk_curr ⊢; dsimp [k_curr] at hk_curr; omega
      simp [hopTerm, f, Function.update_of_ne hne1, Function.update_of_ne hne2]
    have hterm_prev : hopTerm k_prev j =
        if cfg.2 ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j && !cfg.2 i j
        then 1 else 0 := by
      set a : Fin M := ⟨k_prev.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k_prev.2)⟩
      have ha : a.1 + 1 < M := Nat.add_lt_of_lt_sub k_prev.2
      have hnext_eq : (⟨a.1 + 1, ha⟩ : Fin M) = i := by ext; dsimp [a, k_prev]; omega
      have hprev_eq : a = ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ := rfl
      have hsnd : (hopMove cfg a ha j).2 i j = true := hnext_eq ▸ hopMove_snd_next cfg a ha j
      change hopRate cfg a ha j * ((if (hopMove cfg a ha j).2 i j then 1 else 0) -
        if cfg.2 i j then 1 else 0) = _
      rw [hsnd, hopRate_apply, hnext_eq, hprev_eq]
      cases cfg.2 ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ j <;>
        cases cfg.2 i j <;> simp
    have hterm_curr : hopTerm k_curr j =
        -(if cfg.2 i j && !cfg.2 ⟨i.1 + 1, hi_next⟩ j then 1 else 0) := by
      set a : Fin M := ⟨k_curr.1, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k_curr.2)⟩
      have ha : a.1 + 1 < M := Nat.add_lt_of_lt_sub k_curr.2
      have hcurr_eq : a = i := by ext; rfl
      have hnext2_eq : (⟨a.1 + 1, ha⟩ : Fin M) = ⟨i.1 + 1, hi_next⟩ := by ext; rfl
      have hsnd : (hopMove cfg a ha j).2 i j = false := hcurr_eq ▸ hopMove_snd_self cfg a ha j
      change hopRate cfg a ha j * ((if (hopMove cfg a ha j).2 i j then 1 else 0) -
        if cfg.2 i j then 1 else 0) = _
      rw [hsnd, hopRate_apply, hnext2_eq, hcurr_eq]
      cases cfg.2 i j <;> cases cfg.2 ⟨i.1 + 1, hi_next⟩ j <;> simp
    rw [hrest, hterm_prev, hterm_curr]; ring
  rw [hhop, hentry, hexit, hdet, hatt]; ring

/-- Mean-field and isotropic expectation closure for the off-track reservoir drift: under any
finitely supported ensemble $(S, p)$ satisfying $\mathbb{E}[n_i^0] = \rho_0$,
$\mathbb{E}[n_i^j] = \bar{\rho}$, and $\mathbb{E}[n_i^0 n_i^j] = \rho_0 \bar{\rho}$, the expected
generator drift of $n_i^0$ equals $-N\omega_A \rho_0 (1 - \bar{\rho}) + N\omega_D \bar{\rho}$. -/
theorem meanField_reservoir_drift {M N : ℕ} (hM : 0 < M) (α β ωA ωD : ℝ)
    (S : Finset (MultiTrackConfig M N)) (p : MultiTrackConfig M N → ℝ)
    (i : Fin M) {ρ₀ ρbar : ℝ}
    (hρ₀ : ∑ c ∈ S, p c * (c.1 i : ℝ) = ρ₀)
    (hρbar : ∀ j : Fin N, ∑ c ∈ S, p c * (if c.2 i j then (1 : ℝ) else 0) = ρbar)
    (hmf : ∀ j : Fin N,
      ∑ c ∈ S, p c * ((c.1 i : ℝ) * if c.2 i j then (1 : ℝ) else 0) = ρ₀ * ρbar) :
    ∑ c ∈ S, p c * multiTrackGenerator hM α β ωA ωD (fun c ↦ (c.1 i : ℝ)) c =
      -(N : ℝ) * ωA * ρ₀ * (1 - ρbar) + (N : ℝ) * ωD * ρbar := by
  have hpoint : ∀ c ∈ S,
      p c * multiTrackGenerator hM α β ωA ωD (fun c ↦ (c.1 i : ℝ)) c =
        ∑ j : Fin N,
          (-ωA * (p c * (c.1 i : ℝ) - p c * ((c.1 i : ℝ) * if c.2 i j then 1 else 0)) +
            ωD * (p c * if c.2 i j then 1 else 0)) := fun c _ ↦ by
    rw [multiTrackGenerator_reservoirOccupancy]
    have hsplit : ∀ a b : ℝ, p c * (-ωA * (c.1 i : ℝ) * a + ωD * b) =
        (-ωA * p c * (c.1 i : ℝ)) * a + (ωD * p c) * b := fun a b ↦ by ring
    rw [hsplit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by cases c.2 i j <;> simp; ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
  have htrack : ∀ j : Fin N,
      (∑ c ∈ S, (-ωA * (p c * (c.1 i : ℝ) - p c * ((c.1 i : ℝ) * if c.2 i j then 1 else 0)) +
        ωD * (p c * if c.2 i j then 1 else 0))) = -ωA * ρ₀ * (1 - ρbar) + ωD * ρbar := fun j ↦ by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hρ₀, hmf j, hρbar j]
    ring
  simp_rw [htrack]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end MicroscopicLattice

section ContinuumDefinitions

/-- Total density $f_0(\rho_0) = N \frac{\Omega_A\rho_0}{\Omega_A\rho_0 + \Omega_D} + \rho_0$
expressed as a function of the off-track reservoir density $\rho_0$. -/
noncomputable def totalDensityFromOffTrack (N : ℕ) (ΩA ΩD ρ₀ : ℝ) : ℝ :=
  (N : ℝ) * (ΩA * ρ₀ / (ΩA * ρ₀ + ΩD)) + ρ₀

lemma totalDensityFromOffTrack_def (N : ℕ) (ΩA ΩD ρ₀ : ℝ) :
    totalDensityFromOffTrack N ΩA ΩD ρ₀ = (N : ℝ) * (ΩA * ρ₀ / (ΩA * ρ₀ + ΩD)) + ρ₀ := by rfl

@[grind =]
lemma totalDensityFromOffTrack_apply (N : ℕ) (ΩA ΩD ρ₀ : ℝ) :
    totalDensityFromOffTrack N ΩA ΩD ρ₀ = (N : ℝ) * (ΩA * ρ₀ / (ΩA * ρ₀ + ΩD)) + ρ₀ := by rfl

@[simp, grind =]
lemma totalDensityFromOffTrack_zero (N : ℕ) (ΩA ΩD : ℝ) :
    totalDensityFromOffTrack N ΩA ΩD 0 = 0 := by
  rw [totalDensityFromOffTrack_apply]; simp

/-- Total density
$f_a(\bar{\rho}) = N\bar{\rho} + \frac{\Omega_D\bar{\rho}}{\Omega_A(1 - \bar{\rho})}$
expressed as a function of the mean on-track density $\bar{\rho}$. -/
noncomputable def totalDensityFromOnTrack (N : ℕ) (ΩA ΩD ρbar : ℝ) : ℝ :=
  (N : ℝ) * ρbar + ΩD * ρbar / (ΩA * (1 - ρbar))

lemma totalDensityFromOnTrack_def (N : ℕ) (ΩA ΩD ρbar : ℝ) :
    totalDensityFromOnTrack N ΩA ΩD ρbar = (N : ℝ) * ρbar + ΩD * ρbar / (ΩA * (1 - ρbar)) := by
  rfl

@[grind =]
lemma totalDensityFromOnTrack_apply (N : ℕ) (ΩA ΩD ρbar : ℝ) :
    totalDensityFromOnTrack N ΩA ΩD ρbar = (N : ℝ) * ρbar + ΩD * ρbar / (ΩA * (1 - ρbar)) := by
  rfl

@[simp, grind =]
lemma totalDensityFromOnTrack_zero (N : ℕ) (ΩA ΩD : ℝ) :
    totalDensityFromOnTrack N ΩA ΩD 0 = 0 := by
  rw [totalDensityFromOnTrack_apply]; simp

/-- Closed-form inverse $f_a^{-1}(\rho)$ recovering the mean on-track density
$\bar{\rho} \in [0, 1)$ from the total motor density $\rho \ge 0$. -/
noncomputable def onTrackFromTotal (N : ℕ) (ΩA ΩD ρ : ℝ) : ℝ :=
  (((N : ℝ) * ΩA + ΩD + ΩA * ρ) -
    Real.sqrt (((N : ℝ) * ΩA + ΩD + ΩA * ρ) ^ 2 - 4 * (N : ℝ) * ΩA ^ 2 * ρ)) /
    (2 * (N : ℝ) * ΩA)

lemma onTrackFromTotal_def (N : ℕ) (ΩA ΩD ρ : ℝ) :
    onTrackFromTotal N ΩA ΩD ρ =
      (((N : ℝ) * ΩA + ΩD + ΩA * ρ) -
        Real.sqrt (((N : ℝ) * ΩA + ΩD + ΩA * ρ) ^ 2 - 4 * (N : ℝ) * ΩA ^ 2 * ρ)) /
        (2 * (N : ℝ) * ΩA) := by rfl

@[grind =]
lemma onTrackFromTotal_apply (N : ℕ) (ΩA ΩD ρ : ℝ) :
    onTrackFromTotal N ΩA ΩD ρ =
      (((N : ℝ) * ΩA + ΩD + ΩA * ρ) -
        Real.sqrt (((N : ℝ) * ΩA + ΩD + ΩA * ρ) ^ 2 - 4 * (N : ℝ) * ΩA ^ 2 * ρ)) /
        (2 * (N : ℝ) * ΩA) := by rfl

/-- Closed-form inverse $f_0^{-1}(\rho) = \rho - N f_a^{-1}(\rho)$ recovering $\rho_0 \ge 0$. -/
noncomputable def offTrackFromTotal (N : ℕ) (ΩA ΩD ρ : ℝ) : ℝ :=
  ρ - (N : ℝ) * onTrackFromTotal N ΩA ΩD ρ

lemma offTrackFromTotal_def (N : ℕ) (ΩA ΩD ρ : ℝ) :
    offTrackFromTotal N ΩA ΩD ρ = ρ - (N : ℝ) * onTrackFromTotal N ΩA ΩD ρ := by rfl

@[grind =]
lemma offTrackFromTotal_apply (N : ℕ) (ΩA ΩD ρ : ℝ) :
    offTrackFromTotal N ΩA ΩD ρ = ρ - (N : ℝ) * onTrackFromTotal N ΩA ΩD ρ := by rfl

/-- Leading-order isotropic flux $\Phi(\rho) = N \cdot \mathrm{tasepFlux}(f_a^{-1}(\rho))$. -/
noncomputable def isotropicFlux (N : ℕ) (ΩA ΩD ρ : ℝ) : ℝ :=
  (N : ℝ) * tasepFlux (onTrackFromTotal N ΩA ΩD ρ)

lemma isotropicFlux_def (N : ℕ) (ΩA ΩD ρ : ℝ) :
    isotropicFlux N ΩA ΩD ρ = (N : ℝ) * tasepFlux (onTrackFromTotal N ΩA ΩD ρ) := by rfl

@[simp, grind =]
lemma isotropicFlux_apply (N : ℕ) (ΩA ΩD ρ : ℝ) :
    isotropicFlux N ΩA ΩD ρ = (N : ℝ) * tasepFlux (onTrackFromTotal N ΩA ΩD ρ) := by rfl

/-- Leading-order isotropic diffusivity $D_{\mathrm{int}}(\rho) = N f_a^{-1}(\rho)$. -/
noncomputable def isotropicDiffusivity (N : ℕ) (ΩA ΩD ρ : ℝ) : ℝ :=
  (N : ℝ) * onTrackFromTotal N ΩA ΩD ρ

lemma isotropicDiffusivity_def (N : ℕ) (ΩA ΩD ρ : ℝ) :
    isotropicDiffusivity N ΩA ΩD ρ = (N : ℝ) * onTrackFromTotal N ΩA ΩD ρ := by rfl

@[simp, grind =]
lemma isotropicDiffusivity_apply (N : ℕ) (ΩA ΩD ρ : ℝ) :
    isotropicDiffusivity N ΩA ΩD ρ = (N : ℝ) * onTrackFromTotal N ΩA ΩD ρ := by rfl

/-- Nonlinear timescale factor $1 + \frac{\Omega_D / (N\Omega_A)}{(1 - \bar{\rho})^2}$
governing the fast-switching adiabatic reduction. -/
noncomputable def adiabaticTimescaleCoeff (N : ℕ) (ΩA ΩD ρbar : ℝ) : ℝ :=
  1 + (ΩD / ((N : ℝ) * ΩA)) / (1 - ρbar) ^ 2

lemma adiabaticTimescaleCoeff_def (N : ℕ) (ΩA ΩD ρbar : ℝ) :
    adiabaticTimescaleCoeff N ΩA ΩD ρbar = 1 + (ΩD / ((N : ℝ) * ΩA)) / (1 - ρbar) ^ 2 := by rfl

@[simp, grind =]
lemma adiabaticTimescaleCoeff_apply (N : ℕ) (ΩA ΩD ρbar : ℝ) :
    adiabaticTimescaleCoeff N ΩA ΩD ρbar = 1 + (ΩD / ((N : ℝ) * ΩA)) / (1 - ρbar) ^ 2 := by rfl

/-- Predicate that $(\rho_0, \bar{\rho})$ is differentiable in $(x, \tau)$ as required and solves
the continuum mean-field $N$-track TASEP reaction-drift-diffusion PDE system at $(x, \tau)$. -/
noncomputable def IsMultiTrackMeanFieldSolAt (N : ℕ) (ΩA ΩD ε : ℝ)
    (ρ₀ ρbar : ℝ × ℝ → ℝ) (x τ : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ ρ₀ (x, s)) τ ∧ DifferentiableAt ℝ (fun s ↦ ρbar (x, s)) τ ∧
    DifferentiableAt ℝ (fun y ↦ ρbar (y, τ)) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ ρbar (y, τ))) x ∧
    deriv (fun s ↦ ρ₀ (x, s)) τ =
      -(N : ℝ) * ΩA * ρ₀ (x, τ) * (1 - ρbar (x, τ)) + (N : ℝ) * ΩD * ρbar (x, τ) ∧
    deriv (fun s ↦ ρbar (x, s)) τ =
      -(1 - 2 * ρbar (x, τ)) * deriv (fun y ↦ ρbar (y, τ)) x +
        (ε / 2) * iteratedDeriv 2 (fun y ↦ ρbar (y, τ)) x +
        ΩA * ρ₀ (x, τ) * (1 - ρbar (x, τ)) - ΩD * ρbar (x, τ)

lemma isMultiTrackMeanFieldSolAt_def (N : ℕ) (ΩA ΩD ε : ℝ) (ρ₀ ρbar : ℝ × ℝ → ℝ) (x τ : ℝ) :
    IsMultiTrackMeanFieldSolAt N ΩA ΩD ε ρ₀ ρbar x τ =
      (DifferentiableAt ℝ (fun s ↦ ρ₀ (x, s)) τ ∧ DifferentiableAt ℝ (fun s ↦ ρbar (x, s)) τ ∧
        DifferentiableAt ℝ (fun y ↦ ρbar (y, τ)) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ ρbar (y, τ))) x ∧
        deriv (fun s ↦ ρ₀ (x, s)) τ =
          -(N : ℝ) * ΩA * ρ₀ (x, τ) * (1 - ρbar (x, τ)) + (N : ℝ) * ΩD * ρbar (x, τ) ∧
        deriv (fun s ↦ ρbar (x, s)) τ =
          -(1 - 2 * ρbar (x, τ)) * deriv (fun y ↦ ρbar (y, τ)) x +
            (ε / 2) * iteratedDeriv 2 (fun y ↦ ρbar (y, τ)) x +
            ΩA * ρ₀ (x, τ) * (1 - ρbar (x, τ)) - ΩD * ρbar (x, τ)) := by rfl

@[simp, grind =]
lemma isMultiTrackMeanFieldSolAt_iff (N : ℕ) (ΩA ΩD ε : ℝ) (ρ₀ ρbar : ℝ × ℝ → ℝ) (x τ : ℝ) :
    IsMultiTrackMeanFieldSolAt N ΩA ΩD ε ρ₀ ρbar x τ ↔
      DifferentiableAt ℝ (fun s ↦ ρ₀ (x, s)) τ ∧ DifferentiableAt ℝ (fun s ↦ ρbar (x, s)) τ ∧
        DifferentiableAt ℝ (fun y ↦ ρbar (y, τ)) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ ρbar (y, τ))) x ∧
        deriv (fun s ↦ ρ₀ (x, s)) τ =
          -(N : ℝ) * ΩA * ρ₀ (x, τ) * (1 - ρbar (x, τ)) + (N : ℝ) * ΩD * ρbar (x, τ) ∧
        deriv (fun s ↦ ρbar (x, s)) τ =
          -(1 - 2 * ρbar (x, τ)) * deriv (fun y ↦ ρbar (y, τ)) x +
            (ε / 2) * iteratedDeriv 2 (fun y ↦ ρbar (y, τ)) x +
            ΩA * ρ₀ (x, τ) * (1 - ρbar (x, τ)) - ΩD * ρbar (x, τ) := by rfl

/-- Predicate that the total density $\rho(x, \tau)$ solves the leading-order isotropic
conservation-diffusion PDE $\partial_\tau \rho = -\partial_x \Phi(\rho) +
\frac{\varepsilon}{2}\partial_x^2 D_{\mathrm{int}}(\rho)$ at
$(x, \tau) \in \mathbb{R} \times \mathbb{R}$. -/
noncomputable def IsLeadingOrderTotalSolAt (N : ℕ) (ΩA ΩD ε : ℝ)
    (ρ : ℝ × ℝ → ℝ) (x τ : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ ρ (x, s)) τ ∧
    DifferentiableAt ℝ (fun y ↦ isotropicFlux N ΩA ΩD (ρ (y, τ))) x ∧
    DifferentiableAt ℝ (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ))) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ)))) x ∧
    deriv (fun s ↦ ρ (x, s)) τ = -deriv (fun y ↦ isotropicFlux N ΩA ΩD (ρ (y, τ))) x +
      (ε / 2) * iteratedDeriv 2 (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ))) x

lemma isLeadingOrderTotalSolAt_def (N : ℕ) (ΩA ΩD ε : ℝ) (ρ : ℝ × ℝ → ℝ) (x τ : ℝ) :
    IsLeadingOrderTotalSolAt N ΩA ΩD ε ρ x τ =
      (DifferentiableAt ℝ (fun s ↦ ρ (x, s)) τ ∧
        DifferentiableAt ℝ (fun y ↦ isotropicFlux N ΩA ΩD (ρ (y, τ))) x ∧
        DifferentiableAt ℝ (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ))) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ)))) x ∧
        deriv (fun s ↦ ρ (x, s)) τ = -deriv (fun y ↦ isotropicFlux N ΩA ΩD (ρ (y, τ))) x +
          (ε / 2) * iteratedDeriv 2 (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ))) x) := by
  rfl

@[simp, grind =]
lemma isLeadingOrderTotalSolAt_iff (N : ℕ) (ΩA ΩD ε : ℝ) (ρ : ℝ × ℝ → ℝ) (x τ : ℝ) :
    IsLeadingOrderTotalSolAt N ΩA ΩD ε ρ x τ ↔
      DifferentiableAt ℝ (fun s ↦ ρ (x, s)) τ ∧
        DifferentiableAt ℝ (fun y ↦ isotropicFlux N ΩA ΩD (ρ (y, τ))) x ∧
        DifferentiableAt ℝ (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ))) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ)))) x ∧
        deriv (fun s ↦ ρ (x, s)) τ = -deriv (fun y ↦ isotropicFlux N ΩA ΩD (ρ (y, τ))) x +
          (ε / 2) * iteratedDeriv 2 (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ))) x := by
  rfl

/-- Predicate that $\bar{\rho}(x, \tau)$ is differentiable in $(x, \tau)$ as required and solves
the fast-switching nonlinear timescale-rescaled adiabatic PDE at
$(x, \tau) \in \mathbb{R} \times \mathbb{R}$. -/
noncomputable def IsAdiabaticReducedSolAt (N : ℕ) (ΩA ΩD ε : ℝ)
    (ρbar : ℝ × ℝ → ℝ) (x τ : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ ρbar (x, s)) τ ∧ DifferentiableAt ℝ (fun y ↦ ρbar (y, τ)) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ ρbar (y, τ))) x ∧
    adiabaticTimescaleCoeff N ΩA ΩD (ρbar (x, τ)) * deriv (fun s ↦ ρbar (x, s)) τ =
      -deriv (fun y ↦ tasepFlux (ρbar (y, τ))) x +
        (ε / 2) * iteratedDeriv 2 (fun y ↦ ρbar (y, τ)) x

lemma isAdiabaticReducedSolAt_def (N : ℕ) (ΩA ΩD ε : ℝ) (ρbar : ℝ × ℝ → ℝ) (x τ : ℝ) :
    IsAdiabaticReducedSolAt N ΩA ΩD ε ρbar x τ =
      (DifferentiableAt ℝ (fun s ↦ ρbar (x, s)) τ ∧ DifferentiableAt ℝ (fun y ↦ ρbar (y, τ)) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ ρbar (y, τ))) x ∧
        adiabaticTimescaleCoeff N ΩA ΩD (ρbar (x, τ)) * deriv (fun s ↦ ρbar (x, s)) τ =
          -deriv (fun y ↦ tasepFlux (ρbar (y, τ))) x +
            (ε / 2) * iteratedDeriv 2 (fun y ↦ ρbar (y, τ)) x) := by rfl

@[simp, grind =]
lemma isAdiabaticReducedSolAt_iff (N : ℕ) (ΩA ΩD ε : ℝ) (ρbar : ℝ × ℝ → ℝ) (x τ : ℝ) :
    IsAdiabaticReducedSolAt N ΩA ΩD ε ρbar x τ ↔
      DifferentiableAt ℝ (fun s ↦ ρbar (x, s)) τ ∧ DifferentiableAt ℝ (fun y ↦ ρbar (y, τ)) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ ρbar (y, τ))) x ∧
        adiabaticTimescaleCoeff N ΩA ΩD (ρbar (x, τ)) * deriv (fun s ↦ ρbar (x, s)) τ =
          -deriv (fun y ↦ tasepFlux (ρbar (y, τ))) x +
            (ε / 2) * iteratedDeriv 2 (fun y ↦ ρbar (y, τ)) x := by rfl

end ContinuumDefinitions

section QuasiStationaryIsomorphism

/-- Equivalence of the quasi-stationary reaction-balance conditions for $\Omega_A, \Omega_D > 0$,
$\rho_0 \ge 0$, and $\bar{\rho} < 1$. -/
theorem reaction_balance_iff {ΩA ΩD : ℝ} (hΩA : 0 < ΩA) (hΩD : 0 < ΩD)
    {ρ₀ ρbar : ℝ} (hρ₀ : 0 ≤ ρ₀) (hρbar : ρbar < 1) :
    (ΩA * ρ₀ * (1 - ρbar) = ΩD * ρbar ↔ ρ₀ = ΩD * ρbar / (ΩA * (1 - ρbar))) ∧
      (ΩA * ρ₀ * (1 - ρbar) = ΩD * ρbar ↔ ρbar = ΩA * ρ₀ / (ΩA * ρ₀ + ΩD)) := by
  have h1 : ΩA * (1 - ρbar) ≠ 0 := mul_ne_zero (ne_of_gt hΩA) (by linarith)
  have h2 : ΩA * ρ₀ + ΩD ≠ 0 := by nlinarith
  refine ⟨⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [h1]⟩,
    ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [h2]; ring⟩⟩
  · calc ρ₀ = (ΩA * ρ₀ * (1 - ρbar)) / (ΩA * (1 - ρbar)) := by field_simp [h1]
      _ = (ΩD * ρbar) / (ΩA * (1 - ρbar)) := by rw [h]
  · have hlin : (ΩA * ρ₀ + ΩD) * ρbar = ΩA * ρ₀ := by linarith
    calc ρbar = ((ΩA * ρ₀ + ΩD) * ρbar) / (ΩA * ρ₀ + ΩD) := by field_simp [h2]
      _ = (ΩA * ρ₀) / (ΩA * ρ₀ + ΩD) := by rw [hlin]

/-- Along the quasi-steady-state reaction manifold,
$f_0(\rho_0) = f_a(\bar{\rho}) = \rho_0 + N\bar{\rho}$. -/
theorem totalDensityFromOffTrack_eq_totalDensityFromOnTrack (N : ℕ) {ΩA ΩD : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) {ρ₀ ρbar : ℝ} (hρ₀ : 0 ≤ ρ₀) (hρbar : ρbar < 1)
    (hbal : ΩA * ρ₀ * (1 - ρbar) = ΩD * ρbar) :
    totalDensityFromOffTrack N ΩA ΩD ρ₀ = totalDensityFromOnTrack N ΩA ΩD ρbar ∧
      totalDensityFromOnTrack N ΩA ΩD ρbar = ρ₀ + (N : ℝ) * ρbar := by
  have hiff := reaction_balance_iff hΩA hΩD hρ₀ hρbar
  have hρ₀_eq : ρ₀ = ΩD * ρbar / (ΩA * (1 - ρbar)) := hiff.1.mp hbal
  have hρbar_eq : ρbar = ΩA * ρ₀ / (ΩA * ρ₀ + ΩD) := hiff.2.mp hbal
  refine ⟨?_, by rw [totalDensityFromOnTrack_def, ← hρ₀_eq]; ring⟩
  rw [totalDensityFromOffTrack_def, totalDensityFromOnTrack_def, ← hρbar_eq, ← hρ₀_eq]

/-- Strict monotonicity of $f_0 : [0, \infty) \to [0, \infty)$ for $N \ge 1$ and
$\Omega_A, \Omega_D > 0$. -/
theorem strictMonoOn_totalDensityFromOffTrack {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) :
    StrictMonoOn (totalDensityFromOffTrack N ΩA ΩD) (Ici 0) := by
  intro x hx y hy hlt
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdx : 0 < ΩA * x + ΩD := by nlinarith [mem_Ici.mp hx]
  have hdy : 0 < ΩA * y + ΩD := by nlinarith [mem_Ici.mp hy]
  have hfrac : ΩA * x / (ΩA * x + ΩD) < ΩA * y / (ΩA * y + ΩD) := by
    rw [div_lt_div_iff₀ hdx hdy]; nlinarith [mul_pos hΩA hΩD]
  rw [totalDensityFromOffTrack_def, totalDensityFromOffTrack_def]; nlinarith

/-- Strict monotonicity of $f_a : [0, 1) \to [0, \infty)$ for $N \ge 1$ and
$\Omega_A, \Omega_D > 0$. -/
theorem strictMonoOn_totalDensityFromOnTrack {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) :
    StrictMonoOn (totalDensityFromOnTrack N ΩA ΩD) (Ico 0 1) := by
  intro x hx y hy hlt
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdx : 0 < ΩA * (1 - x) := mul_pos hΩA (by linarith [(mem_Ico.mp hx).2])
  have hdy : 0 < ΩA * (1 - y) := mul_pos hΩA (by linarith [(mem_Ico.mp hy).2])
  have hfrac : ΩD * x / (ΩA * (1 - x)) < ΩD * y / (ΩA * (1 - y)) := by
    rw [div_lt_div_iff₀ hdx hdy]; nlinarith [mul_pos hΩD hΩA]
  rw [totalDensityFromOnTrack_def, totalDensityFromOnTrack_def]; nlinarith

private lemma totalDensity_discriminant_pos {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD ρ : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) (hρ : 0 ≤ ρ) :
    0 < ((N : ℝ) * ΩA + ΩD + ΩA * ρ) ^ 2 - 4 * (N : ℝ) * ΩA ^ 2 * ρ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hid : ((N : ℝ) * ΩA + ΩD + ΩA * ρ) ^ 2 - 4 * (N : ℝ) * ΩA ^ 2 * ρ =
      ((N : ℝ) * ΩA - ΩA * ρ) ^ 2 + 2 * ΩD * ((N : ℝ) * ΩA + ΩA * ρ) + ΩD ^ 2 := by ring
  rw [hid]
  have hmid : 0 ≤ 2 * ΩD * ((N : ℝ) * ΩA + ΩA * ρ) := by
    have : 0 ≤ (N : ℝ) * ΩA + ΩA * ρ := by nlinarith
    nlinarith
  linarith [sq_nonneg ((N : ℝ) * ΩA - ΩA * ρ), sq_pos_of_pos hΩD]

private lemma totalDensityFromOnTrack_onTrackFromTotal_of_disc_nonneg {N : ℕ} (hN : 1 ≤ N)
    {ΩA ΩD ρ : ℝ} (hΩA : 0 < ΩA)
    (hdisc : 0 ≤ ((N : ℝ) * ΩA + ΩD + ΩA * ρ) ^ 2 - 4 * (N : ℝ) * ΩA ^ 2 * ρ)
    (hlt : onTrackFromTotal N ΩA ΩD ρ < 1) :
    totalDensityFromOnTrack N ΩA ΩD (onTrackFromTotal N ΩA ΩD ρ) = ρ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set B : ℝ := (N : ℝ) * ΩA + ΩD + ΩA * ρ
  set S : ℝ := Real.sqrt (B ^ 2 - 4 * (N : ℝ) * ΩA ^ 2 * ρ)
  set u : ℝ := onTrackFromTotal N ΩA ΩD ρ
  have hS_sq : S ^ 2 = B ^ 2 - 4 * (N : ℝ) * ΩA ^ 2 * ρ := Real.sq_sqrt hdisc
  have hu_ne : 1 - u ≠ 0 := by linarith
  have hΩA_ne : ΩA ≠ 0 := ne_of_gt hΩA
  have hden_ne : 2 * (N : ℝ) * ΩA ≠ 0 := ne_of_gt (by nlinarith)
  have hquad : (N : ℝ) * ΩA * u ^ 2 - B * u + ΩA * ρ = 0 := by
    rw [show u = (B - S) / (2 * (N : ℝ) * ΩA) from onTrackFromTotal_def N ΩA ΩD ρ]
    field_simp [hden_ne]; nlinarith [hS_sq]
  rw [totalDensityFromOnTrack_def]
  have hclear : ((N : ℝ) * u + ΩD * u / (ΩA * (1 - u)) - ρ) * (ΩA * (1 - u)) = 0 := by
    have h1 : ((N : ℝ) * u + ΩD * u / (ΩA * (1 - u)) - ρ) * (ΩA * (1 - u)) =
        -((N : ℝ) * ΩA * u ^ 2 - B * u + ΩA * ρ) := by
      field_simp [hΩA_ne, hu_ne]; dsimp [B]; ring
    rw [h1, hquad, neg_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hclear).resolve_right (mul_ne_zero hΩA_ne hu_ne))

/-- For every total density $\rho \ge 0$, $f_a^{-1}(\rho) \in [0, 1)$ and
$f_a(f_a^{-1}(\rho)) = \rho$. -/
theorem onTrackFromTotal_mem_and_right_inv {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD ρ : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) (hρ : 0 ≤ ρ) :
    onTrackFromTotal N ΩA ΩD ρ ∈ Ico 0 1 ∧
      totalDensityFromOnTrack N ΩA ΩD (onTrackFromTotal N ΩA ΩD ρ) = ρ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdisc := totalDensity_discriminant_pos hN hΩA hΩD hρ
  set B : ℝ := (N : ℝ) * ΩA + ΩD + ΩA * ρ
  set D₀ : ℝ := B ^ 2 - 4 * (N : ℝ) * ΩA ^ 2 * ρ
  set S : ℝ := Real.sqrt D₀
  have hS_sq : S ^ 2 = D₀ := Real.sq_sqrt (le_of_lt hdisc)
  have hS_le_B : S ≤ B := by
    have hB_pos : 0 < B := by dsimp [B]; nlinarith
    have h1 : S ^ 2 ≤ B ^ 2 := by
      rw [hS_sq]; dsimp [D₀]; linarith [show 0 ≤ 4 * (N : ℝ) * ΩA ^ 2 * ρ by positivity]
    nlinarith [Real.sqrt_nonneg D₀]
  have hB_sub_lt : B - S < 2 * (N : ℝ) * ΩA := by
    have hdiff_pos : 0 < S - (ΩD + ΩA * ρ - (N : ℝ) * ΩA) := by
      by_cases hsign : ΩD + ΩA * ρ - (N : ℝ) * ΩA ≤ 0
      · linarith [Real.sqrt_pos.mpr hdisc]
      · push Not at hsign
        have hNAD : 0 < (N : ℝ) * ΩA * ΩD := by positivity
        have hsq_lt : (ΩD + ΩA * ρ - (N : ℝ) * ΩA) ^ 2 < S ^ 2 := by
          rw [hS_sq]; dsimp [D₀, B]; nlinarith
        nlinarith [Real.sqrt_pos.mpr hdisc]
    change (N : ℝ) * ΩA + ΩD + ΩA * ρ - S < 2 * (N : ℝ) * ΩA; linarith
  have hden : 0 < 2 * (N : ℝ) * ΩA := by nlinarith
  have hmem : onTrackFromTotal N ΩA ΩD ρ ∈ Ico 0 1 := by
    rw [onTrackFromTotal_def]
    exact ⟨div_nonneg (sub_nonneg.mpr hS_le_B) hden.le, (div_lt_one hden).mpr hB_sub_lt⟩
  exact ⟨hmem,
    totalDensityFromOnTrack_onTrackFromTotal_of_disc_nonneg hN hΩA hdisc.le hmem.2⟩

/-- Left-inverse identity $f_a^{-1}(f_a(\bar{\rho})) = \bar{\rho}$ for $\bar{\rho} \in [0, 1)$. -/
theorem onTrackFromTotal_totalDensityFromOnTrack {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD ρbar : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) (hmem : ρbar ∈ Ico 0 1) :
    onTrackFromTotal N ΩA ΩD (totalDensityFromOnTrack N ΩA ΩD ρbar) = ρbar := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hf_nonneg : 0 ≤ totalDensityFromOnTrack N ΩA ΩD ρbar := by
    rw [totalDensityFromOnTrack_def]
    have h1 : 0 ≤ ΩD * ρbar / (ΩA * (1 - ρbar)) :=
      div_nonneg (mul_nonneg hΩD.le hmem.1) (mul_nonneg hΩA.le (by linarith [hmem.2]))
    nlinarith [hmem.1]
  obtain ⟨hinv_mem, hright⟩ := onTrackFromTotal_mem_and_right_inv hN hΩA hΩD hf_nonneg
  exact (strictMonoOn_totalDensityFromOnTrack hN hΩA hΩD).injOn hinv_mem hmem hright

/-- Mutual inverse identities for $f_0 : [0, \infty) \to [0, \infty)$ and $f_0^{-1}$. -/
theorem offTrackFromTotal_bijection {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) :
    (∀ ρ ≥ 0, 0 ≤ offTrackFromTotal N ΩA ΩD ρ ∧
      totalDensityFromOffTrack N ΩA ΩD (offTrackFromTotal N ΩA ΩD ρ) = ρ) ∧
    (∀ ρ₀ ≥ 0, offTrackFromTotal N ΩA ΩD (totalDensityFromOffTrack N ΩA ΩD ρ₀) = ρ₀) := by
  refine ⟨fun ρ hρ ↦ ?_, fun ρ₀ hρ₀ ↦ ?_⟩
  · obtain ⟨hu_mem, hfa⟩ := onTrackFromTotal_mem_and_right_inv hN hΩA hΩD hρ
    set u : ℝ := onTrackFromTotal N ΩA ΩD ρ
    set ρ₀ : ℝ := offTrackFromTotal N ΩA ΩD ρ
    have hρ₀_eq : ρ₀ = ΩD * u / (ΩA * (1 - u)) := by
      rw [totalDensityFromOnTrack_def] at hfa; dsimp [ρ₀]; rw [offTrackFromTotal_def]; linarith
    have hρ₀_nn : 0 ≤ ρ₀ := by
      rw [hρ₀_eq]
      exact div_nonneg (mul_nonneg hΩD.le hu_mem.1) (mul_nonneg hΩA.le (by linarith [hu_mem.2]))
    have hbal := (reaction_balance_iff hΩA hΩD hρ₀_nn hu_mem.2).1.mpr hρ₀_eq
    exact ⟨hρ₀_nn, ((totalDensityFromOffTrack_eq_totalDensityFromOnTrack N hΩA hΩD
      hρ₀_nn hu_mem.2 hbal).1).trans hfa⟩
  · set u : ℝ := ΩA * ρ₀ / (ΩA * ρ₀ + ΩD)
    have hden : 0 < ΩA * ρ₀ + ΩD := by nlinarith
    have hu_mem : u ∈ Ico 0 1 :=
      ⟨div_nonneg (mul_nonneg hΩA.le hρ₀) hden.le, (div_lt_one hden).mpr (by linarith)⟩
    have hbal := (reaction_balance_iff hΩA hΩD hρ₀ hu_mem.2).2.mpr rfl
    have heq := totalDensityFromOffTrack_eq_totalDensityFromOnTrack N hΩA hΩD hρ₀ hu_mem.2 hbal
    rw [offTrackFromTotal_def, heq.1, onTrackFromTotal_totalDensityFromOnTrack hN hΩA hΩD hu_mem,
      heq.2]
    ring

end QuasiStationaryIsomorphism

section ConservationAndAdiabaticPDE

private lemma iteratedDeriv_two_eq (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma hasDerivAt_tasepFlux_comp {g : ℝ → ℝ} {x : ℝ} (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun y ↦ tasepFlux (g y)) ((1 - 2 * g x) * deriv g x) x := by
  rw [show (fun y ↦ tasepFlux (g y)) = fun y ↦ g y * (1 - g y) from
    funext fun y ↦ tasepFlux_def (g y)]
  have hd1 : HasDerivAt (fun y ↦ 1 - g y) (0 - deriv g x) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hg.hasDerivAt
  convert hg.hasDerivAt.mul hd1 using 1
  ring

/-- Exact derivative formula
$f_a'(\bar{\rho}) = N \left(1 + \frac{\Omega_D / (N\Omega_A)}{(1 - \bar{\rho})^2}\right)$
for $\bar{\rho} < 1$. -/
theorem hasDerivAt_totalDensityFromOnTrack {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD ρbar : ℝ}
    (hΩA : 0 < ΩA) (hρbar : ρbar < 1) :
    HasDerivAt (totalDensityFromOnTrack N ΩA ΩD)
      ((N : ℝ) * adiabaticTimescaleCoeff N ΩA ΩD ρbar) ρbar := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hΩA_ne : ΩA ≠ 0 := ne_of_gt hΩA
  have h1_ne : 1 - ρbar ≠ 0 := by linarith
  have hlin1 : HasDerivAt (fun r ↦ (N : ℝ) * r) ((N : ℝ) * 1) ρbar :=
    (hasDerivAt_id ρbar).const_mul (N : ℝ)
  have hnum : HasDerivAt (fun r ↦ ΩD * r) (ΩD * 1) ρbar :=
    (hasDerivAt_id ρbar).const_mul ΩD
  have hden : HasDerivAt (fun r ↦ ΩA * (1 - r)) (ΩA * (0 - 1)) ρbar :=
    ((hasDerivAt_const ρbar (1 : ℝ)).sub (hasDerivAt_id ρbar)).const_mul ΩA
  have hsum := hlin1.add (hnum.div hden (mul_ne_zero hΩA_ne h1_ne))
  rw [show totalDensityFromOnTrack N ΩA ΩD =
    (fun r ↦ (N : ℝ) * r) + (fun r ↦ ΩD * r) / (fun r ↦ ΩA * (1 - r)) from
    funext (totalDensityFromOnTrack_def N ΩA ΩD)]
  convert hsum using 1
  rw [adiabaticTimescaleCoeff_def]; field_simp [hN_ne, hΩA_ne, h1_ne]; ring

/-- Inverse-function derivative formula
$(f_a^{-1})'(\rho) = [N \cdot \mathrm{adiabaticTimescaleCoeff}(f_a^{-1}(\rho))]^{-1}$
for $\rho \ge 0$. -/
theorem hasDerivAt_onTrackFromTotal {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD ρ : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) (hρ : 0 ≤ ρ) :
    HasDerivAt (onTrackFromTotal N ΩA ΩD)
      (((N : ℝ) * adiabaticTimescaleCoeff N ΩA ΩD (onTrackFromTotal N ΩA ΩD ρ))⁻¹) ρ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hB_cont : Continuous fun r : ℝ ↦ (N : ℝ) * ΩA + ΩD + ΩA * r :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hD_cont : Continuous fun r : ℝ ↦
      ((N : ℝ) * ΩA + ΩD + ΩA * r) ^ 2 - 4 * (N : ℝ) * ΩA ^ 2 * r :=
    (hB_cont.pow 2).sub (continuous_const.mul continuous_id)
  have hg_cont : Continuous (onTrackFromTotal N ΩA ΩD) := by
    rw [show onTrackFromTotal N ΩA ΩD = _ from funext (onTrackFromTotal_def N ΩA ΩD)]
    exact (hB_cont.sub (Real.continuous_sqrt.comp hD_cont)).div_const _
  have hu_mem := (onTrackFromTotal_mem_and_right_inv hN hΩA hΩD hρ).1
  have hf := hasDerivAt_totalDensityFromOnTrack hN hΩA (ΩD := ΩD) hu_mem.2
  have h1_pos : 0 < 1 - onTrackFromTotal N ΩA ΩD ρ := by linarith [hu_mem.2]
  have hf' : (N : ℝ) * adiabaticTimescaleCoeff N ΩA ΩD (onTrackFromTotal N ΩA ΩD ρ) ≠ 0 := by
    rw [adiabaticTimescaleCoeff_def]; positivity
  have evD : ∀ᶠ y in 𝓝 ρ,
      0 < ((N : ℝ) * ΩA + ΩD + ΩA * y) ^ 2 - 4 * (N : ℝ) * ΩA ^ 2 * y :=
    (isOpen_lt continuous_const hD_cont).mem_nhds
      (totalDensity_discriminant_pos hN hΩA hΩD hρ)
  have evU : ∀ᶠ y in 𝓝 ρ, onTrackFromTotal N ΩA ΩD y < 1 :=
    (isOpen_lt hg_cont continuous_const).mem_nhds hu_mem.2
  exact HasDerivAt.of_local_left_inverse hg_cont.continuousAt hf hf'
    ((evD.and evU).mono fun y ⟨hyD, hyU⟩ ↦
      totalDensityFromOnTrack_onTrackFromTotal_of_disc_nonneg hN hΩA hyD.le hyU)

/-- Total conservation law: adding the off-track PDE and $N$ times the mean on-track PDE
cancels the attachment-detachment reaction terms identically. -/
theorem multiTrack_total_conservation {N : ℕ} {ΩA ΩD ε : ℝ}
    {ρ₀ ρbar : ℝ × ℝ → ℝ} {x τ : ℝ}
    (hsol : IsMultiTrackMeanFieldSolAt N ΩA ΩD ε ρ₀ ρbar x τ) :
    DifferentiableAt ℝ (fun s ↦ ρ₀ (x, s) + (N : ℝ) * ρbar (x, s)) τ ∧
      deriv (fun s ↦ ρ₀ (x, s) + (N : ℝ) * ρbar (x, s)) τ =
        -(N : ℝ) * deriv (fun y ↦ tasepFlux (ρbar (y, τ))) x +
          ((N : ℝ) * ε / 2) * iteratedDeriv 2 (fun y ↦ ρbar (y, τ)) x := by
  rw [isMultiTrackMeanFieldSolAt_iff] at hsol
  obtain ⟨ht₀, htbar, hxbar, _, heq₀, heqbar⟩ := hsol
  have hsum : deriv (fun s ↦ ρ₀ (x, s) + (N : ℝ) * ρbar (x, s)) τ =
      deriv (fun s ↦ ρ₀ (x, s)) τ + (N : ℝ) * deriv (fun s ↦ ρbar (x, s)) τ :=
    (ht₀.hasDerivAt.add (htbar.hasDerivAt.const_mul (N : ℝ))).deriv
  refine ⟨ht₀.add (htbar.const_mul (N : ℝ)), ?_⟩
  rw [hsum, heq₀, heqbar, (hasDerivAt_tasepFlux_comp hxbar).deriv]
  ring

/-- Fast-switching $O(\delta)$ reaction expansion and transverse Jacobian inversion: at any
quasi-stationary state $(\rho_0, \bar{\rho})$, the transverse reaction eigenvalue is strictly
positive, the $\delta^{-1}$-rescaled reaction rate expands as a linear operator plus $O(\delta)$,
and any target rate $d\rho_0 / d\tau$ admits a unique zero-sum fluctuation $(\mu_0, \bar{\mu})$
with $\mu_0 + N\bar{\mu} = 0$. -/
theorem adiabatic_fluctuation_reaction_balance {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) {ρ₀ ρbar : ℝ} (hρ₀ : 0 ≤ ρ₀) (hρbar : ρbar < 1)
    (hbal : ΩA * ρ₀ * (1 - ρbar) = ΩD * ρbar) {δ : ℝ} (hδ : δ ≠ 0) (dρ₀_dτ : ℝ) :
    0 < (N : ℝ) * ΩA * (1 - ρbar) + ΩA * ρ₀ + ΩD ∧
      (∀ μ₀ μbar : ℝ,
        -(N : ℝ) * (ΩA / δ) * (ρ₀ + δ * μ₀) * (1 - (ρbar + δ * μbar)) +
            (N : ℝ) * (ΩD / δ) * (ρbar + δ * μbar) =
          (-((N : ℝ) * ΩA * μ₀ * (1 - ρbar) - (N : ℝ) * ΩA * ρ₀ * μbar) +
            (N : ℝ) * ΩD * μbar) + δ * ((N : ℝ) * ΩA * μ₀ * μbar)) ∧
      ∃! p : ℝ × ℝ,
        p.1 + (N : ℝ) * p.2 = 0 ∧
          -((N : ℝ) * ΩA * p.1 * (1 - ρbar) - (N : ℝ) * ΩA * ρ₀ * p.2) +
            (N : ℝ) * ΩD * p.2 = dρ₀_dτ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  set lam : ℝ := (N : ℝ) * ΩA * (1 - ρbar) + ΩA * ρ₀ + ΩD
  have hlam_pos : 0 < lam := by
    dsimp [lam]; nlinarith [mul_pos (mul_pos hN_pos hΩA) (show 0 < 1 - ρbar by linarith)]
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  refine ⟨hlam_pos, fun μ₀ μbar ↦ ?_, ?_⟩
  · calc -(N : ℝ) * (ΩA / δ) * (ρ₀ + δ * μ₀) * (1 - (ρbar + δ * μbar)) +
          (N : ℝ) * (ΩD / δ) * (ρbar + δ * μbar)
      _ = (-(N : ℝ) * (ΩA * ρ₀ * (1 - ρbar) - ΩD * ρbar)) / δ +
          ((-((N : ℝ) * ΩA * μ₀ * (1 - ρbar) - (N : ℝ) * ΩA * ρ₀ * μbar) +
            (N : ℝ) * ΩD * μbar) + δ * ((N : ℝ) * ΩA * μ₀ * μbar)) := by field_simp [hδ]; ring
      _ = _ := by rw [hbal]; ring
  · refine ⟨(-dρ₀_dτ / lam, dρ₀_dτ / ((N : ℝ) * lam)),
      ⟨by field_simp [hN_ne, hlam_ne]; ring, by dsimp [lam]; field_simp [hN_ne, hlam_ne]; ring⟩,
      ?_⟩
    rintro ⟨μ₀, μbar⟩ ⟨hsum, hlin⟩
    have hμ₀ : μ₀ = -(N : ℝ) * μbar := by linarith
    have hprod : μbar * ((N : ℝ) * lam) = dρ₀_dτ := by rw [hμ₀] at hlin; dsimp [lam]; linarith
    have hμbar_eq : μbar = dρ₀_dτ / ((N : ℝ) * lam) :=
      eq_div_of_mul_eq (mul_ne_zero hN_ne hlam_ne) hprod
    exact Prod.ext (by rw [hμ₀, hμbar_eq]; field_simp [hN_ne, hlam_ne]) hμbar_eq

/-- Fast-switching adiabatic reduction: for any on-track density field $\bar{\rho}$ locally valued
in $[0, 1)$ around $(x, \tau)$ and induced total density $\rho = f_a \circ \bar{\rho}$, the
leading-order isotropic conservation PDE is equivalent to the nonlinear timescale-rescaled TASEP
equation. -/
theorem multiTrack_adiabatic_pde {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD ε : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) {ρbar : ℝ × ℝ → ℝ} {x τ : ℝ}
    (hx : ∀ᶠ y in 𝓝 x, ρbar (y, τ) ∈ Ico 0 1)
    (hτ : ∀ᶠ s in 𝓝 τ, ρbar (x, s) ∈ Ico 0 1) :
    IsLeadingOrderTotalSolAt N ΩA ΩD ε
        (fun p ↦ totalDensityFromOnTrack N ΩA ΩD (ρbar p)) x τ ↔
      IsAdiabaticReducedSolAt N ΩA ΩD ε ρbar x τ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmem_xτ : ρbar (x, τ) ∈ Ico 0 1 := hx.self_of_nhds
  set ρ : ℝ × ℝ → ℝ := fun p ↦ totalDensityFromOnTrack N ΩA ΩD (ρbar p)
  have hev_diff : (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ))) =ᶠ[𝓝 x]
      fun y ↦ (N : ℝ) * ρbar (y, τ) :=
    hx.mono fun y hy ↦ by
      dsimp only [ρ]
      rw [isotropicDiffusivity_apply, onTrackFromTotal_totalDensityFromOnTrack hN hΩA hΩD hy]
  have hev_flux : (fun y ↦ isotropicFlux N ΩA ΩD (ρ (y, τ))) =ᶠ[𝓝 x]
      fun y ↦ (N : ℝ) * tasepFlux (ρbar (y, τ)) :=
    hx.mono fun y hy ↦ by
      dsimp only [ρ]
      rw [isotropicFlux_apply, onTrackFromTotal_totalDensityFromOnTrack hN hΩA hΩD hy]
  have hev_d1 : deriv (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ))) =ᶠ[𝓝 x]
      fun y ↦ (N : ℝ) * deriv (fun z ↦ ρbar (z, τ)) y :=
    hev_diff.deriv.trans (Eventually.of_forall fun y ↦ deriv_const_mul_field (N : ℝ))
  have h_iter2 : iteratedDeriv 2 (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ))) x =
      (N : ℝ) * iteratedDeriv 2 (fun y ↦ ρbar (y, τ)) x := by
    rw [iteratedDeriv_two_eq, iteratedDeriv_two_eq, hev_d1.deriv_eq,
      deriv_const_mul_field (N : ℝ)]
  rw [isLeadingOrderTotalSolAt_iff, isAdiabaticReducedSolAt_iff]
  constructor
  · rintro ⟨htρ, _, hxD, hxxD, hpde⟩
    have hxbar : DifferentiableAt ℝ (fun y ↦ ρbar (y, τ)) x := by
      have hNbar := (hev_diff.differentiableAt_iff.mp hxD).const_mul (N : ℝ)⁻¹
      rwa [show (fun y ↦ (N : ℝ)⁻¹ * ((N : ℝ) * ρbar (y, τ))) = fun y ↦ ρbar (y, τ) from
        funext fun y ↦ inv_mul_cancel_left₀ hN_ne _] at hNbar
    have hxxbar : DifferentiableAt ℝ (deriv (fun y ↦ ρbar (y, τ))) x := by
      have hNd := (hev_d1.differentiableAt_iff.mp hxxD).const_mul (N : ℝ)⁻¹
      rwa [show (fun y ↦ (N : ℝ)⁻¹ * ((N : ℝ) * deriv (fun z ↦ ρbar (z, τ)) y)) =
        deriv (fun z ↦ ρbar (z, τ)) from funext fun y ↦ inv_mul_cancel_left₀ hN_ne _] at hNd
    have hρ_nn : 0 ≤ ρ (x, τ) := by
      dsimp [ρ]; rw [totalDensityFromOnTrack_def]
      have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have h1 : 0 ≤ ΩD * ρbar (x, τ) / (ΩA * (1 - ρbar (x, τ))) :=
        div_nonneg (mul_nonneg hΩD.le hmem_xτ.1) (mul_nonneg hΩA.le (by linarith [hmem_xτ.2]))
      nlinarith [hmem_xτ.1]
    have hev_t : (onTrackFromTotal N ΩA ΩD ∘ fun s ↦ ρ (x, s)) =ᶠ[𝓝 τ] fun s ↦ ρbar (x, s) :=
      hτ.mono fun s hs ↦ onTrackFromTotal_totalDensityFromOnTrack hN hΩA hΩD hs
    have ht_comp : HasDerivAt (onTrackFromTotal N ΩA ΩD ∘ fun s ↦ ρ (x, s))
        (((N : ℝ) * adiabaticTimescaleCoeff N ΩA ΩD (onTrackFromTotal N ΩA ΩD (ρ (x, τ))))⁻¹ *
          deriv (fun s ↦ ρ (x, s)) τ) τ :=
      HasDerivAt.comp τ (hasDerivAt_onTrackFromTotal hN hΩA hΩD hρ_nn) htρ.hasDerivAt
    have htbar : DifferentiableAt ℝ (fun s ↦ ρbar (x, s)) τ :=
      hev_t.differentiableAt_iff.mp ht_comp.differentiableAt
    have htime : deriv (fun s ↦ ρ (x, s)) τ =
        ((N : ℝ) * adiabaticTimescaleCoeff N ΩA ΩD (ρbar (x, τ))) *
          deriv (fun s ↦ ρbar (x, s)) τ := by
      have hc := HasDerivAt.comp τ
        (hasDerivAt_totalDensityFromOnTrack hN hΩA (ΩD := ΩD) hmem_xτ.2) htbar.hasDerivAt
      exact hc.deriv
    have hflux_x : deriv (fun y ↦ isotropicFlux N ΩA ΩD (ρ (y, τ))) x =
        (N : ℝ) * deriv (fun y ↦ tasepFlux (ρbar (y, τ))) x := by
      rw [hev_flux.deriv_eq, deriv_const_mul_field (N : ℝ)]
    rw [htime, hflux_x, h_iter2] at hpde
    exact ⟨htbar, hxbar, hxxbar, mul_left_cancel₀ hN_ne (by linarith)⟩
  · rintro ⟨htbar, hxbar, hxxbar, hpde⟩
    have htρ_hd : HasDerivAt (fun s ↦ ρ (x, s))
        (((N : ℝ) * adiabaticTimescaleCoeff N ΩA ΩD (ρbar (x, τ))) *
          deriv (fun s ↦ ρbar (x, s)) τ) τ :=
      HasDerivAt.comp τ (hasDerivAt_totalDensityFromOnTrack hN hΩA (ΩD := ΩD) hmem_xτ.2)
        htbar.hasDerivAt
    have hxflux : DifferentiableAt ℝ (fun y ↦ isotropicFlux N ΩA ΩD (ρ (y, τ))) x :=
      hev_flux.differentiableAt_iff.mpr
        ((hasDerivAt_tasepFlux_comp hxbar).differentiableAt.const_mul (N : ℝ))
    have hxD : DifferentiableAt ℝ (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ))) x :=
      hev_diff.differentiableAt_iff.mpr (hxbar.const_mul (N : ℝ))
    have hxxD : DifferentiableAt ℝ (deriv (fun y ↦ isotropicDiffusivity N ΩA ΩD (ρ (y, τ)))) x :=
      hev_d1.differentiableAt_iff.mpr (hxxbar.const_mul (N : ℝ))
    have hflux_x : deriv (fun y ↦ isotropicFlux N ΩA ΩD (ρ (y, τ))) x =
        (N : ℝ) * deriv (fun y ↦ tasepFlux (ρbar (y, τ))) x := by
      rw [hev_flux.deriv_eq, deriv_const_mul_field (N : ℝ)]
    refine ⟨htρ_hd.differentiableAt, hxflux, hxD, hxxD, ?_⟩
    rw [htρ_hd.deriv, hflux_x, h_iter2]
    linear_combination (N : ℝ) * hpde

/-- At steady state ($\partial_\tau \bar{\rho} = 0$), the reduced multi-track adiabatic PDE
reduces identically to the classical single-lane TASEP steady-state equation. -/
theorem multiTrack_steadyState_iff_singleLane_tasep (N : ℕ) (ΩA ΩD ε : ℝ)
    (ρbar : ℝ × ℝ → ℝ) (x τ : ℝ)
    (htbar : DifferentiableAt ℝ (fun s ↦ ρbar (x, s)) τ)
    (hsteady : deriv (fun s ↦ ρbar (x, s)) τ = 0) :
    IsAdiabaticReducedSolAt N ΩA ΩD ε ρbar x τ ↔
      DifferentiableAt ℝ (fun y ↦ ρbar (y, τ)) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ ρbar (y, τ))) x ∧
        -deriv (fun y ↦ tasepFlux (ρbar (y, τ))) x +
          (ε / 2) * iteratedDeriv 2 (fun y ↦ ρbar (y, τ)) x = 0 := by
  simp [isAdiabaticReducedSolAt_iff, htbar, hsteady, eq_comm]

/-- Uniform equilibrium witness: for any $N \ge 1, \Omega_A > 0, \Omega_D > 0$ and uniform
on-track density $\bar{\rho}_* \in [0, 1)$, the spatially homogeneous equilibrium
$(\frac{\Omega_D\bar{\rho}_*}{\Omega_A(1 - \bar{\rho}_*)}, \bar{\rho}_*)$ solves both the
continuum mean-field PDE system and the reduced adiabatic PDE. -/
theorem exists_multiTrack_equilibrium_witness {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD : ℝ} (ε : ℝ)
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) {ρbar₀ : ℝ} (hρbar₀ : ρbar₀ ∈ Ico 0 1) :
    ∃ ρ₀ ρbar : ℝ × ℝ → ℝ, ∀ x τ : ℝ,
      IsMultiTrackMeanFieldSolAt N ΩA ΩD ε ρ₀ ρbar x τ ∧
        IsAdiabaticReducedSolAt N ΩA ΩD ε ρbar x τ := by
  set r₀ : ℝ := ΩD * ρbar₀ / (ΩA * (1 - ρbar₀))
  have hr₀_nn : 0 ≤ r₀ :=
    div_nonneg (mul_nonneg hΩD.le hρbar₀.1) (mul_nonneg hΩA.le (by linarith [hρbar₀.2]))
  have hbal : ΩA * r₀ * (1 - ρbar₀) = ΩD * ρbar₀ :=
    (reaction_balance_iff hΩA hΩD hr₀_nn hρbar₀.2).1.mpr rfl
  refine ⟨fun _ ↦ r₀, fun _ ↦ ρbar₀, fun x τ ↦ ⟨?_, ?_⟩⟩
  · rw [isMultiTrackMeanFieldSolAt_iff]
    refine ⟨differentiableAt_const r₀, differentiableAt_const ρbar₀,
      differentiableAt_const ρbar₀, ?_, ?_, ?_⟩
    · simp only [deriv_const']; exact differentiableAt_const 0
    · simp only [deriv_const']; nlinarith
    · simp only [deriv_const', iteratedDeriv_const, Nat.succ_ne_zero, ↓reduceIte]; nlinarith
  · refine (multiTrack_adiabatic_pde hN hΩA hΩD
      (Eventually.of_forall fun _ ↦ hρbar₀) (Eventually.of_forall fun _ ↦ hρbar₀)).mp ?_
    rw [isLeadingOrderTotalSolAt_iff]
    set c₀ : ℝ := totalDensityFromOnTrack N ΩA ΩD ρbar₀
    refine ⟨differentiableAt_const c₀, differentiableAt_const (isotropicFlux N ΩA ΩD c₀),
      differentiableAt_const (isotropicDiffusivity N ΩA ΩD c₀), ?_, ?_⟩
    · simp only [deriv_const']; exact differentiableAt_const 0
    · simp [deriv_const', iteratedDeriv_const]

/-- Spatially non-constant steady-state witness: for any $N \ge 1, \Omega_A > 0, \Omega_D > 0,
\varepsilon > 0$, the smooth logistic shock profile
$\bar{\rho}(x, \tau) = (1 + e^{-2x/\varepsilon})^{-1}$ and
$\rho_0(x, \tau) = (\Omega_D / \Omega_A) e^{2x/\varepsilon}$ takes values in $(0, 1)$, has
strictly positive spatial derivative $\partial_x \bar{\rho} > 0$ everywhere, and simultaneously
solves the mean-field PDE system, the leading-order isotropic total-density PDE, and the reduced
adiabatic PDE. -/
theorem exists_multiTrack_nonconstant_steady_witness {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD ε : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) (hε : 0 < ε) :
    ∃ ρ₀ ρbar : ℝ × ℝ → ℝ, ∀ x τ : ℝ,
      ρbar (x, τ) ∈ Ioo 0 1 ∧
        0 < deriv (fun y ↦ ρbar (y, τ)) x ∧
        IsMultiTrackMeanFieldSolAt N ΩA ΩD ε ρ₀ ρbar x τ ∧
        IsLeadingOrderTotalSolAt N ΩA ΩD ε (fun p ↦ ρ₀ p + (N : ℝ) * ρbar p) x τ ∧
        IsAdiabaticReducedSolAt N ΩA ΩD ε ρbar x τ := by
  have hΩA_ne : ΩA ≠ 0 := ne_of_gt hΩA
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  let u : ℝ → ℝ := fun x ↦ (1 + Real.exp (-(2 * x / ε)))⁻¹
  let r₀ : ℝ → ℝ := fun x ↦ (ΩD / ΩA) * Real.exp (2 * x / ε)
  have hu_mem : ∀ x : ℝ, u x ∈ Ioo 0 1 := fun x ↦ by
    have hexp : 0 < Real.exp (-(2 * x / ε)) := Real.exp_pos _
    exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hbal : ∀ x : ℝ, ΩA * r₀ x * (1 - u x) = ΩD * u x := fun x ↦ by
    have hden_ne : 1 + Real.exp (-(2 * x / ε)) ≠ 0 :=
      ne_of_gt (by linarith [Real.exp_pos (-(2 * x / ε))])
    have hexp_mul : Real.exp (2 * x / ε) * Real.exp (-(2 * x / ε)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp [r₀, u]; field_simp [hΩA_ne, hden_ne]
    linear_combination hexp_mul
  have hu_hd : ∀ x : ℝ, HasDerivAt u ((2 / ε) * (u x * (1 - u x))) x := fun x ↦ by
    set E : ℝ := Real.exp (-(2 * x / ε))
    have hE_pos : 0 < 1 + E := by dsimp [E]; linarith [Real.exp_pos (-(2 * x / ε))]
    have hlin : HasDerivAt (fun y : ℝ ↦ -(2 * y / ε)) (-((2 * 1) / ε)) x :=
      (((hasDerivAt_id x).const_mul 2).div_const ε).neg
    have hinv := ((hasDerivAt_const x (1 : ℝ)).add hlin.exp).inv (ne_of_gt hE_pos)
    convert hinv using 1
    dsimp [u, E]; field_simp [hε_ne, ne_of_gt hE_pos]; ring
  have hu_deriv_eq : deriv u = fun y ↦ (2 / ε) * (u y * (1 - u y)) :=
    funext fun y ↦ (hu_hd y).deriv
  have hu_hd2 : ∀ x : ℝ,
      HasDerivAt (deriv u) ((2 / ε) * ((1 - 2 * u x) * deriv u x)) x := fun x ↦ by
    have hu_d : HasDerivAt u (deriv u x) x := (hu_hd x).deriv ▸ hu_hd x
    have hsub : HasDerivAt (fun y ↦ 1 - u y) (0 - deriv u x) x :=
      (hasDerivAt_const x (1 : ℝ)).sub hu_d
    have hprod : HasDerivAt (fun y ↦ (2 / ε) * (u y * (1 - u y)))
        ((2 / ε) * ((1 - 2 * u x) * deriv u x)) x := by
      convert (hu_d.mul hsub).const_mul (2 / ε) using 1
      ring
    rwa [← hu_deriv_eq] at hprod
  refine ⟨fun p ↦ r₀ p.1, fun p ↦ u p.1, fun x τ ↦ ?_⟩
  have hpos_du : 0 < deriv u x := by
    rw [(hu_hd x).deriv]
    have h1 : 0 < 1 - u x := by linarith [(hu_mem x).2]
    have h2 : 0 < u x := (hu_mem x).1
    positivity
  have hiter2 : (ε / 2) * iteratedDeriv 2 u x = (1 - 2 * u x) * deriv u x := by
    rw [iteratedDeriv_two_eq, (hu_hd2 x).deriv]; field_simp [hε_ne]
  have hadia : IsAdiabaticReducedSolAt N ΩA ΩD ε (fun p ↦ u p.1) x τ := by
    rw [isAdiabaticReducedSolAt_iff]
    refine ⟨differentiableAt_const (u x), (hu_hd x).differentiableAt,
      (hu_hd2 x).differentiableAt, ?_⟩
    change adiabaticTimescaleCoeff N ΩA ΩD (u x) * deriv (fun _ ↦ u x) τ =
      -deriv (fun y ↦ tasepFlux (u y)) x + (ε / 2) * iteratedDeriv 2 u x
    rw [deriv_const, mul_zero, (hasDerivAt_tasepFlux_comp (hu_hd x).differentiableAt).deriv,
      hiter2]
    ring
  have hmf : IsMultiTrackMeanFieldSolAt N ΩA ΩD ε (fun p ↦ r₀ p.1) (fun p ↦ u p.1) x τ := by
    rw [isMultiTrackMeanFieldSolAt_iff]
    refine ⟨differentiableAt_const (r₀ x), differentiableAt_const (u x),
      (hu_hd x).differentiableAt, (hu_hd2 x).differentiableAt, ?_, ?_⟩
    · change deriv (fun _ ↦ r₀ x) τ =
        -(N : ℝ) * ΩA * r₀ x * (1 - u x) + (N : ℝ) * ΩD * u x
      rw [deriv_const]; linear_combination (N : ℝ) * hbal x
    · change deriv (fun _ ↦ u x) τ =
        -(1 - 2 * u x) * deriv u x + (ε / 2) * iteratedDeriv 2 u x +
          ΩA * r₀ x * (1 - u x) - ΩD * u x
      rw [deriv_const, hiter2]; linear_combination -(hbal x)
  have htot_eq : (fun p : ℝ × ℝ ↦ r₀ p.1 + (N : ℝ) * u p.1) =
      fun p : ℝ × ℝ ↦ totalDensityFromOnTrack N ΩA ΩD (u p.1) := by
    ext ⟨y, _⟩
    have hr₀_nn : 0 ≤ r₀ y := mul_nonneg (div_pos hΩD hΩA).le (Real.exp_pos _).le
    exact (totalDensityFromOffTrack_eq_totalDensityFromOnTrack N hΩA hΩD hr₀_nn
      (hu_mem y).2 (hbal y)).2.symm
  have hlead : IsLeadingOrderTotalSolAt N ΩA ΩD ε
      (fun p ↦ r₀ p.1 + (N : ℝ) * u p.1) x τ := by
    rw [htot_eq]
    exact (multiTrack_adiabatic_pde hN hΩA hΩD
      (Eventually.of_forall fun y ↦ ⟨(hu_mem y).1.le, (hu_mem y).2⟩)
      (Eventually.of_forall fun _ ↦ ⟨(hu_mem x).1.le, (hu_mem x).2⟩)).mpr hadia
  exact ⟨hu_mem x, hpos_du, hmf, hlead, hadia⟩

end ConservationAndAdiabaticPDE

end Papers.arxiv_2610_28952
