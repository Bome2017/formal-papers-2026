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

public import Papers.arxiv_2608_10612.LiouvilleBalance
public import Papers.arxiv_2608_10612.RenormalizedBBGKY

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Local Relative Coordinates and Local BBGKY Hierarchy

Formalization of Section 2.1 (`(2.3)`–`(2.6)`) of *Morrey's Derivation of Hydrodynamics from
Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».localToEulerian`, `Papers.«arxiv-2608.10612».phiMarginal`,
  `Papers.«arxiv-2608.10612».B_l0`, `Papers.«arxiv-2608.10612».B_li`,
  `Papers.«arxiv-2608.10612».relInteractionChi`,
  `Papers.«arxiv-2608.10612».B_l0_add_sum_B_li_eq_zero`,
  `Papers.«arxiv-2608.10612».fderiv_relInteractionChi_eq_neg_B_li`,
  `Papers.«arxiv-2608.10612».errata_2_6_counterexample`,
  `Papers.«arxiv-2608.10612».bbgky_phi_local_hierarchy`: local relative coordinates `(2.3)`–`(2.4)`
  and local BBGKY hierarchy `(2.5)`–`(2.6)`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`):
  - `(2.3)`–`(2.6)` (lines 470–536): `localToEulerian`, `phiMarginal`, `B_l0`, `B_li`,
    `relInteractionChi`, `B_l0_add_sum_B_li_eq_zero`, `fderiv_relInteractionChi_eq_neg_B_li`,
    `errata_2_6_counterexample`, `bbgky_phi_local_hierarchy`.

## Formalization notes

* Equation `(2.5)` (lines 492, 500–509) writes `u^α φ_{Nl, ξ_i^α}` instead of `v_i^α φ_{Nl, ξ_i^α}`,
  `B_{li}^α φ_{Nl, v_i^α}` instead of `(B_{li}^α - B_{l0}^α) φ_{Nl, v_i^α}`, `Φ_N'` instead of
  `Φ'`, and flips `ξ_i^α - ξ_1^α` on the RHS.
* Equation `(2.6)` (line 525) states `B_{l0}^α + B_{li}^α = -𝒳_{l, ξ_i^α}`, whereas
  `-𝒳_{l, ξ_i^α} = B_{li}^α` (`errata_2_6_counterexample`). See
  `Papers/arxiv-2608.10612/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset MeasureTheory Metric Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

section

local instance instSigmaFiniteSpace3LH : SigmaFinite (volume : Measure Space3) := inferInstance

local instance instSigmaFiniteConfig3LH (N : ℕ) :
    SigmaFinite (volume : Measure (Config3 N)) := inferInstance

/-! ### 1. Local Relative Coordinates `(2.3)`–`(2.4)` and Force Identities `(2.6)` -/

/-- Map from local relative coordinates `(x, u; ξ_1, …, ξ_m; v_1, …, v_m)` to `(m + 1)`-particle
Eulerian phase-space coordinates `(x, x + ε ξ_1, …; u, u + v_1, …)` `(2.3)`. -/
def localToEulerian (ε : ℝ) (x u : Space3) {m : ℕ} (ξ v : Fin m → Space3) : Phase3 (m + 1) :=
  (Fin.cases x (fun i ↦ x + ε • ξ i), Fin.cases u (fun i ↦ u + v i))

theorem localToEulerian_def (ε : ℝ) (x u : Space3) {m : ℕ} (ξ v : Fin m → Space3) :
    localToEulerian ε x u ξ v =
      (Fin.cases x (fun i ↦ x + ε • ξ i), Fin.cases u (fun i ↦ u + v i)) := by
  unfold localToEulerian; rfl

@[simp]
theorem localToEulerian_fst_zero (ε : ℝ) (x u : Space3) {m : ℕ} (ξ v : Fin m → Space3) :
    (localToEulerian ε x u ξ v).1 0 = x := by unfold localToEulerian; rfl

@[simp]
theorem localToEulerian_fst_succ (ε : ℝ) (x u : Space3) {m : ℕ} (ξ v : Fin m → Space3)
    (i : Fin m) : (localToEulerian ε x u ξ v).1 i.succ = x + ε • ξ i := by
  unfold localToEulerian; rfl

@[simp]
theorem localToEulerian_snd_zero (ε : ℝ) (x u : Space3) {m : ℕ} (ξ v : Fin m → Space3) :
    (localToEulerian ε x u ξ v).2 0 = u := by unfold localToEulerian; rfl

@[simp]
theorem localToEulerian_snd_succ (ε : ℝ) (x u : Space3) {m : ℕ} (ξ v : Fin m → Space3)
    (i : Fin m) : (localToEulerian ε x u ξ v).2 i.succ = u + v i := by
  unfold localToEulerian; rfl

/-- Rescaled `(m + 1)`-particle local distribution `φ_{N, m+1}` in relative coordinates `(2.4)`. -/
def phiMarginal {N m : ℕ} (hlN : m + 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ)
    (x u : Space3) (ξ v : Fin m → Space3) : ℝ :=
  pMarginal hlN mN pi_t (localToEulerian ε x u ξ v)

theorem phiMarginal_def {N m : ℕ} (hlN : m + 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ)
    (x u : Space3) (ξ v : Fin m → Space3) :
    phiMarginal hlN mN ε pi_t x u ξ v = pMarginal hlN mN pi_t (localToEulerian ε x u ξ v) := by
  unfold phiMarginal; rfl

/-- Rescaled force coefficient `B_{l0}^α(ξ) = K ∑_j Φ'(‖ξ_j‖) (ξ_j^α / ‖ξ_j‖)` on the center
particle `(x, u)` in `(2.5)`. -/
def B_l0 (K : ℝ) (Φ' : ℝ → ℝ) {m : ℕ} (ξ : Fin m → Space3) (α : Fin 3) : ℝ :=
  K * ∑ j : Fin m, Φ' ‖ξ j‖ * (ξ j α / ‖ξ j‖)

theorem B_l0_def (K : ℝ) (Φ' : ℝ → ℝ) {m : ℕ} (ξ : Fin m → Space3) (α : Fin 3) :
    B_l0 K Φ' ξ α = K * ∑ j : Fin m, Φ' ‖ξ j‖ * (ξ j α / ‖ξ j‖) := by unfold B_l0; rfl

@[simp]
theorem B_l0_zero (K : ℝ) (Φ' : ℝ → ℝ) (ξ : Fin 0 → Space3) (α : Fin 3) :
    B_l0 K Φ' ξ α = 0 := by simp [B_l0_def]

/-- Rescaled force coefficient `B_{li}^α(ξ)` on the `(i + 1)`-st particle in `(2.5)`. -/
def B_li (K : ℝ) (Φ' : ℝ → ℝ) {m : ℕ} (ξ : Fin m → Space3) (i : Fin m) (α : Fin 3) : ℝ :=
  -K * (Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖) +
    ∑ k ∈ Finset.univ.erase i, Φ' ‖ξ i - ξ k‖ * ((ξ i α - ξ k α) / ‖ξ i - ξ k‖))

theorem B_li_def (K : ℝ) (Φ' : ℝ → ℝ) {m : ℕ} (ξ : Fin m → Space3) (i : Fin m) (α : Fin 3) :
    B_li K Φ' ξ i α = -K * (Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖) +
      ∑ k ∈ Finset.univ.erase i, Φ' ‖ξ i - ξ k‖ * ((ξ i α - ξ k α) / ‖ξ i - ξ k‖)) := by
  unfold B_li; rfl

/-- Interaction energy `𝒳_{m+1}(ξ) = (K / 2) ∑_{j ≠ k} Φ(‖ξ_j - ξ_k‖)` in the relative frame
with `ξ_0 = 0` `(2.6)`. -/
def relInteractionChi (K : ℝ) (Φ : ℝ → ℝ) {m : ℕ} (ξ : Fin m → Space3) : ℝ :=
  (K / 2) * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
    Φ ‖@Fin.cases m (fun _ ↦ Space3) 0 ξ j - @Fin.cases m (fun _ ↦ Space3) 0 ξ k‖

theorem relInteractionChi_def (K : ℝ) (Φ : ℝ → ℝ) {m : ℕ} (ξ : Fin m → Space3) :
    relInteractionChi K Φ ξ = (K / 2) * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j,
      Φ ‖@Fin.cases m (fun _ ↦ Space3) 0 ξ j - @Fin.cases m (fun _ ↦ Space3) 0 ξ k‖ := by
  unfold relInteractionChi; rfl

/-- For `0 < ε`, the `(m + 1)`-particle Eulerian interaction energy at `localToEulerian ε x u ξ v`
equals `relInteractionChi K Φ ξ`. -/
theorem interactionEnergy_localToEulerian_eq_relInteractionChi {K ε : ℝ} (hε : 0 < ε) (Φ : ℝ → ℝ)
    (x u : Space3) {m : ℕ} (ξ v : Fin m → Space3) :
    interactionEnergy K ε Φ (localToEulerian ε x u ξ v).1 = relInteractionChi K Φ ξ := by
  rw [interactionEnergy_def, relInteractionChi_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiff : (localToEulerian ε x u ξ v).1 j - (localToEulerian ε x u ξ v).1 k =
      ε • (@Fin.cases m (fun _ ↦ Space3) 0 ξ j - @Fin.cases m (fun _ ↦ Space3) 0 ξ k) := by
    cases j using Fin.cases <;> cases k using Fin.cases <;> simp [smul_sub]
  rw [hdiff, norm_smul, Real.norm_of_nonneg hε.le, mul_div_cancel_left₀ _ hε.ne']

/-- Relative momentum conservation identity `B_{l0}^α + ∑_i B_{li}^α = 0` in `(2.6)`. -/
theorem B_l0_add_sum_B_li_eq_zero (K : ℝ) (Φ' : ℝ → ℝ) {m : ℕ} (ξ : Fin m → Space3) (α : Fin 3) :
    B_l0 K Φ' ξ α + ∑ i : Fin m, B_li K Φ' ξ i α = 0 := by
  simp only [B_l0_def, B_li_def, ← Finset.mul_sum, Finset.sum_add_distrib]
  let a (i k : Fin m) : ℝ := Φ' ‖ξ i - ξ k‖ * ((ξ i α - ξ k α) / ‖ξ i - ξ k‖)
  have her (i : Fin m) : ∑ k ∈ Finset.univ.erase i, a i k = ∑ k : Fin m, a i k := by
    have h := Finset.add_sum_erase Finset.univ (a i) (Finset.mem_univ i)
    rwa [show a i i = 0 from by simp [a], zero_add] at h
  have hanti : ∑ i : Fin m, ∑ k ∈ Finset.univ.erase i, a i k = 0 := by
    simp_rw [her]
    have hswap : ∑ i : Fin m, ∑ k : Fin m, a i k = - ∑ i : Fin m, ∑ k : Fin m, a i k := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [a]; rw [norm_sub_rev (ξ k) (ξ i)]; ring
    linarith
  change K * (∑ j : Fin m, Φ' ‖ξ j‖ * (ξ j α / ‖ξ j‖)) +
    -K * ((∑ i : Fin m, Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖)) +
      ∑ i : Fin m, ∑ k ∈ Finset.univ.erase i, a i k) = 0
  rw [hanti, add_zero]; ring

/-- Partial derivative of `relInteractionChi K Φ` with respect to `ξ_i^α` equals `-B_{li}^α(ξ)`
whenever `Φ` has derivative `Φ'` on `(0, ∞)` and `(0, ξ_1, …, ξ_m)` are pairwise distinct. -/
theorem fderiv_relInteractionChi_eq_neg_B_li_of_hasDerivAt {K : ℝ} {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r) {m : ℕ} {ξ : Fin m → Space3}
    (hξ0 : ∀ j : Fin m, 0 < ‖ξ j‖) (hdist : ∀ j k : Fin m, j ≠ k → ξ j ≠ ξ k)
    (i : Fin m) (α : Fin 3) :
    fderiv ℝ (relInteractionChi K Φ) ξ (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
      -B_li K Φ' ξ i α := by
  have heq : relInteractionChi K Φ =
      (interactionEnergy K 1 Φ) ∘ (fun η : Fin m → Space3 ↦ (localToEulerian 1 0 0 η 0).1) := by
    ext η; exact (interactionEnergy_localToEulerian_eq_relInteractionChi one_pos Φ 0 0 η 0).symm
  let L : (Fin m → Space3) →L[ℝ] Config3 (m + 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun η ↦ Fin.cases 0 η
        map_add' := fun η₁ η₂ ↦ funext fun j ↦ by cases j using Fin.cases <;> simp
        map_smul' := fun c η ↦ funext fun j ↦ by cases j using Fin.cases <;> simp }
  have hL_eq : (fun η : Fin m → Space3 ↦ (localToEulerian 1 0 0 η 0).1) = L := by
    ext η j; cases j using Fin.cases <;> simp [L]
  have hdist_ext : ∀ a b : Fin (m + 1), a ≠ b → L ξ a ≠ L ξ b := by
    intro a b hab; cases a using Fin.cases <;> cases b using Fin.cases
    · exact (hab rfl).elim
    · simp only [L, ne_eq, eq_comm]; exact norm_pos_iff.mp (hξ0 _)
    · simp only [L, ne_eq]; exact norm_pos_iff.mp (hξ0 _)
    · simp only [L]; exact hdist _ _ fun h ↦ hab (congrArg Fin.succ h)
  have hcomp := (hasFDerivAt_interactionEnergy (K := K) one_pos hΦ hdist_ext).comp ξ L.hasFDerivAt
  rw [heq, hL_eq, hcomp.fderiv, comp_apply]
  have hL_single : L (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
      Pi.single i.succ (EuclideanSpace.single α (1 : ℝ)) := by
    ext j β; cases j using Fin.cases <;> simp [L, Pi.single_apply, Fin.succ_inj]
  rw [hL_single, ← (hasFDerivAt_interactionEnergy (K := K) one_pos hΦ hdist_ext).fderiv,
    fderiv_interactionEnergy_apply_single one_pos hΦ hdist_ext i.succ
      (EuclideanSpace.single α (1 : ℝ))]
  simp only [pairForce_def, div_one, neg_smul, inner_neg_left, neg_neg, B_li_def,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  have her : (∑ j ∈ Finset.univ.erase (i.succ : Fin (m + 1)),
      (Φ' ‖L ξ i.succ - L ξ j‖ / ‖L ξ i.succ - L ξ j‖) • (L ξ i.succ - L ξ j)) α =
      Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖) +
        ∑ k ∈ Finset.univ.erase i, Φ' ‖ξ i - ξ k‖ * ((ξ i α - ξ k α) / ‖ξ i - ξ k‖) := by
    let term (j : Fin (m + 1)) : ℝ :=
      (Φ' ‖L ξ i.succ - L ξ j‖ / ‖L ξ i.succ - L ξ j‖) * (L ξ i.succ α - L ξ j α)
    have hproj : (∑ j ∈ Finset.univ.erase (i.succ : Fin (m + 1)),
        (Φ' ‖L ξ i.succ - L ξ j‖ / ‖L ξ i.succ - L ξ j‖) • (L ξ i.succ - L ξ j)) α =
        ∑ j ∈ Finset.univ.erase (i.succ : Fin (m + 1)), term j := by
      simp [term, WithLp.ofLp_sum, Finset.sum_apply]
    have htot : ∑ j ∈ Finset.univ.erase (i.succ : Fin (m + 1)), term j =
        ∑ j : Fin (m + 1), term j := by
      have h := Finset.add_sum_erase Finset.univ term (Finset.mem_univ i.succ)
      rwa [show term i.succ = 0 from by simp [term], zero_add] at h
    rw [hproj, htot, Fin.sum_univ_succ]; congr 1
    · dsimp [term, L]; simp only [sub_zero]; ring
    · let term2 (k : Fin m) := Φ' ‖ξ i - ξ k‖ * ((ξ i α - ξ k α) / ‖ξ i - ξ k‖)
      have htot2 : ∑ k ∈ Finset.univ.erase i, term2 k = ∑ k : Fin m, term2 k := by
        have h := Finset.add_sum_erase Finset.univ term2 (Finset.mem_univ i)
        rwa [show term2 i = 0 from by simp [term2], zero_add] at h
      rw [htot2]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [term, term2, L]; ring
  simp only [PiLp.smul_apply, smul_eq_mul, her]; ring

/-- Repaired second identity of `(2.6)` under `HasMorreyPairPotential Φ Φ' s δ`:
`∂_{ξ_i^α} 𝒳_{m+1}(ξ) = -B_{li}^α(ξ)`. -/
theorem fderiv_relInteractionChi_eq_neg_B_li {K s δ : ℝ} {Φ Φ' : ℝ → ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {m : ℕ} {ξ : Fin m → Space3}
    (hξ0 : ∀ j : Fin m, 0 < ‖ξ j‖) (hdist : ∀ j k : Fin m, j ≠ k → ξ j ≠ ξ k)
    (i : Fin m) (α : Fin 3) :
    fderiv ℝ (relInteractionChi K Φ) ξ (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
      -B_li K Φ' ξ i α :=
  fderiv_relInteractionChi_eq_neg_B_li_of_hasDerivAt
    ((hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ).2.2.1 hξ0 hdist i α

/-- Counterexample (`m = 1`, `K = 1`, `Φ(r) = r ^ (-4)`) showing that `(2.6)`'s printed identity
`B_{l0}^α + B_{li}^α = -𝒳_{l, ξ_i^α}` fails at `ξ_1 = e_0`: `B_{2,0}^0 + B_{2,1}^0 = 0`, whereas
`-∂_{ξ_1^0} 𝒳_2 = 4`. -/
theorem errata_2_6_counterexample :
    let Φ : ℝ → ℝ := fun r ↦ r ^ (-4 : ℝ)
    let Φ' : ℝ → ℝ := fun r ↦ -4 * r ^ (-5 : ℝ)
    let ξ : Fin 1 → Space3 := fun _ ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    HasMorreyPairPotential Φ Φ' (7 / 2) 4 ∧
      (∀ j : Fin 1, 0 < ‖ξ j‖) ∧
      B_l0 1 Φ' ξ 0 + B_li 1 Φ' ξ 0 0 = 0 ∧
      -fderiv ℝ (relInteractionChi 1 Φ) ξ (Pi.single 0 (EuclideanSpace.single 0 (1 : ℝ))) = 4 ∧
      B_l0 1 Φ' ξ 0 + B_li 1 Φ' ξ 0 0 ≠
        -fderiv ℝ (relInteractionChi 1 Φ) ξ (Pi.single 0 (EuclideanSpace.single 0 (1 : ℝ))) := by
  let e0 : Space3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let ξ0 : Fin 1 → Space3 := fun _ ↦ e0
  change HasMorreyPairPotential (fun r ↦ r ^ (-4 : ℝ)) (fun r ↦ -4 * r ^ (-5 : ℝ)) (7 / 2) 4 ∧
    (∀ j : Fin 1, 0 < ‖ξ0 j‖) ∧
    B_l0 1 (fun r ↦ -4 * r ^ (-5 : ℝ)) ξ0 0 + B_li 1 (fun r ↦ -4 * r ^ (-5 : ℝ)) ξ0 0 0 = 0 ∧
    -fderiv ℝ (relInteractionChi 1 (fun r ↦ r ^ (-4 : ℝ))) ξ0 (Pi.single 0 e0) = 4 ∧
    B_l0 1 (fun r ↦ -4 * r ^ (-5 : ℝ)) ξ0 0 + B_li 1 (fun r ↦ -4 * r ^ (-5 : ℝ)) ξ0 0 0 ≠
      -fderiv ℝ (relInteractionChi 1 (fun r ↦ r ^ (-4 : ℝ))) ξ0 (Pi.single 0 e0)
  have hMorrey : HasMorreyPairPotential (fun r ↦ r ^ (-4 : ℝ)) (fun r ↦ -4 * r ^ (-5 : ℝ))
      (7 / 2) 4 := by
    convert hasMorreyPairPotential_rpow_neg (by norm_num : (3 : ℝ) < 4) using 2 <;> norm_num
  have hnorm : ‖e0‖ = 1 := by simp [e0]
  have hξ0 : ∀ j : Fin 1, 0 < ‖ξ0 j‖ := fun _ ↦ by simp [ξ0, hnorm]
  have hdist : ∀ j k : Fin 1, j ≠ k → ξ0 j ≠ ξ0 k :=
    fun j k hjk ↦ (hjk (Subsingleton.elim j k)).elim
  have hsum : B_l0 1 (fun r ↦ -4 * r ^ (-5 : ℝ)) ξ0 0 +
      B_li 1 (fun r ↦ -4 * r ^ (-5 : ℝ)) ξ0 0 0 = 0 := by
    simpa using B_l0_add_sum_B_li_eq_zero 1 (fun r ↦ -4 * r ^ (-5 : ℝ)) ξ0 0
  have hfd : -fderiv ℝ (relInteractionChi 1 (fun r ↦ r ^ (-4 : ℝ))) ξ0 (Pi.single 0 e0) = 4 := by
    rw [fderiv_relInteractionChi_eq_neg_B_li hMorrey hξ0 hdist 0 0, neg_neg, B_li_def]
    have her : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx ↦
        (Finset.mem_erase.mp hx).1 (Subsingleton.elim x 0)
    rw [her, Finset.sum_empty, add_zero]; simp [ξ0, e0, hnorm]
  exact ⟨hMorrey, hξ0, hsum, hfd, by rw [hsum, hfd]; norm_num⟩

/-! ### 3. Local Relative BBGKY Hierarchy `(2.5)` -/

private lemma integral_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {g : E → ℝ} {v : E}
    (hg_int : Integrable g volume) (hg'_int : Integrable (fun x ↦ fderiv ℝ g x v) volume)
    (hg_diff : ∀ x : E, DifferentiableAt ℝ g x) : ∫ x : E, fderiv ℝ g x v = 0 := by
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E ↦ (1 : ℝ)) (g := g) (v := v) (by simp) (by simpa using hg'_int)
    (by simpa using hg_int) (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hg_diff x)

private lemma appendParticle_localToEulerian (ε : ℝ) (x u : Space3) {m : ℕ}
    (ξ v : Fin m → Space3) (η w : Space3) :
    appendParticle (localToEulerian ε x u ξ v) (x + ε • η, u + w) =
      localToEulerian ε x u (Fin.snoc ξ η) (Fin.snoc v w) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
  · cases j using Fin.cases with
    | zero => simp [appendParticle_def]
    | succ i =>
      simp only [appendParticle_def, localToEulerian_fst_succ, localToEulerian_snd_succ]
      cases i using Fin.lastCases with
      | last => simp
      | cast k =>
        split_ifs with h
        · rw [show (⟨k.castSucc.succ.1, h⟩ : Fin (m + 1)) = k.succ from Fin.ext (by simp)]; simp
        · exact (h (Nat.succ_lt_succ k.2)).elim

private lemma integral_space3_prod_shift_smul {ε : ℝ} (hε : 0 < ε) (x u : Space3)
    (f : Space3 × Space3 → ℝ) :
    (∫ yw : Space3 × Space3, f yw) =
      ε ^ 3 * ∫ ηw : Space3 × Space3, f (x + ε • ηw.1, u + ηw.2) := by
  let h1 : Space3 ≃ₜ Space3 := (Homeomorph.smul (Units.mk0 ε hε.ne')).trans (Homeomorph.addLeft x)
  let h2 : Space3 ≃ₜ Space3 := Homeomorph.addLeft u
  let c : ENNReal := ENNReal.ofReal ((ε ^ 3)⁻¹)
  have : SigmaFinite (c • (volume : Measure Space3)) :=
    ⟨⟨{ set := spanningSets (volume : Measure Space3)
        set_mem := fun _ ↦ trivial
        finite := fun n ↦ by
          simpa using ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (measure_spanningSets_lt_top (volume : Measure Space3) n)
        spanning := iUnion_spanningSets _ }⟩⟩
  have hm1 : Measure.map h1 (volume : Measure Space3) = c • volume := by
    change Measure.map ((x + ·) ∘ (ε • ·)) volume = c • volume
    rw [← Measure.map_map (measurable_const_add x) (measurable_const_smul ε),
      Measure.map_addHaar_smul volume hε.ne', Measure.map_smul, map_add_left_eq_self]
    · simp [c, abs_of_pos hε]
    · exact (measurable_const_add x).aemeasurable
  have hm2 : Measure.map h2 (volume : Measure Space3) = volume := map_add_left_eq_self volume u
  have hsp : (c • (volume : Measure Space3)).prod (volume : Measure Space3) =
      c • ((volume : Measure Space3).prod volume) :=
    Measure.prod_eq fun s t _ _ ↦ by simp [mul_assoc]
  have hmp : (c • (volume : Measure Space3)).prod (volume : Measure Space3) =
      Measure.map (h1.prodCongr h2) ((volume : Measure Space3).prod volume) :=
    Measure.prod_eq fun s t hs ht ↦ by
      rw [Measure.map_apply (h1.prodCongr h2).measurable (hs.prod ht),
        show h1.prodCongr h2 ⁻¹' (s ×ˢ t) = (h1 ⁻¹' s) ×ˢ (h2 ⁻¹' t) from rfl,
        Measure.prod_prod, ← Measure.map_apply h1.measurable hs,
        ← Measure.map_apply h2.measurable ht, hm1, hm2]
  have hmap : Measure.map (h1.prodCongr h2) (volume : Measure (Space3 × Space3)) = c • volume := by
    rw [Measure.volume_eq_prod, ← hmp, hsp]
  have hint := ((h1.prodCongr h2).measurableEmbedding.integral_map (μ := volume) f).symm
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hint
  have heq : (∫ ηw : Space3 × Space3, f ((h1.prodCongr h2) ηw)) =
      ∫ ηw : Space3 × Space3, f (x + ε • ηw.1, u + ηw.2) := rfl
  rw [heq] at hint
  rw [hint, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hε.ne'), one_mul]

private def diagConfigCLM (n : ℕ) : Space3 →L[ℝ] Config3 n :=
  ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ Space3

private def succConfigCLM {m : ℕ} : (Fin m → Space3) →L[ℝ] Config3 (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η ↦ Fin.cases 0 η
      map_add' := fun _ _ ↦ funext fun j ↦ by cases j using Fin.cases <;> simp
      map_smul' := fun _ _ ↦ funext fun j ↦ by cases j using Fin.cases <;> simp }

private lemma diagConfigCLM_eq_sum_single {n : ℕ} (h : Space3) :
    diagConfigCLM n h = ∑ j : Fin n, Pi.single j h := by
  ext j α; simp [diagConfigCLM, Finset.sum_apply, Pi.single_apply]

private lemma succConfigCLM_single {m : ℕ} (i : Fin m) (h : Space3) :
    succConfigCLM (Pi.single i h) = Pi.single i.succ h := by
  ext j α; cases j using Fin.cases <;> simp [succConfigCLM, Pi.single_apply, Fin.succ_inj]

private lemma eps_mul_pairForce_local_zero {K ε : ℝ} (hε : 0 < ε) (Φ' : ℝ → ℝ)
    (x u : Space3) {m : ℕ} (ξ v : Fin m → Space3) (α : Fin 3) :
    ε * pairForce K ε Φ' (localToEulerian ε x u ξ v).1 0 α = B_l0 K Φ' ξ α := by
  let p := localToEulerian ε x u ξ v
  let term (j : Fin (m + 1)) : ℝ :=
    (Φ' (‖p.1 0 - p.1 j‖ / ε) / ‖p.1 0 - p.1 j‖) * (p.1 0 α - p.1 j α)
  have hproj : pairForce K ε Φ' p.1 0 α = -(K / ε) * ∑ j ∈ Finset.univ.erase 0, term j := by
    rw [pairForce_def]; simp [term, WithLp.ofLp_sum, Finset.sum_apply, mul_sum]
  have htot : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), term j = ∑ j : Fin (m + 1), term j := by
    have h := Finset.add_sum_erase Finset.univ term (Finset.mem_univ 0)
    rwa [show term 0 = 0 by simp [term], zero_add] at h
  rw [hproj, htot, Fin.sum_univ_succ, show term 0 = 0 by simp [term], zero_add, B_l0_def]
  have hsum : ∑ i : Fin m, term i.succ = - ∑ i : Fin m, Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [term, p, localToEulerian_fst_zero, localToEulerian_fst_succ]
    have hsub : x - (x + ε • ξ i) = -(ε • ξ i) := by abel
    have hsub_a : x α - (x + ε • ξ i) α = -(ε * ξ i α) := by simp
    rw [hsub, hsub_a, norm_neg, norm_smul, Real.norm_of_nonneg hε.le,
      mul_div_cancel_left₀ _ hε.ne']
    calc (Φ' ‖ξ i‖ / (ε * ‖ξ i‖)) * -(ε * ξ i α)
        = -(Φ' ‖ξ i‖ * ((ε * ξ i α) / (ε * ‖ξ i‖))) := by ring
      _ = -(Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖)) := by rw [mul_div_mul_left _ _ hε.ne']
  rw [hsum]; field_simp [hε.ne']

private lemma eps_mul_pairForce_local_succ {K ε : ℝ} (hε : 0 < ε) (Φ' : ℝ → ℝ)
    (x u : Space3) {m : ℕ} (ξ v : Fin m → Space3) (i : Fin m) (α : Fin 3) :
    ε * pairForce K ε Φ' (localToEulerian ε x u ξ v).1 i.succ α = B_li K Φ' ξ i α := by
  let p := localToEulerian ε x u ξ v
  let term (j : Fin (m + 1)) : ℝ :=
    (Φ' (‖p.1 i.succ - p.1 j‖ / ε) / ‖p.1 i.succ - p.1 j‖) * (p.1 i.succ α - p.1 j α)
  have hproj : pairForce K ε Φ' p.1 i.succ α =
      -(K / ε) * ∑ j ∈ Finset.univ.erase i.succ, term j := by
    rw [pairForce_def]; simp [term, WithLp.ofLp_sum, Finset.sum_apply, mul_sum]
  have htot : ∑ j ∈ Finset.univ.erase i.succ, term j = ∑ j : Fin (m + 1), term j := by
    have h := Finset.add_sum_erase Finset.univ term (Finset.mem_univ i.succ)
    rwa [show term i.succ = 0 by simp [term], zero_add] at h
  rw [hproj, htot, Fin.sum_univ_succ, B_li_def]
  have h0 : term 0 = Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖) := by
    simp only [term, p, localToEulerian_fst_zero, localToEulerian_fst_succ, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hε.le, mul_div_cancel_left₀ _ hε.ne', PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    calc (Φ' ‖ξ i‖ / (ε * ‖ξ i‖)) * (ε * ξ i α)
        = Φ' ‖ξ i‖ * ((ε * ξ i α) / (ε * ‖ξ i‖)) := by ring
      _ = Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖) := by rw [mul_div_mul_left _ _ hε.ne']
  let term2 (k : Fin m) : ℝ := Φ' ‖ξ i - ξ k‖ * ((ξ i α - ξ k α) / ‖ξ i - ξ k‖)
  have htot2 : ∑ k ∈ Finset.univ.erase i, term2 k = ∑ k : Fin m, term2 k := by
    have h := Finset.add_sum_erase Finset.univ term2 (Finset.mem_univ i)
    rwa [show term2 i = 0 by simp [term2], zero_add] at h
  have hsucc : ∑ k : Fin m, term k.succ = ∑ k : Fin m, term2 k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [term, term2, p, localToEulerian_fst_succ]
    have hsub : (x + ε • ξ i) - (x + ε • ξ k) = ε • (ξ i - ξ k) := by
      rw [add_sub_add_left_eq_sub, smul_sub]
    have hsub_a : (x + ε • ξ i) α - (x + ε • ξ k) α = ε * (ξ i α - ξ k α) := by simp; ring
    rw [hsub, hsub_a, norm_smul, Real.norm_of_nonneg hε.le, mul_div_cancel_left₀ _ hε.ne']
    calc (Φ' ‖ξ i - ξ k‖ / (ε * ‖ξ i - ξ k‖)) * (ε * (ξ i α - ξ k α))
        = Φ' ‖ξ i - ξ k‖ * ((ε * (ξ i α - ξ k α)) / (ε * ‖ξ i - ξ k‖)) := by ring
      _ = Φ' ‖ξ i - ξ k‖ * ((ξ i α - ξ k α) / ‖ξ i - ξ k‖) := by rw [mul_div_mul_left _ _ hε.ne']
  rw [h0, htot2, hsucc]; field_simp [hε.ne']

private lemma eps_mul_liouvilleOp_localToEulerian {ε : ℝ} (K : ℝ) (hε : 0 < ε) (Φ' : ℝ → ℝ)
    {m : ℕ} {P : Phase3 (m + 1) → ℝ} (x u : Space3) (ξ v : Fin m → Space3)
    (hP : DifferentiableAt ℝ P (localToEulerian ε x u ξ v)) :
    ε * liouvilleOp K ε Φ' P (localToEulerian ε x u ξ v) =
      ε * (∑ α : Fin 3, u α *
        fderiv ℝ (fun x' ↦ P (localToEulerian ε x' u ξ v)) x
          (EuclideanSpace.single α (1 : ℝ))) +
      (∑ α : Fin 3, B_l0 K Φ' ξ α *
        fderiv ℝ (fun u' ↦ P (localToEulerian ε x u' ξ v)) u
          (EuclideanSpace.single α (1 : ℝ))) +
      ∑ i : Fin m, ∑ α : Fin 3,
        (v i α * fderiv ℝ (fun ξ' ↦ P (localToEulerian ε x u ξ' v)) ξ
            (Pi.single i (EuclideanSpace.single α (1 : ℝ))) +
          (B_li K Φ' ξ i α - B_l0 K Φ' ξ α) *
            fderiv ℝ (fun v' ↦ P (localToEulerian ε x u ξ v')) v
              (Pi.single i (EuclideanSpace.single α (1 : ℝ)))) := by
  let p := localToEulerian ε x u ξ v
  let e3 (α : Fin 3) : Space3 := EuclideanSpace.single α (1 : ℝ)
  have hP_pos : DifferentiableAt ℝ (fun q : Config3 (m + 1) ↦ P (q, p.2)) p.1 :=
    (hP.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).differentiableAt
  have hP_vel : DifferentiableAt ℝ (fun vel : Config3 (m + 1) ↦ P (p.1, vel)) p.2 :=
    (hP.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).differentiableAt
  have hdx (α : Fin 3) : fderiv ℝ (fun x' ↦ P (localToEulerian ε x' u ξ v)) x (e3 α) =
      ∑ j : Fin (m + 1), fderiv ℝ (fun q ↦ P (q, p.2)) p.1 (Pi.single j (e3 α)) := by
    have heq : (fun x' ↦ (localToEulerian ε x' u ξ v).1) =
        fun x' ↦ diagConfigCLM (m + 1) x' + Fin.cases 0 (fun i ↦ ε • ξ i) := by
      ext x' j β; cases j using Fin.cases <;> simp [diagConfigCLM]
    have hin := ((diagConfigCLM (m + 1)).hasFDerivAt (x := x) |>.add_const _).congr_of_eventuallyEq
      (Eventually.of_forall (congrFun heq))
    have hf := (hP_pos.hasFDerivAt.comp x hin).fderiv
    change fderiv ℝ ((fun q ↦ P (q, p.2)) ∘ fun x' ↦ (localToEulerian ε x' u ξ v).1) x (e3 α) = _
    rw [hf, comp_apply, diagConfigCLM_eq_sum_single, map_sum]
  have hdξ (i : Fin m) (α : Fin 3) :
      fderiv ℝ (fun ξ' ↦ P (localToEulerian ε x u ξ' v)) ξ (Pi.single i (e3 α)) =
        ε * fderiv ℝ (fun q ↦ P (q, p.2)) p.1 (Pi.single i.succ (e3 α)) := by
    have heq : (fun ξ' ↦ (localToEulerian ε x u ξ' v).1) =
        fun ξ' ↦ (ε • succConfigCLM) ξ' + diagConfigCLM (m + 1) x := by
      ext ξ' j β; cases j using Fin.cases <;> simp [diagConfigCLM, succConfigCLM, add_comm]
    have hin := ((ε • succConfigCLM).hasFDerivAt (x := ξ) |>.add_const _).congr_of_eventuallyEq
      (Eventually.of_forall (congrFun heq))
    have hf := (hP_pos.hasFDerivAt.comp ξ hin).fderiv
    change fderiv ℝ ((fun q ↦ P (q, p.2)) ∘ fun ξ' ↦ (localToEulerian ε x u ξ' v).1) ξ _ = _
    rw [hf, comp_apply, smul_apply, succConfigCLM_single, map_smul, smul_eq_mul]
  have hdu (α : Fin 3) : fderiv ℝ (fun u' ↦ P (localToEulerian ε x u' ξ v)) u (e3 α) =
      ∑ j : Fin (m + 1), fderiv ℝ (fun vel ↦ P (p.1, vel)) p.2 (Pi.single j (e3 α)) := by
    have heq : (fun u' ↦ (localToEulerian ε x u' ξ v).2) =
        fun u' ↦ diagConfigCLM (m + 1) u' + Fin.cases 0 v := by
      ext u' j β; cases j using Fin.cases <;> simp [diagConfigCLM]
    have hin := ((diagConfigCLM (m + 1)).hasFDerivAt (x := u) |>.add_const _).congr_of_eventuallyEq
      (Eventually.of_forall (congrFun heq))
    have hf := (hP_vel.hasFDerivAt.comp u hin).fderiv
    change fderiv ℝ ((fun vel ↦ P (p.1, vel)) ∘ fun u' ↦ (localToEulerian ε x u' ξ v).2) u _ = _
    rw [hf, comp_apply, diagConfigCLM_eq_sum_single, map_sum]
  have hdv (i : Fin m) (α : Fin 3) :
      fderiv ℝ (fun v' ↦ P (localToEulerian ε x u ξ v')) v (Pi.single i (e3 α)) =
        fderiv ℝ (fun vel ↦ P (p.1, vel)) p.2 (Pi.single i.succ (e3 α)) := by
    have heq : (fun v' ↦ (localToEulerian ε x u ξ v').2) =
        fun v' ↦ succConfigCLM v' + diagConfigCLM (m + 1) u := by
      ext v' j β; cases j using Fin.cases <;> simp [diagConfigCLM, succConfigCLM, add_comm]
    have hin := (succConfigCLM.hasFDerivAt (x := v) |>.add_const _).congr_of_eventuallyEq
      (Eventually.of_forall (congrFun heq))
    have hf := (hP_vel.hasFDerivAt.comp v hin).fderiv
    change fderiv ℝ ((fun vel ↦ P (p.1, vel)) ∘ fun v' ↦ (localToEulerian ε x u ξ v').2) v _ = _
    rw [hf, comp_apply, succConfigCLM_single]
  have hexp_s {n : ℕ} (L : Config3 n →L[ℝ] ℝ) (j : Fin n) (w : Space3) :
      L (Pi.single j w) = ∑ α : Fin 3, w α * L (Pi.single j (e3 α)) := by
    have hw : w = ∑ α : Fin 3, w α • e3 α := by
      ext β; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single β]
      · simp [e3]
      · intro α _ hα
        rw [PiLp.smul_apply, smul_eq_mul, show e3 α β = 0 by simp [e3, hα.symm], mul_zero]
      · simp
    have hps : (Pi.single j w : Config3 n) = ∑ α : Fin 3, (w α) • Pi.single j (e3 α) := by
      funext k; rw [Finset.sum_apply]; by_cases hk : k = j
      · subst hk; simp only [Pi.single_eq_same, Pi.smul_apply]; exact hw
      · rw [Pi.single_eq_of_ne hk]
        exact (Finset.sum_eq_zero fun α _ ↦ by simp [Pi.single_eq_of_ne hk]).symm
    rw [hps, map_sum]; exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul]
  rw [liouvilleOp_def, Finset.sum_congr rfl fun j _ ↦ hexp_s _ j _,
    Finset.sum_congr rfl fun j _ ↦ hexp_s _ j _,
    Fin.sum_univ_succ (n := m), Fin.sum_univ_succ (n := m), mul_add]
  dsimp only [e3]
  have hdx' (α : Fin 3) : (fderiv ℝ (fun q ↦ P (q, p.2)) p.1) (Pi.single 0 (e3 α)) =
      (fderiv ℝ (fun x' ↦ P (localToEulerian ε x' u ξ v)) x) (e3 α) -
        ∑ i : Fin m, (fderiv ℝ (fun q ↦ P (q, p.2)) p.1) (Pi.single i.succ (e3 α)) := by
    rw [hdx, Fin.sum_univ_succ (n := m)]; ring
  have hdu' (α : Fin 3) : (fderiv ℝ (fun vel ↦ P (p.1, vel)) p.2) (Pi.single 0 (e3 α)) =
      (fderiv ℝ (fun u' ↦ P (localToEulerian ε x u' ξ v)) u) (e3 α) -
        ∑ i : Fin m, (fderiv ℝ (fun vel ↦ P (p.1, vel)) p.2) (Pi.single i.succ (e3 α)) := by
    rw [hdu, Fin.sum_univ_succ (n := m)]; ring
  have hp2_0 (α : Fin 3) : p.2 0 α = u α := by simp [p]
  have hp2_succ (i : Fin m) (α : Fin 3) : p.2 i.succ α = u α + v i α := by simp [p]
  have hpf0 (α : Fin 3) : ε * pairForce K ε Φ' p.1 0 α = B_l0 K Φ' ξ α :=
    eps_mul_pairForce_local_zero hε Φ' x u ξ v α
  have hpfi (i : Fin m) (α : Fin 3) : ε * pairForce K ε Φ' p.1 i.succ α = B_li K Φ' ξ i α :=
    eps_mul_pairForce_local_succ hε Φ' x u ξ v i α
  have hpos_part : ε * ((∑ α : Fin 3, p.2 0 α *
        fderiv ℝ (fun q ↦ P (q, p.2)) p.1 (Pi.single 0 (e3 α))) +
      ∑ i : Fin m, ∑ α : Fin 3, p.2 i.succ α *
        fderiv ℝ (fun q ↦ P (q, p.2)) p.1 (Pi.single i.succ (e3 α))) =
      ε * (∑ α : Fin 3, u α *
        fderiv ℝ (fun x' ↦ P (localToEulerian ε x' u ξ v)) x (e3 α)) +
      ∑ i : Fin m, ∑ α : Fin 3, v i α *
        fderiv ℝ (fun ξ' ↦ P (localToEulerian ε x u ξ' v)) ξ (Pi.single i (e3 α)) := by
    simp_rw [hp2_0, hp2_succ, hdx', hdξ]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, mul_sub, add_mul, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
    simp_rw [← mul_assoc, mul_comm ε]; ring
  have hvel_part : ε * ((∑ α : Fin 3, pairForce K ε Φ' p.1 0 α *
        fderiv ℝ (fun vel ↦ P (p.1, vel)) p.2 (Pi.single 0 (e3 α))) +
      ∑ i : Fin m, ∑ α : Fin 3, pairForce K ε Φ' p.1 i.succ α *
        fderiv ℝ (fun vel ↦ P (p.1, vel)) p.2 (Pi.single i.succ (e3 α))) =
      (∑ α : Fin 3, B_l0 K Φ' ξ α *
        fderiv ℝ (fun u' ↦ P (localToEulerian ε x u' ξ v)) u (e3 α)) +
      ∑ i : Fin m, ∑ α : Fin 3, (B_li K Φ' ξ i α - B_l0 K Φ' ξ α) *
        fderiv ℝ (fun v' ↦ P (localToEulerian ε x u ξ v')) v (Pi.single i (e3 α)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← mul_assoc, hpf0, hpfi, hdu', hdv, mul_sub, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
    ring
  dsimp only [e3] at hpos_part hvel_part
  rw [hpos_part, hvel_part]; simp_rw [Finset.sum_add_distrib]; ring

private def lastVelCLM (m : ℕ) : Space3 →L[ℝ] Config3 (m + 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w' ↦ Pi.single (Fin.last (m + 1)) w'
      map_add' := fun a b ↦ by rw [Pi.single_add]
      map_smul' := fun r a ↦ by simp [Pi.single_smul] }

private lemma localToEulerian_snoc_vel_eq (ε : ℝ) (x u : Space3) {m : ℕ}
    (ξ v : Fin m → Space3) (η w' : Space3) :
    localToEulerian ε x u (Fin.snoc ξ η) (Fin.snoc v w') =
      ((localToEulerian ε x u (Fin.snoc ξ η) (Fin.snoc v 0)).1,
        lastVelCLM m w' + Fin.cases u (Fin.snoc (fun i ↦ u + v i) u)) := by
  refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · cases k using Fin.cases <;> simp
  · cases k using Fin.cases with
    | zero => simp [lastVelCLM, Fin.ext_iff, Fin.last]
    | succ r =>
      simp only [localToEulerian_snd_succ, Pi.add_apply, Fin.cases_succ]
      cases r using Fin.lastCases with
      | last =>
        rw [show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext (by simp [Fin.last])]
        simp [lastVelCLM, add_comm]
      | cast a =>
        have hne : a.castSucc.succ ≠ Fin.last (m + 1) := by
          intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
        have h0 : lastVelCLM m w' a.castSucc.succ = 0 :=
          Pi.single_eq_of_ne (M := fun _ ↦ Space3) hne w'
        rw [h0]; simp

/-- Local relative BBGKY hierarchy `(2.5)` (repaired): under Morrey's scaling `m_N = D * ε ^ 3`
(`D ≠ 0`, `0 < ε`), multiplying `(2.2)` at `l = m + 1` by `ε`, changing variables to local
offsets `(x + ε • η, u + w)`, applying the chain rule, and integrating by parts in the `(m + 2)`-nd
relative velocity `w` yields the rescaled hierarchy for `phiMarginal`. -/
theorem bbgky_phi_local_hierarchy {N m : ℕ} (hl : m + 1 < N) {I : Set ℝ} {D K ε mN : ℝ}
    {Φ' : ℝ → ℝ} (hmN : mN = D * ε ^ 3) (hD : D ≠ 0) (hε : 0 < ε)
    {pi : ℝ → Phase3 N → ℝ} (hpi : IsLiouvilleEquationSolution I K ε Φ' pi)
    {t r : ℝ} (hr : 0 < r) (hI : ball t r ⊆ I) (hsym : IsSymmetricParticles (pi t))
    (x u : Space3) (ξ v : Fin m → Space3)
    (hInt_pi : Integrable (fun rest : Phase3 (N - (m + 1)) ↦
      pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u ξ v) rest)) volume)
    (hMeas_d : AEStronglyMeasurable (fun rest : Phase3 (N - (m + 1)) ↦
      fderiv ℝ (fun tp : ℝ × Phase3 (m + 1) ↦
        pi tp.1 (joinPhase (le_of_lt hl) tp.2 rest)) (t, localToEulerian ε x u ξ v)) volume)
    {bound : Phase3 (N - (m + 1)) → ℝ} (hb_int : Integrable bound volume)
    (hb : ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, localToEulerian ε x u ξ v) r,
      ‖fderiv ℝ (fun tp' : ℝ × Phase3 (m + 1) ↦
        pi tp'.1 (joinPhase (le_of_lt hl) tp'.2 rest)) tp‖ ≤ bound rest)
    (hInt_tail_x : ∀ k : Fin (N - (m + 1)), Integrable (fun rest : Phase3 (N - (m + 1)) ↦
      fderiv ℝ (fun r' ↦ pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u ξ v) (r', rest.2)))
        rest.1 (Pi.single k (rest.2 k))) volume)
    (hInt_tail_u : ∀ k : Fin (N - (m + 1)), Integrable (fun rest : Phase3 (N - (m + 1)) ↦
      fderiv ℝ (fun w ↦ pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u ξ v) (rest.1, w)))
        rest.2 (Pi.single k (pairForce K ε Φ'
          (joinPhase (le_of_lt hl) (localToEulerian ε x u ξ v) rest).1
          ⟨m + 1 + k.1, by omega⟩))) volume)
    (hInt_cross : ∀ (j : Fin (m + 1)) (α : Fin 3), Integrable (fun rest : Phase3 (N - (m + 1)) ↦
      (K / ε) * (Φ' (‖(localToEulerian ε x u ξ v).1 j - rest.1 ⟨0, by omega⟩‖ / ε) /
          ‖(localToEulerian ε x u ξ v).1 j - rest.1 ⟨0, by omega⟩‖) *
        (rest.1 ⟨0, by omega⟩ α - (localToEulerian ε x u ξ v).1 j α) *
        fderiv ℝ (fun vel ↦ pi t (joinPhase (le_of_lt hl)
          ((localToEulerian ε x u ξ v).1, vel) rest))
          (localToEulerian ε x u ξ v).2 (Pi.single j (EuclideanSpace.single α (1 : ℝ)))) volume)
    (hdiff_succ : ∀ ηw : Space3 × Space3, DifferentiableAt ℝ (piMarginal hl (pi t))
      (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v ηw.2)))
    (hInt_succ_w : ∀ α : Fin 3, Integrable (fun ηw : Space3 × Space3 ↦
      Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        phiMarginal hl mN ε (pi t) x u (Fin.snoc ξ ηw.1) (Fin.snoc v ηw.2)) volume)
    (hInt_succ_dw : ∀ α : Fin 3, Integrable (fun ηw : Space3 × Space3 ↦
      Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x u (Fin.snoc ξ ηw.1) (Fin.snoc v w'))
          ηw.2 (EuclideanSpace.single α (1 : ℝ))) volume)
    (hInt_rhs : Integrable (fun ηw : Space3 × Space3 ↦
      ∑ α : Fin 3, (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
          fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u' (Fin.snoc ξ ηw.1) (Fin.snoc v ηw.2))
            u (EuclideanSpace.single α (1 : ℝ)) +
        ∑ i : Fin m, (Φ' ‖ηw.1 - ξ i‖ * ((ηw.1 α - ξ i α) / ‖ηw.1 - ξ i‖) -
            Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
          fderiv ℝ (fun v' ↦ phiMarginal hl mN ε (pi t) x u (Fin.snoc ξ ηw.1) (Fin.snoc v' ηw.2))
            v (Pi.single i (EuclideanSpace.single α (1 : ℝ))))) volume) :
    ε * (deriv (fun τ ↦ phiMarginal (le_of_lt hl) mN ε (pi τ) x u ξ v) t +
        ∑ α : Fin 3, u α *
          fderiv ℝ (fun x' ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x' u ξ v) x
            (EuclideanSpace.single α (1 : ℝ))) +
      (∑ α : Fin 3, B_l0 K Φ' ξ α *
        fderiv ℝ (fun u' ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u' ξ v) u
          (EuclideanSpace.single α (1 : ℝ))) +
      ∑ i : Fin m, ∑ α : Fin 3,
        (v i α * fderiv ℝ (fun ξ' ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u ξ' v) ξ
            (Pi.single i (EuclideanSpace.single α (1 : ℝ))) +
          (B_li K Φ' ξ i α - B_l0 K Φ' ξ α) *
            fderiv ℝ (fun v' ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u ξ v') v
              (Pi.single i (EuclideanSpace.single α (1 : ℝ)))) =
      -(K / D) * ∫ ηw : Space3 × Space3,
        ∑ α : Fin 3, (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
            fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u' (Fin.snoc ξ ηw.1) (Fin.snoc v ηw.2))
              u (EuclideanSpace.single α (1 : ℝ)) +
          ∑ i : Fin m, (Φ' ‖ηw.1 - ξ i‖ * ((ηw.1 α - ξ i α) / ‖ηw.1 - ξ i‖) -
              Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
            fderiv ℝ (fun v' ↦ phiMarginal hl mN ε (pi t) x u (Fin.snoc ξ ηw.1) (Fin.snoc v' ηw.2))
              v (Pi.single i (EuclideanSpace.single α (1 : ℝ)))) := by
  let p := localToEulerian ε x u ξ v
  let e3 (α : Fin 3) : Space3 := EuclideanSpace.single α (1 : ℝ)
  have hp_eq := bbgky_p_hierarchy hl hmN hD hε.ne' hpi hr hI hsym p hInt_pi hMeas_d hb_int hb
    hInt_tail_x hInt_tail_u hInt_cross
  obtain ⟨hdiff_pi, _⟩ := (isLiouvilleEquationSolution_iff I K ε Φ' pi).mp hpi
  have hpi_joint := differentiableAt_piMarginal (le_of_lt hl) hdiff_pi hr hI p hInt_pi hMeas_d
    hb_int hb
  have hp_diff : DifferentiableAt ℝ (pMarginal (le_of_lt hl) mN (pi t)) p := by
    have hpi_p : DifferentiableAt ℝ (piMarginal (le_of_lt hl) (pi t)) p :=
      (hpi_joint.hasFDerivAt.comp p
        ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))).differentiableAt
    rw [funext (pMarginal_def (le_of_lt hl) mN (pi t))]; exact hpi_p.const_mul _
  have hlhs := eps_mul_liouvilleOp_localToEulerian K hε Φ' x u ξ v hp_diff
  simp only [phiMarginal_def] at hInt_succ_w hInt_succ_dw hInt_rhs ⊢
  have hlhs_tot : ε * (deriv (fun τ ↦ pMarginal (le_of_lt hl) mN (pi τ) p) t +
      liouvilleOp K ε Φ' (pMarginal (le_of_lt hl) mN (pi t)) p) =
      ε * (deriv (fun τ ↦ pMarginal (le_of_lt hl) mN (pi τ) p) t +
        ∑ α : Fin 3, u α * fderiv ℝ (fun x' ↦ pMarginal (le_of_lt hl) mN (pi t)
          (localToEulerian ε x' u ξ v)) x (e3 α)) +
      (∑ α : Fin 3, B_l0 K Φ' ξ α * fderiv ℝ (fun u' ↦ pMarginal (le_of_lt hl) mN (pi t)
        (localToEulerian ε x u' ξ v)) u (e3 α)) +
      ∑ i : Fin m, ∑ α : Fin 3,
        (v i α * fderiv ℝ (fun ξ' ↦ pMarginal (le_of_lt hl) mN (pi t)
          (localToEulerian ε x u ξ' v)) ξ (Pi.single i (e3 α)) +
          (B_li K Φ' ξ i α - B_l0 K Φ' ξ α) * fderiv ℝ (fun v' ↦ pMarginal (le_of_lt hl) mN (pi t)
            (localToEulerian ε x u ξ v')) v (Pi.single i (e3 α))) := by
    rw [mul_add, hlhs]; ring
  rw [← hlhs_tot, hp_eq, integral_space3_prod_shift_smul hε x u]
  let P_succ := pMarginal hl mN (pi t)
  have hP_succ_diff (ηw : Space3 × Space3) :
      DifferentiableAt ℝ P_succ (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v ηw.2)) := by
    dsimp only [P_succ]; rw [funext (pMarginal_def hl mN (pi t))]; exact (hdiff_succ ηw).const_mul _
  have hpoint (ηw : Space3 × Space3) :
      (∑ j : Fin (m + 1), ∑ α : Fin 3,
        Φ' (‖p.1 j - (x + ε • ηw.1)‖ / ε) * (((x + ε • ηw.1) α - p.1 j α) /
            ‖(x + ε • ηw.1) - p.1 j‖) *
          fderiv ℝ (fun vel ↦ P_succ (appendParticle (p.1, vel) (x + ε • ηw.1, u + ηw.2))) p.2
            (Pi.single j (e3 α))) =
      (∑ α : Fin 3, (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
          fderiv ℝ (fun u' ↦ P_succ (localToEulerian ε x u' (Fin.snoc ξ ηw.1) (Fin.snoc v ηw.2)))
            u (e3 α) +
        ∑ i : Fin m, (Φ' ‖ηw.1 - ξ i‖ * ((ηw.1 α - ξ i α) / ‖ηw.1 - ξ i‖) -
            Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
          fderiv ℝ (fun v' ↦ P_succ (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v' ηw.2)))
            v (Pi.single i (e3 α)))) -
      ∑ α : Fin 3, Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        fderiv ℝ (fun w' ↦ P_succ (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v w')))
          ηw.2 (e3 α) := by
    let q_s := localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v ηw.2)
    have hq_vel : DifferentiableAt ℝ (fun vel : Config3 (m + 2) ↦ P_succ (q_s.1, vel)) q_s.2 :=
      ((hP_succ_diff ηw).hasFDerivAt.comp q_s.2 (hasFDerivAt_prodMk_right q_s.1 q_s.2))
        |>.differentiableAt
    have happ : appendParticle p (x + ε • ηw.1, u + ηw.2) = q_s :=
      appendParticle_localToEulerian ε x u ξ v ηw.1 ηw.2
    let appCLM : Config3 (m + 1) →L[ℝ] Config3 (m + 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun vel j ↦ if hj : j.1 < m + 1 then vel ⟨j.1, hj⟩ else 0
          map_add' := fun _ _ ↦ funext fun j ↦ by dsimp; split_ifs <;> simp
          map_smul' := fun _ _ ↦ funext fun j ↦ by dsimp; split_ifs <;> simp }
    have happ_vel (j : Fin (m + 1)) (α : Fin 3) :
        fderiv ℝ (fun vel ↦ P_succ (appendParticle (p.1, vel) (x + ε • ηw.1, u + ηw.2))) p.2
          (Pi.single j (e3 α)) =
        fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2 (Pi.single j.castSucc (e3 α)) := by
      have heq2 : (fun vel ↦ (appendParticle (p.1, vel) (x + ε • ηw.1, u + ηw.2)).2) =
          fun vel ↦ appCLM vel + fun k ↦ if k.1 < m + 1 then 0 else u + ηw.2 := by
        ext vel k β; rw [appendParticle_def]; dsimp [appCLM]; split_ifs <;> simp
      have hin := (appCLM.hasFDerivAt (x := p.2) |>.add_const _).congr_of_eventuallyEq
        (Eventually.of_forall (congrFun heq2))
      have hq2 : (appendParticle (p.1, p.2) (x + ε • ηw.1, u + ηw.2)).2 = q_s.2 :=
        congrArg Prod.snd happ
      have hq_vel' : DifferentiableAt ℝ (fun vel ↦ P_succ (q_s.1, vel))
          (appendParticle (p.1, p.2) (x + ε • ηw.1, u + ηw.2)).2 := by rwa [hq2]
      have hf := (hq_vel'.hasFDerivAt.comp p.2 hin).congr_of_eventuallyEq
        (Eventually.of_forall fun vel ↦ by
          have h1 : (appendParticle (p.1, vel) (x + ε • ηw.1, u + ηw.2)).1 = q_s.1 := by
            ext k β; rw [← happ, appendParticle_def, appendParticle_def]
          exact congrArg P_succ (Prod.ext h1 rfl))
      have happ_s : appCLM (Pi.single j (e3 α)) = Pi.single j.castSucc (e3 α) := by
        funext k; dsimp [appCLM]; by_cases hkj : k = j.castSucc
        · subst hkj; simp [j.2]
        · split_ifs with hk
          · have hne : (⟨k.1, hk⟩ : Fin (m + 1)) ≠ j := fun h ↦ hkj (Fin.ext (by simp [← h]))
            rw [Pi.single_eq_of_ne (M := fun _ ↦ Space3) hne,
              Pi.single_eq_of_ne (M := fun _ ↦ Space3) hkj]
          · rw [Pi.single_eq_of_ne (M := fun _ ↦ Space3) hkj]
      rw [hf.fderiv, comp_apply, hq2, happ_s]
    have hdu_s (α : Fin 3) :
        fderiv ℝ (fun u' ↦ P_succ (localToEulerian ε x u' (Fin.snoc ξ ηw.1) (Fin.snoc v ηw.2)))
          u (e3 α) =
        fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2 (Pi.single 0 (e3 α)) +
          (∑ i : Fin m, fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2
            (Pi.single i.succ.castSucc (e3 α))) +
          fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2 (Pi.single (Fin.last (m + 1)) (e3 α)) := by
      have heq2 : (fun u' ↦ (localToEulerian ε x u' (Fin.snoc ξ ηw.1) (Fin.snoc v ηw.2)).2) =
          fun u' ↦ diagConfigCLM (m + 2) u' + Fin.cases 0 (Fin.snoc v ηw.2) := by
        ext u' k β; cases k using Fin.cases <;> simp [diagConfigCLM]
      have hin :=
        ((diagConfigCLM (m + 2)).hasFDerivAt (x := u) |>.add_const _).congr_of_eventuallyEq
          (Eventually.of_forall (congrFun heq2))
      have hf := (hq_vel.hasFDerivAt.comp u hin).congr_of_eventuallyEq
        (Eventually.of_forall fun u' ↦ by
          have h1 : (localToEulerian ε x u' (Fin.snoc ξ ηw.1) (Fin.snoc v ηw.2)).1 = q_s.1 := by
            ext k β; cases k using Fin.cases <;> simp [q_s]
          exact congrArg P_succ (Prod.ext h1 rfl))
      rw [hf.fderiv, comp_apply, diagConfigCLM_eq_sum_single, map_sum, Fin.sum_univ_castSucc,
        Fin.sum_univ_succ, Fin.castSucc_zero]
    let snocVCLM : (Fin m → Space3) →L[ℝ] Config3 (m + 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v' ↦ Fin.cases 0 (Fin.snoc v' 0)
          map_add' := fun a b ↦ funext fun k ↦ by
            cases k using Fin.cases with
            | zero => simp
            | succ r =>
              simp only [Pi.add_apply, Fin.cases_succ]; cases r using Fin.lastCases <;> simp
          map_smul' := fun c a ↦ funext fun k ↦ by
            cases k using Fin.cases with
            | zero => simp
            | succ r =>
              simp only [Pi.smul_apply, Fin.cases_succ, RingHom.id_apply]
              cases r using Fin.lastCases <;> simp }
    have hdv_s (i : Fin m) (α : Fin 3) :
        fderiv ℝ (fun v' ↦ P_succ (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v' ηw.2)))
          v (Pi.single i (e3 α)) =
        fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2 (Pi.single i.succ.castSucc (e3 α)) := by
      have heq2 : (fun v' ↦ (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v' ηw.2)).2) =
          fun v' ↦ snocVCLM v' + Fin.cases u (Fin.snoc (fun _ ↦ u) (u + ηw.2)) := by
        funext v' k
        change (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v' ηw.2)).2 k =
          Fin.cases 0 (Fin.snoc v' 0) k + Fin.cases u (Fin.snoc (fun _ ↦ u) (u + ηw.2)) k
        cases k using Fin.cases with
        | zero => simp
        | succ r =>
          simp only [localToEulerian_snd_succ, Fin.cases_succ]
          cases r using Fin.lastCases with
          | last => simp
          | cast _ => simp [add_comm]
      have hin := (snocVCLM.hasFDerivAt (x := v) |>.add_const _).congr_of_eventuallyEq
        (Eventually.of_forall (congrFun heq2))
      have hf := (hq_vel.hasFDerivAt.comp v hin).congr_of_eventuallyEq
        (Eventually.of_forall fun v' ↦ by
          have h1 : (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v' ηw.2)).1 = q_s.1 := by
            ext k β; cases k using Fin.cases <;> simp [q_s]
          exact congrArg P_succ (Prod.ext h1 rfl))
      have hs : snocVCLM (Pi.single i (e3 α)) = Pi.single i.succ.castSucc (e3 α) := by
        funext k
        change @Fin.cases (m + 1) (fun _ ↦ Space3) 0 (Fin.snoc (Pi.single i (e3 α)) 0) k =
          (Pi.single i.succ.castSucc (e3 α) : Config3 (m + 2)) k
        cases k using Fin.cases with
        | zero =>
          rw [Fin.cases_zero, Pi.single_eq_of_ne (M := fun _ ↦ Space3)
            (Fin.ext_iff.not.mpr (by simp))]
        | succ r =>
          rw [Fin.cases_succ]
          cases r using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last, Pi.single_eq_of_ne (M := fun _ ↦ Space3)
              (Fin.ext_iff.not.mpr (by simp [Fin.last]; omega))]
          | cast a =>
            rw [Fin.snoc_castSucc]
            by_cases ha : a = i
            · subst ha; rw [Pi.single_eq_same]
              have hidx : a.castSucc.succ = a.succ.castSucc := Fin.ext (by simp)
              rw [hidx, Pi.single_eq_same]
            · have hne : a.castSucc.succ ≠ i.succ.castSucc :=
                Fin.ext_iff.not.mpr (by simp [Fin.ext_iff.not.mp ha])
              rw [Pi.single_eq_of_ne (M := fun _ ↦ Space3) ha,
                Pi.single_eq_of_ne (M := fun _ ↦ Space3) hne]
      rw [hf.fderiv, comp_apply, hs]
    have hdw_s (α : Fin 3) :
        fderiv ℝ (fun w' ↦ P_succ (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v w')))
          ηw.2 (e3 α) =
        fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2 (Pi.single (Fin.last (m + 1)) (e3 α)) := by
      have heq2 : (fun w' ↦ (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v w')).2) =
          fun w' ↦ lastVelCLM m w' + Fin.cases u (Fin.snoc (fun i ↦ u + v i) u) :=
        funext fun w' ↦ congrArg Prod.snd (localToEulerian_snoc_vel_eq ε x u ξ v ηw.1 w')
      have hin := ((lastVelCLM m).hasFDerivAt (x := ηw.2) |>.add_const _).congr_of_eventuallyEq
        (Eventually.of_forall (congrFun heq2))
      have hf := (hq_vel.hasFDerivAt.comp ηw.2 hin).congr_of_eventuallyEq
        (Eventually.of_forall fun w' ↦ by
          have h1 : (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v w')).1 = q_s.1 := by
            ext k β; cases k using Fin.cases <;> simp [q_s]
          exact congrArg P_succ (Prod.ext h1 rfl))
      rw [hf.fderiv, comp_apply]; rfl
    have hf0 (α : Fin 3) :
        Φ' (‖p.1 0 - (x + ε • ηw.1)‖ / ε) * (((x + ε • ηw.1) α - p.1 0 α) /
          ‖(x + ε • ηw.1) - p.1 0‖) = Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) := by
      simp only [p, localToEulerian_fst_zero, show x - (x + ε • ηw.1) = -(ε • ηw.1) by abel,
        add_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε.le,
        mul_div_cancel_left₀ _ hε.ne', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mul_div_mul_left _ _ hε.ne']
    have hfi (i : Fin m) (α : Fin 3) :
        Φ' (‖p.1 i.succ - (x + ε • ηw.1)‖ / ε) * (((x + ε • ηw.1) α - p.1 i.succ α) /
          ‖(x + ε • ηw.1) - p.1 i.succ‖) =
        Φ' ‖ηw.1 - ξ i‖ * ((ηw.1 α - ξ i α) / ‖ηw.1 - ξ i‖) := by
      simp only [p, localToEulerian_fst_succ]
      have hs1 : (x + ε • ξ i) - (x + ε • ηw.1) = -(ε • (ηw.1 - ξ i)) := by ext β; simp; ring
      have hs2 : (x + ε • ηw.1) - (x + ε • ξ i) = ε • (ηw.1 - ξ i) := by ext β; simp; ring
      have hs3 : (x + ε • ηw.1) α - (x + ε • ξ i) α = ε * (ηw.1 α - ξ i α) := by simp; ring
      rw [hs1, hs2, hs3, norm_neg, norm_smul, Real.norm_of_nonneg hε.le,
        mul_div_cancel_left₀ _ hε.ne', mul_div_mul_left _ _ hε.ne']
    rw [Fin.sum_univ_succ, Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
    simp_rw [happ_vel, hf0, hfi, hdu_s, hdv_s, hdw_s, Fin.castSucc_zero]
    have hα_eq (α : Fin 3) :
        Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
            (fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2 (Pi.single 0 (e3 α)) +
              (∑ i : Fin m, fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2
                (Pi.single i.succ.castSucc (e3 α))) +
              fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2
                (Pi.single (Fin.last (m + 1)) (e3 α))) +
          ∑ i : Fin m, (Φ' ‖ηw.1 - ξ i‖ * ((ηw.1 α - ξ i α) / ‖ηw.1 - ξ i‖) -
              Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
            fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2 (Pi.single i.succ.castSucc (e3 α)) =
        (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
            fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2 (Pi.single 0 (e3 α)) +
          ∑ i : Fin m, Φ' ‖ηw.1 - ξ i‖ * ((ηw.1 α - ξ i α) / ‖ηw.1 - ξ i‖) *
            fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2 (Pi.single i.succ.castSucc (e3 α))) +
          Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
            fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2
              (Pi.single (Fin.last (m + 1)) (e3 α)) := by
      rw [mul_add, mul_add, Finset.mul_sum]
      have hsc : (∑ i : Fin m, Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
            fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2 (Pi.single i.succ.castSucc (e3 α))) +
          ∑ i : Fin m, (Φ' ‖ηw.1 - ξ i‖ * ((ηw.1 α - ξ i α) / ‖ηw.1 - ξ i‖) -
              Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
            fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2 (Pi.single i.succ.castSucc (e3 α)) =
          ∑ i : Fin m, Φ' ‖ηw.1 - ξ i‖ * ((ηw.1 α - ξ i α) / ‖ηw.1 - ξ i‖) *
            fderiv ℝ (fun vel ↦ P_succ (q_s.1, vel)) q_s.2 (Pi.single i.succ.castSucc (e3 α)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith [hsc]
    simp_rw [hα_eq, Finset.sum_add_distrib]; ring
  dsimp only [e3] at hpoint
  rw [integral_congr_ae (Eventually.of_forall hpoint)]
  have hInt_dw_sum : Integrable (fun ηw : Space3 × Space3 ↦
      ∑ α : Fin 3, Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        fderiv ℝ (fun w' ↦ P_succ (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v w')))
          ηw.2 (EuclideanSpace.single α (1 : ℝ))) volume :=
    integrable_finsetSum _ fun α _ ↦ hInt_succ_dw α
  have hdw_zero (α : Fin 3) : (∫ ηw : Space3 × Space3, Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
      fderiv ℝ (fun w' ↦ P_succ (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v w')))
        ηw.2 (EuclideanSpace.single α (1 : ℝ))) = 0 := by
    have h1 : Integrable (fun ηw : Space3 × Space3 ↦ Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        P_succ (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v ηw.2)))
        (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using hInt_succ_w α
    have h2 : Integrable (fun ηw : Space3 × Space3 ↦ Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        fderiv ℝ (fun w' ↦ P_succ (localToEulerian ε x u (Fin.snoc ξ ηw.1) (Fin.snoc v w')))
          ηw.2 (EuclideanSpace.single α (1 : ℝ))) (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using hInt_succ_dw α
    rw [Measure.volume_eq_prod, integral_prod _ h2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with η hη1 hη2
    dsimp only [Pi.zero_apply]
    let c : ℝ := Φ' ‖η‖ * (η α / ‖η‖)
    change ∫ w : Space3, c * fderiv ℝ _ w (EuclideanSpace.single α (1 : ℝ)) = 0
    by_cases hc : c = 0
    · simp [hc]
    · have hg_int : Integrable
          (fun w ↦ P_succ (localToEulerian ε x u (Fin.snoc ξ η) (Fin.snoc v w))) volume :=
        (hη1.const_mul c⁻¹).congr (Eventually.of_forall fun w ↦ by
          dsimp [c]; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])
      have hgd_int : Integrable (fun w ↦ fderiv ℝ
          (fun w' ↦ P_succ (localToEulerian ε x u (Fin.snoc ξ η) (Fin.snoc v w'))) w
          (EuclideanSpace.single α (1 : ℝ))) volume :=
        (hη2.const_mul c⁻¹).congr (Eventually.of_forall fun w ↦ by
          dsimp [c]; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])
      have hg_diff (w : Space3) : DifferentiableAt ℝ
          (fun w' ↦ P_succ (localToEulerian ε x u (Fin.snoc ξ η) (Fin.snoc v w'))) w := by
        have hin : DifferentiableAt ℝ
            (fun w' ↦ localToEulerian ε x u (Fin.snoc ξ η) (Fin.snoc v w')) w :=
          ((differentiableAt_const _).prodMk
            ((lastVelCLM m).differentiableAt.add (differentiableAt_const _))).congr_of_eventuallyEq
            (Eventually.of_forall (localToEulerian_snoc_vel_eq ε x u ξ v η))
        exact DifferentiableAt.comp
          (f := fun w' ↦ localToEulerian ε x u (Fin.snoc ξ η) (Fin.snoc v w'))
          w (hP_succ_diff (η, w)) hin
      rw [integral_const_mul, integral_fderiv_eq_zero hg_int hgd_int hg_diff, mul_zero]
  rw [integral_sub hInt_rhs hInt_dw_sum, integral_finsetSum _ (fun α _ ↦ hInt_succ_dw α),
    Finset.sum_eq_zero fun α _ ↦ hdw_zero α, sub_zero]
  have hDε4 : D * ε ^ 4 ≠ 0 := mul_ne_zero hD (pow_ne_zero 4 hε.ne')
  field_simp [hD, hε.ne', hDε4]

end

end Papers.arxiv_2608_10612
