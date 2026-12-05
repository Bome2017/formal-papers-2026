module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashkoor Ali, "Gelation and Positivity of
   Solutions to the Discrete Oort--Hulst--Safronov Coagulation Equation", arXiv:2607.26167,
   https://arxiv.org/abs/2607.26167. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26167.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Mass Bounds and Finite-Time Gelation for the Discrete OHS Equation

This module formalizes Section 3 of Mashkoor Ali's paper on the discrete Oort--Hulst--Safronov
(OHS) coagulation equation:

* `Papers.arxiv_2607_26167.totalMass_le_initial` (Proposition 3.1): regardless of the
  symmetric nonnegative kernel $\Lambda$, total mass cannot increase ($M_1(t) \le M_1^{\mathrm{in}}$
  for all $t \ge 0$).
* `Papers.arxiv_2607_26167.blockIntensity`, `Papers.arxiv_2607_26167.blockOccupation`:
  the scale-by-scale block intensity $\Delta(a) = a \inf\{\Lambda_{i,j} : a \le i,j \le \lfloor ra
  \rfloor\}$ and block occupation measure $\Pi_t(a) = \sum_{i=a}^{\lfloor ra \rfloor} \omega_i(t)$.
* `Papers.arxiv_2607_26167.gelationSet`, `Papers.arxiv_2607_26167.GelationOccurs`,
  `Papers.arxiv_2607_26167.gelationTime`: the gelation time
  $T_{\mathrm{gel}} = \inf\{t \ge 0 : M_1(t) < M_1^{\mathrm{in}}\}$.
* `Papers.arxiv_2607_26167.key_energy_estimate`,
  `Papers.arxiv_2607_26167.integrated_tail_mass_sq_bound`,
  `Papers.arxiv_2607_26167.finite_time_gelation_and_bound` (Theorem 3.2): Fournier's
  deterministic scale-by-scale energy estimate and explicit upper bound on $T_{\mathrm{gel}}$.

## Source correspondence

* `MA-DOHS-25JUL26.tex` (`arXiv:2607.26167`):
  * Proposition 3.1: `totalMass_le_initial`.
  * Equation `\label{eq:Ha}` and block occupation: `blockIntensity`, `blockOccupation`.
  * Section 1 & Theorem 3.2: `gelationSet`, `GelationOccurs`,
    `gelationTime`, `sym_triangular_sum_bound`, `key_energy_estimate`,
    `block_counting_lower_bound`, `integrated_tail_mass_sq_bound`,
    `finite_time_gelation_and_bound`.

## Formalization Notes

Proposition 3.1 and Theorem 3.2 in Section 3 compile without errata; the Section 3 integral
comparisons for Example 3.3 and Propositions 3.4–3.5 omit an $a = a_0$ boundary term and are
documented with counterexamples and repairs in `Papers/arxiv_2607_26167/Kernels.lean` and
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2607_26167

/-! ### Proposition 3.1: Non-Increase of Total Mass -/

private lemma fluxCoeff_min_eq_zero_of_lt {a i j : ℕ+} (hji : j ≤ i) (hia : i < a) :
    fluxCoeff (fun k : ℕ+ ↦ min ((k : ℕ) : ℝ) ((a : ℕ) : ℝ)) i j = 0 := by
  have hi_le : ((i : ℕ) : ℝ) ≤ ((a : ℕ) : ℝ) := by exact_mod_cast le_of_lt hia
  have hi1_le : (((i + 1 : ℕ+) : ℕ) : ℝ) ≤ ((a : ℕ) : ℝ) := by
    have : (i : ℕ) + 1 ≤ (a : ℕ) := hia
    exact_mod_cast this
  have hj_le : ((j : ℕ) : ℝ) ≤ ((a : ℕ) : ℝ) := by
    exact_mod_cast le_trans hji (le_of_lt hia)
  simp only [fluxCoeff_apply, min_eq_left hi_le, min_eq_left hi1_le, min_eq_left hj_le]
  have hi1 : (((i + 1 : ℕ+) : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 := by
    change (((i : ℕ) + 1 : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1
    push_cast
    ring
  rw [hi1]
  ring

private lemma fluxCoeff_min_eq_neg_of_ge {a i j : ℕ+} (hai : a ≤ i) :
    fluxCoeff (fun k : ℕ+ ↦ min ((k : ℕ) : ℝ) ((a : ℕ) : ℝ)) i j =
      -min ((j : ℕ) : ℝ) ((a : ℕ) : ℝ) := by
  have ha_le_i : ((a : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hai
  have ha_le_i1 : ((a : ℕ) : ℝ) ≤ (((i + 1 : ℕ+) : ℕ) : ℝ) := by
    have : (a : ℕ) ≤ (i : ℕ) + 1 := le_trans hai (Nat.le_succ _)
    exact_mod_cast this
  simp only [fluxCoeff_apply, min_eq_right ha_le_i, min_eq_right ha_le_i1]
  ring

private lemma fluxCoeff_min_term_nonpos {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (a i j : ℕ+)
    (hji : j ≤ i) {s : ℝ} (hs : 0 ≤ s) :
    let ψ : ℕ+ → ℝ := fun k ↦ min ((k : ℕ) : ℝ) ((a : ℕ) : ℝ)
    fluxCoeff ψ i j * Λ i j * ω i s * ω j s ≤ 0 := by
  intro ψ
  have hflux : fluxCoeff ψ i j ≤ 0 := by
    rcases lt_or_ge i a with hia | hai
    · rw [fluxCoeff_min_eq_zero_of_lt hji hia]
    · rw [fluxCoeff_min_eq_neg_of_ge hai]
      have hj_nn : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
      have ha_nn : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [le_min hj_nn ha_nn]
  have hprod : 0 ≤ Λ i j * ω i s * ω j s :=
    mul_nonneg (mul_nonneg (hΛ.nonneg i j) (hω.nonneg i s hs)) (hω.nonneg j s hs)
  have hstep : fluxCoeff ψ i j * (Λ i j * ω i s * ω j s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hflux hprod
  linarith [show fluxCoeff ψ i j * Λ i j * ω i s * ω j s =
    fluxCoeff ψ i j * (Λ i j * ω i s * ω j s) by ring]

private lemma partial_sum_rhs_nonpos_of_min {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (a N : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    let ψ : ℕ+ → ℝ := fun k ↦ min ((k : ℕ) : ℝ) ((a : ℕ) : ℝ)
    (∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
        fluxCoeff ψ i j * Λ i j * ω i s * ω j s) -
      ψ N * mergeLossSum Λ (fun k ↦ ω k s) N -
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
        (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0) ≤ 0 := by
  intro ψ
  have hψ_nn : ∀ k : ℕ+, 0 ≤ ψ k := fun k ↦ le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 :
      ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
        fluxCoeff ψ i j * Λ i j * ω i s * ω j s ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j hj ↦
      fluxCoeff_min_term_nonpos hΛ hω a i j (Finset.mem_Icc.mp hj).2 hs
  have h2 : 0 ≤ ψ N * mergeLossSum Λ (fun k ↦ ω k s) N := by
    refine mul_nonneg (hψ_nn N) (mul_nonneg (hω.nonneg N s hs) (Finset.sum_nonneg fun j _ ↦ ?_))
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΛ.nonneg N j)) (hω.nonneg j s hs)
  have h3 :
      0 ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
        (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hψ_nn i) (tsum_nonneg fun j ↦ ?_)
    split_ifs
    · exact mul_nonneg (mul_nonneg (hΛ.nonneg i j) (hω.nonneg i s hs)) (hω.nonneg j s hs)
    · exact le_rfl
  linarith

/-- **Proposition 3.1**: For any symmetric nonnegative kernel $\Lambda$ and any solution $\omega$
with finite initial mass $M_1^{\mathrm{in}} < \infty$, the total mass $M_1(t)$ is finite and
satisfies $M_1(t) \le M_1^{\mathrm{in}}$ for all $t \ge 0$. -/
theorem totalMass_le_initial {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω)
    (hMass : FiniteMass ωIn) {t : ℝ} (ht : 0 ≤ t) :
    FiniteMass (fun i ↦ ω i t) ∧ totalMass (fun i ↦ ω i t) ≤ totalMass ωIn := by
  refine summable_and_tsum_le_of_sum_Icc_le
    (fun j ↦ mul_nonneg (Nat.cast_nonneg _) (hω.nonneg j t ht)) fun N ↦ ?_
  let ψ : ℕ+ → ℝ := fun k ↦ min ((k : ℕ) : ℝ) ((N : ℕ) : ℝ)
  have hweak := hω.partial_sum_eq hΛ ψ N ht
  have hint :
      ∫ s in (0 : ℝ)..t,
        ((∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
            fluxCoeff ψ i j * Λ i j * ω i s * ω j s) -
          ψ N * mergeLossSum Λ (fun k ↦ ω k s) N -
          ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
            (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_nonpos measurableSet_Ioc fun s hs ↦
      partial_sum_rhs_nonpos_of_min hΛ hω N N (le_of_lt hs.1)
  have htrunc :
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ω i t ≤
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ωIn i := by
    have hdiff :
        (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ω i t) -
          (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ωIn i) ≤ 0 := by
      rw [hweak]
      exact hint
    linarith
  have hEq : ∀ u : ℕ+ → ℝ,
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * u i =
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * u i := by
    intro u
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : ((i : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
    simp only [ψ, min_eq_left hiN]
  rw [hEq (fun i ↦ ω i t), hEq ωIn] at htrunc
  exact le_trans htrunc (hMass.sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hω.initial_nonneg i))

/-! ### Block Intensity, Block Occupation Measure, and Gelation Time -/

/-- The scale-by-scale block intensity
$\Delta(a) = a \inf\{\Lambda_{i,j} : a \le i, j \le \lfloor r a \rfloor\}$. -/
@[expose] noncomputable def blockIntensity (Λ : ℕ+ → ℕ+ → ℝ) (r : ℝ) (a : ℕ+) : ℝ :=
  ((a : ℕ) : ℝ) * sInf { x : ℝ | ∃ i j : ℕ+,
    a ≤ i ∧ (i : ℕ) ≤ Nat.floor (r * (a : ℕ)) ∧
    a ≤ j ∧ (j : ℕ) ≤ Nat.floor (r * (a : ℕ)) ∧ x = Λ i j }

/-- Definitional unfolding of `blockIntensity`. -/
lemma blockIntensity_def (Λ : ℕ+ → ℕ+ → ℝ) (r : ℝ) (a : ℕ+) :
    blockIntensity Λ r a =
      ((a : ℕ) : ℝ) * sInf { x : ℝ | ∃ i j : ℕ+,
        a ≤ i ∧ (i : ℕ) ≤ Nat.floor (r * (a : ℕ)) ∧
        a ≤ j ∧ (j : ℕ) ≤ Nat.floor (r * (a : ℕ)) ∧ x = Λ i j } := rfl

@[simp]
lemma blockIntensity_apply (Λ : ℕ+ → ℕ+ → ℝ) (r : ℝ) (a : ℕ+) :
    blockIntensity Λ r a =
      ((a : ℕ) : ℝ) * sInf { x : ℝ | ∃ i j : ℕ+,
        a ≤ i ∧ (i : ℕ) ≤ Nat.floor (r * (a : ℕ)) ∧
        a ≤ j ∧ (j : ℕ) ≤ Nat.floor (r * (a : ℕ)) ∧ x = Λ i j } := rfl

/-- Nonnegativity of `blockIntensity` for a symmetric nonnegative kernel. -/
theorem blockIntensity_nonneg {Λ : ℕ+ → ℕ+ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ)
    (r : ℝ) (a : ℕ+) : 0 ≤ blockIntensity Λ r a := by
  refine mul_nonneg (Nat.cast_nonneg _) (Real.sInf_nonneg ?_)
  rintro x ⟨i, j, -, -, -, -, rfl⟩
  exact hΛ.nonneg i j

/-- Upper bound $\Delta(a) \le a\,\Lambda_{i,j}$ for any $(i,j)$ in the block
$[a, \lfloor r a \rfloor]^2$. -/
theorem blockIntensity_mul_le {Λ : ℕ+ → ℕ+ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ)
    {r : ℝ} {a i j : ℕ+} (hai : a ≤ i) (hi : (i : ℕ) ≤ Nat.floor (r * (a : ℕ)))
    (haj : a ≤ j) (hj : (j : ℕ) ≤ Nat.floor (r * (a : ℕ))) :
    blockIntensity Λ r a ≤ ((a : ℕ) : ℝ) * Λ i j := by
  rw [blockIntensity_apply]
  refine mul_le_mul_of_nonneg_left (csInf_le ?_ ⟨i, j, hai, hi, haj, hj, rfl⟩) (Nat.cast_nonneg _)
  refine ⟨0, ?_⟩
  rintro x ⟨i', j', -, -, -, -, rfl⟩
  exact hΛ.nonneg i' j'

/-- Lower bound $a\,c \le \Delta(a)$ when $c \le \Lambda_{i,j}$ on the block
$[a, \lfloor r a \rfloor]^2$ and $r > 1$. -/
theorem le_blockIntensity_of_forall {Λ : ℕ+ → ℕ+ → ℝ} {r c : ℝ} {a : ℕ+} (hr : 1 < r)
    (hc : ∀ i j : ℕ+, a ≤ i → (i : ℕ) ≤ Nat.floor (r * (a : ℕ)) →
      a ≤ j → (j : ℕ) ≤ Nat.floor (r * (a : ℕ)) → c ≤ Λ i j) :
    ((a : ℕ) : ℝ) * c ≤ blockIntensity Λ r a := by
  rw [blockIntensity_apply]
  have ha_le : (a : ℕ) ≤ Nat.floor (r * (a : ℕ)) := by
    refine Nat.le_floor ?_
    have ha_pos : (0 : ℝ) < ((a : ℕ) : ℝ) := Nat.cast_pos.mpr a.pos
    nlinarith
  refine mul_le_mul_of_nonneg_left
    (le_csInf ⟨Λ a a, ⟨a, a, le_rfl, ha_le, le_rfl, ha_le, rfl⟩⟩ ?_) (Nat.cast_nonneg _)
  rintro x ⟨i, j, hai, hi, haj, hj, rfl⟩
  exact hc i j hai hi haj hj

private noncomputable def blockFinset (r : ℝ) (a : ℕ+) : Finset ℕ+ :=
  Finset.Icc a ⟨max (a : ℕ) (Nat.floor (r * (a : ℕ))),
    Nat.lt_of_lt_of_le a.pos (le_max_left _ _)⟩

private lemma mem_blockFinset_iff {r : ℝ} (hr : 1 < r) {a i : ℕ+} :
    i ∈ blockFinset r a ↔ a ≤ i ∧ (i : ℕ) ≤ Nat.floor (r * (a : ℕ)) := by
  have ha_le : (a : ℕ) ≤ Nat.floor (r * (a : ℕ)) := by
    refine Nat.le_floor ?_
    have ha_pos : (0 : ℝ) < ((a : ℕ) : ℝ) := Nat.cast_pos.mpr a.pos
    nlinarith
  let hi_pnat : ℕ+ := ⟨max (a : ℕ) (Nat.floor (r * (a : ℕ))),
    Nat.lt_of_lt_of_le a.pos (le_max_left _ _)⟩
  change i ∈ Finset.Icc a hi_pnat ↔ a ≤ i ∧ (i : ℕ) ≤ Nat.floor (r * (a : ℕ))
  rw [Finset.mem_Icc]
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  · have hi' : (i : ℕ) ≤ max (a : ℕ) (Nat.floor (r * (a : ℕ))) := h.2
    rwa [max_eq_right ha_le] at hi'
  · change (i : ℕ) ≤ max (a : ℕ) (Nat.floor (r * (a : ℕ)))
    rw [max_eq_right ha_le]
    exact h.2

/-- The block occupation measure $\Pi_t(a) = \sum_{i=a}^{\lfloor r a \rfloor} \omega_i(t)$. -/
@[expose] noncomputable def blockOccupation (ω : ℕ+ → ℝ → ℝ) (r : ℝ) (a : ℕ+) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc a ⟨max (a : ℕ) (Nat.floor (r * (a : ℕ))),
    Nat.lt_of_lt_of_le a.pos (le_max_left _ _)⟩, ω i t

/-- Definitional unfolding of `blockOccupation`. -/
lemma blockOccupation_def (ω : ℕ+ → ℝ → ℝ) (r : ℝ) (a : ℕ+) (t : ℝ) :
    blockOccupation ω r a t =
      ∑ i ∈ Finset.Icc a ⟨max (a : ℕ) (Nat.floor (r * (a : ℕ))),
        Nat.lt_of_lt_of_le a.pos (le_max_left _ _)⟩, ω i t := rfl

@[simp]
lemma blockOccupation_apply (ω : ℕ+ → ℝ → ℝ) (r : ℝ) (a : ℕ+) (t : ℝ) :
    blockOccupation ω r a t =
      ∑ i ∈ Finset.Icc a ⟨max (a : ℕ) (Nat.floor (r * (a : ℕ))),
        Nat.lt_of_lt_of_le a.pos (le_max_left _ _)⟩, ω i t := rfl

private lemma blockOccupation_eq_sum_blockFinset (ω : ℕ+ → ℝ → ℝ) (r : ℝ) (a : ℕ+) (t : ℝ) :
    blockOccupation ω r a t = ∑ i ∈ blockFinset r a, ω i t := rfl

/-- Nonnegativity of `blockOccupation` for any solution at $t \ge 0$. -/
theorem blockOccupation_nonneg {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hω : IsSolution Λ ωIn ω) (r : ℝ) (a : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ blockOccupation ω r a t :=
  Finset.sum_nonneg fun i _ ↦ hω.nonneg i t ht

/-- The set of times $\{t \ge 0 : M_1(t) < M_1^{\mathrm{in}}\}$ at which mass deficit has
occurred. -/
@[expose] def gelationSet (ωIn : ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) : Set ℝ :=
  { t : ℝ | 0 ≤ t ∧ totalMass (fun i ↦ ω i t) < totalMass ωIn }

/-- Definitional unfolding of `gelationSet`. -/
lemma gelationSet_def (ωIn : ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) :
    gelationSet ωIn ω = { t : ℝ | 0 ≤ t ∧ totalMass (fun i ↦ ω i t) < totalMass ωIn } := rfl

@[simp]
lemma mem_gelationSet_iff (ωIn : ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) (t : ℝ) :
    t ∈ gelationSet ωIn ω ↔ 0 ≤ t ∧ totalMass (fun i ↦ ω i t) < totalMass ωIn := Iff.rfl

/-- Predicate asserting that gelation occurs in finite time. -/
@[expose] def GelationOccurs (ωIn : ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) : Prop :=
  (gelationSet ωIn ω).Nonempty

/-- Definitional unfolding of `GelationOccurs`. -/
lemma gelationOccurs_def (ωIn : ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) :
    GelationOccurs ωIn ω ↔ (gelationSet ωIn ω).Nonempty := Iff.rfl

@[simp]
lemma gelationOccurs_iff (ωIn : ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) :
    GelationOccurs ωIn ω ↔ (gelationSet ωIn ω).Nonempty := Iff.rfl

/-- The gelation time $T_{\mathrm{gel}} = \inf\{t \ge 0 : M_1(t) < M_1^{\mathrm{in}}\}$. -/
@[expose] noncomputable def gelationTime (ωIn : ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) : ℝ :=
  sInf (gelationSet ωIn ω)

/-- Definitional unfolding of `gelationTime`. -/
lemma gelationTime_def (ωIn : ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) :
    gelationTime ωIn ω = sInf (gelationSet ωIn ω) := rfl

@[simp]
lemma gelationTime_apply (ωIn : ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) :
    gelationTime ωIn ω = sInf (gelationSet ωIn ω) := rfl

/-- Nonnegativity of the gelation time $T_{\mathrm{gel}} \ge 0$. -/
theorem gelationTime_nonneg (ωIn : ℕ+ → ℝ) (ω : ℕ+ → ℝ → ℝ) :
    0 ≤ gelationTime ωIn ω :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

/-- Any time $t \in \mathrm{gelationSet}(\omega^{\mathrm{in}}, \omega)$ bounds
$T_{\mathrm{gel}}$ from above. -/
theorem gelationTime_le_of_mem {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ} {t : ℝ}
    (ht : t ∈ gelationSet ωIn ω) :
    gelationTime ωIn ω ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ht

/-! ### Triangular Sum Bound and Scale-by-Scale Energy Estimate -/

/-- Elementary triangular quadratic inequality:
$\frac{1}{2}\left(\sum_{i \in S} x_i\right)^2 \le \sum_{i,j \in S,\, j \le i} x_i x_j$
for any finite family of nonnegative reals. -/
theorem sym_triangular_sum_bound {ι : Type*} [LinearOrder ι] (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i) ^ 2 / 2 ≤ ∑ i ∈ s, ∑ j ∈ s, if j ≤ i then x i * x j else 0 := by
  have hsq :
      (∑ i ∈ s, x i) ^ 2 ≤
        (∑ i ∈ s, ∑ j ∈ s, if j ≤ i then x i * x j else 0) +
        (∑ i ∈ s, ∑ j ∈ s, if i ≤ j then x i * x j else 0) := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hprod : 0 ≤ x i * x j := mul_nonneg (hx i hi) (hx j hj)
    rcases le_total j i with hji | hij
    · by_cases hij' : i ≤ j <;> simp [hji, hij', hprod]
    · by_cases hji' : j ≤ i <;> simp [hji', hij, hprod]
  have hcomm :
      (∑ i ∈ s, ∑ j ∈ s, if i ≤ j then x i * x j else 0) =
        ∑ i ∈ s, ∑ j ∈ s, if j ≤ i then x i * x j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  linarith

private lemma integrableOn_finset_sum_pnat {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {E : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) E) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_partial_sum_rhs {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ}
    {ω : ℕ+ → ℝ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω)
    (ψ : ℕ+ → ℝ) (N : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦
      (∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
          fluxCoeff ψ i j * Λ i j * ω i s * ω j s) -
        ψ N * mergeLossSum Λ (fun k ↦ ω k s) N -
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
          (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  have h1 :
      IntegrableOn (fun s ↦
        (∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
            fluxCoeff ψ i j * Λ i j * ω i s * ω j s) -
          ψ N * mergeLossSum Λ (fun k ↦ ω k s) N) (Set.Icc 0 t) := by
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.sub ?_ ?_)
    · refine continuousOn_finset_sum_pnat _ _ fun i _ ↦
        continuousOn_finset_sum_pnat _ _ fun j _ ↦ ?_
      exact (continuousOn_const.mul (hω.continuousOn i ht)).mul (hω.continuousOn j ht)
    · refine continuousOn_const.mul ((hω.continuousOn N ht).mul ?_)
      exact continuousOn_finset_sum_pnat _ _ fun j _ ↦
        continuousOn_const.mul (hω.continuousOn j ht)
  have h2 :
      IntegrableOn (fun s ↦
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
          (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)) (Set.Icc 0 t) := by
    refine integrableOn_finset_sum_pnat _ _ fun i hi ↦ ?_
    have hiN : i ≤ N := (Finset.mem_Icc.mp hi).2
    have hzero : ∀ s ∈ Set.Icc 0 t,
        ψ i * (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0) =
          ψ i * (fragLossSum Λ (fun k ↦ ω k s) i -
            ∑ j ∈ Finset.Ico i N, Λ i j * ω i s * ω j s) := by
      intro s hs
      congr 1
      have hsum := ((hω.summable_fragLoss i hs.1).sum_add_tsum_compl (s := Finset.Ico i N))
      rw [fragLossSum_apply, ← hsum]
      have hfin :
          ∑ j ∈ Finset.Ico i N, (if i ≤ j then Λ i j * ω i s * ω j s else 0) =
            ∑ j ∈ Finset.Ico i N, Λ i j * ω i s * ω j s :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun hnot ↦
          absurd (Finset.mem_Ico.mp hj).1 hnot
      have htail :
          (∑' j : ↥(Finset.Ico i N : Set ℕ+)ᶜ,
            if i ≤ (j : ℕ+) then Λ i (j : ℕ+) * ω i s * ω (j : ℕ+) s else 0) =
            ∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0 := by
        rw [tsum_subtype (Finset.Ico i N : Set ℕ+)ᶜ
          (fun j ↦ if i ≤ j then Λ i j * ω i s * ω j s else 0)]
        refine tsum_congr fun j ↦ ?_
        by_cases hj : j ∈ Finset.Ico i N
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hj),
            ite_eq_right_iff.mpr fun hNj ↦ absurd hNj (not_le.mpr (Finset.mem_Ico.mp hj).2)]
        · rw [Set.indicator_of_mem hj]
          rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
          rcases hj with hij | hNj
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hij),
              ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (lt_of_lt_of_le hij hiN))]
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_trans hiN hNj) h,
              ite_eq_left_iff.mpr fun h ↦ absurd hNj h]
      rw [hfin, htail]
      ring
    refine IntegrableOn.congr_fun ?_ (fun s hs ↦ (hzero s hs).symm) measurableSet_Icc
    refine ((hω.integrableOn_fragLoss hΛ i ht).sub ?_).const_mul (ψ i)
    refine ContinuousOn.integrableOn_Icc (continuousOn_finset_sum_pnat _ _ fun j _ ↦ ?_)
    exact (continuousOn_const.mul (hω.continuousOn i ht)).mul (hω.continuousOn j ht)
  exact h1.sub h2

private lemma scale_truncation_upper_bound {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hMass : FiniteMass ωIn)
    (a N : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    let ψ : ℕ+ → ℝ := fun k ↦ min ((k : ℕ) : ℝ) ((a : ℕ) : ℝ)
    ∫ s in (0 : ℝ)..t,
      (-(∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
          fluxCoeff ψ i j * Λ i j * ω i s * ω j s) +
        ψ N * mergeLossSum Λ (fun k ↦ ω k s) N +
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
          (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)) ≤
      totalMass ωIn := by
  intro ψ
  have hweak := hω.partial_sum_eq hΛ ψ N ht
  have hint :
      ∫ s in (0 : ℝ)..t,
        (-(∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
            fluxCoeff ψ i j * Λ i j * ω i s * ω j s) +
          ψ N * mergeLossSum Λ (fun k ↦ ω k s) N +
          ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
            (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)) =
      (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ωIn i) -
        (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ω i t) := by
    have hfun :
        (fun s ↦ -(∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
            fluxCoeff ψ i j * Λ i j * ω i s * ω j s) +
          ψ N * mergeLossSum Λ (fun k ↦ ω k s) N +
          ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
            (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)) =
        fun s ↦ -((∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
            fluxCoeff ψ i j * Λ i j * ω i s * ω j s) -
          ψ N * mergeLossSum Λ (fun k ↦ ω k s) N -
          ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
            (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)) := by
      ext s
      ring
    rw [hfun, intervalIntegral.integral_neg, ← hweak]
    ring
  have hnonneg_t : 0 ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ω i t :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hω.nonneg i t ht)
  have hle_init : ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ωIn i ≤ totalMass ωIn := by
    calc ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ωIn i
        ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) * ωIn i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (min_le_left _ _) (hω.initial_nonneg i)
      _ ≤ totalMass ωIn :=
          hMass.sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun i _ ↦
            mul_nonneg (Nat.cast_nonneg _) (hω.initial_nonneg i)
  linarith

/-- **Key energy estimate**: for every $a \in \mathbb{N}_+$, $r > 1$, and $t \ge 0$,
$$
  \int_0^t \Delta(a)\,[\Pi_s(a)]^2\,ds \le 2 M_1^{\mathrm{in}}.
$$ -/
theorem key_energy_estimate {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hMass : FiniteMass ωIn)
    {r : ℝ} (hr : 1 < r) (a : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, blockIntensity Λ r a * (blockOccupation ω r a s) ^ 2 ≤
      2 * totalMass ωIn := by
  let M : ℕ := Nat.floor (r * (a : ℕ))
  let N : ℕ+ := ⟨M + 1, Nat.succ_pos M⟩
  let ψ : ℕ+ → ℝ := fun k ↦ min ((k : ℕ) : ℝ) ((a : ℕ) : ℝ)
  have hψ_nn : ∀ k : ℕ+, 0 ≤ ψ k := fun k ↦ le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hB_sub : blockFinset r a ⊆ Finset.Ico (1 : ℕ+) N := by
    intro i hi
    rw [mem_blockFinset_iff hr] at hi
    rw [Finset.mem_Ico]
    exact ⟨one_le, Nat.lt_succ_of_le hi.2⟩
  have hpt : ∀ s ∈ Set.Icc 0 t,
      blockIntensity Λ r a * ((blockOccupation ω r a s) ^ 2 / 2) ≤
        -(∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
            fluxCoeff ψ i j * Λ i j * ω i s * ω j s) +
          ψ N * mergeLossSum Λ (fun k ↦ ω k s) N +
          ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
            (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have h2 : 0 ≤ ψ N * mergeLossSum Λ (fun k ↦ ω k s) N := by
      refine mul_nonneg (hψ_nn N) (mul_nonneg (hω.nonneg N s hs0) (Finset.sum_nonneg fun j _ ↦ ?_))
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΛ.nonneg N j)) (hω.nonneg j s hs0)
    have h3 :
        0 ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
          (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0) := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hψ_nn i) (tsum_nonneg fun j ↦ ?_)
      split_ifs
      · exact mul_nonneg (mul_nonneg (hΛ.nonneg i j) (hω.nonneg i s hs0)) (hω.nonneg j s hs0)
      · exact le_rfl
    have hterm_nn : ∀ i ∈ Finset.Ico (1 : ℕ+) N, ∀ j ∈ Finset.Icc (1 : ℕ+) i,
        0 ≤ -(fluxCoeff ψ i j * Λ i j * ω i s * ω j s) := fun i _ j hj ↦
      neg_nonneg.mpr (fluxCoeff_min_term_nonpos hΛ hω a i j (Finset.mem_Icc.mp hj).2 hs0)
    have hblock_le :
        blockIntensity Λ r a * ((blockOccupation ω r a s) ^ 2 / 2) ≤
          ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
            -(fluxCoeff ψ i j * Λ i j * ω i s * ω j s) := by
      calc blockIntensity Λ r a * ((blockOccupation ω r a s) ^ 2 / 2)
          ≤ blockIntensity Λ r a *
              (∑ i ∈ blockFinset r a, ∑ j ∈ blockFinset r a,
                if j ≤ i then ω i s * ω j s else 0) := by
            rw [blockOccupation_eq_sum_blockFinset]
            exact mul_le_mul_of_nonneg_left
              (sym_triangular_sum_bound (blockFinset r a) (fun i ↦ ω i s)
                (fun i _ ↦ hω.nonneg i s hs0))
              (blockIntensity_nonneg hΛ r a)
        _ = ∑ i ∈ blockFinset r a, ∑ j ∈ (blockFinset r a).filter (fun j : ℕ+ ↦ j ≤ i),
              blockIntensity Λ r a * (ω i s * ω j s) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
        _ ≤ ∑ i ∈ blockFinset r a, ∑ j ∈ (blockFinset r a).filter (fun j : ℕ+ ↦ j ≤ i),
              -(fluxCoeff ψ i j * Λ i j * ω i s * ω j s) := by
            refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
            have hiB := (mem_blockFinset_iff hr).mp hi
            have hjB := (mem_blockFinset_iff hr).mp (Finset.mem_filter.mp hj).1
            have hflux : fluxCoeff ψ i j = -((a : ℕ) : ℝ) := by
              rw [fluxCoeff_min_eq_neg_of_ge hiB.1]
              have haj : ((a : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hjB.1
              rw [min_eq_right haj]
            have hrew :
                -(fluxCoeff ψ i j * Λ i j * ω i s * ω j s) =
                  (((a : ℕ) : ℝ) * Λ i j) * (ω i s * ω j s) := by
              rw [hflux]
              ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_right (blockIntensity_mul_le hΛ hiB.1 hiB.2 hjB.1 hjB.2)
              (mul_nonneg (hω.nonneg i s hs0) (hω.nonneg j s hs0))
        _ ≤ ∑ i ∈ blockFinset r a, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
              -(fluxCoeff ψ i j * Λ i j * ω i s * ω j s) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hsub : (blockFinset r a).filter (fun j : ℕ+ ↦ j ≤ i) ⊆ Finset.Icc (1 : ℕ+) i :=
              fun j hj ↦ Finset.mem_Icc.mpr ⟨one_le, (Finset.mem_filter.mp hj).2⟩
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦
              hterm_nn i (hB_sub hi) j hj
        _ ≤ ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
              -(fluxCoeff ψ i j * Λ i j * ω i s * ω j s) :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun i hi _ ↦
              Finset.sum_nonneg fun j hj ↦ hterm_nn i hi j hj
    have hsum_neg :
        -(∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
            fluxCoeff ψ i j * Λ i j * ω i s * ω j s) =
          ∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
            -(fluxCoeff ψ i j * Λ i j * ω i s * ω j s) := by
      simp only [Finset.sum_neg_distrib]
    linarith
  have h_lhs_int :
      IntervalIntegrable (fun s ↦ blockIntensity Λ r a * ((blockOccupation ω r a s) ^ 2 / 2))
        volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    refine ContinuousOn.integrableOn_Icc ?_
    refine continuousOn_const.mul ((ContinuousOn.pow ?_ 2).div_const 2)
    exact continuousOn_finset_sum_pnat _ _ fun i _ ↦ hω.continuousOn i ht
  have h_rhs_int :
      IntervalIntegrable (fun s ↦
        -(∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
            fluxCoeff ψ i j * Λ i j * ω i s * ω j s) +
          ψ N * mergeLossSum Λ (fun k ↦ ω k s) N +
          ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
            (∑' j : ℕ+, if N ≤ j then Λ i j * ω i s * ω j s else 0)) volume 0 t := by
    refine (intervalIntegrable_partial_sum_rhs hΛ hω ψ N ht).neg.congr fun s _ ↦ ?_
    rw [Pi.neg_apply]
    ring
  have h_int_le :
      ∫ s in (0 : ℝ)..t, blockIntensity Λ r a * ((blockOccupation ω r a s) ^ 2 / 2) ≤
        totalMass ωIn :=
    le_trans (intervalIntegral.integral_mono_on ht h_lhs_int h_rhs_int hpt)
      (scale_truncation_upper_bound hΛ hω hMass a N ht)
  have h_pull :
      ∫ s in (0 : ℝ)..t, blockIntensity Λ r a * ((blockOccupation ω r a s) ^ 2 / 2) =
        (∫ s in (0 : ℝ)..t, blockIntensity Λ r a * (blockOccupation ω r a s) ^ 2) / 2 := by
    have hfun :
        (fun s ↦ blockIntensity Λ r a * ((blockOccupation ω r a s) ^ 2 / 2)) =
          fun s ↦ (blockIntensity Λ r a * (blockOccupation ω r a s) ^ 2) * (2 : ℝ)⁻¹ := by
      ext s
      ring
    rw [hfun, intervalIntegral.integral_mul_const, div_eq_mul_inv]
  linarith

/-! ### Block Counting Bound, Integrated Tail Estimate, and Theorem 3.2 -/

/-- Counting lower bound: for $a_0 < i$ and $r > 1$, the number of scales
$a \in [a_0, i]$ with $i \le \lfloor r a \rfloor$ is at least
$\frac{r - 1}{r}(i - a_0)$. -/
theorem block_counting_lower_bound {a₀ i : ℕ+} (ha : a₀ < i) {r : ℝ} (hr : 1 < r) :
    ((r - 1) / r) * (((i : ℕ) : ℝ) - ((a₀ : ℕ) : ℝ)) ≤
      (((Finset.Icc a₀ i).filter (fun a : ℕ+ ↦ (i : ℕ) ≤ Nat.floor (r * (a : ℕ)))).card : ℝ) := by
  let S := (Finset.Icc a₀ i).filter (fun a : ℕ+ ↦ (i : ℕ) ≤ Nat.floor (r * (a : ℕ)))
  let k : ℕ := S.card
  have hr_pos : 0 < r := by linarith
  have ha_le_i : (a₀ : ℕ) ≤ (i : ℕ) := le_of_lt ha
  have h_i_mem : i ∈ S := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨ha_le_i, le_rfl⟩, Nat.le_floor ?_⟩
    have hi_pos : (0 : ℝ) < ((i : ℕ) : ℝ) := Nat.cast_pos.mpr i.pos
    nlinarith
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨i, h_i_mem⟩
  have hk_le : k ≤ (i : ℕ) := by
    have hcard : (Finset.Icc a₀ i).card ≤ (i : ℕ) := by
      rw [PNat.card_Icc]
      have ha_pos : 1 ≤ (a₀ : ℕ) := a₀.pos
      omega
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hcard
  let b : ℕ := (i : ℕ) - k
  have hfrac_nn : 0 ≤ (r - 1) / r := div_nonneg (by linarith) (le_of_lt hr_pos)
  by_cases hb : b < (a₀ : ℕ)
  · have hlt : ((i : ℕ) : ℝ) - ((a₀ : ℕ) : ℝ) < (k : ℝ) := by
      have hnat : (i : ℕ) - (a₀ : ℕ) < k := by omega
      have hcast : (((i : ℕ) - (a₀ : ℕ) : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub ha_le_i] at hcast
    have hfrac : (r - 1) / r ≤ 1 := by
      rw [div_le_one hr_pos]
      linarith
    have hdiff_nn : 0 ≤ ((i : ℕ) : ℝ) - ((a₀ : ℕ) : ℝ) := by
      have hcast : ((a₀ : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast ha_le_i
      linarith
    nlinarith
  · push Not at hb
    let bp : ℕ+ := ⟨b, Nat.lt_of_lt_of_le a₀.pos hb⟩
    have hbp_Icc : bp ∈ Finset.Icc a₀ i := Finset.mem_Icc.mpr ⟨hb, Nat.sub_le _ _⟩
    have hbp_notMem : bp ∉ S := by
      intro hmem
      have hsub : Finset.Icc bp i ⊆ S := by
        intro x hx
        rw [Finset.mem_Icc] at hx
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨le_trans hb hx.1, hx.2⟩,
          le_trans (Finset.mem_filter.mp hmem).2 (Nat.floor_mono ?_)⟩
        have hbx : ((bp : ℕ) : ℝ) ≤ ((x : ℕ) : ℝ) := by exact_mod_cast hx.1
        exact mul_le_mul_of_nonneg_left hbx (le_of_lt hr_pos)
      have hcard_le := Finset.card_le_card hsub
      rw [PNat.card_Icc] at hcard_le
      change (i : ℕ) + 1 - b ≤ k at hcard_le
      omega
    have hnot_floor : ¬((i : ℕ) ≤ Nat.floor (r * (bp : ℕ))) := fun hfl ↦
      hbp_notMem (Finset.mem_filter.mpr ⟨hbp_Icc, hfl⟩)
    have hrb_lt : r * ((bp : ℕ) : ℝ) < ((i : ℕ) : ℝ) :=
      (Nat.floor_lt (mul_nonneg (le_of_lt hr_pos) (Nat.cast_nonneg _))).mp
        (Nat.lt_of_not_ge hnot_floor)
    have hb_cast : ((bp : ℕ) : ℝ) = ((i : ℕ) : ℝ) - (k : ℝ) := by
      change ((b : ℕ) : ℝ) = ((i : ℕ) : ℝ) - (k : ℝ)
      rw [Nat.cast_sub hk_le]
    rw [hb_cast] at hrb_lt
    have hi_le_k : ((r - 1) / r) * ((i : ℕ) : ℝ) ≤ (k : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]
      nlinarith
    have ha_pos : (0 : ℝ) < ((a₀ : ℕ) : ℝ) := Nat.cast_pos.mpr a₀.pos
    nlinarith

private noncomputable def tailMass (a₀ : ℕ+) (u : ℕ+ → ℝ) : ℝ :=
  ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * u i else 0

private lemma summable_tailMass_of_finiteMass (a₀ : ℕ+) {u : ℕ+ → ℝ}
    (hu_nn : ∀ i : ℕ+, 0 ≤ u i) (hu_mass : FiniteMass u) :
    Summable (fun i : ℕ+ ↦ if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * u i else 0) ∧
      0 ≤ tailMass a₀ u ∧ tailMass a₀ u ≤ totalMass u := by
  have hterm_nn : ∀ i : ℕ+, 0 ≤ (if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * u i else 0) := by
    intro i
    split_ifs with h
    · have ha_le : ((a₀ : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast le_of_lt h
      exact mul_nonneg (by linarith) (hu_nn i)
    · exact le_rfl
  have hterm_le : ∀ i : ℕ+,
      (if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * u i else 0) ≤ ((i : ℕ) : ℝ) * u i := by
    intro i
    split_ifs with h
    · have ha_nn : (0 : ℝ) ≤ ((a₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [hu_nn i]
    · exact mul_nonneg (Nat.cast_nonneg _) (hu_nn i)
  have hsum := Summable.of_nonneg_of_le hterm_nn hterm_le hu_mass
  exact ⟨hsum, tsum_nonneg hterm_nn, hsum.tsum_le_tsum hterm_le hu_mass⟩

private lemma tailMass_le_tsum_blockOccupation {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ}
    {ω : ℕ+ → ℝ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω)
    (hMass : FiniteMass ωIn) (a₀ : ℕ+) {r : ℝ} (hr : 1 < r) {s : ℝ} (hs : 0 ≤ s) :
    Summable (fun a : ℕ+ ↦ if a₀ ≤ a then blockOccupation ω r a s else 0) ∧
      ((r - 1) / r) * tailMass a₀ (fun i ↦ ω i s) ≤
        ∑' a : ℕ+, if a₀ ≤ a then blockOccupation ω r a s else 0 := by
  have hs_mass : FiniteMass (fun i ↦ ω i s) := (totalMass_le_initial hΛ hω hMass hs).1
  have hr_pos : 0 < r := by linarith
  have hsub_M : ∀ (N : ℕ+), ∀ a ∈ Finset.Icc (1 : ℕ+) N,
      blockFinset r a ⊆ Finset.Icc (1 : ℕ+) ⟨max (N : ℕ) (Nat.floor (r * (N : ℕ))),
        Nat.lt_of_lt_of_le N.pos (le_max_left _ _)⟩ := by
    intro N a ha i hi
    rw [mem_blockFinset_iff hr] at hi
    let M : ℕ+ := ⟨max (N : ℕ) (Nat.floor (r * (N : ℕ))),
      Nat.lt_of_lt_of_le N.pos (le_max_left _ _)⟩
    change i ∈ Finset.Icc (1 : ℕ+) M
    rw [Finset.mem_Icc]
    refine ⟨one_le, ?_⟩
    change (i : ℕ) ≤ max (N : ℕ) (Nat.floor (r * (N : ℕ)))
    have haN : ((a : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).2
    have hfl : Nat.floor (r * (a : ℕ)) ≤ Nat.floor (r * (N : ℕ)) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left haN (le_of_lt hr_pos))
    exact le_trans (le_trans hi.2 hfl) (le_max_right _ _)
  have hsum_block : Summable (fun a : ℕ+ ↦ if a₀ ≤ a then blockOccupation ω r a s else 0) := by
    refine (summable_and_tsum_le_of_sum_Icc_le (C := totalMass (fun i ↦ ω i s))
      (fun a ↦ by
        split_ifs
        · exact blockOccupation_nonneg hω r a hs
        · exact le_rfl) fun N ↦ ?_).1
    let M : ℕ+ := ⟨max (N : ℕ) (Nat.floor (r * (N : ℕ))),
      Nat.lt_of_lt_of_le N.pos (le_max_left _ _)⟩
    calc ∑ a ∈ Finset.Icc (1 : ℕ+) N, (if a₀ ≤ a then blockOccupation ω r a s else 0)
        ≤ ∑ a ∈ Finset.Icc (1 : ℕ+) N, ∑ i ∈ blockFinset r a, ω i s := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          split_ifs
          · rfl
          · exact Finset.sum_nonneg fun i _ ↦ hω.nonneg i s hs
      _ = ∑ a ∈ Finset.Icc (1 : ℕ+) N,
            ∑ i ∈ Finset.Icc (1 : ℕ+) M, (if i ∈ blockFinset r a then ω i s else 0) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          calc ∑ i ∈ blockFinset r a, ω i s
              = ∑ i ∈ (blockFinset r a).filter (fun i : ℕ+ ↦ i ∈ Finset.Icc (1 : ℕ+) M),
                  ω i s :=
                (congrArg (fun S ↦ ∑ i ∈ S, ω i s)
                  (Finset.filter_true_of_mem fun i hi ↦ hsub_M N a ha hi)).symm
            _ = ∑ i ∈ (Finset.Icc (1 : ℕ+) M).filter (fun i : ℕ+ ↦ i ∈ blockFinset r a),
                  ω i s := by
                congr 1
                ext i
                simp only [Finset.mem_filter]
                exact and_comm
            _ = ∑ i ∈ Finset.Icc (1 : ℕ+) M, (if i ∈ blockFinset r a then ω i s else 0) :=
                Finset.sum_filter _ _
      _ = ∑ i ∈ Finset.Icc (1 : ℕ+) M,
            ∑ a ∈ Finset.Icc (1 : ℕ+) N, (if i ∈ blockFinset r a then ω i s else 0) :=
          Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) M, ((i : ℕ) : ℝ) * ω i s := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hω.nonneg i s hs)
          have hsub_i :
              (Finset.Icc (1 : ℕ+) N).filter (fun a : ℕ+ ↦ i ∈ blockFinset r a) ⊆
                Finset.Icc (1 : ℕ+) i := fun a ha ↦
            Finset.mem_Icc.mpr ⟨one_le, ((mem_blockFinset_iff hr).mp (Finset.mem_filter.mp ha).2).1⟩
          have hcard := Finset.card_le_card hsub_i
          simp only [PNat.card_Icc, PNat.val_ofNat] at hcard
          exact_mod_cast (show ((Finset.Icc (1 : ℕ+) N).filter
            (fun a : ℕ+ ↦ i ∈ blockFinset r a)).card ≤ (i : ℕ) by omega)
      _ ≤ totalMass (fun i ↦ ω i s) :=
          hs_mass.sum_le_tsum (Finset.Icc (1 : ℕ+) M) fun i _ ↦
            mul_nonneg (Nat.cast_nonneg _) (hω.nonneg i s hs)
  have htail_sum := (summable_tailMass_of_finiteMass a₀ (fun i ↦ hω.nonneg i s hs) hs_mass).1
  refine ⟨hsum_block, le_of_tendsto_of_tendsto'
    ((tendsto_sum_Icc_pnat htail_sum).const_mul _)
    (tendsto_sum_Icc_pnat hsum_block) fun N ↦ ?_⟩
  let M : ℕ+ := ⟨max (N : ℕ) (Nat.floor (r * (N : ℕ))),
    Nat.lt_of_lt_of_le N.pos (le_max_left _ _)⟩
  have hsub_NM : Finset.Icc (1 : ℕ+) N ⊆ Finset.Icc (1 : ℕ+) M := by
    intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have hiN : (i : ℕ) ≤ (N : ℕ) := hi.2
    change (i : ℕ) ≤ max (N : ℕ) (Nat.floor (r * (N : ℕ)))
    exact le_trans hiN (le_max_left _ _)
  calc ((r - 1) / r) *
        ∑ i ∈ Finset.Icc (1 : ℕ+) N,
          (if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ω i s else 0)
      = ∑ i ∈ Finset.Icc (1 : ℕ+) N,
          (if a₀ < i then ((r - 1) / r) * (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ω i s else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
    _ ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) N,
          ∑ a ∈ Finset.Icc (1 : ℕ+) N,
            (if a₀ ≤ a ∧ i ∈ blockFinset r a then ω i s else 0) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        split_ifs with ha₀i
        · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hω.nonneg i s hs)
          refine le_trans (block_counting_lower_bound ha₀i hr) ?_
          have hsub_cnt :
              (Finset.Icc a₀ i).filter (fun a : ℕ+ ↦ (i : ℕ) ≤ Nat.floor (r * (a : ℕ))) ⊆
                (Finset.Icc (1 : ℕ+) N).filter (fun a : ℕ+ ↦ a₀ ≤ a ∧ i ∈ blockFinset r a) := by
            intro a ha
            rw [Finset.mem_filter] at ha ⊢
            have ha_icc := Finset.mem_Icc.mp ha.1
            refine ⟨Finset.mem_Icc.mpr ⟨one_le, le_trans ha_icc.2 (Finset.mem_Icc.mp hi).2⟩,
              ha_icc.1, (mem_blockFinset_iff hr).mpr ⟨ha_icc.2, ha.2⟩⟩
          exact_mod_cast Finset.card_le_card hsub_cnt
        · exact Finset.sum_nonneg fun a _ ↦ by
            split_ifs
            · exact hω.nonneg i s hs
            · exact le_rfl
    _ ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) M,
          ∑ a ∈ Finset.Icc (1 : ℕ+) N,
            (if a₀ ≤ a ∧ i ∈ blockFinset r a then ω i s else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_NM fun i _ _ ↦
          Finset.sum_nonneg fun a _ ↦ by
            split_ifs
            · exact hω.nonneg i s hs
            · exact le_rfl
    _ = ∑ a ∈ Finset.Icc (1 : ℕ+) N,
          ∑ i ∈ Finset.Icc (1 : ℕ+) M,
            (if a₀ ≤ a ∧ i ∈ blockFinset r a then ω i s else 0) := Finset.sum_comm
    _ = ∑ a ∈ Finset.Icc (1 : ℕ+) N, (if a₀ ≤ a then blockOccupation ω r a s else 0) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        split_ifs with ha₀a
        · rw [blockOccupation_eq_sum_blockFinset]
          calc ∑ i ∈ Finset.Icc (1 : ℕ+) M,
                (if a₀ ≤ a ∧ i ∈ blockFinset r a then ω i s else 0)
              = ∑ i ∈ (Finset.Icc (1 : ℕ+) M).filter (fun i : ℕ+ ↦ a₀ ≤ a ∧ i ∈ blockFinset r a),
                  ω i s := (Finset.sum_filter _ _).symm
            _ = ∑ i ∈ (Finset.Icc (1 : ℕ+) M).filter (fun i : ℕ+ ↦ i ∈ blockFinset r a),
                  ω i s := by
                congr 1
                exact Finset.filter_congr fun i _ ↦ by simp [ha₀a]
            _ = ∑ i ∈ (blockFinset r a).filter (fun i : ℕ+ ↦ i ∈ Finset.Icc (1 : ℕ+) M),
                  ω i s := by
                congr 1
                ext i
                simp only [Finset.mem_filter]
                exact and_comm
            _ = ∑ i ∈ blockFinset r a, ω i s :=
                congrArg (fun S ↦ ∑ i ∈ S, ω i s)
                  (Finset.filter_true_of_mem fun i hi ↦ hsub_M N a ha hi)
        · simp [ha₀a]

private lemma rpow_neg_quarter_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / 4 : ℝ))) ^ 2 = x ^ (-(1 / 2 : ℝ)) := by
  rw [sq, ← Real.rpow_add hx]
  norm_num

private lemma rpow_quarter_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
  rw [sq, ← Real.rpow_add hx]
  norm_num

private lemma rpow_neg_quarter_mul_quarter {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) = 1 := by
  rw [← Real.rpow_add hx]
  simp

private lemma finite_cs_blockOccupation {Λ : ℕ+ → ℕ+ → ℝ} {a₀ : ℕ+} {r : ℝ} (u : ℕ+ → ℝ)
    (hDeltaPos : ∀ a : ℕ+, a₀ ≤ a → 0 < blockIntensity Λ r a) (N : ℕ+) :
    (∑ a ∈ Finset.Icc (1 : ℕ+) N, if a₀ ≤ a then u a else 0) ^ 2 ≤
      (∑ a ∈ Finset.Icc (1 : ℕ+) N,
        if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) *
      (∑ a ∈ Finset.Icc (1 : ℕ+) N,
        if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (u a) ^ 2 else 0) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (1 : ℕ+) N)
    (fun a ↦ if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 4 : ℝ)) else 0)
    (fun a ↦ if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 4 : ℝ) * u a else 0)
  have h1 :
      (∑ a ∈ Finset.Icc (1 : ℕ+) N,
        (if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 4 : ℝ)) else 0) *
        (if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 4 : ℝ) * u a else 0)) =
      ∑ a ∈ Finset.Icc (1 : ℕ+) N, if a₀ ≤ a then u a else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · rw [← mul_assoc, rpow_neg_quarter_mul_quarter (hDeltaPos a ha), one_mul]
    · simp
  have h2 :
      (∑ a ∈ Finset.Icc (1 : ℕ+) N,
        (if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 4 : ℝ)) else 0) ^ 2) =
      ∑ a ∈ Finset.Icc (1 : ℕ+) N,
        if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · rw [rpow_neg_quarter_sq (hDeltaPos a ha)]
    · simp
  have h3 :
      (∑ a ∈ Finset.Icc (1 : ℕ+) N,
        (if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 4 : ℝ) * u a else 0) ^ 2) =
      ∑ a ∈ Finset.Icc (1 : ℕ+) N,
        if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (u a) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · rw [mul_pow, rpow_quarter_sq (hDeltaPos a ha)]
    · simp
  rwa [h1, h2, h3] at hcs

private lemma sq_tsum_blockOccupation_le {Λ : ℕ+ → ℕ+ → ℝ} {a₀ : ℕ+} {r : ℝ} {u : ℕ+ → ℝ}
    (hu : ∀ a : ℕ+, 0 ≤ u a) (hDeltaPos : ∀ a : ℕ+, a₀ ≤ a → 0 < blockIntensity Λ r a)
    (hEll : Summable (fun a : ℕ+ ↦ if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0))
    (hG : Summable (fun a : ℕ+ ↦
      if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (u a) ^ 2 else 0)) :
    (∑' a : ℕ+, if a₀ ≤ a then u a else 0) ^ 2 ≤
      (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) *
      (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (u a) ^ 2 else 0) := by
  have hA_nn : 0 ≤ ∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0 :=
    tsum_nonneg fun a ↦ by
      split_ifs with ha
      · exact Real.rpow_nonneg (le_of_lt (hDeltaPos a ha)) _
      · exact le_rfl
  have hB_nn : 0 ≤ ∑' a : ℕ+,
      if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (u a) ^ 2 else 0 :=
    tsum_nonneg fun a ↦ by
      split_ifs with ha
      · exact mul_nonneg (Real.rpow_nonneg (le_of_lt (hDeltaPos a ha)) _) (sq_nonneg _)
      · exact le_rfl
  have hu_sum : Summable (fun a : ℕ+ ↦ if a₀ ≤ a then u a else 0) := by
    refine (summable_and_tsum_le_of_sum_Icc_le
      (C :=
        (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) ^ (1 / 2 : ℝ) *
        (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (u a) ^ 2 else 0) ^
          (1 / 2 : ℝ))
      (fun a ↦ by
        split_ifs
        · exact hu a
        · exact le_rfl) fun N ↦ ?_).1
    have hcs := finite_cs_blockOccupation u hDeltaPos N
    have h2_le := hEll.sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun a _ ↦ by
      split_ifs with ha
      · exact Real.rpow_nonneg (le_of_lt (hDeltaPos a ha)) _
      · exact le_rfl
    have h3_le := hG.sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun a _ ↦ by
      split_ifs with ha
      · exact mul_nonneg (Real.rpow_nonneg (le_of_lt (hDeltaPos a ha)) _) (sq_nonneg _)
      · exact le_rfl
    have h3_nn : 0 ≤ ∑ a ∈ Finset.Icc (1 : ℕ+) N,
        if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (u a) ^ 2 else 0 :=
      Finset.sum_nonneg fun a _ ↦ by
        split_ifs with ha
        · exact mul_nonneg (Real.rpow_nonneg (le_of_lt (hDeltaPos a ha)) _) (sq_nonneg _)
        · exact le_rfl
    have hprod_sq :
        ((∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) ^ (1 / 2 : ℝ) *
         (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (u a) ^ 2 else 0) ^
           (1 / 2 : ℝ)) ^ 2 =
        (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) *
        (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (u a) ^ 2 else 0) := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hA_nn,
        ← Real.rpow_natCast, ← Real.rpow_mul hB_nn]
      norm_num
    have hsum_nn : 0 ≤ ∑ a ∈ Finset.Icc (1 : ℕ+) N, if a₀ ≤ a then u a else 0 :=
      Finset.sum_nonneg fun a _ ↦ by
        split_ifs
        · exact hu a
        · exact le_rfl
    have hrhs_nn :
        0 ≤
          (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) ^
            (1 / 2 : ℝ) *
          (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (u a) ^ 2 else 0) ^
            (1 / 2 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _)
    have hsq_le :
        (∑ a ∈ Finset.Icc (1 : ℕ+) N, if a₀ ≤ a then u a else 0) ^ 2 ≤
          ((∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) ^
            (1 / 2 : ℝ) *
           (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (u a) ^ 2 else 0) ^
             (1 / 2 : ℝ)) ^ 2 := by
      rw [hprod_sq]
      exact le_trans hcs (mul_le_mul h2_le h3_le h3_nn hA_nn)
    nlinarith
  exact le_of_tendsto_of_tendsto'
    ((tendsto_sum_Icc_pnat hu_sum).pow 2)
    ((tendsto_sum_Icc_pnat hEll).mul (tendsto_sum_Icc_pnat hG))
    (finite_cs_blockOccupation u hDeltaPos)

private lemma tonelli_weighted_blockOccupation_sq {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ}
    {ω : ℕ+ → ℝ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω)
    (hMass : FiniteMass ωIn) (a₀ : ℕ+) {r : ℝ} (hr : 1 < r)
    (hDeltaPos : ∀ a : ℕ+, a₀ ≤ a → 0 < blockIntensity Λ r a)
    (hEll : Summable (fun a : ℕ+ ↦ if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0))
    {t : ℝ} (ht : 0 ≤ t) :
    let f : ℕ+ → ℝ → ℝ := fun a s ↦
      if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (blockOccupation ω r a s) ^ 2 else 0
    (∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), Summable (fun a : ℕ+ ↦ f a s)) ∧
      IntervalIntegrable (fun s ↦ ∑' a : ℕ+, f a s) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, (∑' a : ℕ+, f a s) ≤
        2 * (∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) *
          totalMass ωIn := by
  intro f
  let μ := volume.restrict (Set.Ioc 0 t)
  have hf_nn : ∀ a s, 0 ≤ f a s := fun a s ↦ by
    dsimp only [f]
    split_ifs with ha
    · exact mul_nonneg (Real.rpow_nonneg (le_of_lt (hDeltaPos a ha)) _) (sq_nonneg _)
    · exact le_rfl
  have hf_cont : ∀ a : ℕ+, ContinuousOn (f a) (Set.Icc 0 t) := by
    intro a
    dsimp only [f]
    split_ifs with ha
    · refine continuousOn_const.mul (ContinuousOn.pow ?_ 2)
      exact continuousOn_finset_sum_pnat _ _ fun i _ ↦ hω.continuousOn i ht
    · exact continuousOn_const
  have hf_int : ∀ a : ℕ+, Integrable (f a) μ := fun a ↦
    ((hf_cont a).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hf_int_le : ∀ a : ℕ+,
      ∫ s, f a s ∂μ ≤
        (if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) * (2 * totalMass ωIn) := by
    intro a
    dsimp only [f]
    split_ifs with ha
    · have hpos := hDeltaPos a ha
      have hpow :
          (blockIntensity Λ r a) ^ (1 / 2 : ℝ) =
            (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) * blockIntensity Λ r a := by
        calc (blockIntensity Λ r a) ^ (1 / 2 : ℝ)
            = (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ) + 1) := by norm_num
          _ = (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) * blockIntensity Λ r a := by
              rw [Real.rpow_add hpos, Real.rpow_one]
      have hfun :
          (fun s ↦ (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (blockOccupation ω r a s) ^ 2) =
            fun s ↦ (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) *
              (blockIntensity Λ r a * (blockOccupation ω r a s) ^ 2) := by
        ext s
        rw [hpow]
        ring
      change ∫ s in Set.Ioc 0 t, _ ≤ _
      rw [← intervalIntegral.integral_of_le ht, hfun, intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (key_energy_estimate hΛ hω hMass hr a ht)
        (Real.rpow_nonneg (le_of_lt hpos) _)
    · simp
  have hM_nn : 0 ≤ totalMass ωIn :=
    tsum_nonneg fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hω.initial_nonneg i)
  have hc_nn : ∀ a : ℕ+,
      0 ≤ (if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) *
        (2 * totalMass ωIn) := by
    intro a
    split_ifs with ha
    · exact mul_nonneg (Real.rpow_nonneg (le_of_lt (hDeltaPos a ha)) _) (by linarith)
    · simp
  have htonelli :
      ∫⁻ s, ∑' a : ℕ+, ENNReal.ofReal (f a s) ∂μ ≤
        ENNReal.ofReal (2 * (∑' a : ℕ+,
          if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) * totalMass ωIn) := by
    rw [lintegral_tsum fun a ↦ (hf_int a).aemeasurable.ennreal_ofReal]
    have hterm :
        ∀ a : ℕ+, ∫⁻ s, ENNReal.ofReal (f a s) ∂μ ≤
          ENNReal.ofReal ((if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) *
            (2 * totalMass ωIn)) := fun a ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int a) (ae_of_all _ (hf_nn a))]
      exact ENNReal.ofReal_le_ofReal (hf_int_le a)
    calc ∑' a : ℕ+, ∫⁻ s, ENNReal.ofReal (f a s) ∂μ
        ≤ ∑' a : ℕ+, ENNReal.ofReal
            ((if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) *
              (2 * totalMass ωIn)) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' a : ℕ+,
            (if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) *
              (2 * totalMass ωIn)) :=
          (ENNReal.ofReal_tsum_of_nonneg hc_nn (hEll.mul_right (2 * totalMass ωIn))).symm
      _ = ENNReal.ofReal (2 * (∑' a : ℕ+,
            if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) * totalMass ωIn) := by
          rw [tsum_mul_right]
          congr 1
          ring
  have hae_lt : ∀ᵐ s ∂μ, ∑' a : ℕ+, ENNReal.ofReal (f a s) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun a ↦ (hf_int a).aemeasurable.ennreal_ofReal)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htonelli)
  have hae_sum : ∀ᵐ s ∂μ, Summable (fun a : ℕ+ ↦ f a s) := by
    filter_upwards [hae_lt] with s hs
    exact (ENNReal.summable_toReal (ne_of_lt hs)).congr fun a ↦ ENNReal.toReal_ofReal (hf_nn a s)
  have hsum_aemeas : ∀ N : ℕ+,
      AEStronglyMeasurable (fun s ↦ ∑ a ∈ Finset.Icc (1 : ℕ+) N, f a s) μ := by
    intro N
    induction Finset.Icc (1 : ℕ+) N using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | @insert a s ha ih =>
      have heq :
          (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x
        rw [Finset.sum_insert ha]
      rw [heq]
      exact (hf_int a).aestronglyMeasurable.add ih
  have hG_aemeas : AEStronglyMeasurable (fun s ↦ ∑' a : ℕ+, f a s) μ := by
    refine aestronglyMeasurable_of_tendsto_ae
      (f := fun (N : ℕ+) (s : ℝ) ↦ ∑ a ∈ Finset.Icc (1 : ℕ+) N, f a s) atTop hsum_aemeas ?_
    filter_upwards [hae_sum] with s hs
    exact tendsto_sum_Icc_pnat hs
  have hG_nn : ∀ s, 0 ≤ ∑' a : ℕ+, f a s := fun s ↦ tsum_nonneg fun a ↦ hf_nn a s
  have hG_lintegral :
      ∫⁻ s, ENNReal.ofReal (∑' a : ℕ+, f a s) ∂μ ≤
        ENNReal.ofReal (2 * (∑' a : ℕ+,
          if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) * totalMass ωIn) := by
    refine le_trans (lintegral_mono_ae ?_) htonelli
    filter_upwards [hae_sum] with s hs
    rw [ENNReal.ofReal_tsum_of_nonneg (fun a ↦ hf_nn a s) hs]
  have hG_int : Integrable (fun s ↦ ∑' a : ℕ+, f a s) μ := by
    refine ⟨hG_aemeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [Real.eNorm_of_nonneg (hG_nn _)]
    exact lt_of_le_of_lt hG_lintegral ENNReal.ofReal_lt_top
  refine ⟨hae_sum, (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hG_int, ?_⟩
  rw [intervalIntegral.integral_of_le ht]
  change ∫ s, (∑' a : ℕ+, f a s) ∂μ ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG_nn) hG_aemeas]
  have hell_nn : 0 ≤ ∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0 :=
    tsum_nonneg fun a ↦ by
      split_ifs with ha
      · exact Real.rpow_nonneg (le_of_lt (hDeltaPos a ha)) _
      · exact le_rfl
  calc (∫⁻ s, ENNReal.ofReal (∑' a : ℕ+, f a s) ∂μ).toReal
      ≤ (ENNReal.ofReal (2 * (∑' a : ℕ+,
          if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) * totalMass ωIn)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hG_lintegral
    _ = 2 * (∑' a : ℕ+,
          if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0) * totalMass ωIn :=
        ENNReal.toReal_ofReal (by positivity)

private lemma integrable_tailMass_sq {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hMass : FiniteMass ωIn)
    (a₀ : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun s ↦ (tailMass a₀ (fun i ↦ ω i s)) ^ 2)
      (volume.restrict (Set.Ioc 0 t)) := by
  let μ := volume.restrict (Set.Ioc 0 t)
  have htail_aemeas : AEStronglyMeasurable (fun s ↦ tailMass a₀ (fun i ↦ ω i s)) μ := by
    refine aestronglyMeasurable_of_tendsto_ae
      (f := fun (N : ℕ+) (s : ℝ) ↦ ∑ i ∈ Finset.Icc (1 : ℕ+) N,
        if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ω i s else 0) atTop
      (fun N ↦ ContinuousOn.aestronglyMeasurable
        (continuousOn_finset_sum_pnat _ _ fun i _ ↦ by
          split_ifs
          · exact continuousOn_const.mul ((hω.continuousOn i ht).mono Set.Ioc_subset_Icc_self)
          · exact continuousOn_const) measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hmem
    have hs0 : 0 ≤ s := le_of_lt hmem.1
    exact tendsto_sum_Icc_pnat
      (summable_tailMass_of_finiteMass a₀ (fun i ↦ hω.nonneg i s hs0)
        (totalMass_le_initial hΛ hω hMass hs0).1).1
  have hconst_int : Integrable (fun _ : ℝ ↦ (totalMass ωIn) ^ 2) μ := by
    rw [← integrableOn_univ]
    exact integrableOn_const (by simp [μ])
  refine hconst_int.mono' (htail_aemeas.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hmem
  have hs0 : 0 ≤ s := le_of_lt hmem.1
  obtain ⟨hs_mass, hs_le⟩ := totalMass_le_initial hΛ hω hMass hs0
  obtain ⟨_, h0, hle1⟩ :=
    summable_tailMass_of_finiteMass a₀ (fun i ↦ hω.nonneg i s hs0) hs_mass
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ h0 (le_trans hle1 hs_le) 2

/-- Integrated tail-mass squared estimate: under the summability condition on
$\Delta(a)^{-1/2}$,
$$
  \int_0^t \left(\sum_{i=a_0+1}^\infty (i - a_0)\,\omega_i(s)\right)^2 ds
  \le 2\left(\frac{r}{r-1}\right)^2 \ell^2 M_1^{\mathrm{in}}.
$$ -/
theorem integrated_tail_mass_sq_bound {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hMass : FiniteMass ωIn)
    (a₀ : ℕ+) {r : ℝ} (hr : 1 < r)
    (hDeltaPos : ∀ a : ℕ+, a₀ ≤ a → 0 < blockIntensity Λ r a)
    (hEll : Summable (fun a : ℕ+ ↦ if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0))
    {t : ℝ} (ht : 0 ≤ t) :
    let ell := ∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0
    ∫ s in (0 : ℝ)..t,
      (∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ω i s else 0) ^ 2 ≤
      2 * (r / (r - 1)) ^ 2 * ell ^ 2 * totalMass ωIn := by
  intro ell
  let μ := volume.restrict (Set.Ioc 0 t)
  obtain ⟨hae_sum, hG_int, hG_le⟩ :=
    tonelli_weighted_blockOccupation_sq hΛ hω hMass a₀ hr hDeltaPos hEll ht
  let G : ℝ → ℝ := fun s ↦ ∑' a : ℕ+,
    if a₀ ≤ a then (blockIntensity Λ r a) ^ (1 / 2 : ℝ) * (blockOccupation ω r a s) ^ 2 else 0
  have hr_pos : 0 < r := by linarith
  have hr1_pos : 0 < r - 1 := by linarith
  have h_ae_le :
      ∀ᵐ s ∂μ, (tailMass a₀ (fun i ↦ ω i s)) ^ 2 ≤ (r / (r - 1)) ^ 2 * ell * G s := by
    filter_upwards [hae_sum, ae_restrict_mem measurableSet_Ioc] with s hs hmem
    have hs0 : 0 ≤ s := le_of_lt hmem.1
    have htail_nn : 0 ≤ tailMass a₀ (fun i ↦ ω i s) :=
      (summable_tailMass_of_finiteMass a₀ (fun i ↦ hω.nonneg i s hs0)
        (totalMass_le_initial hΛ hω hMass hs0).1).2.1
    have h1 := (tailMass_le_tsum_blockOccupation hΛ hω hMass a₀ hr hs0).2
    have h2 := sq_tsum_blockOccupation_le (fun a ↦ blockOccupation_nonneg hω r a hs0)
      hDeltaPos hEll hs
    have hfrac_nn : 0 ≤ (r - 1) / r := div_nonneg (le_of_lt hr1_pos) (le_of_lt hr_pos)
    have hsq2 : (((r - 1) / r) * tailMass a₀ (fun i ↦ ω i s)) ^ 2 ≤ ell * G s :=
      le_trans (pow_le_pow_left₀ (mul_nonneg hfrac_nn htail_nn) h1 2) h2
    have hinv : (r / (r - 1)) ^ 2 * ((r - 1) / r) ^ 2 = 1 := by
      field_simp [ne_of_gt hr_pos, ne_of_gt hr1_pos]
    calc (tailMass a₀ (fun i ↦ ω i s)) ^ 2
        = (r / (r - 1)) ^ 2 * (((r - 1) / r) * tailMass a₀ (fun i ↦ ω i s)) ^ 2 := by
          calc (tailMass a₀ (fun i ↦ ω i s)) ^ 2
              = ((r / (r - 1)) ^ 2 * ((r - 1) / r) ^ 2) *
                  (tailMass a₀ (fun i ↦ ω i s)) ^ 2 := by rw [hinv, one_mul]
            _ = (r / (r - 1)) ^ 2 * (((r - 1) / r) * tailMass a₀ (fun i ↦ ω i s)) ^ 2 := by ring
      _ ≤ (r / (r - 1)) ^ 2 * (ell * G s) := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
      _ = (r / (r - 1)) ^ 2 * ell * G s := by ring
  have h_rhs_int : Integrable (fun s ↦ (r / (r - 1)) ^ 2 * ell * G s) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hG_int).const_mul _
  change ∫ s in (0 : ℝ)..t, (tailMass a₀ (fun i ↦ ω i s)) ^ 2 ≤ _
  rw [intervalIntegral.integral_of_le ht]
  change ∫ s, (tailMass a₀ (fun i ↦ ω i s)) ^ 2 ∂μ ≤ _
  calc ∫ s, (tailMass a₀ (fun i ↦ ω i s)) ^ 2 ∂μ
      ≤ ∫ s, (r / (r - 1)) ^ 2 * ell * G s ∂μ :=
        integral_mono_ae (integrable_tailMass_sq hΛ hω hMass a₀ ht) h_rhs_int h_ae_le
    _ = (r / (r - 1)) ^ 2 * ell * (∫ s in (0 : ℝ)..t, G s) := by
        rw [integral_const_mul, intervalIntegral.integral_of_le ht]
    _ ≤ (r / (r - 1)) ^ 2 * ell * (2 * ell * totalMass ωIn) :=
        mul_le_mul_of_nonneg_left hG_le (mul_nonneg (sq_nonneg _)
          (tsum_nonneg fun a ↦ by
            split_ifs with ha
            · exact Real.rpow_nonneg (le_of_lt (hDeltaPos a ha)) _
            · exact le_rfl))
    _ = 2 * (r / (r - 1)) ^ 2 * ell ^ 2 * totalMass ωIn := by ring

private lemma totalMass_sub_tailMass_le_initial {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ}
    {ω : ℕ+ → ℝ → ℝ} (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω)
    (hMass : FiniteMass ωIn) (a₀ : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    totalMass (fun i ↦ ω i s) - tailMass a₀ (fun i ↦ ω i s) ≤ totalMass ωIn - tailMass a₀ ωIn := by
  have hs_mass : FiniteMass (fun i ↦ ω i s) := (totalMass_le_initial hΛ hω hMass hs).1
  let ψ : ℕ+ → ℝ := fun k ↦ min ((k : ℕ) : ℝ) ((a₀ : ℕ) : ℝ)
  have hdecomp : ∀ u : ℕ+ → ℝ, (∀ i, 0 ≤ u i) → FiniteMass u →
      totalMass u - tailMass a₀ u = ∑' i : ℕ+, ψ i * u i := by
    intro u hu_nn hu_m
    rw [totalMass_apply, tailMass,
      ← hu_m.tsum_sub (summable_tailMass_of_finiteMass a₀ hu_nn hu_m).1]
    refine tsum_congr fun i ↦ ?_
    dsimp only [ψ]
    split_ifs with h
    · have ha_le : ((a₀ : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast le_of_lt h
      rw [min_eq_right ha_le]
      ring
    · have hi_le : ((i : ℕ) : ℝ) ≤ ((a₀ : ℕ) : ℝ) := by exact_mod_cast not_lt.mp h
      rw [min_eq_left hi_le]
      ring
  have hsum_ψ : ∀ u : ℕ+ → ℝ, (∀ i, 0 ≤ u i) → FiniteMass u →
      Summable (fun i : ℕ+ ↦ ψ i * u i) := fun u hu_nn hu_m ↦
    Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hu_nn i))
      (fun i ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (hu_nn i)) hu_m
  rw [hdecomp (fun i ↦ ω i s) (fun i ↦ hω.nonneg i s hs) hs_mass,
    hdecomp ωIn hω.initial_nonneg hMass]
  refine le_of_tendsto_of_tendsto'
    (tendsto_sum_Icc_pnat (hsum_ψ (fun i ↦ ω i s) (fun i ↦ hω.nonneg i s hs) hs_mass))
    (tendsto_sum_Icc_pnat (hsum_ψ ωIn hω.initial_nonneg hMass)) fun N ↦ ?_
  have hweak := hω.partial_sum_eq hΛ ψ N hs
  have hint :
      ∫ τ in (0 : ℝ)..s,
        ((∑ i ∈ Finset.Ico (1 : ℕ+) N, ∑ j ∈ Finset.Icc (1 : ℕ+) i,
            fluxCoeff ψ i j * Λ i j * ω i τ * ω j τ) -
          ψ N * mergeLossSum Λ (fun k ↦ ω k τ) N -
          ∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i *
            (∑' j : ℕ+, if N ≤ j then Λ i j * ω i τ * ω j τ else 0)) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hs]
    exact setIntegral_nonpos measurableSet_Ioc fun τ hτ ↦
      partial_sum_rhs_nonpos_of_min hΛ hω a₀ N (le_of_lt hτ.1)
  have hdiff :
      (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ω i s) -
        (∑ i ∈ Finset.Icc (1 : ℕ+) N, ψ i * ωIn i) ≤ 0 := by
    rw [hweak]
    exact hint
  exact sub_nonpos.mp hdiff

/-- **Theorem 3.2 (Main Finite-Time Gelation Theorem)**: under $\Delta(a) > 0$ for all
$a \ge a_0$, $\ell := \sum_{a=a_0}^\infty \Delta(a)^{-1/2} < \infty$, $M_1^{\mathrm{in}} < \infty$,
and $\mu_0 := \sum_{i=a_0+1}^\infty (i - a_0)\,\omega_i^{\mathrm{in}} > 0$, gelation occurs in
finite time and
$$
  T_{\mathrm{gel}} \le \frac{2\ell^2 \left(\frac{r}{r-1}\right)^2 M_1^{\mathrm{in}}}{\mu_0^2}.
$$ -/
theorem finite_time_gelation_and_bound {Λ : ℕ+ → ℕ+ → ℝ} {ωIn : ℕ+ → ℝ} {ω : ℕ+ → ℝ → ℝ}
    (hΛ : IsSymmetricNonnegKernel Λ) (hω : IsSolution Λ ωIn ω) (hMass : FiniteMass ωIn)
    (a₀ : ℕ+) {r : ℝ} (hr : 1 < r)
    (hDeltaPos : ∀ a : ℕ+, a₀ ≤ a → 0 < blockIntensity Λ r a)
    (hEll : Summable (fun a : ℕ+ ↦ if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0))
    (hMuPos : 0 < ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0) :
    let ell := ∑' a : ℕ+, if a₀ ≤ a then (blockIntensity Λ r a) ^ (-(1 / 2 : ℝ)) else 0
    let mu0 := ∑' i : ℕ+, if a₀ < i then (((i : ℕ) : ℝ) - (a₀ : ℕ)) * ωIn i else 0
    GelationOccurs ωIn ω ∧
      gelationTime ωIn ω ≤ 2 * ell ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn / mu0 ^ 2 := by
  intro ell mu0
  let C : ℝ := 2 * (r / (r - 1)) ^ 2 * ell ^ 2 * totalMass ωIn
  have hC_nn : 0 ≤ C := by
    have hell_nn : 0 ≤ ell := tsum_nonneg fun a ↦ by
      split_ifs with ha
      · exact Real.rpow_nonneg (le_of_lt (hDeltaPos a ha)) _
      · exact le_rfl
    have hM_nn : 0 ≤ totalMass ωIn :=
      tsum_nonneg fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hω.initial_nonneg i)
    positivity
  have hmu0_sq_pos : 0 < mu0 ^ 2 := sq_pos_of_pos hMuPos
  have hbound_of_no_gel : ∀ {T : ℝ}, 0 ≤ T →
      (∀ s ∈ Set.Ico 0 T, totalMass ωIn ≤ totalMass (fun i ↦ ω i s)) →
      T * mu0 ^ 2 ≤ C := by
    intro T hT hno
    have h1 := integrated_tail_mass_sq_bound hΛ hω hMass a₀ hr hDeltaPos hEll hT
    have h2 : T * mu0 ^ 2 ≤
        ∫ s in (0 : ℝ)..T, (tailMass a₀ (fun i ↦ ω i s)) ^ 2 := by
      have hconst : ∫ _ in (0 : ℝ)..T, mu0 ^ 2 = T * mu0 ^ 2 := by simp [sub_zero]
      rw [← hconst, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_ae_restrict
        (integrableOn_const (by simp))
        (IntegrableOn.mono_set (integrable_tailMass_sq hΛ hω hMass a₀ hT) Set.Ioo_subset_Ioc_self)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hmass_ge := hno s ⟨le_of_lt hs.1, hs.2⟩
      have hsub := totalMass_sub_tailMass_le_initial hΛ hω hMass a₀ (le_of_lt hs.1)
      have hmu_eq : tailMass a₀ ωIn = mu0 := rfl
      have htail_ge : mu0 ≤ tailMass a₀ (fun i ↦ ω i s) := by linarith
      exact pow_le_pow_left₀ (le_of_lt hMuPos) htail_ge 2
    exact le_trans h2 h1
  have hGel : GelationOccurs ωIn ω := by
    by_contra hnotGel
    rw [gelationOccurs_iff, Set.not_nonempty_iff_eq_empty] at hnotGel
    let T : ℝ := (C + 1) / mu0 ^ 2
    have hT_pos : 0 < T := div_pos (by linarith) hmu0_sq_pos
    have hno : ∀ s ∈ Set.Ico 0 T, totalMass ωIn ≤ totalMass (fun i ↦ ω i s) := by
      intro s hs
      by_contra hlt
      push Not at hlt
      have hmem : s ∈ gelationSet ωIn ω := ⟨hs.1, hlt⟩
      rw [hnotGel] at hmem
      exact Set.notMem_empty s hmem
    have hbad := hbound_of_no_gel (le_of_lt hT_pos) hno
    have hTMu : T * mu0 ^ 2 = C + 1 := div_mul_cancel₀ _ (ne_of_gt hmu0_sq_pos)
    linarith
  refine ⟨hGel, ?_⟩
  have hno_gel : ∀ s ∈ Set.Ico 0 (gelationTime ωIn ω),
      totalMass ωIn ≤ totalMass (fun i ↦ ω i s) := by
    intro s hs
    by_contra hlt
    push Not at hlt
    linarith [hs.2, gelationTime_le_of_mem ⟨hs.1, hlt⟩]
  rw [le_div_iff₀ hmu0_sq_pos]
  calc gelationTime ωIn ω * mu0 ^ 2
      ≤ C := hbound_of_no_gel (gelationTime_nonneg ωIn ω) hno_gel
    _ = 2 * ell ^ 2 * (r / (r - 1)) ^ 2 * totalMass ωIn := by
        dsimp only [C]
        ring

end Papers.arxiv_2607_26167
