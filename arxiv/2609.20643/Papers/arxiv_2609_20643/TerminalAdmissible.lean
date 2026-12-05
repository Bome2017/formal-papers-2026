module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.Linearization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Admissible Terminal Partitions, Transverse Doubling, and Rectangular Localization

This module formalizes Definition `def:terminal-admissible` and Sections 2.7–2.8
(`20_terminal_geometry_RGM-EN.tex`) of `arXiv:2609.20643`:

- `OrderedCapPartition` and `AdmissibleTerminalPartition` (Definition `def:terminal-admissible`).
- `AdmissibleTerminalPartition.terminal_rectangle_curve` (Lemma `lem:terminal-rectangle-curve`).
- `ConvexPlanarCurve.RotatedGraphChart.qPhi_asymp_doubling` (Lemma `lem:q-separation-doubling`).
- `ConvexPlanarCurve.RotatedGraphChart.near_diagonal_few_caps` (Lemma `lem:near-diagonal-few-caps`).

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Monotone Telescoping Helper and Curve Parameter-Domain Helpers -/

/-- Monotone telescoping upper bound on a subset of `Finset.range n`. -/
lemma sum_sub_le_of_monotone_range {g : ℕ → ℝ} {n : ℕ}
    (hg : ∀ k < n, g k ≤ g (k + 1)) {S : Finset ℕ} (hS : S ⊆ Finset.range n)
    {A B : ℝ} (hAB : A ≤ B) (hbounds : ∀ k ∈ S, A ≤ g k ∧ g (k + 1) ≤ B) :
    ∑ k ∈ S, (g (k + 1) - g k) ≤ B - A := by
  by_cases hne : S.Nonempty
  · set k₀ := S.min' hne
    set k₁ := S.max' hne
    have hk₀_mem : k₀ ∈ S := S.min'_mem hne
    have hk₁_mem : k₁ ∈ S := S.max'_mem hne
    have hk₀_le_k₁ : k₀ ≤ k₁ := S.min'_le k₁ hk₁_mem
    have hk₁_lt : k₁ < n := Finset.mem_range.mp (hS hk₁_mem)
    have hsub : S ⊆ Finset.Ico k₀ (k₁ + 1) := fun k hk ↦
      Finset.mem_Ico.mpr ⟨S.min'_le k hk, Nat.lt_succ_of_le (S.le_max' k hk)⟩
    have hnn : ∀ k ∈ Finset.Ico k₀ (k₁ + 1), k ∉ S → 0 ≤ g (k + 1) - g k := fun k hk _ ↦
      sub_nonneg.mpr (hg k (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hk₁_lt))
    calc ∑ k ∈ S, (g (k + 1) - g k)
        ≤ ∑ k ∈ Finset.Ico k₀ (k₁ + 1), (g (k + 1) - g k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
      _ = g (k₁ + 1) - g k₀ := Finset.sum_Ico_sub g (Nat.le_succ_of_le hk₀_le_k₁)
      _ ≤ B - A := sub_le_sub (hbounds k₁ hk₁_mem).2 (hbounds k₀ hk₀_mem).1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact sub_nonneg.mpr hAB

namespace ConvexPlanarCurve

private lemma angle_shift_int_ta (Γ : ConvexPlanarCurve) (hc : Γ.isClosed = true)
    (k : ℤ) (u : ℝ) :
    Γ.angle (u + (k : ℝ) * Γ.length) = Γ.angle u + (k : ℝ) * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : u + (((n : ℤ) + 1 : ℤ) : ℝ) * Γ.length =
        (u + ((n : ℤ) : ℝ) * Γ.length) + Γ.length := by push_cast; ring
    rw [hstep, Γ.periodic_angle hc, ih]; push_cast; ring
  | pred n ih =>
    have h1 := Γ.periodic_angle hc (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length)
    have h2 : u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length + Γ.length =
        u + ((-(n : ℤ) : ℤ) : ℝ) * Γ.length := by push_cast; ring
    rw [h2, ih] at h1; push_cast at h1 ⊢; linarith

private lemma pos_shift_int_ta (Γ : ConvexPlanarCurve) (hc : Γ.isClosed = true)
    (k : ℤ) (u : ℝ) :
    Γ.pos (u + (k : ℝ) * Γ.length) = Γ.pos u := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : u + (((n : ℤ) + 1 : ℤ) : ℝ) * Γ.length =
        (u + ((n : ℤ) : ℝ) * Γ.length) + Γ.length := by push_cast; ring
    rw [hstep, Γ.periodic_pos hc, ih]
  | pred n ih =>
    have h1 := Γ.periodic_pos hc (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length)
    have h2 : u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length + Γ.length =
        u + ((-(n : ℤ) : ℤ) : ℝ) * Γ.length := by push_cast; ring
    rw [h2, ih] at h1; exact h1.symm

/-- Every parameter in `Γ.paramDomain` maps into `Γ.carrier`. -/
lemma pos_mem_carrier_of_paramDomain (Γ : ConvexPlanarCurve) {t : ℝ} (ht : t ∈ Γ.paramDomain) :
    Γ.pos t ∈ Γ.carrier := by
  by_cases hc : Γ.isClosed = true
  · set q : ℤ := ⌊t / Γ.length⌋
    set t₀ := t - (q : ℝ) * Γ.length
    have ht₀ : t₀ ∈ Set.Icc 0 Γ.length := ⟨by
      have := (le_div_iff₀ Γ.length_pos).mp (Int.floor_le (t / Γ.length)); linarith,
      by have := (div_lt_iff₀ Γ.length_pos).mp (Int.lt_floor_add_one (t / Γ.length)); linarith⟩
    have hpos : Γ.pos t = Γ.pos t₀ := by
      have h := Γ.pos_shift_int_ta hc q t₀
      rwa [show t₀ + (q : ℝ) * Γ.length = t by dsimp [t₀]; ring] at h
    rw [hpos, carrier_def]
    exact ⟨t₀, ht₀, rfl⟩
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    have htI : t ∈ Set.Icc 0 Γ.length := by simpa [paramDomain_def, hcf] using ht
    rw [carrier_def]
    exact ⟨t, htI, rfl⟩

/-- `Γ.gaussMap (Γ.pos t) = Γ.normal t` for all `t ∈ Γ.paramDomain`. -/
lemma gaussMap_pos_paramDomain (Γ : ConvexPlanarCurve) {t : ℝ} (ht : t ∈ Γ.paramDomain) :
    Γ.gaussMap (Γ.pos t) = Γ.normal t := by
  by_cases hc : Γ.isClosed = true
  · set q : ℤ := ⌊t / Γ.length⌋
    set t₀ := t - (q : ℝ) * Γ.length
    have ht₀ : t₀ ∈ Set.Icc 0 Γ.length := ⟨by
      have := (le_div_iff₀ Γ.length_pos).mp (Int.floor_le (t / Γ.length)); linarith,
      by have := (div_lt_iff₀ Γ.length_pos).mp (Int.lt_floor_add_one (t / Γ.length)); linarith⟩
    have hp : Γ.pos t = Γ.pos t₀ := by
      have h := Γ.pos_shift_int_ta hc q t₀
      rwa [show t₀ + (q : ℝ) * Γ.length = t by dsimp [t₀]; ring] at h
    have ha : Γ.angle t = Γ.angle t₀ + (q : ℝ) * (2 * Real.pi) := by
      have h := Γ.angle_shift_int_ta hc q t₀
      rwa [show t₀ + (q : ℝ) * Γ.length = t by dsimp [t₀]; ring] at h
    rw [hp, Γ.gaussMap_pos ht₀, normal_def, normal_def, normalVec_def, normalVec_def, ha,
      Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    exact Γ.gaussMap_pos (by simpa [paramDomain_def, hcf] using ht)

/-- On `Γ.paramDomain`, intrinsic distance between `Γ.pos s` and `Γ.pos t` is bounded by
`|s - t|`. -/
lemma intrinsicDist_pos_le_abs (Γ : ConvexPlanarCurve) {s t : ℝ}
    (hs : s ∈ Γ.paramDomain) (ht : t ∈ Γ.paramDomain) :
    Γ.intrinsicDist (Γ.pos s) (Γ.pos t) ≤ |s - t| := by
  by_cases hc : Γ.isClosed = true
  · set qs : ℤ := ⌊s / Γ.length⌋
    set s₀ := s - (qs : ℝ) * Γ.length
    set qt : ℤ := ⌊t / Γ.length⌋
    set t₀ := t - (qt : ℝ) * Γ.length
    have hs₀ : s₀ ∈ Set.Icc 0 Γ.length := ⟨by
      have := (le_div_iff₀ Γ.length_pos).mp (Int.floor_le (s / Γ.length)); linarith,
      by have := (div_lt_iff₀ Γ.length_pos).mp (Int.lt_floor_add_one (s / Γ.length)); linarith⟩
    have ht₀ : t₀ ∈ Set.Icc 0 Γ.length := ⟨by
      have := (le_div_iff₀ Γ.length_pos).mp (Int.floor_le (t / Γ.length)); linarith,
      by have := (div_lt_iff₀ Γ.length_pos).mp (Int.lt_floor_add_one (t / Γ.length)); linarith⟩
    have hps : Γ.pos s = Γ.pos s₀ := by
      have h := Γ.pos_shift_int_ta hc qs s₀
      rwa [show s₀ + (qs : ℝ) * Γ.length = s by dsimp [s₀]; ring] at h
    have hpt : Γ.pos t = Γ.pos t₀ := by
      have h := Γ.pos_shift_int_ta hc qt t₀
      rwa [show t₀ + (qt : ℝ) * Γ.length = t by dsimp [t₀]; ring] at h
    have hshift_l : ∀ (k : ℤ) (u v : ℝ),
        Γ.paramDist (u + (k : ℝ) * Γ.length) v = Γ.paramDist u v := fun k u v ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [show u + (((m : ℤ) + 1 : ℤ) : ℝ) * Γ.length =
          (u + ((m : ℤ) : ℝ) * Γ.length) + Γ.length by push_cast; ring,
          Γ.paramDist_add_length_left hc, ih]
      | pred m ih =>
        have h1 := Γ.paramDist_add_length_left hc (u + ((-(m : ℤ) - 1 : ℤ) : ℝ) * Γ.length) v
        rw [show u + ((-(m : ℤ) - 1 : ℤ) : ℝ) * Γ.length + Γ.length =
          u + ((-(m : ℤ) : ℤ) : ℝ) * Γ.length by push_cast; ring, ih] at h1
        exact h1.symm
    have hpd : Γ.paramDist s₀ t₀ = Γ.paramDist s t := by
      have h1 := hshift_l qs s₀ t₀
      rw [show s₀ + (qs : ℝ) * Γ.length = s by dsimp [s₀]; ring] at h1
      have h2 := hshift_l qt t₀ s
      rw [show t₀ + (qt : ℝ) * Γ.length = t by dsimp [t₀]; ring, Γ.paramDist_comm t s,
        Γ.paramDist_comm t₀ s] at h2
      exact h1.symm.trans h2.symm
    rw [hps, hpt, Γ.intrinsicDist_pos hs₀ ht₀, hpd]
    exact Γ.paramDist_le_abs s t
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    have hsI : s ∈ Set.Icc 0 Γ.length := by simpa [paramDomain_def, hcf] using hs
    have htI : t ∈ Set.Icc 0 Γ.length := by simpa [paramDomain_def, hcf] using ht
    rw [Γ.intrinsicDist_pos hsI htI]
    exact Γ.paramDist_le_abs s t

/-- Centered midpoint ball turning measure identity on `Γ.paramDomain`. -/
lemma turningMeasure_ball_midpoint_paramDomain (Γ : ConvexPlanarCurve) {a b : ℝ}
    (hsub : Set.Icc a b ⊆ Γ.paramDomain) (hab : a ≤ b)
    (hlen : b - a ≤ 8 * Γ.structuralRadius) :
    Γ.pos ((a + b) / 2) ∈ Γ.carrier ∧
      (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos ((a + b) / 2)) ((b - a) / 2))).toReal =
        Γ.angle b - Γ.angle a := by
  set y := (a + b) / 2
  set ρ := (b - a) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ4 : ρ ≤ 4 * Γ.structuralRadius := by dsimp [ρ]; linarith
  by_cases hc : Γ.isClosed = true
  · set q : ℤ := ⌊y / Γ.length⌋
    set t₀ := y - (q : ℝ) * Γ.length
    have ht₀ : t₀ ∈ Set.Icc 0 Γ.length := ⟨by
      have := (le_div_iff₀ Γ.length_pos).mp (Int.floor_le (y / Γ.length)); linarith,
      by have := (div_lt_iff₀ Γ.length_pos).mp (Int.lt_floor_add_one (y / Γ.length)); linarith⟩
    have hpos_eq : Γ.pos y = Γ.pos t₀ := by
      have h := Γ.pos_shift_int_ta hc q t₀
      rwa [show t₀ + (q : ℝ) * Γ.length = y by dsimp [t₀]; ring] at h
    refine ⟨by rw [hpos_eq, carrier_def]; exact ⟨t₀, ht₀, rfl⟩, ?_⟩
    rw [hpos_eq, Γ.turningMeasure_intrinsicBall_toReal_eq ht₀ hρ0 hρ4]
    simp only [hc, ↓reduceIte]
    have hsh : ∀ u, Γ.angle (u - (q : ℝ) * Γ.length) =
        Γ.angle u - (q : ℝ) * (2 * Real.pi) := fun u ↦ by
      have h := Γ.angle_shift_int_ta hc (-q) u
      push_cast at h
      rw [show u - (q : ℝ) * Γ.length = u + -(q : ℝ) * Γ.length by ring, h]; ring
    rw [show t₀ + ρ = b - (q : ℝ) * Γ.length by dsimp [t₀, y, ρ]; ring,
      show t₀ - ρ = a - (q : ℝ) * Γ.length by dsimp [t₀, y, ρ]; ring, hsh b, hsh a]; ring
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    have habI : Set.Icc a b ⊆ Set.Icc 0 Γ.length := by simpa [paramDomain_def, hcf] using hsub
    have hy : y ∈ Set.Icc 0 Γ.length := habI ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
    have ha0 : 0 ≤ a := (habI ⟨le_rfl, hab⟩).1
    have hbL : b ≤ Γ.length := (habI ⟨hab, le_rfl⟩).2
    refine ⟨by rw [carrier_def]; exact ⟨y, hy, rfl⟩, ?_⟩
    rw [Γ.turningMeasure_intrinsicBall_toReal_eq hy hρ0 hρ4]
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    rw [show y + ρ = b by dsimp [y, ρ]; ring, show y - ρ = a by dsimp [y, ρ]; ring,
      min_eq_right hbL, max_eq_right ha0]

end ConvexPlanarCurve

/-! ### 2. Ordered Cap Partitions and Admissible Terminal Partitions (`def:terminal-admissible`) -/

/-- An ordered partition $\mathcal{P} = \{I_j\}_{j < n}$ of a compact arc-length interval
$[a_0, b_0]$ into $n \ge 1$ consecutive subintervals with reference points $t_j \in I_j$. -/
structure OrderedCapPartition (a₀ b₀ : ℝ) where
  /-- Number of caps $n \ge 1$. -/
  n : ℕ
  /-- Nontriviality $0 < n$. -/
  n_pos : 0 < n
  /-- Increasing knot sequence $e_0 = a_0 < e_1 < \dots < e_n = b_0$. -/
  knot : ℕ → ℝ
  /-- Left endpoint $e_0 = a_0$. -/
  knot_zero : knot 0 = a₀
  /-- Right endpoint $e_n = b_0$. -/
  knot_last : knot n = b₀
  /-- Strict monotonicity $e_j < e_{j + 1}$ for $0 \le j < n$. -/
  knot_strictMono : ∀ j < n, knot j < knot (j + 1)
  /-- Reference parameter $t_j \in [e_j, e_{j + 1}]$ for each cap $j < n$. -/
  rep : ℕ → ℝ
  /-- Membership $t_j \in [e_j, e_{j + 1}]$ for $j < n$. -/
  rep_mem : ∀ j < n, rep j ∈ Set.Icc (knot j) (knot (j + 1))

namespace OrderedCapPartition

variable {a₀ b₀ : ℝ}

/-- Closed cap interval $[e_j, e_{j + 1}]$. -/
def capIcc (P : OrderedCapPartition a₀ b₀) (j : ℕ) : Set ℝ :=
  Set.Icc (P.knot j) (P.knot (j + 1))

/-- Definitional unfolding of `capIcc`. -/
lemma capIcc_def (P : OrderedCapPartition a₀ b₀) (j : ℕ) :
    P.capIcc j = Set.Icc (P.knot j) (P.knot (j + 1)) := by rfl

/-- Pairwise-disjoint cap cell (`[e_j, e_{j + 1})` for `j + 1 < n`, `[e_j, e_{j + 1}]`
at `j = n - 1`). -/
def cap (P : OrderedCapPartition a₀ b₀) (j : ℕ) : Set ℝ :=
  if j + 1 < P.n then Set.Ico (P.knot j) (P.knot (j + 1))
  else Set.Icc (P.knot j) (P.knot (j + 1))

/-- Definitional unfolding of `cap`. -/
lemma cap_def (P : OrderedCapPartition a₀ b₀) (j : ℕ) :
    P.cap j = if j + 1 < P.n then Set.Ico (P.knot j) (P.knot (j + 1))
      else Set.Icc (P.knot j) (P.knot (j + 1)) := by rfl

/-- Cap arc-length $|I_j| = e_{j + 1} - e_j$. -/
def capLen (P : OrderedCapPartition a₀ b₀) (j : ℕ) : ℝ := P.knot (j + 1) - P.knot j

/-- Definitional unfolding of `capLen`. -/
lemma capLen_def (P : OrderedCapPartition a₀ b₀) (j : ℕ) :
    P.capLen j = P.knot (j + 1) - P.knot j := by rfl

/-- Normal-image diameter $\alpha_j = \mathrm{diam}\, \mathcal{N}(I_j)$. -/
noncomputable def alpha (P : OrderedCapPartition a₀ b₀) (Γ : ConvexPlanarCurve) (j : ℕ) : ℝ :=
  Metric.diam (Γ.normal '' P.capIcc j)

/-- Definitional unfolding of `alpha`. -/
lemma alpha_def (P : OrderedCapPartition a₀ b₀) (Γ : ConvexPlanarCurve) (j : ℕ) :
    P.alpha Γ j = Metric.diam (Γ.normal '' P.capIcc j) := by rfl

/-- Terminal angular cutoff $\rho_j = \rho_R(\gamma(t_j))$ at the cap reference point. -/
noncomputable def rho (P : OrderedCapPartition a₀ b₀) (Γ : ConvexPlanarCurve) (R : ℝ)
    (j : ℕ) : ℝ :=
  Γ.terminalCutoff R (Γ.pos (P.rep j))

/-- Definitional unfolding of `rho`. -/
lemma rho_def (P : OrderedCapPartition a₀ b₀) (Γ : ConvexPlanarCurve) (R : ℝ) (j : ℕ) :
    P.rho Γ R j = Γ.terminalCutoff R (Γ.pos (P.rep j)) := by rfl

/-- Truncated enlarged interval $I_j^{[A]} = [a_0, b_0] \cap \{t : |t - t_j| \le A |I_j|\}$. -/
def enlarged (P : OrderedCapPartition a₀ b₀) (j : ℕ) (A : ℝ) : Set ℝ :=
  Set.Icc a₀ b₀ ∩ {t | |t - P.rep j| ≤ A * P.capLen j}

/-- Definitional unfolding of `enlarged`. -/
lemma enlarged_def (P : OrderedCapPartition a₀ b₀) (j : ℕ) (A : ℝ) :
    P.enlarged j A = Set.Icc a₀ b₀ ∩ {t | |t - P.rep j| ≤ A * P.capLen j} := by rfl

/-- Finset of cap indices `k < P.n` whose closed cap meets `P.enlarged j A`. -/
noncomputable def enlargedCapSet (P : OrderedCapPartition a₀ b₀) (j : ℕ) (A : ℝ) : Finset ℕ :=
  @Finset.filter _ (fun k ↦ (P.capIcc k ∩ P.enlarged j A).Nonempty)
    (fun _ ↦ Classical.propDecidable _) (Finset.range P.n)

/-- Membership characterization for `enlargedCapSet`. -/
lemma mem_enlargedCapSet (P : OrderedCapPartition a₀ b₀) (j : ℕ) (A : ℝ) (k : ℕ) :
    k ∈ P.enlargedCapSet j A ↔ k < P.n ∧ (P.capIcc k ∩ P.enlarged j A).Nonempty := by
  classical
  change k ∈ (Finset.range P.n).filter (fun m ↦ (P.capIcc m ∩ P.enlarged j A).Nonempty) ↔ _
  rw [Finset.mem_filter, Finset.mem_range]

lemma knot_mono_on (P : OrderedCapPartition a₀ b₀) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.n) :
    P.knot i ≤ P.knot j := by
  induction j with
  | zero =>
    rcases Nat.eq_zero_of_le_zero hij with rfl
    exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hj)).trans
        (P.knot_strictMono m (Nat.lt_of_succ_le hj)).le

lemma knot_strictMono_on (P : OrderedCapPartition a₀ b₀) {i j : ℕ} (hij : i < j)
    (hj : j ≤ P.n) : P.knot i < P.knot j := by
  have hjpos : 0 < j := lt_of_le_of_lt (Nat.zero_le i) hij
  have hm : j - 1 < P.n := lt_of_lt_of_le (Nat.pred_lt hjpos.ne') hj
  have h1 : P.knot i ≤ P.knot (j - 1) :=
    P.knot_mono_on (Nat.le_pred_of_lt hij) hm.le
  have h2 := P.knot_strictMono (j - 1) hm
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hjpos)] at h2
  exact lt_of_le_of_lt h1 h2

lemma lt_endpoints (P : OrderedCapPartition a₀ b₀) : a₀ < b₀ := by
  have h := P.knot_strictMono_on P.n_pos le_rfl
  rwa [P.knot_zero, P.knot_last] at h

lemma capLen_pos (P : OrderedCapPartition a₀ b₀) {j : ℕ} (hj : j < P.n) : 0 < P.capLen j := by
  rw [capLen_def]
  exact sub_pos.mpr (P.knot_strictMono j hj)

lemma cap_subset_capIcc (P : OrderedCapPartition a₀ b₀) (j : ℕ) : P.cap j ⊆ P.capIcc j := by
  rw [cap_def, capIcc_def]
  split_ifs
  · exact Set.Ico_subset_Icc_self
  · exact Subset.rfl

lemma capIcc_subset_Icc (P : OrderedCapPartition a₀ b₀) {j : ℕ} (hj : j < P.n) :
    P.capIcc j ⊆ Set.Icc a₀ b₀ := by
  rw [capIcc_def]
  have h1 : a₀ ≤ P.knot j := P.knot_zero.symm.le.trans (P.knot_mono_on (Nat.zero_le j) hj.le)
  have h2 : P.knot (j + 1) ≤ b₀ :=
    (P.knot_mono_on (Nat.succ_le_of_lt hj) le_rfl).trans P.knot_last.le
  exact Set.Icc_subset_Icc h1 h2

lemma cap_subset_Icc (P : OrderedCapPartition a₀ b₀) {j : ℕ} (hj : j < P.n) :
    P.cap j ⊆ Set.Icc a₀ b₀ :=
  (P.cap_subset_capIcc j).trans (P.capIcc_subset_Icc hj)

lemma measurableSet_capIcc (P : OrderedCapPartition a₀ b₀) (j : ℕ) :
    MeasurableSet (P.capIcc j) := by
  rw [capIcc_def]; exact measurableSet_Icc

lemma measurableSet_cap (P : OrderedCapPartition a₀ b₀) (j : ℕ) : MeasurableSet (P.cap j) := by
  rw [cap_def]
  split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Icc

lemma cap_ae_eq_capIcc (P : OrderedCapPartition a₀ b₀) (j : ℕ) :
    P.cap j =ᵐ[volume] P.capIcc j := by
  rw [cap_def, capIcc_def]
  split_ifs
  · exact Ico_ae_eq_Icc
  · exact Filter.Eventually.of_forall fun _ ↦ Iff.rfl

lemma pairwiseDisjoint_cap (P : OrderedCapPartition a₀ b₀) :
    (↑(Finset.range P.n) : Set ℕ).PairwiseDisjoint P.cap := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  change Disjoint (P.cap i) (P.cap j)
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_left]
  intro t hti htj
  have hi1 : i + 1 < P.n := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) hj
  rw [cap_def] at hti
  simp only [hi1, ↓reduceIte, Set.mem_Ico] at hti
  have htj' : t ∈ P.capIcc j := P.cap_subset_capIcc j htj
  rw [capIcc_def, Set.mem_Icc] at htj'
  have hle : P.knot (i + 1) ≤ P.knot j := P.knot_mono_on (Nat.succ_le_of_lt hlt) hj.le
  linarith

lemma biUnion_cap (P : OrderedCapPartition a₀ b₀) :
    (⋃ j ∈ Finset.range P.n, P.cap j) = Set.Icc a₀ b₀ := by
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun j hj ↦ ?_
    exact P.cap_subset_Icc (Finset.mem_range.mp hj)
  · intro t ht
    let S := (Finset.range P.n).filter fun j ↦ P.knot j ≤ t
    have h0_mem : 0 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr P.n_pos, P.knot_zero.symm ▸ ht.1⟩
    set j := S.max' ⟨0, h0_mem⟩
    have hj_mem : j ∈ S := S.max'_mem ⟨0, h0_mem⟩
    have hj_lt : j < P.n := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hj_le : P.knot j ≤ t := (Finset.mem_filter.mp hj_mem).2
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    rw [cap_def]
    split_ifs with hj1
    · refine ⟨hj_le, ?_⟩
      by_contra hge
      rw [not_lt] at hge
      have hmem1 : j + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1, hge⟩
      have := S.le_max' (j + 1) hmem1
      omega
    · have hjeq : j + 1 = P.n := by omega
      exact ⟨hj_le, hjeq.symm ▸ P.knot_last.symm ▸ ht.2⟩

lemma sum_capLen (P : OrderedCapPartition a₀ b₀) :
    ∑ j ∈ Finset.range P.n, P.capLen j = b₀ - a₀ := by
  simp_rw [capLen_def]
  rw [Finset.sum_range_sub, P.knot_last, P.knot_zero]

lemma ordered_of_lt (P : OrderedCapPartition a₀ b₀) {i j : ℕ} (hij : i < j) (hj : j < P.n)
    {u v : ℝ} (hu : u ∈ P.capIcc i) (hv : v ∈ P.capIcc j) : u ≤ v := by
  rw [capIcc_def] at hu hv
  exact hu.2.trans ((P.knot_mono_on (Nat.succ_le_of_lt hij) hj.le).trans hv.1)

end OrderedCapPartition

/-- Definition `def:terminal-admissible`: an admissible family of terminal partitions
$\{\mathcal{P}_R\}_{R \ge 1}$ on an arc-length convex chart interval $[a_0, b_0]$ of $\Gamma$. -/
structure AdmissibleTerminalPartition (Γ : ConvexPlanarCurve) (a₀ b₀ : ℝ)
    (P : ℝ → OrderedCapPartition a₀ b₀) where
  /-- The chart interval lies inside `Γ.paramDomain`. -/
  sub_domain : Set.Icc a₀ b₀ ⊆ Γ.paramDomain
  /-- Total turning across `[a₀, b₀]` is at most `π / 4`. -/
  angle_range : Γ.angle b₀ - Γ.angle a₀ ≤ Real.pi / 4
  /-- Index-adjacency neighbor threshold $n_{\mathrm{nb}} \ge 3$. -/
  n_nb : ℕ
  /-- At least two intermediate caps separate non-neighbors (`n_nb ≥ 3`). -/
  three_le_nb : 3 ≤ n_nb
  /-- Lower terminal-product constant. -/
  c_prod : ℝ
  /-- Upper terminal-product constant. -/
  C_prod : ℝ
  /-- Consecutive-cap comparability factor. -/
  C_adj : ℝ
  /-- Angular-separation constant for non-neighboring caps. -/
  c_sep : ℝ
  c_prod_pos : 0 < c_prod
  C_prod_pos : 0 < C_prod
  one_le_adj : 1 ≤ C_adj
  c_sep_pos : 0 < c_sep
  /-- Property (1): $|I_j| \alpha_j \asymp R^{-1}$ for every cap. -/
  terminal_prod : ∀ {R : ℝ}, 1 ≤ R → ∀ j < (P R).n,
    c_prod * R⁻¹ ≤ (P R).capLen j * (P R).alpha Γ j ∧
      (P R).capLen j * (P R).alpha Γ j ≤ C_prod * R⁻¹
  /-- Property (2): consecutive caps have comparable lengths and angular widths. -/
  consecutive_comparable : ∀ {R : ℝ}, 1 ≤ R → ∀ j, j + 1 < (P R).n →
    (C_adj⁻¹ * (P R).capLen j ≤ (P R).capLen (j + 1) ∧
      (P R).capLen (j + 1) ≤ C_adj * (P R).capLen j) ∧
    (C_adj⁻¹ * (P R).alpha Γ j ≤ (P R).alpha Γ (j + 1) ∧
      (P R).alpha Γ (j + 1) ≤ C_adj * (P R).alpha Γ j)
  /-- Property (3): non-neighboring caps satisfy angular separation. -/
  angular_separation : ∀ {R : ℝ}, 1 ≤ R → ∀ i < (P R).n, ∀ j < (P R).n,
    n_nb < Int.natAbs ((i : ℤ) - (j : ℤ)) →
      ∀ u ∈ (P R).capIcc i, ∀ v ∈ (P R).capIcc j,
        c_sep * ((P R).alpha Γ i + (P R).alpha Γ j) ≤ ‖Γ.normal u - Γ.normal v‖
  /-- Property (4): for every $A \ge 1$, the truncated enlarged interval $I_j^{[A]}$ meets at
  most $N_{\mathrm{enl}}(A)$ caps, all of comparable length and angular width. -/
  local_enlargement : ∀ A : ℝ, 1 ≤ A →
    ∃ (N_enl : ℕ) (C_enl : ℝ), 1 ≤ C_enl ∧
      ∀ {R : ℝ}, 1 ≤ R → ∀ j < (P R).n,
        ((P R).enlargedCapSet j A).card ≤ N_enl ∧
        ∀ k < (P R).n, ((P R).capIcc k ∩ (P R).enlarged j A).Nonempty →
          (C_enl⁻¹ * (P R).capLen j ≤ (P R).capLen k ∧
            (P R).capLen k ≤ C_enl * (P R).capLen j) ∧
          (C_enl⁻¹ * (P R).alpha Γ j ≤ (P R).alpha Γ k ∧
            (P R).alpha Γ k ≤ C_enl * (P R).alpha Γ j)

namespace AdmissibleTerminalPartition

variable {Γ : ConvexPlanarCurve} {a₀ b₀ : ℝ} {P : ℝ → OrderedCapPartition a₀ b₀}

/-- Every cap of an admissible terminal partition has strictly positive angular width bounded
above by `π / 4`. -/
lemma alpha_bounds (adm : AdmissibleTerminalPartition Γ a₀ b₀ P) (R : ℝ)
    {j : ℕ} (hj : j < (P R).n) :
    0 < (P R).alpha Γ j ∧ (P R).alpha Γ j ≤ Real.pi / 4 := by
  have hab : a₀ < b₀ := (P R).lt_endpoints
  have hsub_j : (P R).capIcc j ⊆ Γ.paramDomain :=
    ((P R).capIcc_subset_Icc hj).trans adm.sub_domain
  have hlt_j : (P R).knot j < (P R).knot (j + 1) := (P R).knot_strictMono j hj
  have hmono := Γ.strictMonoOn_angle
  have hang_pos : 0 < Γ.angle ((P R).knot (j + 1)) - Γ.angle ((P R).knot j) :=
    sub_pos.mpr (hmono (hsub_j ⟨le_rfl, hlt_j.le⟩) (hsub_j ⟨hlt_j.le, le_rfl⟩) hlt_j)
  have hang_le : Γ.angle ((P R).knot (j + 1)) - Γ.angle ((P R).knot j) ≤ Real.pi / 4 := by
    have h1 : Γ.angle a₀ ≤ Γ.angle ((P R).knot j) :=
      hmono.monotoneOn (adm.sub_domain ⟨le_rfl, hab.le⟩)
        (hsub_j ⟨le_rfl, hlt_j.le⟩) (((P R).capIcc_subset_Icc hj ⟨le_rfl, hlt_j.le⟩).1)
    have h2 : Γ.angle ((P R).knot (j + 1)) ≤ Γ.angle b₀ :=
      hmono.monotoneOn (hsub_j ⟨hlt_j.le, le_rfl⟩)
        (adm.sub_domain ⟨hab.le, le_rfl⟩)
        (((P R).capIcc_subset_Icc hj ⟨hlt_j.le, le_rfl⟩).2)
    linarith [adm.angle_range]
  rw [OrderedCapPartition.alpha_def, OrderedCapPartition.capIcc_def]
  have hdiam := Γ.normal_diam_bounds hsub_j hlt_j.le (by linarith [Real.pi_pos])
  refine ⟨lt_of_lt_of_le (mul_pos (div_pos (by norm_num) Real.pi_pos) hang_pos) hdiam.1,
    hdiam.2.trans hang_le⟩

/-- Uniform lower bound `R⁻¹ ≲ |I_j|` on every cap of an admissible terminal partition. -/
lemma inv_R_le_capLen (adm : AdmissibleTerminalPartition Γ a₀ b₀ P) {R : ℝ} (hR : 1 ≤ R)
    {j : ℕ} (hj : j < (P R).n) :
    (4 * adm.c_prod / Real.pi) * R⁻¹ ≤ (P R).capLen j := by
  have hprod := (adm.terminal_prod hR j hj).1
  have halpha := (adm.alpha_bounds R hj).2
  have hlen_pos := (P R).capLen_pos hj
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : adm.c_prod * R⁻¹ ≤ (P R).capLen j * (Real.pi / 4) :=
    hprod.trans (mul_le_mul_of_nonneg_left halpha hlen_pos.le)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / Real.pi by positivity)
  calc (4 * adm.c_prod / Real.pi) * R⁻¹
      = (4 / Real.pi) * (adm.c_prod * R⁻¹) := by ring
    _ ≤ (4 / Real.pi) * ((P R).capLen j * (Real.pi / 4)) := h2
    _ = (P R).capLen j := by field_simp

/-- Each cap has at most `2 * n_nb + 1` index neighbors. -/
lemma card_neighbors_le (adm : AdmissibleTerminalPartition Γ a₀ b₀ P) (R : ℝ) (j : ℕ) :
    ((Finset.range (P R).n).filter
      (fun k : ℕ ↦ Int.natAbs ((j : ℤ) - (k : ℤ)) ≤ adm.n_nb)).card ≤ 2 * adm.n_nb + 1 := by
  have hsub : (Finset.range (P R).n).filter
      (fun k : ℕ ↦ Int.natAbs ((j : ℤ) - (k : ℤ)) ≤ adm.n_nb) ⊆
      Finset.Icc (j - adm.n_nb) (j + adm.n_nb) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_Icc]
    omega
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

/-- If cap `k` meets the truncated enlarged interval `I_j^{[A]}` (`A ≥ 1`), then `|j - k|` is
bounded by `N_enl`. -/
lemma natAbs_sub_le_of_enlarged (adm : AdmissibleTerminalPartition Γ a₀ b₀ P)
    {A : ℝ} (hA : 1 ≤ A) :
    ∃ N_enl : ℕ, ∀ {R : ℝ}, 1 ≤ R → ∀ j < (P R).n, ∀ k < (P R).n,
      ((P R).capIcc k ∩ (P R).enlarged j A).Nonempty →
        Int.natAbs ((j : ℤ) - (k : ℤ)) ≤ N_enl := by
  obtain ⟨N_enl, _, _, henl⟩ := adm.local_enlargement A hA
  refine ⟨N_enl, fun {R} hR j hj k hk hmeet ↦ ?_⟩
  rcases hmeet with ⟨u, hu_cap, hu_enl⟩
  rw [OrderedCapPartition.enlarged_def] at hu_enl
  rw [OrderedCapPartition.capIcc_def] at hu_cap
  have hrep_mem : (P R).rep j ∈ (P R).capIcc j := (P R).rep_mem j hj
  have hrep_Icc : (P R).rep j ∈ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc hj hrep_mem
  rw [OrderedCapPartition.capIcc_def] at hrep_mem
  have hlen_nn : 0 ≤ A * (P R).capLen j :=
    mul_nonneg (by linarith) ((P R).capLen_pos hj).le
  have hrep_enl : (P R).rep j ∈ (P R).enlarged j A := by
    rw [OrderedCapPartition.enlarged_def]
    exact ⟨hrep_Icc, by rw [Set.mem_ofPred_eq]; simp [hlen_nn]⟩
  have hconv : ∀ z : ℝ, min ((P R).rep j) u ≤ z → z ≤ max ((P R).rep j) u →
      z ∈ (P R).enlarged j A := by
    intro z hz1 hz2
    rw [OrderedCapPartition.enlarged_def]
    refine ⟨⟨le_trans (le_min hrep_Icc.1 hu_enl.1.1) hz1,
      hz2.trans (max_le hrep_Icc.2 hu_enl.1.2)⟩, ?_⟩
    have hu_abs : |u - (P R).rep j| ≤ A * (P R).capLen j := hu_enl.2
    rw [abs_le] at hu_abs
    rw [Set.mem_ofPred_eq, abs_le]
    rcases le_total ((P R).rep j) u with hle | hle
    · rw [min_eq_left hle] at hz1
      rw [max_eq_right hle] at hz2
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hle] at hz1
      rw [max_eq_left hle] at hz2
      exact ⟨by linarith, by linarith⟩
  have hIcc_sub : Finset.Icc (min j k) (max j k) ⊆ (P R).enlargedCapSet j A := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_lt : m < (P R).n := lt_of_le_of_lt hm.2 (max_lt hj hk)
    rw [OrderedCapPartition.mem_enlargedCapSet]
    refine ⟨hm_lt, ?_⟩
    rcases eq_or_ne j m with rfl | hjm_ne
    · exact ⟨(P R).rep j, (P R).rep_mem j hj, hrep_enl⟩
    · rcases le_total j k with hjk | hkj
      · rw [min_eq_left hjk, max_eq_right hjk] at hm
        have hjm : j < m := lt_of_le_of_ne hm.1 hjm_ne
        have h1 : (P R).rep j ≤ (P R).knot m :=
          hrep_mem.2.trans ((P R).knot_mono_on (Nat.succ_le_of_lt hjm) hm_lt.le)
        have h2 : (P R).knot m ≤ u :=
          ((P R).knot_mono_on hm.2 hk.le).trans hu_cap.1
        have hle_ru : (P R).rep j ≤ u := h1.trans h2
        refine ⟨(P R).knot m, ?_, hconv _ (by rwa [min_eq_left hle_ru])
          (by rwa [max_eq_right hle_ru])⟩
        rw [OrderedCapPartition.capIcc_def]
        exact ⟨le_rfl, ((P R).knot_strictMono m hm_lt).le⟩
      · rw [min_eq_right hkj, max_eq_left hkj] at hm
        have hmj_lt : m < j := lt_of_le_of_ne hm.2 hjm_ne.symm
        have h1 : u ≤ (P R).knot (m + 1) :=
          hu_cap.2.trans ((P R).knot_mono_on (Nat.add_le_add_right hm.1 1)
            ((Nat.succ_le_of_lt hmj_lt).trans hj.le))
        have h2 : (P R).knot (m + 1) ≤ (P R).rep j :=
          ((P R).knot_mono_on (Nat.succ_le_of_lt hmj_lt) hj.le).trans hrep_mem.1
        have hle_ur : u ≤ (P R).rep j := h1.trans h2
        refine ⟨(P R).knot (m + 1), ?_, hconv _ (by rwa [min_eq_right hle_ur])
          (by rwa [max_eq_left hle_ur])⟩
        rw [OrderedCapPartition.capIcc_def]
        exact ⟨((P R).knot_strictMono m hm_lt).le, le_rfl⟩
  have hcard := (Finset.card_le_card hIcc_sub).trans (henl hR j hj).1
  rw [Nat.card_Icc] at hcard
  omega

/-- Lemma `lem:terminal-rectangle-curve`: for any admissible terminal partition and any fixed
factor $A \ge 1$, there exist $C = C(\Gamma, D, A) \ge 1$, $N_{\mathrm{enl}}$, and
$C_{\mathrm{enl}} \ge 1$ such that for all $R \ge 1$ and every cap $I_j$:
1. $\gamma(I_j) + \overline{B}(0, A R^{-1}) \subseteq C \Pi(I_j, R^{-1})$;
2. the truncated enlarged interval $I_j^{(A)} = [a_0, b_0] \cap \{t : |t - t_j| \le C |I_j|\}$
   meets at most $N_{\mathrm{enl}}$ terminal caps, all with comparable length and angular width
   and at index distance at most $N_{\mathrm{enl}}$ from $j$. -/
theorem terminal_rectangle_curve (adm : AdmissibleTerminalPartition Γ a₀ b₀ P)
    {A : ℝ} (hA : 1 ≤ A) :
    ∃ (C : ℝ) (N_enl : ℕ) (C_enl : ℝ), 1 ≤ C ∧ 1 ≤ C_enl ∧
      ∀ {R : ℝ}, 1 ≤ R → ∀ j < (P R).n,
        (∀ t ∈ (P R).capIcc j, ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ ≤ A * R⁻¹ →
          Γ.pos t + e ∈
            Γ.tangentialRect ((P R).knot j) ((P R).knot (j + 1)) R⁻¹ C) ∧
        (((P R).enlargedCapSet j C).card ≤ N_enl ∧
        ∀ k < (P R).n, ((P R).capIcc k ∩ (P R).enlarged j C).Nonempty →
          Int.natAbs ((j : ℤ) - (k : ℤ)) ≤ N_enl ∧
          (C_enl⁻¹ * (P R).capLen j ≤ (P R).capLen k ∧
            (P R).capLen k ≤ C_enl * (P R).capLen j) ∧
          (C_enl⁻¹ * (P R).alpha Γ j ≤ (P R).alpha Γ k ∧
            (P R).alpha Γ k ≤ C_enl * (P R).alpha Γ j)) := by
  set C_len := Real.pi / (4 * adm.c_prod)
  have hC_len_pos : 0 < C_len := div_pos Real.pi_pos (mul_pos (by norm_num) adm.c_prod_pos)
  set C := max 1 (max (1 + A * C_len) (max 1 ((Real.pi / 4) * adm.C_prod) + A))
  have hC1 : 1 ≤ C := le_max_left _ _
  obtain ⟨N₁, C_enl, hC_enl1, henl⟩ := adm.local_enlargement C hC1
  obtain ⟨N₂, hdist_idx⟩ := adm.natAbs_sub_le_of_enlarged hC1
  refine ⟨C, max N₁ N₂, C_enl, hC1, hC_enl1, fun {R} hR j hj ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · intro t ht e he
    have hab₀ : a₀ < b₀ := (P R).lt_endpoints
    have hRpos : 0 < R := by linarith
    have hδ_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hRpos.le
    set a := (P R).knot j
    set b := (P R).knot (j + 1)
    set mid := (a + b) / 2
    have hab : a < b := (P R).knot_strictMono j hj
    have hsub : Set.Icc a b ⊆ Γ.paramDomain :=
      ((P R).capIcc_subset_Icc hj).trans adm.sub_domain
    have hmid : mid ∈ Set.Icc a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have ht_ab : t ∈ Set.Icc a b := by simpa [OrderedCapPartition.capIcc_def, a, b] using ht
    have hang_le : Γ.angle b - Γ.angle a ≤ Real.pi := by
      have hmono := Γ.strictMonoOn_angle.monotoneOn
      have h1 : Γ.angle a₀ ≤ Γ.angle a :=
        hmono (adm.sub_domain ⟨le_rfl, hab₀.le⟩) (hsub ⟨le_rfl, hab.le⟩)
          (((P R).capIcc_subset_Icc hj ⟨le_rfl, hab.le⟩).1)
      have h2 : Γ.angle b ≤ Γ.angle b₀ :=
        hmono (hsub ⟨hab.le, le_rfl⟩) (adm.sub_domain ⟨hab₀.le, le_rfl⟩)
          (((P R).capIcc_subset_Icc hj ⟨hab.le, le_rfl⟩).2)
      linarith [adm.angle_range, Real.pi_pos]
    have hprod_le : (b - a) * (Γ.angle b - Γ.angle a) ≤
        ((Real.pi / 2) * adm.C_prod) * R⁻¹ := by
      have hd := (Γ.normal_diam_bounds hsub hab.le hang_le).1
      have h1 : Γ.angle b - Γ.angle a ≤ (Real.pi / 2) * (P R).alpha Γ j := by
        rw [OrderedCapPartition.alpha_def, OrderedCapPartition.capIcc_def]
        have := mul_le_mul_of_nonneg_left hd (show 0 ≤ Real.pi / 2 by positivity)
        have hc : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp
        rwa [← mul_assoc, hc, one_mul] at this
      calc (b - a) * (Γ.angle b - Γ.angle a)
          ≤ (b - a) * ((Real.pi / 2) * (P R).alpha Γ j) :=
            mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hab.le)
        _ = (Real.pi / 2) * ((P R).capLen j * (P R).alpha Γ j) := by
            rw [OrderedCapPartition.capLen_def]; ring
        _ ≤ (Real.pi / 2) * (adm.C_prod * R⁻¹) :=
            mul_le_mul_of_nonneg_left (adm.terminal_prod hR j hj).2 (by positivity)
        _ = ((Real.pi / 2) * adm.C_prod) * R⁻¹ := by ring
    -- Decompose `(Γ.pos t - Γ.pos mid) + e` directly in `(Γ.tangent mid, Γ.normal mid)`:
    set v := (Γ.pos t - Γ.pos mid) + e
    set x := ⟪v, Γ.tangent mid⟫_ℝ
    set y := ⟪v, Γ.normal mid⟫_ℝ
    have hv_decomp : v = x • Γ.tangent mid + y • Γ.normal mid := by
      ext idx
      fin_cases idx
      · simp only [x, y, Fin.isValue, Fin.mk_zero, ConvexPlanarCurve.tangent_def,
          ConvexPlanarCurve.normal_def, unitVec_def, normalVec_def, inner_fin2,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeVec_zero, planeVec_one]
        linear_combination -(v 0) * Real.sin_sq_add_cos_sq (Γ.angle mid)
      · simp only [x, y, Fin.isValue, Fin.mk_one, ConvexPlanarCurve.tangent_def,
          ConvexPlanarCurve.normal_def, unitVec_def, normalVec_def, inner_fin2,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeVec_zero, planeVec_one]
        linear_combination -(v 1) * Real.sin_sq_add_cos_sq (Γ.angle mid)
    rw [ConvexPlanarCurve.tangentialRect_def, Set.mem_ofPred_eq]
    refine ⟨x, y, ?_, ?_, ?_⟩
    · have hx_split : x = ⟪Γ.pos t - Γ.pos mid, Γ.tangent mid⟫_ℝ + ⟪e, Γ.tangent mid⟫_ℝ :=
        inner_add_left _ _ _
      have hx1 : |⟪Γ.pos t - Γ.pos mid, Γ.tangent mid⟫_ℝ| ≤ b - a := by
        have hx_int : |⟪Γ.pos t - Γ.pos mid, Γ.tangent mid⟫_ℝ| ≤ |t - mid| := by
          rcases le_total mid t with hle | hle
          · rw [Γ.inner_pos_sub_eq_integral ((Set.Icc_subset_Icc hmid.1 ht_ab.2).trans hsub) hle]
            have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := mid) (b := t)
              (f := fun u ↦ ⟪Γ.tangent u, Γ.tangent mid⟫_ℝ) (C := 1) fun u _ ↦ by
                rw [ConvexPlanarCurve.tangent_def, ConvexPlanarCurve.tangent_def,
                  inner_unitVec_unitVec_eq_cos, Real.norm_eq_abs]
                exact Real.abs_cos_le_one _
            simpa using hi
          · have hneg : Γ.pos t - Γ.pos mid = -(Γ.pos mid - Γ.pos t) := by abel
            rw [hneg, inner_neg_left, abs_neg,
              Γ.inner_pos_sub_eq_integral ((Set.Icc_subset_Icc ht_ab.1 hmid.2).trans hsub) hle,
              abs_sub_comm]
            have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := mid)
              (f := fun u ↦ ⟪Γ.tangent u, Γ.tangent mid⟫_ℝ) (C := 1) fun u _ ↦ by
                rw [ConvexPlanarCurve.tangent_def, ConvexPlanarCurve.tangent_def,
                  inner_unitVec_unitVec_eq_cos, Real.norm_eq_abs]
                exact Real.abs_cos_le_one _
            simpa using hi
        refine hx_int.trans ?_
        rw [abs_le]
        exact ⟨by dsimp [mid]; linarith [ht_ab.1], by dsimp [mid]; linarith [ht_ab.2]⟩
      have hx2 : |⟪e, Γ.tangent mid⟫_ℝ| ≤ A * C_len * (b - a) := by
        have h1 : |⟪e, Γ.tangent mid⟫_ℝ| ≤ ‖e‖ := by
          calc |⟪e, Γ.tangent mid⟫_ℝ| ≤ ‖e‖ * ‖Γ.tangent mid‖ := abs_real_inner_le_norm _ _
            _ = ‖e‖ := by simp [ConvexPlanarCurve.tangent_def]
        have hm := mul_le_mul_of_nonneg_left (adm.inv_R_le_capLen hR hj) hC_len_pos.le
        have hc : C_len * (4 * adm.c_prod / Real.pi) = 1 := by
          dsimp [C_len]; field_simp [adm.c_prod_pos.ne']
        rw [← mul_assoc, hc, one_mul, OrderedCapPartition.capLen_def] at hm
        calc |⟪e, Γ.tangent mid⟫_ℝ| ≤ A * R⁻¹ := h1.trans he
          _ ≤ A * (C_len * (b - a)) := mul_le_mul_of_nonneg_left hm (by linarith)
          _ = A * C_len * (b - a) := by ring
      have hC_ge : 1 + A * C_len ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      rw [hx_split]
      calc |⟪Γ.pos t - Γ.pos mid, Γ.tangent mid⟫_ℝ + ⟪e, Γ.tangent mid⟫_ℝ|
          ≤ (b - a) + A * C_len * (b - a) := (abs_add_le _ _).trans (add_le_add hx1 hx2)
        _ = (1 + A * C_len) * (b - a) := by ring
        _ ≤ C * (b - a) := mul_le_mul_of_nonneg_right hC_ge (sub_nonneg.mpr hab.le)
        _ ≤ 2 * C * (b - a) := by nlinarith [sub_nonneg.mpr hab.le]
    · have hy_split : y = ⟪Γ.pos t - Γ.pos mid, Γ.normal mid⟫_ℝ + ⟪e, Γ.normal mid⟫_ℝ :=
        inner_add_left _ _ _
      have hy1 : |⟪Γ.pos t - Γ.pos mid, Γ.normal mid⟫_ℝ| ≤
          ((Real.pi / 2) * adm.C_prod) * R⁻¹ := by
        rw [← Γ.gaussMap_pos_paramDomain (hsub hmid), ← Γ.tangentLineDist_eq_abs_inner_normal]
        exact (Γ.product_implies_linearization hsub hab.le hmid t ht_ab).trans hprod_le
      have hy2 : |⟪e, Γ.normal mid⟫_ℝ| ≤ A * R⁻¹ := by
        calc |⟪e, Γ.normal mid⟫_ℝ| ≤ ‖e‖ * ‖Γ.normal mid‖ := abs_real_inner_le_norm _ _
          _ = ‖e‖ := by simp [ConvexPlanarCurve.normal_def]
          _ ≤ A * R⁻¹ := he
      have hC_ge : max 1 ((Real.pi / 4) * adm.C_prod) + A ≤ C :=
        (le_max_right _ _).trans (le_max_right _ _)
      have h1 : (Real.pi / 2) * adm.C_prod + A ≤ 2 * C := by
        have := le_max_right (1 : ℝ) ((Real.pi / 4) * adm.C_prod)
        linarith
      rw [hy_split]
      calc |⟪Γ.pos t - Γ.pos mid, Γ.normal mid⟫_ℝ + ⟪e, Γ.normal mid⟫_ℝ|
          ≤ ((Real.pi / 2) * adm.C_prod) * R⁻¹ + A * R⁻¹ :=
            (abs_add_le _ _).trans (add_le_add hy1 hy2)
        _ = ((Real.pi / 2) * adm.C_prod + A) * R⁻¹ := by ring
        _ ≤ 2 * C * R⁻¹ := mul_le_mul_of_nonneg_right h1 hδ_nn
    · calc Γ.pos t + e = Γ.pos mid + v := by dsimp [v]; abel
        _ = Γ.pos mid + x • Γ.tangent mid + y • Γ.normal mid := by rw [hv_decomp, add_assoc]
  · have he := henl hR j hj
    refine ⟨he.1.trans (le_max_left _ _), fun k hk hmeet ↦ ?_⟩
    exact ⟨(hdist_idx hR j hj k hk hmeet).trans (le_max_right _ _), he.2 k hk hmeet⟩

end AdmissibleTerminalPartition

/-! ### 3. Transverse Geometry (`lem:q-separation-doubling`, `lem:near-diagonal-few-caps`) -/

namespace ConvexPlanarCurve

namespace RotatedGraphChart

variable {Γ : ConvexPlanarCurve} (ch : Γ.RotatedGraphChart)

/-- Bi-Lipschitz and monotonicity properties of `ch.sOfX` on `[x(a), x(b)]`. -/
lemma sOfX_strictMono_and_lipschitz :
    let J_x := Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
    StrictMonoOn ch.sOfX J_x ∧
      ∀ x ∈ J_x, ∀ y ∈ J_x, x ≤ y →
        y - x ≤ ch.sOfX y - ch.sOfX x ∧ ch.sOfX y - ch.sOfX x ≤ Real.sqrt 2 * (y - x) := by
  intro J_x
  have hmono : StrictMonoOn ch.sOfX J_x := by
    intro x hx y hy hxy
    by_contra hle
    rw [not_lt] at hle
    have h1 := ch.xCoord_strictMono.monotoneOn (ch.sOfX_mapsTo hy) (ch.sOfX_mapsTo hx) hle
    rw [ch.xCoord_sOfX y hy, ch.xCoord_sOfX x hx] at h1
    linarith
  refine ⟨hmono, fun x hx y hy hxy ↦ ?_⟩
  set s := ch.sOfX x
  set t := ch.sOfX y
  have hs : s ∈ Set.Icc ch.a ch.b := ch.sOfX_mapsTo hx
  have ht : t ∈ Set.Icc ch.a ch.b := ch.sOfX_mapsTo hy
  have hst : s ≤ t := hmono.monotoneOn hx hy hxy
  have hdiff_x : y - x = ∫ u in s..t, Real.cos (Γ.angle u - ch.θ₀) := by
    rw [← ch.xCoord_sOfX y hy, ← ch.xCoord_sOfX x hx, ch.xCoord_eq t, ch.xCoord_eq s,
      ← inner_sub_left,
      Γ.inner_pos_sub_eq_integral ((Set.Icc_subset_Icc hs.1 ht.2).trans ch.sub_domain) hst]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [ConvexPlanarCurve.tangent_def, inner_unitVec_unitVec_eq_cos]
  have hcos_cont : ContinuousOn (fun u ↦ Real.cos (Γ.angle u - ch.θ₀)) (Set.Icc s t) :=
    Real.continuous_cos.comp_continuousOn
      ((Γ.continuousOn_angle.mono ((Set.Icc_subset_Icc hs.1 ht.2).trans ch.sub_domain)).sub
        continuousOn_const)
  have hint_cos : IntervalIntegrable (fun u ↦ Real.cos (Γ.angle u - ch.θ₀)) volume s t := by
    apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hst]
  have hub : y - x ≤ t - s := by
    rw [hdiff_x]
    calc ∫ u in s..t, Real.cos (Γ.angle u - ch.θ₀)
        ≤ ∫ _u in s..t, (1 : ℝ) := intervalIntegral.integral_mono_on hst hint_cos
            intervalIntegrable_const fun u _ ↦ Real.cos_le_one _
      _ = t - s := by simp
  have hlb : (Real.sqrt 2 / 2) * (t - s) ≤ y - x := by
    rw [hdiff_x]
    calc (Real.sqrt 2 / 2) * (t - s)
        = ∫ _u in s..t, (Real.sqrt 2 / 2 : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ u in s..t, Real.cos (Γ.angle u - ch.θ₀) :=
          intervalIntegral.integral_mono_on hst intervalIntegrable_const hint_cos
            fun u hu ↦ (ch.cos_bounds u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩).1
  refine ⟨hub, ?_⟩
  have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hm := mul_le_mul_of_nonneg_left hlb (Real.sqrt_nonneg 2)
  rwa [← mul_assoc, hsq, one_mul] at hm

/-- On `J_x`, `qPhiDerivWithin ch.phi J_x xBar r` is comparable to the turning angle difference
and to the Euclidean normal separation. -/
lemma qPhiDerivWithin_bounds {xBar r : ℝ} (hr : 0 ≤ r)
    (hsub : Set.Icc (xBar - r) (xBar + r) ⊆ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)) :
    let J_x := Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
    let s₁ := ch.sOfX (xBar - r)
    let s₂ := ch.sOfX (xBar + r)
    ((2 / Real.pi) * (Γ.angle s₂ - Γ.angle s₁) ≤ qPhiDerivWithin ch.phi J_x xBar r ∧
      qPhiDerivWithin ch.phi J_x xBar r ≤ 2 * (Γ.angle s₂ - Γ.angle s₁)) ∧
    ((2 / Real.pi) * ‖Γ.normal s₁ - Γ.normal s₂‖ ≤ qPhiDerivWithin ch.phi J_x xBar r ∧
      qPhiDerivWithin ch.phi J_x xBar r ≤ Real.pi * ‖Γ.normal s₁ - Γ.normal s₂‖) := by
  intro J_x s₁ s₂
  have hxab : ch.xCoord ch.a < ch.xCoord ch.b :=
    ch.xCoord_strictMono ⟨le_rfl, ch.hab.le⟩ ⟨ch.hab.le, le_rfl⟩ ch.hab
  have huniq : UniqueDiffOn ℝ J_x := uniqueDiffOn_Icc hxab
  have hx₁ : xBar - r ∈ J_x := hsub ⟨le_rfl, by linarith⟩
  have hx₂ : xBar + r ∈ J_x := hsub ⟨by linarith, le_rfl⟩
  have hd₁ : derivWithin ch.phi J_x (xBar - r) = Real.tan (Γ.angle s₁ - ch.θ₀) :=
    (ch.hasDeriv_phi (xBar - r) hx₁).derivWithin (huniq _ hx₁)
  have hd₂ : derivWithin ch.phi J_x (xBar + r) = Real.tan (Γ.angle s₂ - ch.θ₀) :=
    (ch.hasDeriv_phi (xBar + r) hx₂).derivWithin (huniq _ hx₂)
  have hs₁ : s₁ ∈ Set.Icc ch.a ch.b := ch.sOfX_mapsTo hx₁
  have hs₂ : s₂ ∈ Set.Icc ch.a ch.b := ch.sOfX_mapsTo hx₂
  have hs₁₂ : s₁ ≤ s₂ :=
    ch.sOfX_strictMono_and_lipschitz.1.monotoneOn hx₁ hx₂ (by linarith)
  have hθ₁₂ : Γ.angle s₁ ≤ Γ.angle s₂ :=
    Γ.strictMonoOn_angle.monotoneOn (ch.sub_domain hs₁) (ch.sub_domain hs₂) hs₁₂
  have hdiff_le : Γ.angle s₂ - Γ.angle s₁ ≤ Real.pi / 4 := by
    have h1 := Γ.strictMonoOn_angle.monotoneOn (ch.sub_domain ⟨le_rfl, ch.hab.le⟩)
      (ch.sub_domain hs₁) hs₁.1
    have h2 := Γ.strictMonoOn_angle.monotoneOn (ch.sub_domain hs₂)
      (ch.sub_domain ⟨ch.hab.le, le_rfl⟩) hs₂.2
    linarith [ch.angle_range]
  set α := Γ.angle s₁ - ch.θ₀
  set β := Γ.angle s₂ - ch.θ₀
  have hcα : Real.sqrt 2 / 2 ≤ Real.cos α ∧ Real.cos α ≤ 1 := ch.cos_bounds s₁ hs₁
  have hcβ : Real.sqrt 2 / 2 ≤ Real.cos β ∧ Real.cos β ≤ 1 := ch.cos_bounds s₂ hs₂
  have hcα_pos : 0 < Real.cos α := lt_of_lt_of_le (by positivity) hcα.1
  have hcβ_pos : 0 < Real.cos β := lt_of_lt_of_le (by positivity) hcβ.1
  have htan_sub : Real.tan β - Real.tan α =
      Real.sin (Γ.angle s₂ - Γ.angle s₁) / (Real.cos α * Real.cos β) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      div_sub_div _ _ hcβ_pos.ne' hcα_pos.ne',
      show Real.sin β * Real.cos α - Real.cos β * Real.sin α = Real.sin (β - α) from
        (Real.sin_sub β α).symm,
      show β - α = Γ.angle s₂ - Γ.angle s₁ by dsimp [α, β]; ring,
      mul_comm (Real.cos β) (Real.cos α)]
  have hprod_cos : (1 / 2 : ℝ) ≤ Real.cos α * Real.cos β ∧ Real.cos α * Real.cos β ≤ 1 := by
    refine ⟨?_, by calc Real.cos α * Real.cos β
          ≤ 1 * 1 := mul_le_mul hcα.2 hcβ.2 hcβ_pos.le zero_le_one
        _ = 1 := mul_one 1⟩
    have hsq : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    calc (1 / 2 : ℝ) = (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) := hsq.symm
      _ ≤ Real.cos α * Real.cos β := mul_le_mul hcα.1 hcβ.1 (by positivity) hcα_pos.le
  set δθ := Γ.angle s₂ - Γ.angle s₁
  have hδθ_nn : 0 ≤ δθ := sub_nonneg.mpr hθ₁₂
  have hsin_lo : (2 / Real.pi) * δθ ≤ Real.sin δθ :=
    Real.mul_le_sin hδθ_nn (by linarith [Real.pi_pos])
  have hsin_hi : Real.sin δθ ≤ δθ := Real.sin_le hδθ_nn
  have hsin_nn : 0 ≤ Real.sin δθ := (mul_nonneg (by positivity) hδθ_nn).trans hsin_lo
  have hq_eq : qPhiDerivWithin ch.phi J_x xBar r = Real.tan β - Real.tan α := by
    rw [qPhiDerivWithin_def, hd₂, hd₁]
  have hang_cmp : (2 / Real.pi) * δθ ≤ qPhiDerivWithin ch.phi J_x xBar r ∧
      qPhiDerivWithin ch.phi J_x xBar r ≤ 2 * δθ := by
    rw [hq_eq, htan_sub]
    refine ⟨?_, ?_⟩
    · calc (2 / Real.pi) * δθ ≤ Real.sin δθ := hsin_lo
        _ = Real.sin δθ / 1 := (div_one _).symm
        _ ≤ Real.sin δθ / (Real.cos α * Real.cos β) :=
            div_le_div_of_nonneg_left hsin_nn (mul_pos hcα_pos hcβ_pos) hprod_cos.2
    · calc Real.sin δθ / (Real.cos α * Real.cos β)
          ≤ Real.sin δθ / (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_left hsin_nn (by norm_num) hprod_cos.1
        _ = 2 * Real.sin δθ := by ring
        _ ≤ 2 * δθ := mul_le_mul_of_nonneg_left hsin_hi (by norm_num)
  have hnb := norm_normalVec_sub_bounds (θ₁ := Γ.angle s₁) (θ₂ := Γ.angle s₂)
    (by rw [abs_sub_comm, abs_of_nonneg hδθ_nn]; linarith [Real.pi_pos])
  rw [abs_sub_comm, abs_of_nonneg hδθ_nn, ← ConvexPlanarCurve.normal_def,
    ← ConvexPlanarCurve.normal_def] at hnb
  refine ⟨hang_cmp, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hnb.2 (by positivity)).trans hang_cmp.1
  · calc qPhiDerivWithin ch.phi J_x xBar r ≤ 2 * δθ := hang_cmp.2
      _ = Real.pi * ((2 / Real.pi) * δθ) := by field_simp
      _ ≤ Real.pi * ‖Γ.normal s₁ - Γ.normal s₂‖ :=
          mul_le_mul_of_nonneg_left hnb.1 Real.pi_pos.le

/-- When `[xBar - r, xBar + r]` lies in the open interior `(x(a), x(b))`, `qPhiDerivWithin`
agrees with `qPhiDeriv`. -/
lemma qPhiDerivWithin_eq_qPhiDeriv_of_Ioo {xBar r : ℝ}
    (hsub : Set.Icc (xBar - r) (xBar + r) ⊆ Set.Ioo (ch.xCoord ch.a) (ch.xCoord ch.b))
    (hr : 0 ≤ r) :
    qPhiDerivWithin ch.phi (Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)) xBar r =
      qPhiDeriv ch.phi xBar r := by
  set J_x := Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
  have hx₁_ioo : xBar - r ∈ Set.Ioo (ch.xCoord ch.a) (ch.xCoord ch.b) := hsub ⟨le_rfl, by linarith⟩
  have hx₂_ioo : xBar + r ∈ Set.Ioo (ch.xCoord ch.a) (ch.xCoord ch.b) := hsub ⟨by linarith, le_rfl⟩
  have hxab : ch.xCoord ch.a < ch.xCoord ch.b := hx₁_ioo.1.trans hx₁_ioo.2
  have huniq : UniqueDiffOn ℝ J_x := uniqueDiffOn_Icc hxab
  have hd1 := ch.hasDeriv_phi (xBar - r) (Set.Ioo_subset_Icc_self hx₁_ioo)
  have hd2 := ch.hasDeriv_phi (xBar + r) (Set.Ioo_subset_Icc_self hx₂_ioo)
  rw [qPhiDerivWithin_def, qPhiDeriv_def,
    hd2.derivWithin (huniq _ (Set.Ioo_subset_Icc_self hx₂_ioo)),
    hd1.derivWithin (huniq _ (Set.Ioo_subset_Icc_self hx₁_ioo)),
    (hd2.hasDerivAt (Icc_mem_nhds hx₂_ioo.1 hx₂_ioo.2)).deriv,
    (hd1.hasDerivAt (Icc_mem_nhds hx₁_ioo.1 hx₁_ioo.2)).deriv]

/-- Lemma `lem:q-separation-doubling`: under local doubling of $\mu_\kappa$, on any rotated
convex graph chart `ch` with horizontal domain `J_x = [x(a), x(b)]`:
`qPhi ch.phi xBar xTilde ≍_{Γ, D} xTilde * qPhiDerivWithin ch.phi J_x xBar xTilde`, and
`qPhiDerivWithin ch.phi J_x xBar xTilde ≍ ‖N(s(xBar - xTilde)) - N(s(xBar + xTilde))‖`. -/
theorem qPhi_asymp_doubling {D : ℝ} (hD : Γ.IsLocallyDoubling D) :
    ∃ c_q > 0, ∀ {xBar xTilde : ℝ}, 0 ≤ xTilde →
      Set.Icc (xBar - xTilde) (xBar + xTilde) ⊆ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b) →
      let J_x := Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
      (c_q * (xTilde * qPhiDerivWithin ch.phi J_x xBar xTilde) ≤ qPhi ch.phi xBar xTilde ∧
        qPhi ch.phi xBar xTilde ≤ xTilde * qPhiDerivWithin ch.phi J_x xBar xTilde) ∧
      ((2 / Real.pi) * ‖Γ.normal (ch.sOfX (xBar - xTilde)) -
          Γ.normal (ch.sOfX (xBar + xTilde))‖ ≤ qPhiDerivWithin ch.phi J_x xBar xTilde ∧
        qPhiDerivWithin ch.phi J_x xBar xTilde ≤
          Real.pi * ‖Γ.normal (ch.sOfX (xBar - xTilde)) -
            Γ.normal (ch.sOfX (xBar + xTilde))‖) := by
  have hsr_pos : 0 < Γ.structuralRadius := Γ.structuralRadius_pos
  have hc_frac : (0 : ℝ) < 1 / (2 * Real.sqrt 2) := by positivity
  have hc_frac1 : (1 : ℝ) / (2 * Real.sqrt 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  obtain ⟨c_dbl, hc_dbl_pos, hsub_dbl_all⟩ :=
    ConvexPlanarCurve.doubling_local_comparison_subarcs
      ((Γ.isLocallyDoubling_iff D).mp hD).1 hc_frac hc_frac1
  set r_min_sub := Γ.structuralRadius / (4 * Real.sqrt 2)
  have hr_min_pos : 0 < r_min_sub := by positivity
  have hr_min_le : r_min_sub ≤ 4 * Γ.structuralRadius := by
    have : 1 ≤ 4 * Real.sqrt 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    exact (div_le_self hsr_pos.le this).trans (by linarith)
  obtain ⟨m_sub, hm_sub_pos, hm_sub⟩ := Γ.exists_pos_le_terminalProd hr_min_pos hr_min_le
  set c_ang := min c_dbl (4 * m_sub / (Real.pi * r_min_sub))
  have hc_ang_pos : 0 < c_ang := lt_min hc_dbl_pos (by positivity)
  set c_q := c_ang / (2 * Real.pi)
  refine ⟨c_q, by positivity, fun {xBar xTilde} hxT hsub ↦ ?_⟩
  dsimp only
  set J_x := Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
  have hb_top := ch.qPhiDerivWithin_bounds hxT hsub
  refine ⟨?_, hb_top.2⟩
  rcases eq_or_lt_of_le hxT with rfl | hxT_pos
  · rw [qPhi_def]; simp; constructor <;> linarith
  · -- Integral representation `qPhi = ∫_0^xTilde qPhiDerivWithin` and monotonicity!
    have hxab : ch.xCoord ch.a < ch.xCoord ch.b :=
      ch.xCoord_strictMono ⟨le_rfl, ch.hab.le⟩ ⟨ch.hab.le, le_rfl⟩ ch.hab
    have huniq : UniqueDiffOn ℝ J_x := uniqueDiffOn_Icc hxab
    have hphi'_eq : ∀ y ∈ J_x,
        derivWithin ch.phi J_x y = Real.tan (Γ.angle (ch.sOfX y) - ch.θ₀) := fun y hy ↦
      (ch.hasDeriv_phi y hy).derivWithin (huniq y hy)
    have hphi'_cont : ContinuousOn (derivWithin ch.phi J_x) J_x :=
      (ch.contDiff_phi.continuousOn_derivWithin huniq (by norm_num))
    have hmap_p : Set.MapsTo (fun r : ℝ ↦ xBar + r) (Set.Icc 0 xTilde) J_x :=
      fun r hr ↦ hsub ⟨by linarith [hr.1, hr.2], by linarith [hr.2]⟩
    have hmap_m : Set.MapsTo (fun r : ℝ ↦ xBar - r) (Set.Icc 0 xTilde) J_x :=
      fun r hr ↦ hsub ⟨by linarith [hr.2], by linarith [hr.1, hr.2]⟩
    have hc_add : Continuous (fun r : ℝ ↦ xBar + r) := continuous_const.add continuous_id
    have hc_sub : Continuous (fun r : ℝ ↦ xBar - r) := continuous_const.sub continuous_id
    have hA_cont : ContinuousOn (fun r ↦ qPhiDerivWithin ch.phi J_x xBar r)
        (Set.Icc 0 xTilde) := by
      have hfun : (fun r ↦ qPhiDerivWithin ch.phi J_x xBar r) =
          fun r ↦ derivWithin ch.phi J_x (xBar + r) - derivWithin ch.phi J_x (xBar - r) :=
        funext fun r ↦ qPhiDerivWithin_def _ _ _ _
      rw [hfun]
      exact (hphi'_cont.comp hc_add.continuousOn hmap_p).sub
        (hphi'_cont.comp hc_sub.continuousOn hmap_m)
    have hq_cont : ContinuousOn (fun r ↦ qPhi ch.phi xBar r) (Set.Icc 0 xTilde) := by
      have hfun : (fun r ↦ qPhi ch.phi xBar r) =
          fun r ↦ ch.phi (xBar + r) + ch.phi (xBar - r) - 2 * ch.phi xBar :=
        funext fun r ↦ qPhi_def _ _ _
      rw [hfun]
      have hc := ch.contDiff_phi.continuousOn
      exact ((hc.comp hc_add.continuousOn hmap_p).add
        (hc.comp hc_sub.continuousOn hmap_m)).sub continuousOn_const
    have hq_int : qPhi ch.phi xBar xTilde =
        ∫ r in (0 : ℝ)..xTilde, qPhiDerivWithin ch.phi J_x xBar r := by
      have h0 : qPhi ch.phi xBar 0 = 0 := by rw [qPhi_def]; simp; ring
      have hftc : ∫ r in (0 : ℝ)..xTilde, qPhiDerivWithin ch.phi J_x xBar r =
          qPhi ch.phi xBar xTilde - qPhi ch.phi xBar 0 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxT_pos.le hq_cont
        · intro r hr
          have hp_in : xBar + r ∈ Set.Ioo (ch.xCoord ch.a) (ch.xCoord ch.b) :=
            ⟨lt_of_le_of_lt (hsub ⟨le_rfl, by linarith⟩).1 (by linarith [hr.1, hr.2]),
              lt_of_lt_of_le (by linarith [hr.2]) (hsub ⟨by linarith, le_rfl⟩).2⟩
          have hm_in : xBar - r ∈ Set.Ioo (ch.xCoord ch.a) (ch.xCoord ch.b) :=
            ⟨lt_of_le_of_lt (hsub ⟨le_rfl, by linarith⟩).1 (by linarith [hr.2]),
              lt_of_lt_of_le (by linarith [hr.1, hr.2]) (hsub ⟨by linarith, le_rfl⟩).2⟩
          have hd_p : HasDerivAt ch.phi (derivWithin ch.phi J_x (xBar + r)) (xBar + r) := by
            rw [hphi'_eq _ (Set.Ioo_subset_Icc_self hp_in)]
            exact (ch.hasDeriv_phi _ (Set.Ioo_subset_Icc_self hp_in)).hasDerivAt
              (Icc_mem_nhds hp_in.1 hp_in.2)
          have hd_m : HasDerivAt ch.phi (derivWithin ch.phi J_x (xBar - r)) (xBar - r) := by
            rw [hphi'_eq _ (Set.Ioo_subset_Icc_self hm_in)]
            exact (ch.hasDeriv_phi _ (Set.Ioo_subset_Icc_self hm_in)).hasDerivAt
              (Icc_mem_nhds hm_in.1 hm_in.2)
          have hcomp_p := hd_p.comp r ((hasDerivAt_id r).const_add xBar)
          have hcomp_m := hd_m.comp r ((hasDerivAt_const r xBar).sub (hasDerivAt_id r))
          have hcomb := (hcomp_p.add hcomp_m).sub_const (2 * ch.phi xBar)
          have hval : derivWithin ch.phi J_x (xBar + r) * 1 +
              derivWithin ch.phi J_x (xBar - r) * (0 - 1) =
              qPhiDerivWithin ch.phi J_x xBar r := by
            rw [qPhiDerivWithin_def]; ring
          rw [hval] at hcomb
          rw [show (fun s ↦ qPhi ch.phi xBar s) =
            fun x ↦ ch.phi (xBar + x) + ch.phi (xBar - x) - 2 * ch.phi xBar from
            funext (qPhi_def ch.phi xBar)]
          exact hcomb
        · apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hxT_pos.le]
      linarith
    -- Monotonicity of `r ↦ qPhiDerivWithin ch.phi J_x xBar r` on `[0, xTilde]`:
    have hA_mono : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ xTilde →
        qPhiDerivWithin ch.phi J_x xBar r₁ ≤ qPhiDerivWithin ch.phi J_x xBar r₂ := by
      intro r₁ r₂ hr₁ hr₁₂ hr₂
      have htan_mono : ∀ u v : ℝ, u ∈ J_x → v ∈ J_x → u ≤ v →
          derivWithin ch.phi J_x u ≤ derivWithin ch.phi J_x v := by
        intro u v hu hv huv
        rw [hphi'_eq u hu, hphi'_eq v hv]
        have hsu := ch.sOfX_mapsTo hu
        have hsv := ch.sOfX_mapsTo hv
        have hle_s := ch.sOfX_strictMono_and_lipschitz.1.monotoneOn hu hv huv
        have hle_ang := Γ.strictMonoOn_angle.monotoneOn (ch.sub_domain hsu) (ch.sub_domain hsv)
          hle_s
        have hcu := (ch.cos_bounds _ hsu).1
        have hcv := (ch.cos_bounds _ hsv).1
        have hpos_u : 0 < Real.cos (Γ.angle (ch.sOfX u) - ch.θ₀) :=
          lt_of_lt_of_le (by positivity) hcu
        have hpos_v : 0 < Real.cos (Γ.angle (ch.sOfX v) - ch.θ₀) :=
          lt_of_lt_of_le (by positivity) hcv
        have hdiff_tan : Real.tan (Γ.angle (ch.sOfX v) - ch.θ₀) -
            Real.tan (Γ.angle (ch.sOfX u) - ch.θ₀) =
            Real.sin (Γ.angle (ch.sOfX v) - Γ.angle (ch.sOfX u)) /
              (Real.cos (Γ.angle (ch.sOfX u) - ch.θ₀) *
                Real.cos (Γ.angle (ch.sOfX v) - ch.θ₀)) := by
          rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
            div_sub_div _ _ hpos_v.ne' hpos_u.ne',
            show Real.sin (Γ.angle (ch.sOfX v) - ch.θ₀) *
                Real.cos (Γ.angle (ch.sOfX u) - ch.θ₀) -
              Real.cos (Γ.angle (ch.sOfX v) - ch.θ₀) *
                Real.sin (Γ.angle (ch.sOfX u) - ch.θ₀) =
              Real.sin ((Γ.angle (ch.sOfX v) - ch.θ₀) - (Γ.angle (ch.sOfX u) - ch.θ₀)) from
                (Real.sin_sub _ _).symm,
            show (Γ.angle (ch.sOfX v) - ch.θ₀) - (Γ.angle (ch.sOfX u) - ch.θ₀) =
              Γ.angle (ch.sOfX v) - Γ.angle (ch.sOfX u) by ring,
            mul_comm (Real.cos (Γ.angle (ch.sOfX v) - ch.θ₀))]
        have hδ_le : Γ.angle (ch.sOfX v) - Γ.angle (ch.sOfX u) ≤ Real.pi := by
          have h1 := Γ.strictMonoOn_angle.monotoneOn (ch.sub_domain ⟨le_rfl, ch.hab.le⟩)
            (ch.sub_domain hsu) hsu.1
          have h2 := Γ.strictMonoOn_angle.monotoneOn (ch.sub_domain hsv)
            (ch.sub_domain ⟨ch.hab.le, le_rfl⟩) hsv.2
          linarith [ch.angle_range, Real.pi_pos]
        have hnn : 0 ≤ Real.tan (Γ.angle (ch.sOfX v) - ch.θ₀) -
            Real.tan (Γ.angle (ch.sOfX u) - ch.θ₀) := by
          rw [hdiff_tan]
          exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle_ang) hδ_le)
            (mul_pos hpos_u hpos_v).le
        linarith
      rw [qPhiDerivWithin_def, qPhiDerivWithin_def]
      exact sub_le_sub
        (htan_mono _ _ (hsub ⟨by linarith, by linarith⟩) (hsub ⟨by linarith, by linarith⟩)
          (by linarith))
        (htan_mono _ _ (hsub ⟨by linarith, by linarith⟩) (hsub ⟨by linarith, by linarith⟩)
          (by linarith))
    have hint_A : IntervalIntegrable (fun r ↦ qPhiDerivWithin ch.phi J_x xBar r)
        volume 0 xTilde := by
      apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hxT_pos.le]
    have hupper : qPhi ch.phi xBar xTilde ≤
        xTilde * qPhiDerivWithin ch.phi J_x xBar xTilde := by
      rw [hq_int]
      calc ∫ r in (0 : ℝ)..xTilde, qPhiDerivWithin ch.phi J_x xBar r
          ≤ ∫ _r in (0 : ℝ)..xTilde, qPhiDerivWithin ch.phi J_x xBar xTilde :=
            intervalIntegral.integral_mono_on hxT_pos.le hint_A intervalIntegrable_const
              fun r hr ↦ hA_mono r xTilde hr.1 hr.2 le_rfl
        _ = xTilde * qPhiDerivWithin ch.phi J_x xBar xTilde := by simp
    -- Compare turning on `[s_{-1/2}, s_{+1/2}]` with `[s_-, s_+]`!
    set s₁ := ch.sOfX (xBar - xTilde)
    set s₂ := ch.sOfX (xBar + xTilde)
    set s₁_half := ch.sOfX (xBar - xTilde / 2)
    set s₂_half := ch.sOfX (xBar + xTilde / 2)
    have hlip := ch.sOfX_strictMono_and_lipschitz.2
    have hsub_half : Set.Icc (xBar - xTilde / 2) (xBar + xTilde / 2) ⊆ J_x :=
      (Set.Icc_subset_Icc (by linarith) (by linarith)).trans hsub
    have hhalf_len : xTilde ≤ s₂_half - s₁_half := by
      have h := (hlip (xBar - xTilde / 2) (hsub_half ⟨le_rfl, by linarith⟩)
        (xBar + xTilde / 2) (hsub_half ⟨by linarith, le_rfl⟩) (by linarith)).1
      linarith
    have hfull_len : s₂ - s₁ ≤ 2 * Real.sqrt 2 * xTilde := by
      have h := (hlip (xBar - xTilde) (hsub ⟨le_rfl, by linarith⟩)
        (xBar + xTilde) (hsub ⟨by linarith, le_rfl⟩) (by linarith)).2
      linarith
    have hs_ord1 : s₁ ≤ s₁_half :=
      ch.sOfX_strictMono_and_lipschitz.1.monotoneOn (hsub ⟨le_rfl, by linarith⟩)
        (hsub_half ⟨le_rfl, by linarith⟩) (by linarith)
    have hs_ord2 : s₁_half ≤ s₂_half := by linarith
    have hs_ord3 : s₂_half ≤ s₂ :=
      ch.sOfX_strictMono_and_lipschitz.1.monotoneOn (hsub_half ⟨by linarith, le_rfl⟩)
        (hsub ⟨by linarith, le_rfl⟩) (by linarith)
    have hsub_dom12 : Set.Icc s₁ s₂ ⊆ Γ.paramDomain :=
      (Set.Icc_subset_Icc (ch.sOfX_mapsTo (hsub ⟨le_rfl, by linarith⟩)).1
        (ch.sOfX_mapsTo (hsub ⟨by linarith, le_rfl⟩)).2).trans ch.sub_domain
    have hang_half_ge : c_ang * (Γ.angle s₂ - Γ.angle s₁) ≤
        Γ.angle s₂_half - Γ.angle s₁_half := by
      rcases le_or_gt (s₂ - s₁) Γ.structuralRadius with hsmall | hlarge
      · have hfrac : (1 / (2 * Real.sqrt 2)) * (s₂ - s₁) ≤ s₂_half - s₁_half := by
          have hm := mul_le_mul_of_nonneg_left hfull_len hc_frac.le
          have hc : (1 / (2 * Real.sqrt 2)) * (2 * Real.sqrt 2 * xTilde) = xTilde := by
            field_simp
          linarith
        have hd := hsub_dbl_all Γ hD hsub_dom12 hs_ord1 hs_ord2 hs_ord3 hsmall hfrac
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (sub_nonneg.mpr (Γ.strictMonoOn_angle.monotoneOn (hsub_dom12 ⟨le_rfl, by linarith⟩)
            (hsub_dom12 ⟨by linarith, le_rfl⟩) (by linarith)))).trans hd
      · have hxT_ge : r_min_sub * 2 ≤ xTilde := by
          have hm := mul_lt_mul_of_pos_left hlarge (show 0 < (2 * Real.sqrt 2)⁻¹ by positivity)
          have hle := mul_le_mul_of_nonneg_left hfull_len
            (show 0 ≤ (2 * Real.sqrt 2)⁻¹ by positivity)
          have hc : (2 * Real.sqrt 2)⁻¹ * (2 * Real.sqrt 2 * xTilde) = xTilde := by field_simp
          rw [hc] at hle
          have hr_eq : (2 * Real.sqrt 2)⁻¹ * Γ.structuralRadius = r_min_sub * 2 := by
            dsimp [r_min_sub]; field_simp; ring
          linarith
        set smid := (s₁_half + s₂_half) / 2
        have hsub_mid : Set.Icc (smid - r_min_sub) (smid + r_min_sub) ⊆
            Set.Icc s₁_half s₂_half :=
          Set.Icc_subset_Icc (by dsimp [smid]; linarith) (by dsimp [smid]; linarith)
        have hmid_eq : ((smid - r_min_sub) + (smid + r_min_sub)) / 2 = smid := by ring
        have hrad_eq : ((smid + r_min_sub) - (smid - r_min_sub)) / 2 = r_min_sub := by ring
        have hball := Γ.turningMeasure_ball_midpoint_paramDomain
          (hsub_mid.trans ((Set.Icc_subset_Icc hs_ord1 hs_ord3).trans hsub_dom12))
          (by linarith) (by linarith [Γ.structuralRadius_pos, hr_min_le])
        rw [hmid_eq, hrad_eq] at hball
        have hprod_lo := hm_sub (Γ.pos smid) hball.1
        rw [ConvexPlanarCurve.terminalProd_def, hball.2] at hprod_lo
        have hdiv : m_sub / r_min_sub ≤
            Γ.angle (smid + r_min_sub) - Γ.angle (smid - r_min_sub) := by
          rw [div_le_iff₀ hr_min_pos]; linarith
        have hmono_a := Γ.strictMonoOn_angle.monotoneOn
        have hdom_h : Set.Icc s₁_half s₂_half ⊆ Γ.paramDomain :=
          (Set.Icc_subset_Icc hs_ord1 hs_ord3).trans hsub_dom12
        have ha1 := hmono_a (hdom_h ⟨le_rfl, hs_ord2⟩)
          (hdom_h (hsub_mid ⟨le_rfl, by linarith⟩)) (hsub_mid ⟨le_rfl, by linarith⟩).1
        have ha2 := hmono_a (hdom_h (hsub_mid ⟨by linarith, le_rfl⟩))
          (hdom_h ⟨hs_ord2, le_rfl⟩) (hsub_mid ⟨by linarith, le_rfl⟩).2
        have hang_full_le : Γ.angle s₂ - Γ.angle s₁ ≤ Real.pi / 4 := by
          have hb1 := hmono_a (ch.sub_domain ⟨le_rfl, ch.hab.le⟩)
            (hsub_dom12 ⟨le_rfl, by linarith⟩)
            (ch.sOfX_mapsTo (hsub ⟨le_rfl, by linarith⟩)).1
          have hb2 := hmono_a (hsub_dom12 ⟨by linarith, le_rfl⟩)
            (ch.sub_domain ⟨ch.hab.le, le_rfl⟩)
            (ch.sOfX_mapsTo (hsub ⟨by linarith, le_rfl⟩)).2
          linarith [ch.angle_range]
        calc c_ang * (Γ.angle s₂ - Γ.angle s₁)
            ≤ (4 * m_sub / (Real.pi * r_min_sub)) * (Real.pi / 4) :=
              mul_le_mul (min_le_right _ _) hang_full_le
                (sub_nonneg.mpr (hmono_a (hsub_dom12 ⟨le_rfl, by linarith⟩)
                  (hsub_dom12 ⟨by linarith, le_rfl⟩) (by linarith))) (by positivity)
          _ = m_sub / r_min_sub := by field_simp
          _ ≤ Γ.angle s₂_half - Γ.angle s₁_half := by linarith
    have hA_half_ge : (c_ang / Real.pi) * qPhiDerivWithin ch.phi J_x xBar xTilde ≤
        qPhiDerivWithin ch.phi J_x xBar (xTilde / 2) := by
      have hb_half := (ch.qPhiDerivWithin_bounds (by positivity) hsub_half).1.1
      calc (c_ang / Real.pi) * qPhiDerivWithin ch.phi J_x xBar xTilde
          ≤ (c_ang / Real.pi) * (2 * (Γ.angle s₂ - Γ.angle s₁)) :=
            mul_le_mul_of_nonneg_left hb_top.1.2 (by positivity)
        _ = (2 / Real.pi) * (c_ang * (Γ.angle s₂ - Γ.angle s₁)) := by ring
        _ ≤ (2 / Real.pi) * (Γ.angle s₂_half - Γ.angle s₁_half) :=
            mul_le_mul_of_nonneg_left hang_half_ge (by positivity)
        _ ≤ qPhiDerivWithin ch.phi J_x xBar (xTilde / 2) := hb_half
    have hlower : c_q * (xTilde * qPhiDerivWithin ch.phi J_x xBar xTilde) ≤
        qPhi ch.phi xBar xTilde := by
      rw [hq_int]
      have hint1 : IntervalIntegrable (fun r ↦ qPhiDerivWithin ch.phi J_x xBar r)
          volume 0 (xTilde / 2) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)]
        exact hA_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith))
      have hint2 : IntervalIntegrable (fun r ↦ qPhiDerivWithin ch.phi J_x xBar r)
          volume (xTilde / 2) xTilde := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)]
        exact hA_cont.mono (Set.Icc_subset_Icc (by linarith) le_rfl)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hfirst_nn : 0 ≤ ∫ r in (0 : ℝ)..(xTilde / 2), qPhiDerivWithin ch.phi J_x xBar r :=
        intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ by
          have h0 : qPhiDerivWithin ch.phi J_x xBar 0 = 0 := by
            rw [qPhiDerivWithin_def]; simp
          rw [← h0]
          exact hA_mono 0 r le_rfl hr.1 (hr.2.trans (by linarith))
      have hsecond_ge : (xTilde / 2) * qPhiDerivWithin ch.phi J_x xBar (xTilde / 2) ≤
          ∫ r in (xTilde / 2)..xTilde, qPhiDerivWithin ch.phi J_x xBar r := by
        calc (xTilde / 2) * qPhiDerivWithin ch.phi J_x xBar (xTilde / 2)
            = ∫ _r in (xTilde / 2)..xTilde, qPhiDerivWithin ch.phi J_x xBar (xTilde / 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ ∫ r in (xTilde / 2)..xTilde, qPhiDerivWithin ch.phi J_x xBar r :=
              intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
                (by apply ContinuousOn.intervalIntegrable
                    rw [Set.uIcc_of_le (by linarith)]
                    exact hA_cont.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
                fun r hr ↦ hA_mono (xTilde / 2) r (by linarith) hr.1 hr.2
      calc c_q * (xTilde * qPhiDerivWithin ch.phi J_x xBar xTilde)
          = (xTilde / 2) * ((c_ang / Real.pi) * qPhiDerivWithin ch.phi J_x xBar xTilde) := by
            dsimp [c_q]; ring
        _ ≤ (xTilde / 2) * qPhiDerivWithin ch.phi J_x xBar (xTilde / 2) :=
            mul_le_mul_of_nonneg_left hA_half_ge (by positivity)
        _ ≤ ∫ r in (0 : ℝ)..xTilde, qPhiDerivWithin ch.phi J_x xBar r := by
            linarith [hsplit]
    exact ⟨hlower, hupper⟩

/-- Lemma `lem:near-diagonal-few-caps`: let `P` be an admissible terminal partition on an
arc-length interval `[a₀, b₀]` of a curve `Γ` with local doubling, and let `ch` be a rotated
convex graph chart of `Γ`. For each `C_diag : ℝ`, there exists `N_diag : ℕ` such that whenever
`R ≥ 1`, `0 ≤ xTilde`, `[xBar - xTilde, xBar + xTilde] ⊆ [x(ch.a), x(ch.b)]`, and
`qPhi ch.phi xBar xTilde ≤ C_diag * R⁻¹`:
1. at most `N_diag` complete terminal caps `k < (P R).n` lie inside
   `[s(xBar - xTilde), s(xBar + xTilde)]`;
2. if `ch.sOfX (xBar - xTilde) ∈ (P R).capIcc i` and
   `ch.sOfX (xBar + xTilde) ∈ (P R).capIcc j` (`i, j < (P R).n`), then
   `Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ N_diag + 1`. -/
theorem near_diagonal_few_caps {D a₀ b₀ : ℝ} {P : ℝ → OrderedCapPartition a₀ b₀}
    (hD : Γ.IsLocallyDoubling D)
    (adm : AdmissibleTerminalPartition Γ a₀ b₀ P)
    (C_diag : ℝ) :
    ∃ N_diag : ℕ, ∀ {R : ℝ}, 1 ≤ R → ∀ {xBar xTilde : ℝ}, 0 ≤ xTilde →
      Set.Icc (xBar - xTilde) (xBar + xTilde) ⊆ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b) →
      qPhi ch.phi xBar xTilde ≤ C_diag * R⁻¹ →
      let s₁ := ch.sOfX (xBar - xTilde)
      let s₂ := ch.sOfX (xBar + xTilde)
      (((Finset.range (P R).n).filter (fun k ↦
        (P R).knot k ∈ Set.Icc s₁ s₂ ∧ (P R).knot (k + 1) ∈ Set.Icc s₁ s₂)).card ≤ N_diag) ∧
      (∀ i < (P R).n, ∀ j < (P R).n,
        s₁ ∈ (P R).capIcc i → s₂ ∈ (P R).capIcc j →
          Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ N_diag + 1) := by
  obtain ⟨c_q, hc_q_pos, hq_asymp⟩ := ch.qPhi_asymp_doubling hD
  set N_diag := ⌈Real.sqrt (4 * Real.sqrt 2 * C_diag / (c_q * adm.c_prod))⌉₊
  refine ⟨N_diag, fun {R} hR {xBar xTilde} hxT hsub hq_le ↦ ?_⟩
  dsimp only
  set s₁ := ch.sOfX (xBar - xTilde)
  set s₂ := ch.sOfX (xBar + xTilde)
  set S := (Finset.range (P R).n).filter fun k ↦
    (P R).knot k ∈ Set.Icc s₁ s₂ ∧ (P R).knot (k + 1) ∈ Set.Icc s₁ s₂
  have hRpos : 0 < R := by linarith
  have hs₁₂ : s₁ ≤ s₂ :=
    ch.sOfX_strictMono_and_lipschitz.1.monotoneOn
      (hsub ⟨le_rfl, by linarith⟩) (hsub ⟨by linarith, le_rfl⟩) (by linarith)
  have hfull_len : s₂ - s₁ ≤ 2 * Real.sqrt 2 * xTilde := by
    have h := (ch.sOfX_strictMono_and_lipschitz.2 (xBar - xTilde)
      (hsub ⟨le_rfl, by linarith⟩) (xBar + xTilde) (hsub ⟨by linarith, le_rfl⟩) (by linarith)).2
    linarith
  have hsum_len : ∑ k ∈ S, (P R).capLen k ≤ 2 * Real.sqrt 2 * xTilde := by
    simp_rw [OrderedCapPartition.capLen_def]
    refine (sum_sub_le_of_monotone_range (fun k hk ↦ ((P R).knot_strictMono k hk).le)
      (Finset.filter_subset _ _) hs₁₂ ?_).trans hfull_len
    intro k hk
    obtain ⟨_, hk1, hk2⟩ := Finset.mem_filter.mp hk
    exact ⟨hk1.1, hk2.2⟩
  have hmono_a := Γ.strictMonoOn_angle.monotoneOn
  have hdom_k : ∀ m ≤ (P R).n, (P R).knot m ∈ Γ.paramDomain := fun m hm ↦
    adm.sub_domain ⟨(P R).knot_zero.symm.le.trans ((P R).knot_mono_on (Nat.zero_le m) hm),
      ((P R).knot_mono_on hm le_rfl).trans (P R).knot_last.le⟩
  have hs₁_dom : s₁ ∈ Γ.paramDomain :=
    ch.sub_domain (ch.sOfX_mapsTo (hsub ⟨le_rfl, by linarith⟩))
  have hs₂_dom : s₂ ∈ Γ.paramDomain :=
    ch.sub_domain (ch.sOfX_mapsTo (hsub ⟨by linarith, le_rfl⟩))
  have hS_sub : S ⊆ Finset.range (P R).n := Finset.filter_subset _ _
  have hsum_alpha : ∑ k ∈ S, (P R).alpha Γ k ≤
      (Real.pi / 2) * qPhiDerivWithin ch.phi (Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b))
        xBar xTilde := by
    have hle_ang : ∑ k ∈ S, (P R).alpha Γ k ≤
        ∑ k ∈ S, (Γ.angle ((P R).knot (k + 1)) - Γ.angle ((P R).knot k)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < (P R).n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hd := (Γ.normal_diam_bounds (((P R).capIcc_subset_Icc hk_lt).trans adm.sub_domain)
        ((P R).knot_strictMono k hk_lt).le (by
          have h1 := hmono_a (adm.sub_domain ⟨le_rfl, (P R).lt_endpoints.le⟩) (hdom_k k hk_lt.le)
            ((P R).knot_zero.symm.le.trans ((P R).knot_mono_on (Nat.zero_le k) hk_lt.le))
          have h2 := hmono_a (hdom_k (k + 1) hk_lt)
            (adm.sub_domain ⟨(P R).lt_endpoints.le, le_rfl⟩)
            (((P R).knot_mono_on hk_lt le_rfl).trans (P R).knot_last.le)
          linarith [adm.angle_range, Real.pi_pos])).2
      rwa [← OrderedCapPartition.capIcc_def, ← OrderedCapPartition.alpha_def] at hd
    have htele := sum_sub_le_of_monotone_range
      (g := fun k ↦ Γ.angle ((P R).knot k))
      (fun k hk ↦ hmono_a (hdom_k k hk.le) (hdom_k (k + 1) hk)
        ((P R).knot_strictMono k hk).le)
      hS_sub
      (hmono_a hs₁_dom hs₂_dom hs₁₂)
      (fun k hk ↦ by
        obtain ⟨hk_r, hk1, hk2⟩ := Finset.mem_filter.mp hk
        have hk_lt := Finset.mem_range.mp hk_r
        exact ⟨hmono_a hs₁_dom (hdom_k k hk_lt.le) hk1.1,
          hmono_a (hdom_k (k + 1) hk_lt) hs₂_dom hk2.2⟩)
    have hqd := (ch.qPhiDerivWithin_bounds hxT hsub).1.1
    have hqd' : Γ.angle s₂ - Γ.angle s₁ ≤
        (Real.pi / 2) * qPhiDerivWithin ch.phi (Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b))
          xBar xTilde := by
      have hm := mul_le_mul_of_nonneg_left hqd (show 0 ≤ Real.pi / 2 by positivity)
      have hc : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp
      rwa [← mul_assoc, hc, one_mul] at hm
    exact (hle_ang.trans htele).trans hqd'
  -- Cauchy--Schwarz on `S`:
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun k ↦ Real.sqrt ((P R).capLen k)) (fun k ↦ Real.sqrt ((P R).alpha Γ k))
  have hsq_len : ∑ k ∈ S, (Real.sqrt ((P R).capLen k)) ^ 2 = ∑ k ∈ S, (P R).capLen k :=
    Finset.sum_congr rfl fun k hk ↦ Real.sq_sqrt
      ((P R).capLen_pos (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)).le
  have hsq_alpha : ∑ k ∈ S, (Real.sqrt ((P R).alpha Γ k)) ^ 2 = ∑ k ∈ S, (P R).alpha Γ k :=
    Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt
      (by rw [OrderedCapPartition.alpha_def]; exact Metric.diam_nonneg)
  rw [hsq_len, hsq_alpha] at hcs
  have hlb_sum : (S.card : ℝ) * Real.sqrt (adm.c_prod * R⁻¹) ≤
      ∑ k ∈ S, Real.sqrt ((P R).capLen k) * Real.sqrt ((P R).alpha Γ k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < (P R).n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    rw [← Real.sqrt_mul ((P R).capLen_pos hk_lt).le]
    exact Real.sqrt_le_sqrt (adm.terminal_prod hR k hk_lt).1
  have hcard_sq : (S.card : ℝ) ^ 2 * (adm.c_prod * R⁻¹) ≤
      (4 * Real.sqrt 2 * C_diag / c_q) * R⁻¹ := by
    have h1 : ((S.card : ℝ) * Real.sqrt (adm.c_prod * R⁻¹)) ^ 2 ≤
        (∑ k ∈ S, (P R).capLen k) * (∑ k ∈ S, (P R).alpha Γ k) :=
      (pow_le_pow_left₀ (by positivity) hlb_sum 2).trans hcs
    rw [mul_pow, Real.sq_sqrt (mul_nonneg adm.c_prod_pos.le (inv_nonneg.mpr hRpos.le))] at h1
    have hq_lo := (hq_asymp hxT hsub).1.1
    have hpi_le4 : Real.pi / 2 ≤ 2 := by
      have := Real.pi_le_four; linarith
    have hqd_nn : 0 ≤ qPhiDerivWithin ch.phi (Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b))
        xBar xTilde :=
      (mul_nonneg (by positivity) (norm_nonneg _)).trans (hq_asymp hxT hsub).2.1
    calc (S.card : ℝ) ^ 2 * (adm.c_prod * R⁻¹)
        ≤ (2 * Real.sqrt 2 * xTilde) *
            ((Real.pi / 2) * qPhiDerivWithin ch.phi
              (Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)) xBar xTilde) :=
          h1.trans (mul_le_mul hsum_len hsum_alpha
            (Finset.sum_nonneg fun _ _ ↦ by
              rw [OrderedCapPartition.alpha_def]; exact Metric.diam_nonneg)
            (by positivity))
      _ ≤ (2 * Real.sqrt 2 * xTilde) *
            (2 * qPhiDerivWithin ch.phi
              (Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)) xBar xTilde) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpi_le4 hqd_nn) (by positivity)
      _ = (4 * Real.sqrt 2 / c_q) *
            (c_q * (xTilde * qPhiDerivWithin ch.phi
              (Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)) xBar xTilde)) := by
          field_simp [hc_q_pos.ne']; ring
      _ ≤ (4 * Real.sqrt 2 / c_q) * (C_diag * R⁻¹) :=
          mul_le_mul_of_nonneg_left (hq_lo.trans hq_le) (by positivity)
      _ = (4 * Real.sqrt 2 * C_diag / c_q) * R⁻¹ := by ring
  have hcard_le : S.card ≤ N_diag := by
    have hpos_f : 0 < adm.c_prod * R⁻¹ := mul_pos adm.c_prod_pos (inv_pos.mpr hRpos)
    have hsq_le : (S.card : ℝ) ^ 2 ≤ 4 * Real.sqrt 2 * C_diag / (c_q * adm.c_prod) := by
      rw [le_div_iff₀ (mul_pos hc_q_pos adm.c_prod_pos)]
      have hm := le_of_mul_le_mul_right (by
        calc ((S.card : ℝ) ^ 2 * adm.c_prod) * R⁻¹
            = (S.card : ℝ) ^ 2 * (adm.c_prod * R⁻¹) := by ring
          _ ≤ (4 * Real.sqrt 2 * C_diag / c_q) * R⁻¹ := hcard_sq) (inv_pos.mpr hRpos)
      have hm2 := mul_le_mul_of_nonneg_right hm hc_q_pos.le
      have hc : (4 * Real.sqrt 2 * C_diag / c_q) * c_q = 4 * Real.sqrt 2 * C_diag :=
        div_mul_cancel₀ _ hc_q_pos.ne'
      linarith
    have h1 : (S.card : ℝ) ≤ Real.sqrt (4 * Real.sqrt 2 * C_diag / (c_q * adm.c_prod)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg S.card)]
      exact Real.sqrt_le_sqrt hsq_le
    exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
  refine ⟨hcard_le, fun i hi j hj hs₁_i hs₂_j ↦ ?_⟩
  rw [OrderedCapPartition.capIcc_def] at hs₁_i hs₂_j
  rcases le_or_gt j (i + 1) with hj_small | hj_gt
  · have hi_le_j1 : i ≤ j + 1 := by
      by_contra hlt
      rw [not_le] at hlt
      have hlt_k : (P R).knot (j + 1) < (P R).knot i :=
        (P R).knot_strictMono_on hlt hi.le
      linarith [hs₁_i.1, hs₂_j.2]
    omega
  · have hsub_Ioo : Finset.Ioo i j ⊆ S := by
      intro k hk
      rw [Finset.mem_Ioo] at hk
      have hk_lt : k < (P R).n := lt_trans hk.2 hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, ?_, ?_⟩
      · exact ⟨hs₁_i.2.trans ((P R).knot_mono_on (Nat.succ_le_of_lt hk.1) hk_lt.le),
          ((P R).knot_mono_on hk.2.le hj.le).trans hs₂_j.1⟩
      · exact ⟨hs₁_i.2.trans ((P R).knot_mono_on (by omega) (Nat.succ_le_of_lt hk_lt)),
          ((P R).knot_mono_on (Nat.succ_le_of_lt hk.2) hj.le).trans hs₂_j.1⟩
    have hcard_ioo := (Finset.card_le_card hsub_Ioo).trans hcard_le
    rw [Nat.card_Ioo] at hcard_ioo
    omega

end RotatedGraphChart

end ConvexPlanarCurve

end Papers.arxiv_2609_20643
