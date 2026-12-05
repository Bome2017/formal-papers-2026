module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Khan, Akram Bin Sediq, Sara Azadegi
   Naeini, Raviraj S. Adve, "Agentic Autoresearch for Cell-Edge Power Control: Radically
   Redefining the Researcher's Role", arXiv:2608.26093 (v1), https://arxiv.org/abs/2608.26093.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.StandardInterference
public import Papers.arxiv_2608_26093.Model

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Renormalized SINR Balancing Recursion and Max-Min Optimality

Formalizes the classical SINR balancing recursion (`\eqref{eq:recursion}`) and proves all three
parts of Proposition 1 plus losslessness of the SINR-profile
reparameterization from Section IV of
Khan, Bin Sediq, Azadegi Naeini, and Adve (`arXiv:2608.26093v1`).

## Main declarations

- `IsPosWeight`: positivity predicate `∀ u, 0 < w u` for target SINR profiles.
- `normInterference`, `weightedInterference`, `balancingStep`: normalized interference map
  `F_{k,b}(p) = ℬ_{k,b}(p) / |h_{k,b,b}|^2` and renormalized recursion
  `T_w(p) = P_max · (w ⊙ F(p)) / max(w ⊙ F(p))` (`\eqref{eq:recursion}`).
- `isStandardInterference_weightedInterference`: bridges `w ⊙ F` to
  `Optimization.IsStandardInterference` via `Optimization.affineInterference`.
- `balancingStep_smul_weight`: positive scale invariance `T_{c • w}(p) = T_w(p)` for `c > 0`.
- `balancingStep_fixedPoint_iff`: Proposition 1(i), characterizing fixed points of `T_w` by
  `γ(p) = c • w` (`c > 0`) and peak power `max_{k,b} p_{k,b} = P_max`.
- `balancingFixedPoint`, `balancingFixedPoint_unique`, `tendsto_balancingStep_iterate`:
  Proposition 1(iii), proving existence, uniqueness, and global geometric convergence of
  `T_w^[n] p₀` to the unique fixed point from every positive initialization `p₀ > 0`.
- `maxMinOptimalPower`, `maxMinOptimalPower_optimal`, `eq_maxMinOptimalPower_of_min_rate_ge`:
  Proposition 1(ii), proving that for `w ≡ 1` the fixed point `p^*(H)` is the unique global
  max-min-rate (and `K_q = 1` SLqP) optimum over `[0, P_max]^{K×B}`.
- `lossless_sinr_reparameterization`: every positive feasible allocation with peak power `P_max`
  is the unique balancing fixed point of its own SINR profile `γ(p)`.

## Source correspondence

From `workshop_autoresearch.tex`:
- : `normInterference`, `weightedInterference`, `balancingStep`,
  `balancingStep_smul_weight`.
- : `balancingStep_fixedPoint_iff` (part (i)),
  `maxMinOptimalPower_optimal` and `eq_maxMinOptimalPower_of_min_rate_ge` (part (ii)),
  `tendsto_balancingStep_iterate` and `balancingFixedPoint_unique` (part (iii)).

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2608_26093

/-! ### Balancing Recursion and Standard Interference Structure -/

section BalancingDefs

variable {K B : ℕ} (net : DownlinkNetwork K B)

/-- A target SINR profile `w : Fin K × Fin B → ℝ` is valid when every user target `w u` is
strictly positive. -/
def IsPosWeight (w : Fin K × Fin B → ℝ) : Prop :=
  ∀ u, 0 < w u

/-- Characterization of `IsPosWeight`. -/
@[simp]
theorem isPosWeight_iff (w : Fin K × Fin B → ℝ) :
    IsPosWeight w ↔ ∀ u, 0 < w u :=
  Iff.rfl

/-- Normalized interference-plus-noise map `F_{k,b}(p) = ℬ_{k,b}(p) / |h_{k,b,b}|^2`
(`\eqref{eq:recursion}`). -/
noncomputable def normInterference (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) : ℝ :=
  interferencePlusNoise net p u / net.gain u.1 u.2 u.2

/-- Definitional unfolding of `normInterference`. -/
theorem normInterference_def (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    normInterference net p u = interferencePlusNoise net p u / net.gain u.1 u.2 u.2 :=
  rfl

/-- Evaluation of `normInterference`. -/
@[simp]
theorem normInterference_apply (p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    normInterference net p u = interferencePlusNoise net p u / net.gain u.1 u.2 u.2 :=
  rfl

/-- Weighted interference map `(w ⊙ F(p))_{k,b} = w_{k,b} · F_{k,b}(p)`. -/
noncomputable def weightedInterference (w p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) : ℝ :=
  w u * normInterference net p u

/-- Definitional unfolding of `weightedInterference`. -/
theorem weightedInterference_def (w p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    weightedInterference net w p u = w u * normInterference net p u :=
  rfl

/-- Evaluation of `weightedInterference`. -/
@[simp]
theorem weightedInterference_apply (w p : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    weightedInterference net w p u = w u * normInterference net p u :=
  rfl

/-- One step of the renormalized SINR balancing recursion
`T_w(p) = P_max · (w ⊙ F(p)) / max(w ⊙ F(p))` (`\eqref{eq:recursion}`). -/
noncomputable def balancingStep [NeZero K] [NeZero B] (w p : Fin K × Fin B → ℝ)
    (u : Fin K × Fin B) : ℝ :=
  net.pMax * (weightedInterference net w p u / peakPower (weightedInterference net w p))

/-- Definitional unfolding of `balancingStep`. -/
theorem balancingStep_def [NeZero K] [NeZero B] (w p : Fin K × Fin B → ℝ)
    (u : Fin K × Fin B) :
    balancingStep net w p u =
      net.pMax * (weightedInterference net w p u / peakPower (weightedInterference net w p)) :=
  rfl

/-- Evaluation of `balancingStep`. -/
@[simp]
theorem balancingStep_apply [NeZero K] [NeZero B] (w p : Fin K × Fin B → ℝ)
    (u : Fin K × Fin B) :
    balancingStep net w p u =
      net.pMax * (weightedInterference net w p u / peakPower (weightedInterference net w p)) :=
  rfl

end BalancingDefs

section StandardInterferenceBridge

variable {K B : ℕ} (net : DownlinkNetwork K B)

/-- Coupling matrix `A_{(k,b),(k',b')} = w_{k,b} |h_{k,b,b'}|^2 / |h_{k,b,b}|^2` (for
`(k',b') ≠ (k,b)`, and `0` on the diagonal) representing `w ⊙ F` as an affine interference
operator. -/
noncomputable def couplingMatrix (w : Fin K × Fin B → ℝ)
    (u v : Fin K × Fin B) : ℝ :=
  by
    classical
    exact if v = u then 0 else w u * net.gain u.1 u.2 v.2 / net.gain u.1 u.2 u.2

/-- Effective receiver noise vector `σ_{k,b} = w_{k,b} σ^2 / |h_{k,b,b}|^2` for `w ⊙ F`. -/
noncomputable def effNoiseVector (w : Fin K × Fin B → ℝ) (u : Fin K × Fin B) : ℝ :=
  w u * net.noise / net.gain u.1 u.2 u.2

/-- `weightedInterference net w` is an instance of `Optimization.affineInterference`. -/
theorem weightedInterference_eq_affineInterference (w : Fin K × Fin B → ℝ) :
    weightedInterference net w =
      Optimization.affineInterference (couplingMatrix net w) (effNoiseVector net w) := by
  classical
  ext p u
  rw [weightedInterference_apply, normInterference_apply, interferencePlusNoise_eq_sum_ne,
    Optimization.affineInterference_apply]
  simp only [couplingMatrix, effNoiseVector, ite_mul, zero_mul]
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ u)]
  simp only [↓reduceIte, add_zero]
  have hsum :
      ∑ v ∈ Finset.univ.erase u,
        (if v = u then 0 else w u * net.gain u.1 u.2 v.2 / net.gain u.1 u.2 u.2 * p v) =
      ∑ v ∈ Finset.univ.erase u,
        w u * net.gain u.1 u.2 v.2 / net.gain u.1 u.2 u.2 * p v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hv).1
  rw [hsum, add_div, mul_add]
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  · ring

/-- For any strictly positive target SINR profile `w > 0`, the weighted interference map
`p ↦ w ⊙ F(p)` is a Yates standard interference function (`Optimization.IsStandardInterference`). -/
theorem isStandardInterference_weightedInterference [NeZero K] [NeZero B]
    {w : Fin K × Fin B → ℝ} (hw : IsPosWeight w) :
    Optimization.IsStandardInterference (weightedInterference net w) := by
  classical
  rw [weightedInterference_eq_affineInterference]
  refine Optimization.isStandardInterference_affineInterference ?_ ?_
  · intro u v
    dsimp [couplingMatrix]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hw u).le (net.gain_nonneg u.1 u.2 v.2))
        (net.own_gain_pos u.1 u.2).le
  · intro u
    exact div_pos (mul_pos (hw u) net.noise_pos) (net.own_gain_pos u.1 u.2)

/-- For any positive weight `w > 0` and nonnegative power vector `p ≥ 0`, `w ⊙ F(p)` is
strictly positive. -/
theorem weightedInterference_pos {w p : Fin K × Fin B → ℝ} (hw : IsPosWeight w)
    (hp : ∀ u, 0 ≤ p u) (u : Fin K × Fin B) :
    0 < weightedInterference net w p u := by
  rw [weightedInterference_apply, normInterference_apply]
  exact mul_pos (hw u)
    (div_pos (interferencePlusNoise_pos net hp u) (net.own_gain_pos u.1 u.2))

end StandardInterferenceBridge

/-! ### Range, Scale Invariance, and Fixed-Point Characterization (Proposition 1(i)) -/

section BalancingFixedPointCharacterization

variable {K B : ℕ} [NeZero K] [NeZero B] (net : DownlinkNetwork K B)

/-- Each step `balancingStep net w p` of the balancing recursion produces a strictly positive
power vector whenever `w > 0` and `p ≥ 0`. -/
theorem balancingStep_pos {w p : Fin K × Fin B → ℝ} (hw : IsPosWeight w) (hp : ∀ u, 0 ≤ p u) :
    IsPosPower (balancingStep net w p) := by
  intro u
  rw [balancingStep_apply]
  exact mul_pos net.pMax_pos
    (div_pos (weightedInterference_pos net hw hp u)
      (peakPower_pos (weightedInterference_pos net hw hp)))

/-- Each step `balancingStep net w p` satisfies `balancingStep net w p u ≤ P_max`. -/
theorem balancingStep_le_pMax {w p : Fin K × Fin B → ℝ} (hw : IsPosWeight w) (hp : ∀ u, 0 ≤ p u)
    (u : Fin K × Fin B) :
    balancingStep net w p u ≤ net.pMax := by
  rw [balancingStep_apply]
  have hpeak : 0 < peakPower (weightedInterference net w p) :=
    peakPower_pos (weightedInterference_pos net hw hp)
  have hdiv :
      weightedInterference net w p u / peakPower (weightedInterference net w p) ≤ 1 :=
    (div_le_one hpeak).mpr (le_peakPower (weightedInterference net w p) u)
  calc
    net.pMax * (weightedInterference net w p u / peakPower (weightedInterference net w p))
      ≤ net.pMax * 1 := mul_le_mul_of_nonneg_left hdiv net.pMax_pos.le
    _ = net.pMax := mul_one _

/-- Each step `balancingStep net w p` produces a feasible power allocation. -/
theorem isFeasiblePower_balancingStep {w p : Fin K × Fin B → ℝ} (hw : IsPosWeight w)
    (hp : ∀ u, 0 ≤ p u) :
    IsFeasiblePower net (balancingStep net w p) :=
  fun u ↦ ⟨(balancingStep_pos net hw hp u).le, balancingStep_le_pMax net hw hp u⟩

/-- The peak power of `balancingStep net w p` equals `P_max` for every `w > 0` and `p ≥ 0`. -/
theorem peakPower_balancingStep {w p : Fin K × Fin B → ℝ} (hw : IsPosWeight w)
    (hp : ∀ u, 0 ≤ p u) :
    peakPower (balancingStep net w p) = net.pMax := by
  refine le_antisymm ((peakPower_le_iff _ _).mpr (balancingStep_le_pMax net hw hp)) ?_
  obtain ⟨u₀, -, hu₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (weightedInterference net w p)
  have hu₀_pos : 0 < weightedInterference net w p u₀ := weightedInterference_pos net hw hp u₀
  have heq : balancingStep net w p u₀ = net.pMax := by
    rw [balancingStep_apply, peakPower_def, hu₀, div_self hu₀_pos.ne', mul_one]
  exact heq ▸ le_peakPower (balancingStep net w p) u₀

private lemma peakPower_smul {c : ℝ} (hc : 0 < c) (x : Fin K × Fin B → ℝ) :
    peakPower (c • x) = c * peakPower x := by
  refine le_antisymm ?_ ?_
  · rw [peakPower_le_iff]
    intro u
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_peakPower x u) hc.le
  · obtain ⟨u₀, -, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    have hle : (c • x) u₀ ≤ peakPower (c • x) := le_peakPower (c • x) u₀
    simp only [Pi.smul_apply, smul_eq_mul] at hle
    rwa [peakPower_def, hu₀]

/-- Positive scale invariance of the balancing recursion: scaling `w` by `c > 0` leaves
`balancingStep` unchanged. -/
theorem balancingStep_smul_weight {c : ℝ} (hc : 0 < c) (w p : Fin K × Fin B → ℝ) :
    balancingStep net (c • w) p = balancingStep net w p := by
  ext u
  have hvec : weightedInterference net (c • w) p = c • weightedInterference net w p := by
    ext v
    simp only [weightedInterference_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpeak :
      peakPower (weightedInterference net (c • w) p) =
        c * peakPower (weightedInterference net w p) := by
    rw [hvec]
    exact peakPower_smul hc (weightedInterference net w p)
  rw [balancingStep_apply, balancingStep_apply, hpeak, hvec]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hc.ne']

/-- **Proposition 1(i).** For a positive target SINR profile `w > 0` and
nonnegative power vector `p ≥ 0`, `p` is a fixed point of the balancing recursion
(`balancingStep net w p = p`) if and only if `γ(p) = c • w` for some `c > 0` and
`max_{k,b} p_{k,b} = P_max`. -/
theorem balancingStep_fixedPoint_iff {w p : Fin K × Fin B → ℝ} (hw : IsPosWeight w)
    (hp : ∀ u, 0 ≤ p u) :
    balancingStep net w p = p ↔
      (∃ c : ℝ, 0 < c ∧ sinr net p = c • w) ∧ peakPower p = net.pMax := by
  constructor
  · intro hfix
    have hpeak_wF : 0 < peakPower (weightedInterference net w p) :=
      peakPower_pos (weightedInterference_pos net hw hp)
    refine ⟨⟨net.pMax / peakPower (weightedInterference net w p),
      div_pos net.pMax_pos hpeak_wF, ?_⟩, ?_⟩
    · ext u
      have hu : balancingStep net w p u = p u := congr_fun hfix u
      rw [balancingStep_apply, weightedInterference_apply, normInterference_apply] at hu
      have hB : 0 < interferencePlusNoise net p u := interferencePlusNoise_pos net hp u
      have hG : 0 < net.gain u.1 u.2 u.2 := net.own_gain_pos u.1 u.2
      rw [sinr_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hB.ne', hG.ne', hpeak_wF.ne', net.pMax_pos.ne'] at hu ⊢
      linarith [show p u * net.gain u.1 u.2 u.2 * peakPower (weightedInterference net w p) =
        net.gain u.1 u.2 u.2 * peakPower (weightedInterference net w p) * p u by ring,
        show net.pMax * w u * interferencePlusNoise net p u =
        net.pMax * w u * interferencePlusNoise net p u by rfl]
    · rw [← hfix]
      exact peakPower_balancingStep net hw hp
  · rintro ⟨⟨c, hc, hsinr⟩, hpeak⟩
    have hwF_eq : weightedInterference net w p = c⁻¹ • p := by
      ext u
      have hsu : sinr net p u = c * w u := by
        simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hsinr u
      rw [sinr_apply] at hsu
      have hB : 0 < interferencePlusNoise net p u := interferencePlusNoise_pos net hp u
      have hG : 0 < net.gain u.1 u.2 u.2 := net.own_gain_pos u.1 u.2
      rw [weightedInterference_apply, normInterference_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hc.ne', hB.ne', hG.ne'] at hsu ⊢
      linarith
    have hpeak_wF : peakPower (weightedInterference net w p) = c⁻¹ * net.pMax := by
      rw [hwF_eq, peakPower_smul (inv_pos.mpr hc), hpeak]
    ext u
    rw [balancingStep_apply, hpeak_wF, hwF_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hc.ne', net.pMax_pos.ne']

end BalancingFixedPointCharacterization

/-! ### Hilbert Oscillation Contraction and Global Convergence (Proposition 1(iii)) -/

section BalancingConvergence

variable {K B : ℕ} [NeZero K] [NeZero B] (net : DownlinkNetwork K B)

/-- Minimum componentwise ratio `min_u (p u / q u)` between two power allocations. -/
noncomputable def minRatio (p q : Fin K × Fin B → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun u ↦ p u / q u)

/-- Maximum componentwise ratio `max_u (p u / q u)` between two power allocations. -/
noncomputable def maxRatio (p q : Fin K × Fin B → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun u ↦ p u / q u)

/-- Multiplicative Hilbert oscillation `max_u (p u / q u) / min_u (p u / q u)` between two
strictly positive power allocations. -/
noncomputable def oscillationRatio (p q : Fin K × Fin B → ℝ) : ℝ :=
  maxRatio p q / minRatio p q

private lemma minRatio_pos {p q : Fin K × Fin B → ℝ} (hp : IsPosPower p) (hq : IsPosPower q) :
    0 < minRatio p q := by
  rw [minRatio, Finset.lt_inf'_iff]
  intro u _
  exact div_pos (hp u) (hq u)

private lemma minRatio_le_div (p q : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    minRatio p q ≤ p u / q u :=
  Finset.inf'_le (fun v ↦ p v / q v) (Finset.mem_univ u)

private lemma div_le_maxRatio (p q : Fin K × Fin B → ℝ) (u : Fin K × Fin B) :
    p u / q u ≤ maxRatio p q :=
  Finset.le_sup' (fun v ↦ p v / q v) (Finset.mem_univ u)

private lemma minRatio_le_maxRatio (p q : Fin K × Fin B → ℝ) :
    minRatio p q ≤ maxRatio p q := by
  obtain ⟨u₀⟩ := (inferInstance : Nonempty (Fin K × Fin B))
  exact le_trans (minRatio_le_div p q u₀) (div_le_maxRatio p q u₀)

private lemma maxRatio_pos {p q : Fin K × Fin B → ℝ} (hp : IsPosPower p) (hq : IsPosPower q) :
    0 < maxRatio p q :=
  lt_of_lt_of_le (minRatio_pos hp hq) (minRatio_le_maxRatio p q)

private lemma one_le_oscillationRatio {p q : Fin K × Fin B → ℝ} (hp : IsPosPower p)
    (hq : IsPosPower q) :
    1 ≤ oscillationRatio p q :=
  (one_le_div (minRatio_pos hp hq)).mpr (minRatio_le_maxRatio p q)

private lemma minRatio_le_one_le_maxRatio_of_peakPower_eq {p q : Fin K × Fin B → ℝ}
    (hq : IsPosPower q) (hpeak : peakPower p = peakPower q) :
    minRatio p q ≤ 1 ∧ 1 ≤ maxRatio p q := by
  obtain ⟨u₁, -, hu₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  obtain ⟨u₂, -, hu₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  have h1 : 1 ≤ maxRatio p q := by
    have hle : q u₁ ≤ p u₁ := by
      calc
        q u₁ ≤ peakPower q := le_peakPower q u₁
        _ = peakPower p := hpeak.symm
        _ = p u₁ := hu₁
    exact le_trans ((one_le_div (hq u₁)).mpr hle) (div_le_maxRatio p q u₁)
  have h2 : minRatio p q ≤ 1 := by
    have hle : p u₂ ≤ q u₂ := by
      calc
        p u₂ ≤ peakPower p := le_peakPower p u₂
        _ = peakPower q := hpeak
        _ = q u₂ := hu₂
    exact le_trans (minRatio_le_div p q u₂) ((div_le_one (hq u₂)).mpr hle)
  exact ⟨h2, h1⟩

private lemma abs_sub_le_pMax_mul_oscillationRatio_sub_one {p q : Fin K × Fin B → ℝ}
    (hp : IsPosPower p) (hq : IsPosPower q)
    (hpeak_p : peakPower p = net.pMax) (hpeak_q : peakPower q = net.pMax)
    (u : Fin K × Fin B) :
    |p u - q u| ≤ net.pMax * (oscillationRatio p q - 1) := by
  obtain ⟨hm1, hM1⟩ :=
    minRatio_le_one_le_maxRatio_of_peakPower_eq hq (hpeak_p.trans hpeak_q.symm)
  have hm_pos : 0 < minRatio p q := minRatio_pos hp hq
  have hq_pos : 0 < q u := hq u
  have hq_le : q u ≤ net.pMax := hpeak_q ▸ le_peakPower q u
  have hlow : minRatio p q * q u ≤ p u := (le_div_iff₀ hq_pos).mp (minRatio_le_div p q u)
  have hhigh : p u ≤ maxRatio p q * q u := (div_le_iff₀ hq_pos).mp (div_le_maxRatio p q u)
  have hM_bound : maxRatio p q - 1 ≤ oscillationRatio p q - 1 := by
    have hle : maxRatio p q ≤ maxRatio p q / minRatio p q :=
      le_div_self (maxRatio_pos hp hq).le hm_pos hm1
    linarith [show oscillationRatio p q = maxRatio p q / minRatio p q from rfl]
  have hm_bound : 1 - minRatio p q ≤ oscillationRatio p q - 1 := by
    have hmul : (1 - minRatio p q) * minRatio p q ≤ maxRatio p q - minRatio p q := by
      nlinarith [minRatio_le_maxRatio p q]
    have hdiv : 1 - minRatio p q ≤ (maxRatio p q - minRatio p q) / minRatio p q :=
      (le_div_iff₀ hm_pos).mpr hmul
    have hrew : (maxRatio p q - minRatio p q) / minRatio p q = oscillationRatio p q - 1 := by
      rw [oscillationRatio, sub_div, div_self hm_pos.ne']
    linarith
  rw [abs_sub_le_iff]
  constructor
  · calc
      p u - q u ≤ (maxRatio p q - 1) * q u := by linarith
      _ ≤ (oscillationRatio p q - 1) * net.pMax :=
        mul_le_mul hM_bound hq_le hq_pos.le (by linarith [one_le_oscillationRatio hp hq])
      _ = net.pMax * (oscillationRatio p q - 1) := mul_comm _ _
  · calc
      q u - p u ≤ (1 - minRatio p q) * q u := by linarith
      _ ≤ (oscillationRatio p q - 1) * net.pMax :=
        mul_le_mul hm_bound hq_le hq_pos.le (by linarith [one_le_oscillationRatio hp hq])
      _ = net.pMax * (oscillationRatio p q - 1) := mul_comm _ _

/-- Uniform interference upper bound `B_max` across all users on `[0, P_max]^{K×B}`. -/
noncomputable def interfUpperBound : ℝ :=
  ((K * B : ℕ) : ℝ) *
    (Finset.univ.sup' Finset.univ_nonempty
      fun t : (Fin K × Fin B) × Fin B ↦ net.gain t.1.1 t.1.2 t.2) * net.pMax

/-- Strict contraction factor `λ = B_max / (σ^2 + B_max) ∈ [0, 1)` governing the Hilbert
projective oscillation decay of `balancingStep`. -/
noncomputable def contractionFactor : ℝ :=
  interfUpperBound net / (net.noise + interfUpperBound net)

private lemma interfUpperBound_nonneg : 0 ≤ interfUpperBound net := by
  obtain ⟨u₀⟩ := (inferInstance : Nonempty (Fin K × Fin B))
  have hgain :
      0 ≤ Finset.univ.sup' Finset.univ_nonempty
        fun t : (Fin K × Fin B) × Fin B ↦ net.gain t.1.1 t.1.2 t.2 :=
    le_trans (net.gain_nonneg u₀.1 u₀.2 u₀.2)
      (Finset.le_sup' (fun t : (Fin K × Fin B) × Fin B ↦ net.gain t.1.1 t.1.2 t.2)
        (Finset.mem_univ (u₀, u₀.2)))
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hgain) net.pMax_pos.le

private lemma contractionFactor_nonneg : 0 ≤ contractionFactor net :=
  div_nonneg (interfUpperBound_nonneg net)
    (by linarith [net.noise_pos, interfUpperBound_nonneg net])

private lemma contractionFactor_lt_one : contractionFactor net < 1 :=
  (div_lt_one (by linarith [net.noise_pos, interfUpperBound_nonneg net])).mpr
    (by linarith [net.noise_pos])

private lemma sum_interference_le_interfUpperBound {q : Fin K × Fin B → ℝ} (hq : IsPosPower q)
    (hpeak_q : peakPower q = net.pMax) (u : Fin K × Fin B) :
    (∑ v ∈ Finset.univ.erase u, net.gain u.1 u.2 v.2 * q v) ≤ interfUpperBound net := by
  let gMax : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty
      fun t : (Fin K × Fin B) × Fin B ↦ net.gain t.1.1 t.1.2 t.2
  have hgMax_nonneg : 0 ≤ gMax :=
    le_trans (net.gain_nonneg u.1 u.2 u.2)
      (Finset.le_sup' (fun t : (Fin K × Fin B) × Fin B ↦ net.gain t.1.1 t.1.2 t.2)
        (Finset.mem_univ (u, u.2)))
  have hterm : ∀ v ∈ Finset.univ.erase u, net.gain u.1 u.2 v.2 * q v ≤ gMax * net.pMax := by
    intro v _
    have hg : net.gain u.1 u.2 v.2 ≤ gMax :=
      Finset.le_sup' (fun t : (Fin K × Fin B) × Fin B ↦ net.gain t.1.1 t.1.2 t.2)
        (Finset.mem_univ (u, v.2))
    have hqv : q v ≤ net.pMax := hpeak_q ▸ le_peakPower q v
    exact mul_le_mul hg hqv (hq v).le hgMax_nonneg
  have hcard : ((Finset.univ.erase u).card : ℝ) ≤ ((K * B : ℕ) : ℝ) := by
    exact_mod_cast le_trans (Finset.card_erase_le)
      (by simp [Fintype.card_prod])
  calc
    ∑ v ∈ Finset.univ.erase u, net.gain u.1 u.2 v.2 * q v
      ≤ ∑ _ ∈ Finset.univ.erase u, gMax * net.pMax := Finset.sum_le_sum hterm
    _ = ((Finset.univ.erase u).card : ℝ) * (gMax * net.pMax) := by
        simp [nsmul_eq_mul]
    _ ≤ ((K * B : ℕ) : ℝ) * (gMax * net.pMax) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hgMax_nonneg net.pMax_pos.le)
    _ = interfUpperBound net := by
        dsimp [interfUpperBound, gMax]
        ring

/-- Geometric contraction of the Hilbert oscillation ratio `oscillationRatio (T_w p) (T_w q) - 1`
under `balancingStep`. -/
theorem oscillationRatio_balancingStep_sub_one_le {w p q : Fin K × Fin B → ℝ}
    (hw : IsPosWeight w) (hp : IsPosPower p) (hq : IsPosPower q)
    (hpeak_p : peakPower p = net.pMax) (hpeak_q : peakPower q = net.pMax) :
    oscillationRatio (balancingStep net w p) (balancingStep net w q) - 1 ≤
      contractionFactor net * (oscillationRatio p q - 1) := by
  obtain ⟨hm1, hM1⟩ :=
    minRatio_le_one_le_maxRatio_of_peakPower_eq hq (hpeak_p.trans hpeak_q.symm)
  have hm_pos : 0 < minRatio p q := minRatio_pos hp hq
  let m := minRatio p q
  let M := maxRatio p q
  let lam := contractionFactor net
  have hlam0 : 0 ≤ lam := contractionFactor_nonneg net
  have hlam1 : lam < 1 := contractionFactor_lt_one net
  have hden_pos : 0 < 1 - lam * (1 - m) := by nlinarith
  have hratio_bounds :
      ∀ u, 1 - lam * (1 - m) ≤ balancingStep net w p u / balancingStep net w q u *
            (peakPower (weightedInterference net w p) /
              peakPower (weightedInterference net w q)) ∧
          balancingStep net w p u / balancingStep net w q u *
            (peakPower (weightedInterference net w p) /
              peakPower (weightedInterference net w q)) ≤ 1 + lam * (M - 1) := by
    intro u
    have hpeak_wp : 0 < peakPower (weightedInterference net w p) :=
      peakPower_pos (weightedInterference_pos net hw hp.nonneg)
    have hpeak_wq : 0 < peakPower (weightedInterference net w q) :=
      peakPower_pos (weightedInterference_pos net hw hq.nonneg)
    have hG : 0 < net.gain u.1 u.2 u.2 := net.own_gain_pos u.1 u.2
    have hBq : 0 < interferencePlusNoise net q u := interferencePlusNoise_pos net hq.nonneg u
    have hcancel :
        balancingStep net w p u / balancingStep net w q u *
          (peakPower (weightedInterference net w p) /
            peakPower (weightedInterference net w q)) =
          interferencePlusNoise net p u / interferencePlusNoise net q u := by
      rw [balancingStep_apply, balancingStep_apply, weightedInterference_apply,
        weightedInterference_apply, normInterference_apply, normInterference_apply]
      field_simp [net.pMax_pos.ne', hpeak_wp.ne', hpeak_wq.ne', (hw u).ne', hG.ne', hBq.ne']
    rw [hcancel]
    let S_q : ℝ := ∑ v ∈ Finset.univ.erase u, net.gain u.1 u.2 v.2 * q v
    have hSq_nonneg : 0 ≤ S_q :=
      Finset.sum_nonneg fun v _ ↦ mul_nonneg (net.gain_nonneg u.1 u.2 v.2) (hq v).le
    have hSq_le : S_q ≤ interfUpperBound net :=
      sum_interference_le_interfUpperBound net hq hpeak_q u
    have hfrac_le : S_q / (S_q + net.noise) ≤ lam := by
      rw [div_le_iff₀ (by linarith [net.noise_pos])]
      dsimp [lam, contractionFactor]
      rw [div_mul_eq_mul_div,
        le_div_iff₀ (by linarith [net.noise_pos, interfUpperBound_nonneg net])]
      nlinarith [net.noise_pos]
    have hBp_low : net.noise + m * S_q ≤ interferencePlusNoise net p u := by
      rw [interferencePlusNoise_eq_sum_ne]
      have hsum : m * S_q ≤ ∑ v ∈ Finset.univ.erase u, net.gain u.1 u.2 v.2 * p v := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hmv : m * q v ≤ p v := (le_div_iff₀ (hq v)).mp (minRatio_le_div p q v)
        calc
          m * (net.gain u.1 u.2 v.2 * q v) = net.gain u.1 u.2 v.2 * (m * q v) := by ring
          _ ≤ net.gain u.1 u.2 v.2 * p v :=
              mul_le_mul_of_nonneg_left hmv (net.gain_nonneg u.1 u.2 v.2)
      linarith
    have hBp_high : interferencePlusNoise net p u ≤ net.noise + M * S_q := by
      rw [interferencePlusNoise_eq_sum_ne]
      have hsum : ∑ v ∈ Finset.univ.erase u, net.gain u.1 u.2 v.2 * p v ≤ M * S_q := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hMv : p v ≤ M * q v := (div_le_iff₀ (hq v)).mp (div_le_maxRatio p q v)
        calc
          net.gain u.1 u.2 v.2 * p v ≤ net.gain u.1 u.2 v.2 * (M * q v) :=
            mul_le_mul_of_nonneg_left hMv (net.gain_nonneg u.1 u.2 v.2)
          _ = M * (net.gain u.1 u.2 v.2 * q v) := by ring
      linarith
    have hBq_eq : interferencePlusNoise net q u = S_q + net.noise :=
      interferencePlusNoise_eq_sum_ne net q u
    constructor
    · rw [le_div_iff₀ hBq, hBq_eq]
      have h1 : (1 - lam * (1 - m)) * (S_q + net.noise) ≤ net.noise + m * S_q := by
        have hmul : S_q ≤ lam * (S_q + net.noise) :=
          (div_le_iff₀ (by linarith [net.noise_pos])).mp hfrac_le
        nlinarith [hm1]
      linarith
    · rw [div_le_iff₀ hBq, hBq_eq]
      have h2 : net.noise + M * S_q ≤ (1 + lam * (M - 1)) * (S_q + net.noise) := by
        have hmul : S_q ≤ lam * (S_q + net.noise) :=
          (div_le_iff₀ (by linarith [net.noise_pos])).mp hfrac_le
        nlinarith [hM1]
      linarith
  let C : ℝ :=
    peakPower (weightedInterference net w p) / peakPower (weightedInterference net w q)
  have hC_pos : 0 < C :=
    div_pos (peakPower_pos (weightedInterference_pos net hw hp.nonneg))
      (peakPower_pos (weightedInterference_pos net hw hq.nonneg))
  have hmin_ge :
      (1 - lam * (1 - m)) / C ≤ minRatio (balancingStep net w p) (balancingStep net w q) := by
    rw [minRatio, Finset.le_inf'_iff]
    intro u _
    rw [div_le_iff₀ hC_pos]
    exact (hratio_bounds u).1
  have hmax_le :
      maxRatio (balancingStep net w p) (balancingStep net w q) ≤ (1 + lam * (M - 1)) / C := by
    rw [maxRatio, Finset.sup'_le_iff]
    intro u _
    rw [le_div_iff₀ hC_pos]
    exact (hratio_bounds u).2
  have hosc_le :
      oscillationRatio (balancingStep net w p) (balancingStep net w q) ≤
        (1 + lam * (M - 1)) / (1 - lam * (1 - m)) := by
    rw [oscillationRatio]
    have hnum_nonneg : 0 ≤ (1 + lam * (M - 1)) / C :=
      div_nonneg (by nlinarith) hC_pos.le
    calc
      maxRatio (balancingStep net w p) (balancingStep net w q) /
          minRatio (balancingStep net w p) (balancingStep net w q)
        ≤ ((1 + lam * (M - 1)) / C) / ((1 - lam * (1 - m)) / C) :=
          div_le_div₀ hnum_nonneg hmax_le (div_pos hden_pos hC_pos) hmin_ge
      _ = (1 + lam * (M - 1)) / (1 - lam * (1 - m)) :=
          div_div_div_cancel_right₀ hC_pos.ne' _ _
  have hfrac_sub :
      (1 + lam * (M - 1)) / (1 - lam * (1 - m)) - 1 ≤ lam * (M / m - 1) := by
    rw [div_sub_one hden_pos.ne', div_le_iff₀ hden_pos]
    have hnum : 1 + lam * (M - 1) - (1 - lam * (1 - m)) = lam * (M - m) := by ring
    rw [hnum]
    have hm_le_den : m ≤ 1 - lam * (1 - m) := by nlinarith [hm1, hlam1]
    have hMm_div : 0 ≤ M / m - 1 := by
      have : 1 ≤ M / m := one_le_oscillationRatio hp hq
      linarith
    calc
      lam * (M - m) = lam * ((M / m - 1) * m) := by
        have hrew : (M / m - 1) * m = M - m := by
          rw [sub_mul, div_mul_cancel₀ _ hm_pos.ne', one_mul]
        rw [hrew]
      _ = lam * (M / m - 1) * m := by ring
      _ ≤ lam * (M / m - 1) * (1 - lam * (1 - m)) :=
        mul_le_mul_of_nonneg_left hm_le_den (mul_nonneg hlam0 hMm_div)
  dsimp [lam, oscillationRatio, M, m] at hosc_le hfrac_sub
  dsimp [oscillationRatio]
  linarith

private lemma iterate_balancingStep_pos {w p₀ : Fin K × Fin B → ℝ} (hw : IsPosWeight w)
    (hp₀ : IsPosPower p₀) (n : ℕ) :
    IsPosPower ((balancingStep net w)^[n] p₀) := by
  induction n with
  | zero => exact hp₀
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact balancingStep_pos net hw ih.nonneg

private lemma iterate_balancingStep_peakPower {w p₀ : Fin K × Fin B → ℝ} (hw : IsPosWeight w)
    (hp₀ : IsPosPower p₀) (n : ℕ) :
    peakPower ((balancingStep net w)^[n + 1] p₀) = net.pMax := by
  rw [Function.iterate_succ_apply']
  exact peakPower_balancingStep net hw (iterate_balancingStep_pos net hw hp₀ n).nonneg

/-- From any positive initialization `p₀ > 0`, the iterates `(balancingStep net w)^[n] p₀` form a
Cauchy sequence and converge to a strictly positive fixed point of `balancingStep net w`. -/
theorem exists_tendsto_balancingStep_iterate {w p₀ : Fin K × Fin B → ℝ} (hw : IsPosWeight w)
    (hp₀ : IsPosPower p₀) :
    ∃ pStar, IsPosPower pStar ∧ IsFeasiblePower net pStar ∧ peakPower pStar = net.pMax ∧
      balancingStep net w pStar = pStar ∧
      Tendsto (fun n ↦ (balancingStep net w)^[n] p₀) atTop (nhds pStar) := by
  let x : ℕ → Fin K × Fin B → ℝ := fun n ↦ (balancingStep net w)^[n + 1] p₀
  have hx_pos : ∀ n, IsPosPower (x n) := fun n ↦ iterate_balancingStep_pos net hw hp₀ (n + 1)
  have hx_peak : ∀ n, peakPower (x n) = net.pMax :=
    fun n ↦ iterate_balancingStep_peakPower net hw hp₀ n
  let C₀ : ℝ := net.pMax * (oscillationRatio (x 1) (x 0) - 1)
  have hC₀_nonneg : 0 ≤ C₀ :=
    mul_nonneg net.pMax_pos.le (by linarith [one_le_oscillationRatio (hx_pos 1) (hx_pos 0)])
  have hosc_iter :
      ∀ n, oscillationRatio (x (n + 1)) (x n) - 1 ≤
        (contractionFactor net) ^ n * (oscillationRatio (x 1) (x 0) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep :
          oscillationRatio (x (n + 2)) (x (n + 1)) - 1 ≤
            contractionFactor net * (oscillationRatio (x (n + 1)) (x n) - 1) := by
        simpa [x, Function.iterate_succ_apply'] using
          oscillationRatio_balancingStep_sub_one_le net hw (hx_pos (n + 1)) (hx_pos n)
            (hx_peak (n + 1)) (hx_peak n)
      calc
        oscillationRatio (x (n + 2)) (x (n + 1)) - 1
          ≤ contractionFactor net * (oscillationRatio (x (n + 1)) (x n) - 1) := hstep
        _ ≤ contractionFactor net *
              ((contractionFactor net) ^ n * (oscillationRatio (x 1) (x 0) - 1)) :=
            mul_le_mul_of_nonneg_left ih (contractionFactor_nonneg net)
        _ = (contractionFactor net) ^ (n + 1) * (oscillationRatio (x 1) (x 0) - 1) := by
            rw [pow_succ']
            ring
  have hdist : ∀ n, dist (x n) (x (n + 1)) ≤ C₀ * (contractionFactor net) ^ n := by
    intro n
    rw [dist_comm,
      dist_pi_le_iff (mul_nonneg hC₀_nonneg (pow_nonneg (contractionFactor_nonneg net) n))]
    intro u
    rw [Real.dist_eq]
    calc
      |x (n + 1) u - x n u| ≤ net.pMax * (oscillationRatio (x (n + 1)) (x n) - 1) :=
        abs_sub_le_pMax_mul_oscillationRatio_sub_one net (hx_pos (n + 1)) (hx_pos n)
          (hx_peak (n + 1)) (hx_peak n) u
      _ ≤ net.pMax * ((contractionFactor net) ^ n * (oscillationRatio (x 1) (x 0) - 1)) :=
          mul_le_mul_of_nonneg_left (hosc_iter n) net.pMax_pos.le
      _ = C₀ * (contractionFactor net) ^ n := by
          dsimp [C₀]
          ring
  have hcauchy : CauchySeq x :=
    cauchySeq_of_le_geometric (contractionFactor net) C₀ (contractionFactor_lt_one net) hdist
  obtain ⟨pStar, hpStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htendsto : Tendsto (fun n ↦ (balancingStep net w)^[n] p₀) atTop (nhds pStar) :=
    (tendsto_add_atTop_iff_nat 1).mp hpStar_lim
  have hpStar_nonneg : ∀ u, 0 ≤ pStar u := by
    intro u
    exact ge_of_tendsto' ((continuous_apply u).continuousAt.tendsto.comp htendsto)
      fun n ↦ (iterate_balancingStep_pos net hw hp₀ n u).le
  have hcont : ContinuousAt (balancingStep net w) pStar := by
    have hwF_pos : ∀ u, 0 < weightedInterference net w pStar u :=
      weightedInterference_pos net hw hpStar_nonneg
    have hcont_wF : Continuous (weightedInterference net w) := by
      rw [weightedInterference_eq_affineInterference]
      refine continuous_pi fun u ↦ ?_
      simp only [Optimization.affineInterference_apply]
      refine Continuous.add ?_ continuous_const
      induction (Finset.univ : Finset (Fin K × Fin B)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert v s hv ih =>
        simp only [Finset.sum_insert hv]
        exact (continuous_const.mul (continuous_apply v)).add ih
    have hcont_peak : ContinuousAt (fun q ↦ peakPower (weightedInterference net w q)) pStar := by
      simp only [peakPower_def]
      convert ContinuousAt.finset_sup' Finset.univ_nonempty fun u _ ↦
        (continuous_apply u).continuousAt.comp hcont_wF.continuousAt using 1
      ext q
      rw [Finset.sup'_apply]
      rfl
    rw [continuousAt_pi]
    intro u
    have hpeak_ne : peakPower (weightedInterference net w pStar) ≠ 0 :=
      (peakPower_pos hwF_pos).ne'
    exact continuousAt_const.mul
      (((continuous_apply u).continuousAt.comp hcont_wF.continuousAt).div hcont_peak hpeak_ne)
  have hstep_lim :
      Tendsto (fun n ↦ balancingStep net w ((balancingStep net w)^[n] p₀)) atTop
        (nhds (balancingStep net w pStar)) :=
    hcont.tendsto.comp htendsto
  have hshift_lim :
      Tendsto (fun n ↦ balancingStep net w ((balancingStep net w)^[n] p₀)) atTop (nhds pStar) := by
    have h1 : Tendsto (fun n ↦ (balancingStep net w)^[n + 1] p₀) atTop (nhds pStar) :=
      (tendsto_add_atTop_iff_nat 1).mpr htendsto
    simpa only [Function.iterate_succ_apply'] using h1
  have hfix : balancingStep net w pStar = pStar := tendsto_nhds_unique hstep_lim hshift_lim
  have hpStar_pos : IsPosPower pStar := fun u ↦ hfix ▸ balancingStep_pos net hw hpStar_nonneg u
  have hpStar_feas : IsFeasiblePower net pStar :=
    fun u ↦ hfix ▸ isFeasiblePower_balancingStep net hw hpStar_nonneg u
  have hpStar_peak : peakPower pStar = net.pMax := by
    rw [← hfix]
    exact peakPower_balancingStep net hw hpStar_nonneg
  exact ⟨pStar, hpStar_pos, hpStar_feas, hpStar_peak, hfix, htendsto⟩

/-- The unique strictly positive fixed point `p^*_w` of the balancing recursion
`balancingStep net w`, defined canonically as the limit of iterates starting from `P_max · 1`. -/
noncomputable def balancingFixedPoint (w : Fin K × Fin B → ℝ) : Fin K × Fin B → ℝ :=
  limUnder atTop (fun n ↦ (balancingStep net w)^[n] (fun _ ↦ net.pMax))

/-- Uniqueness of fixed points of `balancingStep net w` on the nonnegative orthant. -/
theorem balancingStep_fixedPoint_unique {w p₁ p₂ : Fin K × Fin B → ℝ} (hw : IsPosWeight w)
    (hp₁ : ∀ u, 0 ≤ p₁ u) (hp₂ : ∀ u, 0 ≤ p₂ u)
    (hfix₁ : balancingStep net w p₁ = p₁) (hfix₂ : balancingStep net w p₂ = p₂) :
    p₁ = p₂ := by
  have hp₁_pos : IsPosPower p₁ := fun u ↦ hfix₁ ▸ balancingStep_pos net hw hp₁ u
  have hp₂_pos : IsPosPower p₂ := fun u ↦ hfix₂ ▸ balancingStep_pos net hw hp₂ u
  have hpeak₁ : peakPower p₁ = net.pMax := by
    rw [← hfix₁]; exact peakPower_balancingStep net hw hp₁
  have hpeak₂ : peakPower p₂ = net.pMax := by
    rw [← hfix₂]; exact peakPower_balancingStep net hw hp₂
  have hosc :
      oscillationRatio p₁ p₂ - 1 ≤ contractionFactor net * (oscillationRatio p₁ p₂ - 1) := by
    conv_lhs => rw [← hfix₁, ← hfix₂]
    exact oscillationRatio_balancingStep_sub_one_le net hw hp₁_pos hp₂_pos hpeak₁ hpeak₂
  have hosc_le_one : oscillationRatio p₁ p₂ ≤ 1 := by
    nlinarith [contractionFactor_lt_one net, one_le_oscillationRatio hp₁_pos hp₂_pos]
  ext u
  have habs : |p₁ u - p₂ u| ≤ 0 := by
    calc
      |p₁ u - p₂ u| ≤ net.pMax * (oscillationRatio p₁ p₂ - 1) :=
        abs_sub_le_pMax_mul_oscillationRatio_sub_one net hp₁_pos hp₂_pos hpeak₁ hpeak₂ u
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos net.pMax_pos.le (by linarith)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

/-- `balancingFixedPoint net w` is a fixed point of `balancingStep net w`. -/
theorem balancingStep_balancingFixedPoint {w : Fin K × Fin B → ℝ} (hw : IsPosWeight w) :
    balancingStep net w (balancingFixedPoint net w) = balancingFixedPoint net w := by
  obtain ⟨pStar, -, -, -, hfix, htendsto⟩ :=
    exists_tendsto_balancingStep_iterate net hw (fun _ ↦ net.pMax_pos)
  have heq : balancingFixedPoint net w = pStar := htendsto.limUnder_eq
  rw [heq]
  exact hfix

/-- `balancingFixedPoint net w` is strictly positive. -/
theorem isPosPower_balancingFixedPoint {w : Fin K × Fin B → ℝ} (hw : IsPosWeight w) :
    IsPosPower (balancingFixedPoint net w) := by
  intro u
  rw [← balancingStep_balancingFixedPoint net hw]
  obtain ⟨pStar, hpStar_pos, -, -, -, htendsto⟩ :=
    exists_tendsto_balancingStep_iterate net hw (fun _ ↦ net.pMax_pos)
  have heq : balancingFixedPoint net w = pStar := htendsto.limUnder_eq
  rw [heq]
  exact balancingStep_pos net hw hpStar_pos.nonneg u

/-- `balancingFixedPoint net w` is a feasible power allocation in `[0, P_max]^{K×B}`. -/
theorem isFeasiblePower_balancingFixedPoint {w : Fin K × Fin B → ℝ} (hw : IsPosWeight w) :
    IsFeasiblePower net (balancingFixedPoint net w) := by
  intro u
  rw [← balancingStep_balancingFixedPoint net hw]
  exact isFeasiblePower_balancingStep net hw (isPosPower_balancingFixedPoint net hw).nonneg u

/-- `balancingFixedPoint net w` attains peak transmit power `P_max`. -/
theorem peakPower_balancingFixedPoint {w : Fin K × Fin B → ℝ} (hw : IsPosWeight w) :
    peakPower (balancingFixedPoint net w) = net.pMax := by
  rw [← balancingStep_balancingFixedPoint net hw]
  exact peakPower_balancingStep net hw (isPosPower_balancingFixedPoint net hw).nonneg

/-- Every nonnegative fixed point of `balancingStep net w` equals `balancingFixedPoint net w`. -/
theorem eq_balancingFixedPoint_of_fixedPoint {w p : Fin K × Fin B → ℝ} (hw : IsPosWeight w)
    (hp : ∀ u, 0 ≤ p u) (hfix : balancingStep net w p = p) :
    p = balancingFixedPoint net w :=
  balancingStep_fixedPoint_unique net hw hp (isPosPower_balancingFixedPoint net hw).nonneg hfix
    (balancingStep_balancingFixedPoint net hw)

/-- Positive scale invariance of the fixed point: `balancingFixedPoint net (c • w) =
balancingFixedPoint net w` for `c > 0`. -/
theorem balancingFixedPoint_smul_weight {c : ℝ} (hc : 0 < c) {w : Fin K × Fin B → ℝ}
    (hw : IsPosWeight w) :
    balancingFixedPoint net (c • w) = balancingFixedPoint net w := by
  have hcw : IsPosWeight (c • w) := fun u ↦ mul_pos hc (hw u)
  refine balancingStep_fixedPoint_unique net hcw
    (isPosPower_balancingFixedPoint net hcw).nonneg
    (isPosPower_balancingFixedPoint net hw).nonneg
    (balancingStep_balancingFixedPoint net hcw) ?_
  rw [balancingStep_smul_weight net hc]
  exact balancingStep_balancingFixedPoint net hw

/-- **Proposition 1(iii).** From any strictly positive initial power
allocation `p₀ > 0`, the balancing recursion `(balancingStep net w)^[n] p₀` converges to the
unique fixed point `balancingFixedPoint net w`. -/
theorem tendsto_balancingStep_iterate {w p₀ : Fin K × Fin B → ℝ} (hw : IsPosWeight w)
    (hp₀ : IsPosPower p₀) :
    Tendsto (fun n ↦ (balancingStep net w)^[n] p₀) atTop
      (nhds (balancingFixedPoint net w)) := by
  obtain ⟨pStar, hpStar_pos, -, -, hfix, htendsto⟩ :=
    exists_tendsto_balancingStep_iterate net hw hp₀
  have heq : pStar = balancingFixedPoint net w :=
    eq_balancingFixedPoint_of_fixedPoint net hw hpStar_pos.nonneg hfix
  rwa [heq] at htendsto

end BalancingConvergence

/-! ### Max-Min-Rate Optimality and Lossless Reparameterization (Proposition 1(ii)) -/

section MaxMinOptimality

variable {K B : ℕ} [NeZero K] [NeZero B] (net : DownlinkNetwork K B)

/-- The canonical max-min-rate optimal power allocation `p^*(H) = balancingFixedPoint net 1`
driven by the uniform target SINR profile `w ≡ 1`. -/
noncomputable def maxMinOptimalPower : Fin K × Fin B → ℝ :=
  balancingFixedPoint net (fun _ ↦ 1)

/-- Definitional unfolding of `maxMinOptimalPower`. -/
theorem maxMinOptimalPower_def :
    maxMinOptimalPower net = balancingFixedPoint net (fun _ ↦ 1) :=
  rfl

/-- `maxMinOptimalPower net` is strictly positive. -/
theorem isPosPower_maxMinOptimalPower : IsPosPower (maxMinOptimalPower net) :=
  isPosPower_balancingFixedPoint net (fun _ ↦ zero_lt_one)

/-- `maxMinOptimalPower net` is feasible (`0 ≤ p^*(H)_{k,b} ≤ P_max`). -/
theorem isFeasiblePower_maxMinOptimalPower : IsFeasiblePower net (maxMinOptimalPower net) :=
  isFeasiblePower_balancingFixedPoint net (fun _ ↦ zero_lt_one)

/-- `maxMinOptimalPower net` attains peak power `P_max`. -/
theorem peakPower_maxMinOptimalPower : peakPower (maxMinOptimalPower net) = net.pMax :=
  peakPower_balancingFixedPoint net (fun _ ↦ zero_lt_one)

/-- At `p^*(H) = maxMinOptimalPower net`, all users achieve the exact same strictly positive
SINR `c^* > 0`. -/
theorem exists_equal_sinr_maxMinOptimalPower :
    ∃ cStar : ℝ, 0 < cStar ∧ ∀ u, sinr net (maxMinOptimalPower net) u = cStar := by
  have h1 : IsPosWeight (fun _ : Fin K × Fin B ↦ (1 : ℝ)) := fun _ ↦ zero_lt_one
  have hfix :
      balancingStep net (fun _ ↦ 1) (maxMinOptimalPower net) = maxMinOptimalPower net :=
    balancingStep_balancingFixedPoint net h1
  obtain ⟨⟨cStar, hcStar, hsinr⟩, -⟩ :=
    (balancingStep_fixedPoint_iff net h1 (isPosPower_maxMinOptimalPower net).nonneg).mp hfix
  refine ⟨cStar, hcStar, fun u ↦ ?_⟩
  simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hsinr u

/-- **Proposition 1(ii).** `p^*(H) = maxMinOptimalPower net` maximizes
the worst-case SINR, the worst-case rate `min_{k,b} r_{k,b}(p)`, and the `K_q = 1` SLqP utility
over all feasible power allocations `p ∈ [0, P_max]^{K×B}`. -/
theorem maxMinOptimalPower_optimal {p : Fin K × Fin B → ℝ} (hp : IsFeasiblePower net p) :
    Finset.univ.inf' Finset.univ_nonempty (sinr net p) ≤
      Finset.univ.inf' Finset.univ_nonempty (sinr net (maxMinOptimalPower net)) ∧
    Finset.univ.inf' Finset.univ_nonempty (userRate net p) ≤
      Finset.univ.inf' Finset.univ_nonempty (userRate net (maxMinOptimalPower net)) ∧
    slqpUtility 1 (userRate net p) ≤ slqpUtility 1 (userRate net (maxMinOptimalPower net)) := by
  obtain ⟨cStar, hcStar, hsinr_star⟩ := exists_equal_sinr_maxMinOptimalPower net
  have hstar_pos : IsPosPower (maxMinOptimalPower net) := isPosPower_maxMinOptimalPower net
  have hstar_peak : peakPower (maxMinOptimalPower net) = net.pMax :=
    peakPower_maxMinOptimalPower net
  have hp_nonneg : ∀ u, 0 ≤ p u := fun u ↦ (hp u).1
  have hinf_star :
      Finset.univ.inf' Finset.univ_nonempty (sinr net (maxMinOptimalPower net)) = cStar := by
    refine le_antisymm ?_ ?_
    · obtain ⟨u₀⟩ := (inferInstance : Nonempty (Fin K × Fin B))
      exact (Finset.inf'_le _ (Finset.mem_univ u₀)).trans_eq (hsinr_star u₀)
    · rw [Finset.le_inf'_iff]
      intro u _
      exact (hsinr_star u).ge
  have hsinr_le : Finset.univ.inf' Finset.univ_nonempty (sinr net p) ≤ cStar := by
    by_contra hlt
    push Not at hlt
    have hall_gt : ∀ u, cStar < sinr net p u :=
      fun u ↦ lt_of_lt_of_le hlt (Finset.inf'_le _ (Finset.mem_univ u))
    let mu : ℝ := minRatio p (maxMinOptimalPower net)
    obtain ⟨u₀, -, hu₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u ↦ p u / maxMinOptimalPower net u)
    have hmu_eq : p u₀ = mu * maxMinOptimalPower net u₀ :=
      (div_eq_iff (hstar_pos u₀).ne').mp hu₀.symm
    have hmu_le_one : mu ≤ 1 := by
      obtain ⟨uMax, -, huMax⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (maxMinOptimalPower net)
      have hstar_uMax : maxMinOptimalPower net uMax = net.pMax := huMax.symm.trans hstar_peak
      calc
        mu ≤ p uMax / maxMinOptimalPower net uMax :=
          minRatio_le_div p (maxMinOptimalPower net) uMax
        _ = p uMax / net.pMax := by rw [hstar_uMax]
        _ ≤ 1 := (div_le_one net.pMax_pos).mpr (hp uMax).2
    have hmu_pos : 0 < mu := by
      have hs0 := lt_trans hcStar (hall_gt u₀)
      rw [sinr_apply] at hs0
      have hB0 : 0 < interferencePlusNoise net p u₀ := interferencePlusNoise_pos net hp_nonneg u₀
      have hG0 : 0 < net.gain u₀.1 u₀.2 u₀.2 := net.own_gain_pos u₀.1 u₀.2
      have hnum : 0 < p u₀ * net.gain u₀.1 u₀.2 u₀.2 := (div_pos_iff_of_pos_right hB0).mp hs0
      have hpu0 : 0 < p u₀ := pos_of_mul_pos_left hnum hG0.le
      rw [hmu_eq] at hpu0
      exact pos_of_mul_pos_left hpu0 (hstar_pos u₀).le
    have hB_ge :
        mu * interferencePlusNoise net (maxMinOptimalPower net) u₀ ≤
          interferencePlusNoise net p u₀ := by
      rw [interferencePlusNoise_eq_sum_ne, interferencePlusNoise_eq_sum_ne, mul_add]
      have hsum :
          mu * ∑ v ∈ Finset.univ.erase u₀,
              net.gain u₀.1 u₀.2 v.2 * maxMinOptimalPower net v ≤
            ∑ v ∈ Finset.univ.erase u₀, net.gain u₀.1 u₀.2 v.2 * p v := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hmv : mu * maxMinOptimalPower net v ≤ p v :=
          (le_div_iff₀ (hstar_pos v)).mp (minRatio_le_div p (maxMinOptimalPower net) v)
        calc
          mu * (net.gain u₀.1 u₀.2 v.2 * maxMinOptimalPower net v)
            = net.gain u₀.1 u₀.2 v.2 * (mu * maxMinOptimalPower net v) := by ring
          _ ≤ net.gain u₀.1 u₀.2 v.2 * p v :=
              mul_le_mul_of_nonneg_left hmv (net.gain_nonneg u₀.1 u₀.2 v.2)
      have hnoise : mu * net.noise ≤ net.noise := by nlinarith [net.noise_pos, hmu_le_one]
      linarith
    have hB_star_pos : 0 < interferencePlusNoise net (maxMinOptimalPower net) u₀ :=
      interferencePlusNoise_pos net hstar_pos.nonneg u₀
    have hsinr_u0_le : sinr net p u₀ ≤ cStar := by
      rw [← hsinr_star u₀, sinr_apply, sinr_apply, hmu_eq]
      calc
        mu * maxMinOptimalPower net u₀ * net.gain u₀.1 u₀.2 u₀.2 /
            interferencePlusNoise net p u₀
          ≤ mu * maxMinOptimalPower net u₀ * net.gain u₀.1 u₀.2 u₀.2 /
              (mu * interferencePlusNoise net (maxMinOptimalPower net) u₀) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg hmu_pos.le (hstar_pos u₀).le)
                (net.own_gain_pos u₀.1 u₀.2).le)
              (mul_pos hmu_pos hB_star_pos) hB_ge
        _ = maxMinOptimalPower net u₀ * net.gain u₀.1 u₀.2 u₀.2 /
              interferencePlusNoise net (maxMinOptimalPower net) u₀ := by
            field_simp [hmu_pos.ne', hB_star_pos.ne']
    exact not_lt_of_ge hsinr_u0_le (hall_gt u₀)
  have hrate_le :
      Finset.univ.inf' Finset.univ_nonempty (userRate net p) ≤
        Finset.univ.inf' Finset.univ_nonempty (userRate net (maxMinOptimalPower net)) := by
    obtain ⟨u_min, -, hu_min⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (sinr net p)
    have hsu : sinr net p u_min ≤ cStar := hu_min.symm.trans_le hsinr_le
    rw [Finset.le_inf'_iff]
    intro u _
    have hru : userRate net p u_min ≤ userRate net (maxMinOptimalPower net) u :=
      (userRate_le_iff_sinr_le net hp_nonneg hstar_pos.nonneg u_min u).mpr
        (hsu.trans (hsinr_star u).ge)
    exact (Finset.inf'_le (userRate net p) (Finset.mem_univ u_min)).trans hru
  refine ⟨hinf_star ▸ hsinr_le, hrate_le, ?_⟩
  rw [slqpUtility_one_eq_min, slqpUtility_one_eq_min]
  exact hrate_le

/-- **Losslessness of the SINR-profile reparameterization.** Any strictly
positive feasible power allocation `p` with peak power `max_{k,b} p_{k,b} = P_max` is the unique
balancing fixed point of its own SINR profile `γ(p)`. -/
theorem lossless_sinr_reparameterization {p : Fin K × Fin B → ℝ} (hp : IsPosPower p)
    (hpeak : peakPower p = net.pMax) :
    balancingFixedPoint net (sinr net p) = p := by
  have hw : IsPosWeight (sinr net p) := sinr_pos net hp
  have hfix : balancingStep net (sinr net p) p = p :=
    (balancingStep_fixedPoint_iff net hw hp.nonneg).mpr ⟨⟨1, zero_lt_one, by simp⟩, hpeak⟩
  exact (eq_balancingFixedPoint_of_fixedPoint net hw hp.nonneg hfix).symm

end MaxMinOptimality

end Papers.arxiv_2608_26093
