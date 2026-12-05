module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. de Castro, "From gauge-covariant
   Noether invariants to electromagnetic velocity-dependent mechanics", arXiv:2610.38128 (v1),
   https://arxiv.org/abs/2610.38128. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38128.NonrelativisticGenerators
public import Papers.arxiv_2610_38128.SymGaugePseudomomentum
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Darwin Many-Particle Lagrangian, Vector Potential, and Canonical Momentum (Eqs. (36)–(38))

Formalization of the first half of the Darwin reduction hierarchy in Section 4 of A. S. de Castro's
*"From gauge-covariant Noether invariants to electromagnetic velocity-dependent mechanics"*,
verifying all results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `O(c⁻⁴)` relativistic kinetic Lagrangian, momentum, and energy expansions supporting Eq. (36).
* The `O(c⁻²)` Darwin `N`-particle Lagrangian `darwinLagrangian`, `i < j` ↔ `(1/2) ∑_{i ≠ j}`
  pair-sum symmetries, and the homogeneous velocity-dependent decomposition `U_D = U₀ + U₂`
  (Eq. (36)).
* The Coulomb-gauge Darwin vector potential `darwinVectorPotential` and proof of `div A_D = 0`
  away from source positions (Eq. (37)).
* The Darwin canonical momentum `darwinCanonicalMomentum` as `gradAt` of `darwinLagrangian` and
  its `O(c⁻⁴)` correspondence with `relCanonicalMom3` (Eq. (38)).
-/

public section

noncomputable section

open Filter Function Set TauCeti
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_38128

/-! ### Private Algebra and Sum-Symmetry Helpers -/

private lemma isBigO_inv_zpow_four {F : Type*} [NormedAddCommGroup F] {g : ℝ → F}
    {K c₀ : ℝ} (hbound : ∀ c : ℝ, c₀ ≤ c → ‖g c‖ ≤ K / c ^ 4) :
    Asymptotics.IsBigO atTop g (fun c : ℝ ↦ c ^ (-4 : ℤ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, eventually_atTop.mpr ⟨max 1 c₀, fun c hc ↦ ?_⟩⟩
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one ((le_max_left 1 c₀).trans hc)
  have hnorm : ‖c ^ (-4 : ℤ)‖ = (c ^ 4)⁻¹ := by
    rw [zpow_neg, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
    norm_cast
  rw [hnorm, ← div_eq_mul_inv]
  exact hbound c ((le_max_right 1 c₀).trans hc)

private lemma rel_half_sq_facts {v2 c2 : ℝ} (hc2 : 0 < c2) (hv2 : 0 ≤ v2) (h : 2 * v2 ≤ c2) :
    let x := v2 / c2
    let s := Real.sqrt (1 - x)
    0 ≤ x ∧ x ≤ 1 / 2 ∧ s ^ 2 = 1 - x ∧ 0 < s ∧ s ≤ 1 ∧ 1 / 2 < s ∧
      s ≠ 0 ∧ 1 + s ≠ 0 ∧ x = (1 - s) * (1 + s) ∧ v2 = c2 * x := by
  intro x s
  have hx0 : 0 ≤ x := div_nonneg hv2 hc2.le
  have hxhalf : x ≤ 1 / 2 := (div_le_iff₀ hc2).mpr (by linarith)
  have hs2 : s ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hshalf : 1 / 2 < s := by nlinarith [sq_nonneg (s - 1 / 2)]
  exact ⟨hx0, hxhalf, hs2, hs0, hs1, hshalf, hs0.ne', by linarith, by linarith,
    (mul_div_cancel₀ _ hc2.ne').symm⟩

private lemma sum_filter_lt_eq_half_sum_erase {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hsym : ∀ i j : Fin N, f j i = f i j) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), f p.1 p.2) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j := by
  let Slt := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)
  let Sgt := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1)
  let Sne := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)
  have hdisj : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : Slt ∪ Sgt = Sne := by
    ext p
    simp only [Slt, Sgt, Sne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, ne_iff_lt_or_gt]
  have hswap : (∑ p ∈ Sgt, f p.1 p.2) = ∑ p ∈ Slt, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; refine ⟨(q.2, q.1), ?_, Prod.ext rfl rfl⟩
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
    · intro p _; exact (hsym p.1 p.2).symm
  have hne : (∑ p ∈ Sne, f p.1 p.2) = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have her : Finset.univ.erase i = Finset.univ.filter (fun j : Fin N ↦ i ≠ j) := by
      ext j; simp [ne_comm]
    rw [her, Finset.sum_filter]
  rw [← hne, ← hunion, Finset.sum_union hdisj, hswap]
  ring

/-! ### 1. Relativistic Kinetic Expansions to `O(c⁻⁴)` (Eq. (36)) -/

private lemma rel_expansion_cases {v : Vec3} {c : ℝ} (hc : 2 * ‖v‖ ^ 2 ≤ c ^ 2) {P : Prop}
    (hzero : c = 0 → v = 0 → P) (hpos : 0 < c ^ 2 → P) : P := by
  by_cases hc0 : c = 0
  · exact hzero hc0 (norm_eq_zero.mp (by nlinarith [norm_nonneg v, hc0]))
  · exact hpos (sq_pos_of_ne_zero hc0)

/-- Exact `O(c⁻⁴)` bound for the relativistic kinetic Lagrangian
`-m c² √(1 - ‖v‖² / c²) + m c² - ((1/2) m ‖v‖² + m ‖v‖⁴ / (8 c²))`. -/
theorem abs_relKineticLagrangian_sub_darwin_le (m : ℝ) (v : Vec3) (c : ℝ)
    (hc : 2 * ‖v‖ ^ 2 ≤ c ^ 2) :
    |(-m * c ^ 2 * Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2) + m * c ^ 2) -
        ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 + m * ‖v‖ ^ 4 / (8 * c ^ 2))| ≤
      |m| * ‖v‖ ^ 6 / (2 * c ^ 4) := by
  refine rel_expansion_cases hc (fun hc0 hv0 ↦ by subst hc0 hv0; simp) fun hc2 ↦ ?_
  set x := ‖v‖ ^ 2 / c ^ 2
  set s := Real.sqrt (1 - x)
  obtain ⟨_, _, _, hs0, hs1, hshalf, _, h1s, hx_eq, hvc⟩ :=
    rel_half_sq_facts hc2 (sq_nonneg _) hc
  change 0 < s at hs0; change s ≤ 1 at hs1; change 1 / 2 < s at hshalf
  change 1 + s ≠ 0 at h1s; change x = (1 - s) * (1 + s) at hx_eq
  change ‖v‖ ^ 2 = c ^ 2 * x at hvc
  have hvc4 : ‖v‖ ^ 4 = c ^ 4 * x ^ 2 := by
    rw [show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, hvc]; ring
  have hvc6 : ‖v‖ ^ 6 = c ^ 6 * x ^ 3 := by
    rw [show ‖v‖ ^ 6 = (‖v‖ ^ 2) ^ 3 by ring, hvc]; ring
  have h1 : -m * c ^ 2 * s + m * c ^ 2 = m * ‖v‖ ^ 2 / (1 + s) := by
    rw [hvc, hx_eq]; field_simp [h1s]; ring
  have hnum : 8 - (4 + x) * (1 + s) = x ^ 2 * (3 + s) / (1 + s) ^ 2 := by
    field_simp [h1s]; rw [hx_eq]; ring
  have hdiff : (-m * c ^ 2 * s + m * c ^ 2) -
      ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 + m * ‖v‖ ^ 4 / (8 * c ^ 2)) =
      m * (‖v‖ ^ 6 / c ^ 4) * ((3 + s) / (8 * (1 + s) ^ 3)) := by
    rw [h1, hvc, hvc4, hvc6]
    have h2 : m * (c ^ 2 * x) / (1 + s) -
        (1 / 2 * m * (c ^ 2 * x) + m * (c ^ 4 * x ^ 2) / (8 * c ^ 2)) =
        m * c ^ 2 * x * ((8 - (4 + x) * (1 + s)) / (8 * (1 + s))) := by
      field_simp [h1s, hc2.ne']; ring
    rw [h2, hnum]; field_simp [h1s, hc2.ne']
  have hrem0 : 0 ≤ ‖v‖ ^ 6 / c ^ 4 * ((3 + s) / (8 * (1 + s) ^ 3)) := by positivity
  have hrem_le : ‖v‖ ^ 6 / c ^ 4 * ((3 + s) / (8 * (1 + s) ^ 3)) ≤
      ‖v‖ ^ 6 / (2 * c ^ 4) := by
    have hfrac : (3 + s) / (8 * (1 + s) ^ 3) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 9 / 4 ≤ (1 + s) ^ 2 := by nlinarith
      nlinarith
    calc ‖v‖ ^ 6 / c ^ 4 * ((3 + s) / (8 * (1 + s) ^ 3))
        ≤ ‖v‖ ^ 6 / c ^ 4 * (1 / 2) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = ‖v‖ ^ 6 / (2 * c ^ 4) := by ring
  change |(-m * c ^ 2 * s + m * c ^ 2) -
    ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 + m * ‖v‖ ^ 4 / (8 * c ^ 2))| ≤ _
  rw [hdiff, mul_assoc, abs_mul, abs_of_nonneg hrem0]
  calc |m| * (‖v‖ ^ 6 / c ^ 4 * ((3 + s) / (8 * (1 + s) ^ 3)))
      ≤ |m| * (‖v‖ ^ 6 / (2 * c ^ 4)) := mul_le_mul_of_nonneg_left hrem_le (abs_nonneg m)
    _ = |m| * ‖v‖ ^ 6 / (2 * c ^ 4) := by ring

/-- Asymptotic `O(c⁻⁴)` error for the relativistic kinetic Lagrangian. -/
theorem relKineticLagrangian_sub_darwin_isBigO (m : ℝ) (v : Vec3) :
    Asymptotics.IsBigO atTop
      (fun c : ℝ ↦ (-m * c ^ 2 * Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2) + m * c ^ 2) -
        ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 + m * ‖v‖ ^ 4 / (8 * c ^ 2)))
      (fun c : ℝ ↦ c ^ (-4 : ℤ)) :=
  isBigO_inv_zpow_four fun c hc ↦ by
    have hle := abs_relKineticLagrangian_sub_darwin_le m v c
      (by nlinarith [norm_nonneg v, (le_max_right 1 (2 * ‖v‖)).trans hc])
    rw [Real.norm_eq_abs]
    calc _ ≤ |m| * ‖v‖ ^ 6 / (2 * c ^ 4) := hle
      _ = (|m| * ‖v‖ ^ 6 / 2) / c ^ 4 := by ring

/-- Asymptotic `O(c⁻⁴)` expansion of the single-particle relativistic Lagrangian. -/
theorem relLagrangian_sub_darwin_isBigO (m q : ℝ) (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v : Vec3) :
    Asymptotics.IsBigO atTop
      (fun c : ℝ ↦ (relLagrangian m c q φ Avec t r v + m * c ^ 2) -
        (((1 / 2 : ℝ) * m * ‖v‖ ^ 2 + m * ‖v‖ ^ 4 / (8 * c ^ 2)) -
          q * φ t r + q * ⟪v, Avec t r⟫_ℝ))
      (fun c : ℝ ↦ c ^ (-4 : ℤ)) := by
  refine (relKineticLagrangian_sub_darwin_isBigO m v).congr'
    (Filter.Eventually.of_forall fun c ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [relLagrangian_def]; ring

/-- Exact `O(c⁻⁴)` bound for the relativistic kinetic momentum `γ m v`. -/
theorem norm_relKineticMom_sub_darwin_le (m : ℝ) (v : Vec3) (c : ℝ)
    (hc : 2 * ‖v‖ ^ 2 ≤ c ^ 2) :
    ‖lorentzGamma c v • (m • v) - (m • v + (m * ‖v‖ ^ 2 / (2 * c ^ 2)) • v)‖ ≤
      3 * |m| * ‖v‖ ^ 5 / (2 * c ^ 4) := by
  refine rel_expansion_cases hc (fun hc0 hv0 ↦ by subst hc0 hv0; simp) fun hc2 ↦ ?_
  set x := ‖v‖ ^ 2 / c ^ 2
  set s := Real.sqrt (1 - x)
  obtain ⟨_, _, _, hs0, _, hshalf, hsne, h1s, hx_eq, _⟩ :=
    rel_half_sq_facts hc2 (sq_nonneg _) hc
  change 0 < s at hs0; change 1 / 2 < s at hshalf; change s ≠ 0 at hsne
  change 1 + s ≠ 0 at h1s; change x = (1 - s) * (1 + s) at hx_eq
  have hscalar : lorentzGamma c v - 1 - x / 2 =
      x ^ 2 * ((2 + s) / (2 * s * (1 + s) ^ 2)) := by
    rw [lorentzGamma_def]; change s⁻¹ - 1 - x / 2 = _
    have h1 : s⁻¹ - 1 = x / (s * (1 + s)) := by rw [hx_eq]; field_simp [hsne, h1s]
    have h2 : 2 - s * (1 + s) = x * (2 + s) / (1 + s) := by
      field_simp [h1s]; rw [hx_eq]; ring
    calc s⁻¹ - 1 - x / 2 = x / (s * (1 + s)) - x / 2 := by rw [h1]
      _ = x * (2 - s * (1 + s)) / (2 * s * (1 + s)) := by field_simp [hsne, h1s]
      _ = x ^ 2 * ((2 + s) / (2 * s * (1 + s) ^ 2)) := by rw [h2]; field_simp [hsne, h1s]
  have hvec : lorentzGamma c v • (m • v) - (m • v + (m * ‖v‖ ^ 2 / (2 * c ^ 2)) • v) =
      ((lorentzGamma c v - 1 - x / 2) * m) • v := by
    dsimp [x]; ext k; simp; ring
  have hf0 : 0 ≤ lorentzGamma c v - 1 - x / 2 := by rw [hscalar]; positivity
  have hfle : lorentzGamma c v - 1 - x / 2 ≤ 3 / 2 * x ^ 2 := by
    rw [hscalar]
    have hfrac : (2 + s) / (2 * s * (1 + s) ^ 2) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 9 / 4 ≤ (1 + s) ^ 2 := by nlinarith
      nlinarith
    calc x ^ 2 * ((2 + s) / (2 * s * (1 + s) ^ 2)) ≤ x ^ 2 * (3 / 2) :=
          mul_le_mul_of_nonneg_left hfrac (sq_nonneg x)
      _ = 3 / 2 * x ^ 2 := by ring
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hf0]
  calc (lorentzGamma c v - 1 - x / 2) * |m| * ‖v‖
      ≤ (3 / 2 * x ^ 2) * |m| * ‖v‖ := by gcongr
    _ = 3 * |m| * ‖v‖ ^ 5 / (2 * c ^ 4) := by dsimp [x]; ring

/-- Asymptotic `O(c⁻⁴)` error for the relativistic kinetic momentum `γ m v`. -/
theorem relKineticMom_sub_darwin_isBigO (m : ℝ) (v : Vec3) :
    Asymptotics.IsBigO atTop
      (fun c : ℝ ↦ lorentzGamma c v • (m • v) - (m • v + (m * ‖v‖ ^ 2 / (2 * c ^ 2)) • v))
      (fun c : ℝ ↦ c ^ (-4 : ℤ)) :=
  isBigO_inv_zpow_four fun c hc ↦ by
    have hle := norm_relKineticMom_sub_darwin_le m v c
      (by nlinarith [norm_nonneg v, (le_max_right 1 (2 * ‖v‖)).trans hc])
    calc _ ≤ 3 * |m| * ‖v‖ ^ 5 / (2 * c ^ 4) := hle
      _ = (3 * |m| * ‖v‖ ^ 5 / 2) / c ^ 4 := by ring

/-- Exact `O(c⁻⁴)` bound for the relativistic kinetic energy `(γ - 1) m c²`. -/
theorem abs_relKineticEnergy_sub_darwin_le (m : ℝ) (v : Vec3) (c : ℝ)
    (hc : 2 * ‖v‖ ^ 2 ≤ c ^ 2) :
    |(lorentzGamma c v * m * c ^ 2 - m * c ^ 2) -
        ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 + (3 * m * ‖v‖ ^ 4) / (8 * c ^ 2))| ≤
      2 * |m| * ‖v‖ ^ 6 / c ^ 4 := by
  refine rel_expansion_cases hc (fun hc0 hv0 ↦ by subst hc0 hv0; simp) fun hc2 ↦ ?_
  set x := ‖v‖ ^ 2 / c ^ 2
  set s := Real.sqrt (1 - x)
  obtain ⟨_, _, _, hs0, hs1, hshalf, hsne, h1s, hx_eq, hvc⟩ :=
    rel_half_sq_facts hc2 (sq_nonneg _) hc
  change 0 < s at hs0; change s ≤ 1 at hs1; change 1 / 2 < s at hshalf
  change s ≠ 0 at hsne; change 1 + s ≠ 0 at h1s; change x = (1 - s) * (1 + s) at hx_eq
  change ‖v‖ ^ 2 = c ^ 2 * x at hvc
  have hvc4 : ‖v‖ ^ 4 = c ^ 4 * x ^ 2 := by
    rw [show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, hvc]; ring
  have hvc6 : ‖v‖ ^ 6 = c ^ 6 * x ^ 3 := by
    rw [show ‖v‖ ^ 6 = (‖v‖ ^ 2) ^ 3 by ring, hvc]; ring
  have hdiff : (lorentzGamma c v * m * c ^ 2 - m * c ^ 2) -
      ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 + (3 * m * ‖v‖ ^ 4) / (8 * c ^ 2)) =
      m * (‖v‖ ^ 6 / c ^ 4) * ((8 + 9 * s + 3 * s ^ 2) / (8 * s * (1 + s) ^ 3)) := by
    rw [lorentzGamma_def]; change (s⁻¹ * m * c ^ 2 - m * c ^ 2) -
      ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 + (3 * m * ‖v‖ ^ 4) / (8 * c ^ 2)) = _
    have h1 : s⁻¹ * m * c ^ 2 - m * c ^ 2 = m * c ^ 2 * (x / (s * (1 + s))) := by
      rw [hx_eq]; field_simp [hsne, h1s]
    have h2 : x / (s * (1 + s)) - x / 2 - 3 / 8 * x ^ 2 =
        x ^ 3 * ((8 + 9 * s + 3 * s ^ 2) / (8 * s * (1 + s) ^ 3)) := by
      have h2a : x / (s * (1 + s)) - x / 2 = x ^ 2 * ((2 + s) / (2 * s * (1 + s) ^ 2)) := by
        have hnum : 2 - s * (1 + s) = x * (2 + s) / (1 + s) := by
          field_simp [h1s]; rw [hx_eq]; ring
        calc x / (s * (1 + s)) - x / 2 = x * (2 - s * (1 + s)) / (2 * s * (1 + s)) := by
              field_simp [hsne, h1s]
          _ = x ^ 2 * ((2 + s) / (2 * s * (1 + s) ^ 2)) := by rw [hnum]; field_simp [hsne, h1s]
      have h2b : (2 + s) / (2 * s * (1 + s) ^ 2) - 3 / 8 =
          x * ((8 + 9 * s + 3 * s ^ 2) / (8 * s * (1 + s) ^ 3)) := by
        calc (2 + s) / (2 * s * (1 + s) ^ 2) - 3 / 8
            = (4 * (2 + s) - 3 * s * (1 + s) ^ 2) / (8 * s * (1 + s) ^ 2) := by
              field_simp [hsne, h1s]; ring
          _ = (1 - s) * (8 + 9 * s + 3 * s ^ 2) / (8 * s * (1 + s) ^ 2) := by ring
          _ = x * ((8 + 9 * s + 3 * s ^ 2) / (8 * s * (1 + s) ^ 3)) := by
              rw [hx_eq]; field_simp [hsne, h1s]
      calc x / (s * (1 + s)) - x / 2 - 3 / 8 * x ^ 2
          = x ^ 2 * ((2 + s) / (2 * s * (1 + s) ^ 2) - 3 / 8) := by rw [h2a]; ring
        _ = x ^ 3 * ((8 + 9 * s + 3 * s ^ 2) / (8 * s * (1 + s) ^ 3)) := by rw [h2b]; ring
    rw [h1, hvc, hvc4, hvc6]
    have hmid : m * c ^ 2 * (x / (s * (1 + s))) -
        (1 / 2 * m * (c ^ 2 * x) + 3 * m * (c ^ 4 * x ^ 2) / (8 * c ^ 2)) =
        m * c ^ 2 * (x / (s * (1 + s)) - x / 2 - 3 / 8 * x ^ 2) := by
      field_simp [hc2.ne']; ring
    rw [hmid, h2]; field_simp [hc2.ne']
  have hrem0 : 0 ≤ ‖v‖ ^ 6 / c ^ 4 * ((8 + 9 * s + 3 * s ^ 2) / (8 * s * (1 + s) ^ 3)) := by
    positivity
  have hrem_le : ‖v‖ ^ 6 / c ^ 4 * ((8 + 9 * s + 3 * s ^ 2) / (8 * s * (1 + s) ^ 3)) ≤
      2 * ‖v‖ ^ 6 / c ^ 4 := by
    have hfrac : (8 + 9 * s + 3 * s ^ 2) / (8 * s * (1 + s) ^ 3) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 27 / 8 ≤ (1 + s) ^ 3 := by
        have : 9 / 4 ≤ (1 + s) ^ 2 := by nlinarith
        nlinarith
      have h2 : 8 + 9 * s + 3 * s ^ 2 ≤ 20 := by nlinarith
      nlinarith
    calc ‖v‖ ^ 6 / c ^ 4 * ((8 + 9 * s + 3 * s ^ 2) / (8 * s * (1 + s) ^ 3))
        ≤ ‖v‖ ^ 6 / c ^ 4 * 2 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 2 * ‖v‖ ^ 6 / c ^ 4 := by ring
  rw [hdiff, mul_assoc, abs_mul, abs_of_nonneg hrem0]
  calc |m| * (‖v‖ ^ 6 / c ^ 4 * ((8 + 9 * s + 3 * s ^ 2) / (8 * s * (1 + s) ^ 3)))
      ≤ |m| * (2 * ‖v‖ ^ 6 / c ^ 4) := mul_le_mul_of_nonneg_left hrem_le (abs_nonneg m)
    _ = 2 * |m| * ‖v‖ ^ 6 / c ^ 4 := by ring

/-- Asymptotic `O(c⁻⁴)` error for the relativistic kinetic energy `(γ - 1) m c²`. -/
theorem relKineticEnergy_sub_darwin_isBigO (m : ℝ) (v : Vec3) :
    Asymptotics.IsBigO atTop
      (fun c : ℝ ↦ (lorentzGamma c v * m * c ^ 2 - m * c ^ 2) -
        ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 + (3 * m * ‖v‖ ^ 4) / (8 * c ^ 2)))
      (fun c : ℝ ↦ c ^ (-4 : ℤ)) :=
  isBigO_inv_zpow_four fun c hc ↦ by
    have hle := abs_relKineticEnergy_sub_darwin_le m v c
      (by nlinarith [norm_nonneg v, (le_max_right 1 (2 * ‖v‖)).trans hc])
    rw [Real.norm_eq_abs]; exact hle

/-- Asymptotic `O(c⁻⁴)` expansion of `exactRelEnergy`. -/
theorem exactRelEnergy_sub_darwin_isBigO (m q : ℝ) (φ : ℝ → Vec3 → ℝ) (t : ℝ) (r v : Vec3) :
    Asymptotics.IsBigO atTop
      (fun c : ℝ ↦ (exactRelEnergy m c q φ t r v - m * c ^ 2) -
        (((1 / 2 : ℝ) * m * ‖v‖ ^ 2 + (3 * m * ‖v‖ ^ 4) / (8 * c ^ 2)) + q * φ t r))
      (fun c : ℝ ↦ c ^ (-4 : ℤ)) := by
  refine (relKineticEnergy_sub_darwin_isBigO m v).congr'
    (Filter.Eventually.of_forall fun c ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [exactRelEnergy_def]; ring

/-! ### 2. Darwin `N`-Particle Lagrangian and Homogeneous Potential Decomposition (Eq. (36)) -/

/-- Standard orthonormal basis vector `e_k` in `Vec3 := EuclideanSpace ℝ (Fin 3)`. -/
def vec3Basis (k : Fin 3) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single k 1)

theorem vec3Basis_def (k : Fin 3) :
    vec3Basis k = (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single k 1) := by rfl

@[simp, grind =]
theorem vec3Basis_apply (k i : Fin 3) : vec3Basis k i = if i = k then 1 else 0 := by
  fin_cases k <;> fin_cases i <;> rfl

/-- Inner product of a vector on the left with a standard basis vector `vec3Basis k`. -/
theorem inner_vec3Basis_right (x : Vec3) (k : Fin 3) : ⟪x, vec3Basis k⟫_ℝ = x k := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases k <;> simp [vec3Basis_apply]

/-- Inner product of a standard basis vector `vec3Basis k` on the left with a vector. -/
theorem inner_vec3Basis_left (k : Fin 3) (x : Vec3) : ⟪vec3Basis k, x⟫_ℝ = x k := by
  rw [real_inner_comm, inner_vec3Basis_right]

/-- Every standard basis vector `vec3Basis k` has unit Euclidean norm. -/
theorem norm_vec3Basis (k : Fin 3) : ‖vec3Basis k‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
    inner_vec3Basis_left]
  simp [vec3Basis_apply]

/-- Relative separation vector `r_{ij} = r_i - r_j`. -/
def rDiff {N : ℕ} (r : Config N) (i j : Fin N) : Vec3 := r i - r j

theorem rDiff_def {N : ℕ} (r : Config N) (i j : Fin N) : rDiff r i j = r i - r j := by rfl

@[simp, grind =]
theorem rDiff_apply {N : ℕ} (r : Config N) (i j : Fin N) (k : Fin 3) :
    rDiff r i j k = r i k - r j k := by rfl

/-- Normalized direction vector `x̂ = ‖x‖⁻¹ • x` (with `0̂ = 0`). -/
def rUnit (x : Vec3) : Vec3 := (‖x‖⁻¹) • x

theorem rUnit_def (x : Vec3) : rUnit x = (‖x‖⁻¹) • x := by rfl

@[simp, grind =]
theorem rUnit_apply (x : Vec3) (k : Fin 3) : rUnit x k = ‖x‖⁻¹ * x k := by rfl

/-- Negation equivariance of the normalized direction vector `rUnit`. -/
theorem rUnit_neg (x : Vec3) : rUnit (-x) = -rUnit x := by
  rw [rUnit_def, rUnit_def, norm_neg, smul_neg]

/-- Orthogonal equivariance of `rUnit` under linear isometry equivalences. -/
theorem rUnit_linearIsometryEquiv (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (x : Vec3) :
    rUnit (R x) = R (rUnit x) := by
  rw [rUnit_def, rUnit_def, R.norm_map, map_smul]

/-- Collision-free configuration predicate `∀ i ≠ j, r_i ≠ r_j`. -/
def IsCollisionFree {N : ℕ} (r : Config N) : Prop :=
  ∀ i j : Fin N, i ≠ j → r i ≠ r j

theorem isCollisionFree_def {N : ℕ} (r : Config N) :
    IsCollisionFree r ↔ ∀ i j : Fin N, i ≠ j → r i ≠ r j := Iff.rfl

@[simp, grind =]
theorem isCollisionFree_iff {N : ℕ} (r : Config N) :
    IsCollisionFree r ↔ ∀ i j : Fin N, i ≠ j → r i ≠ r j := Iff.rfl

/-- Darwin magnetic interaction term between particles `i` and `j`. -/
def darwinPairTerm {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N) (i j : Fin N) : ℝ :=
  q i * q j / (8 * Real.pi * eps0 * c ^ 2 * ‖r i - r j‖) *
    (⟪v i, v j⟫_ℝ + ⟪v i, rUnit (r i - r j)⟫_ℝ * ⟪v j, rUnit (r i - r j)⟫_ℝ)

theorem darwinPairTerm_def {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i j : Fin N) :
    darwinPairTerm q c eps0 r v i j =
      q i * q j / (8 * Real.pi * eps0 * c ^ 2 * ‖r i - r j‖) *
        (⟪v i, v j⟫_ℝ + ⟪v i, rUnit (r i - r j)⟫_ℝ * ⟪v j, rUnit (r i - r j)⟫_ℝ) := by rfl

@[simp, grind =]
theorem darwinPairTerm_apply {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i j : Fin N) :
    darwinPairTerm q c eps0 r v i j =
      q i * q j / (8 * Real.pi * eps0 * c ^ 2 * ‖r i - r j‖) *
        (⟪v i, v j⟫_ℝ + ⟪v i, rUnit (r i - r j)⟫_ℝ * ⟪v j, rUnit (r i - r j)⟫_ℝ) := by rfl

/-- Particle-exchange symmetry of `darwinPairTerm`. -/
theorem darwinPairTerm_symm {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i j : Fin N) :
    darwinPairTerm q c eps0 r v j i = darwinPairTerm q c eps0 r v i j := by
  have hneg : r j - r i = -(r i - r j) := by abel
  simp only [darwinPairTerm_def, hneg, norm_neg, rUnit_neg, inner_neg_right]
  rw [real_inner_comm (v j) (v i)]; ring

/-- Algebraic expansion of `darwinPairTerm` separating inverse-norm powers. -/
theorem darwinPairTerm_eq_alg {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i j : Fin N) :
    darwinPairTerm q c eps0 r v i j =
      (q i * q j / (8 * Real.pi * eps0 * c ^ 2)) *
        (⟪v i, v j⟫_ℝ * ‖r i - r j‖⁻¹ +
          ⟪v i, r i - r j⟫_ℝ * ⟪v j, r i - r j⟫_ℝ * (‖r i - r j‖⁻¹) ^ 3) := by
  rw [darwinPairTerm_def, rUnit_def, inner_smul_right, inner_smul_right]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- `O(c⁻²)` Darwin `N`-particle Lagrangian `L_D`. -/
def darwinLagrangian {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (_t : ℝ)
    (r v : Config N) : ℝ :=
  (∑ i : Fin N, ((1 / 2 : ℝ) * m i * ‖v i‖ ^ 2 + m i * ‖v i‖ ^ 4 / (8 * c ^ 2))) -
    (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      q p.1 * q p.2 / (4 * Real.pi * eps0 * ‖r p.1 - r p.2‖)) +
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      darwinPairTerm q c eps0 r v p.1 p.2

theorem darwinLagrangian_def {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (t : ℝ)
    (r v : Config N) :
    darwinLagrangian m q c eps0 t r v =
      (∑ i : Fin N, ((1 / 2 : ℝ) * m i * ‖v i‖ ^ 2 + m i * ‖v i‖ ^ 4 / (8 * c ^ 2))) -
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          q p.1 * q p.2 / (4 * Real.pi * eps0 * ‖r p.1 - r p.2‖)) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          darwinPairTerm q c eps0 r v p.1 p.2 := by rfl

@[simp, grind =]
theorem darwinLagrangian_apply {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (t : ℝ)
    (r v : Config N) :
    darwinLagrangian m q c eps0 t r v =
      (∑ i : Fin N, (2⁻¹ * m i * ‖v i‖ ^ 2 + m i * ‖v i‖ ^ 4 / (8 * c ^ 2))) -
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          q p.1 * q p.2 / (4 * Real.pi * eps0 * ‖r p.1 - r p.2‖)) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          darwinPairTerm q c eps0 r v p.1 p.2 := by
  simp [darwinLagrangian_def]

/-- Pair-sum symmetry for the Coulomb electrostatic potential (`∑_{i < j} = (1/2) ∑_{i ≠ j}`). -/
theorem coulombSum_eq_half_sum_erase {N : ℕ} (q : Fin N → ℝ) (eps0 : ℝ) (r : Config N) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        q p.1 * q p.2 / (4 * Real.pi * eps0 * ‖r p.1 - r p.2‖)) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        q i * q j / (4 * Real.pi * eps0 * ‖r i - r j‖) :=
  sum_filter_lt_eq_half_sum_erase
    (fun i j ↦ q i * q j / (4 * Real.pi * eps0 * ‖r i - r j‖)) fun i j ↦ by
      have hneg : r j - r i = -(r i - r j) := by abel
      rw [hneg, norm_neg, mul_comm (q j) (q i)]

/-- Pair-sum symmetry for `darwinPairTerm` (`∑_{i < j} = (1/2) ∑_{i ≠ j}`). -/
theorem darwinPairSum_eq_half_sum_erase {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ)
    (r v : Config N) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        darwinPairTerm q c eps0 r v p.1 p.2) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, darwinPairTerm q c eps0 r v i j :=
  sum_filter_lt_eq_half_sum_erase _ (darwinPairTerm_symm q c eps0 r v)

/-- Relativistic `O(c⁻²)` kinetic correction `∑ m_i ‖v_i‖⁴ / (8 c²)`. -/
def darwinRelKineticCorr {N : ℕ} (m : Fin N → ℝ) (c : ℝ) (v : Config N) : ℝ :=
  ∑ i : Fin N, m i * ‖v i‖ ^ 4 / (8 * c ^ 2)

theorem darwinRelKineticCorr_def {N : ℕ} (m : Fin N → ℝ) (c : ℝ) (v : Config N) :
    darwinRelKineticCorr m c v = ∑ i : Fin N, m i * ‖v i‖ ^ 4 / (8 * c ^ 2) := by rfl

@[simp, grind =]
theorem darwinRelKineticCorr_apply {N : ℕ} (m : Fin N → ℝ) (c : ℝ) (v : Config N) :
    darwinRelKineticCorr m c v = ∑ i : Fin N, m i * ‖v i‖ ^ 4 / (8 * c ^ 2) := by rfl

/-- Degree-0 (Coulomb) part `U₀` of the Darwin interaction potential. -/
def darwinPotentialU0 {N : ℕ} (q : Fin N → ℝ) (eps0 : ℝ) (_t : ℝ)
    (r _v : Config N) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
    q p.1 * q p.2 / (4 * Real.pi * eps0 * ‖r p.1 - r p.2‖)

theorem darwinPotentialU0_def {N : ℕ} (q : Fin N → ℝ) (eps0 : ℝ) (t : ℝ) (r v : Config N) :
    darwinPotentialU0 q eps0 t r v =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        q p.1 * q p.2 / (4 * Real.pi * eps0 * ‖r p.1 - r p.2‖) := by rfl

@[simp, grind =]
theorem darwinPotentialU0_apply {N : ℕ} (q : Fin N → ℝ) (eps0 : ℝ) (t : ℝ) (r v : Config N) :
    darwinPotentialU0 q eps0 t r v =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        q p.1 * q p.2 / (4 * Real.pi * eps0 * ‖r p.1 - r p.2‖) := by rfl

/-- Degree-2 (magnetic) part `U₂` of the Darwin interaction potential. -/
def darwinPotentialU2 {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (_t : ℝ) (r v : Config N) : ℝ :=
  -∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
    darwinPairTerm q c eps0 r v p.1 p.2

theorem darwinPotentialU2_def {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (t : ℝ) (r v : Config N) :
    darwinPotentialU2 q c eps0 t r v =
      -∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        darwinPairTerm q c eps0 r v p.1 p.2 := by rfl

@[simp, grind =]
theorem darwinPotentialU2_apply {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (t : ℝ) (r v : Config N) :
    darwinPotentialU2 q c eps0 t r v =
      -∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        darwinPairTerm q c eps0 r v p.1 p.2 := by rfl

/-- Total Darwin velocity-dependent interaction potential `U_D = U₀ + U₂` (`U₁ = 0`). -/
def darwinPotentialU {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (t : ℝ) (r v : Config N) : ℝ :=
  darwinPotentialU0 q eps0 t r v + darwinPotentialU2 q c eps0 t r v

theorem darwinPotentialU_def {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (t : ℝ) (r v : Config N) :
    darwinPotentialU q c eps0 t r v =
      darwinPotentialU0 q eps0 t r v + darwinPotentialU2 q c eps0 t r v := by rfl

@[simp, grind =]
theorem darwinPotentialU_apply {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (t : ℝ) (r v : Config N) :
    darwinPotentialU q c eps0 t r v =
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        q p.1 * q p.2 / (4 * Real.pi * eps0 * ‖r p.1 - r p.2‖)) +
      -∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        darwinPairTerm q c eps0 r v p.1 p.2 := by
  simp [darwinPotentialU_def]

/-- Decomposition `L_D = T_nr + T_rel^(4) - U_D`. -/
theorem darwinLagrangian_eq_nrKinetic_add_corr_sub_U {N : ℕ} (m q : Fin N → ℝ)
    (c eps0 t : ℝ) (r v : Config N) :
    darwinLagrangian m q c eps0 t r v =
      nrKinetic m v + darwinRelKineticCorr m c v - darwinPotentialU q c eps0 t r v := by
  rw [darwinLagrangian_def, nrKinetic_def, darwinRelKineticCorr_def, darwinPotentialU_def,
    darwinPotentialU0_def, darwinPotentialU2_def, ← Finset.sum_add_distrib]
  ring

/-- Velocity homogeneity of degree 0 for `darwinPotentialU0`. -/
theorem darwinPotentialU0_hom {N : ℕ} (q : Fin N → ℝ) (eps0 t : ℝ) (r v : Config N)
    (α : ℝ) (_hα : 0 < α) :
    darwinPotentialU0 q eps0 t r (α • v) = α ^ 0 * darwinPotentialU0 q eps0 t r v := by simp

/-- Velocity homogeneity of degree 2 for `darwinPotentialU2`. -/
theorem darwinPotentialU2_hom {N : ℕ} (q : Fin N → ℝ) (c eps0 t : ℝ) (r v : Config N)
    (α : ℝ) (_hα : 0 < α) :
    darwinPotentialU2 q c eps0 t r (α • v) = α ^ 2 * darwinPotentialU2 q c eps0 t r v := by
  simp only [darwinPotentialU2_def, darwinPairTerm_def, Pi.smul_apply, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, mul_neg, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_; ring

/-- Velocity homogeneity of degree 4 for `darwinRelKineticCorr`. -/
theorem darwinRelKineticCorr_hom {N : ℕ} (m : Fin N → ℝ) (c : ℝ) (v : Config N)
    (α : ℝ) (hα : 0 < α) :
    darwinRelKineticCorr m c (α • v) = α ^ 4 * darwinRelKineticCorr m c v := by
  simp only [darwinRelKineticCorr_def, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hα.le,
    mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Differentiability of `darwinRelKineticCorr` with respect to velocities. -/
theorem differentiableAt_darwinRelKineticCorr {N : ℕ} (m : Fin N → ℝ) (c : ℝ)
    (v : Config N) : DifferentiableAt ℝ (darwinRelKineticCorr m c) v := by
  have heq : darwinRelKineticCorr m c =
      fun w ↦ ∑ i : Fin N, m i / (8 * c ^ 2) * (⟪w i, w i⟫_ℝ) ^ 2 := by
    funext w; rw [darwinRelKineticCorr_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_self_eq_norm_sq]; ring
  rw [heq]
  have hid : DifferentiableAt ℝ (id : Config N → Config N) v := differentiableAt_id
  exact DifferentiableAt.fun_sum fun i _ ↦
    ((((differentiableAt_pi.mp hid) i).inner ℝ ((differentiableAt_pi.mp hid) i)).pow 2).const_mul _

private lemma differentiableAt_darwinPotentialU2 {N : ℕ} (q : Fin N → ℝ) (c eps0 t : ℝ)
    (r v : Config N) :
    DifferentiableAt ℝ (fun w ↦ darwinPotentialU2 q c eps0 t r w) v := by
  have heq : (fun w ↦ darwinPotentialU2 q c eps0 t r w) =
      fun w ↦ -∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (q p.1 * q p.2 / (8 * Real.pi * eps0 * c ^ 2 * ‖r p.1 - r p.2‖)) *
          (⟪w p.1, w p.2⟫_ℝ + ⟪w p.1, rUnit (r p.1 - r p.2)⟫_ℝ *
            ⟪w p.2, rUnit (r p.1 - r p.2)⟫_ℝ) := by
    funext w; rw [darwinPotentialU2_def]; rfl
  rw [heq]
  have hid : DifferentiableAt ℝ (id : Config N → Config N) v := differentiableAt_id
  refine (DifferentiableAt.fun_sum fun p _ ↦ ?_).neg
  have h1 := ((differentiableAt_pi.mp hid) p.1).inner ℝ ((differentiableAt_pi.mp hid) p.2)
  have h2 := ((differentiableAt_pi.mp hid) p.1).inner ℝ
    (differentiableAt_const (rUnit (r p.1 - r p.2)))
  have h3 := ((differentiableAt_pi.mp hid) p.2).inner ℝ
    (differentiableAt_const (rUnit (r p.1 - r p.2)))
  exact (h1.add (h2.mul h3)).const_mul _

/-- Strict-energy evaluation on `U_D = U₀ + U₂` via Euler's homogeneous potential theorem. -/
theorem strictEnergy_darwinPotentialU_eq {N : ℕ} (m q : Fin N → ℝ) (c eps0 t : ℝ)
    (r v : Config N) :
    strictEnergy m (darwinPotentialU q c eps0) t r v =
      nrKinetic m v + darwinPotentialU0 q eps0 t r v - darwinPotentialU2 q c eps0 t r v := by
  have hUeq : (fun t' r' v' ↦ darwinPotentialU q c eps0 t' r' v') =
      fun t' r' v' ↦
        darwinPotentialU0 q eps0 t' r' v' + 0 + darwinPotentialU2 q c eps0 t' r' v' := by
    funext t' r' v'; rw [darwinPotentialU_def, add_zero]
  change strictEnergy m (fun t' r' v' ↦ darwinPotentialU q c eps0 t' r' v') t r v = _
  rw [hUeq]
  exact strictEnergy_homogeneous_decomp m (darwinPotentialU0 q eps0) (fun _ _ _ ↦ 0)
    (darwinPotentialU2 q c eps0) t r v (differentiableAt_const _) (differentiableAt_const _)
    (differentiableAt_darwinPotentialU2 q c eps0 t r v) (darwinPotentialU0_hom q eps0 t r v)
    (fun α _ ↦ by simp) (darwinPotentialU2_hom q c eps0 t r v)

/-! ### 3. Darwin Vector Potential `A_D` and Coulomb Gauge `div A_D = 0` (Eq. (37)) -/

/-- Pairwise Darwin vector potential contribution at point `x` from source `(q_j, r_j, v_j)`. -/
def darwinPairPotential (qj c eps0 : ℝ) (rj vj x : Vec3) : Vec3 :=
  (qj / (8 * Real.pi * eps0 * c ^ 2 * ‖x - rj‖)) •
    (vj + ⟪vj, rUnit (x - rj)⟫_ℝ • rUnit (x - rj))

theorem darwinPairPotential_def (qj c eps0 : ℝ) (rj vj x : Vec3) :
    darwinPairPotential qj c eps0 rj vj x =
      (qj / (8 * Real.pi * eps0 * c ^ 2 * ‖x - rj‖)) •
        (vj + ⟪vj, rUnit (x - rj)⟫_ℝ • rUnit (x - rj)) := by rfl

@[simp, grind =]
theorem darwinPairPotential_apply (qj c eps0 : ℝ) (rj vj x : Vec3) (k : Fin 3) :
    darwinPairPotential qj c eps0 rj vj x k =
      qj / (8 * Real.pi * eps0 * c ^ 2 * ‖x - rj‖) *
        (vj k + ⟪vj, rUnit (x - rj)⟫_ℝ * (‖x - rj‖⁻¹ * (x k - rj k))) := by
  simp [darwinPairPotential_def, rUnit_def]; ring

/-- Darwin vector potential `A_D(r_i)` at particle `i`. -/
def darwinVectorPotential {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i : Fin N) : Vec3 :=
  ∑ j ∈ Finset.univ.erase i, darwinPairPotential (q j) c eps0 (r j) (v j) (r i)

theorem darwinVectorPotential_def {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i : Fin N) :
    darwinVectorPotential q c eps0 r v i =
      ∑ j ∈ Finset.univ.erase i, darwinPairPotential (q j) c eps0 (r j) (v j) (r i) := by rfl

@[simp, grind =]
theorem darwinVectorPotential_apply {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i : Fin N) (k : Fin 3) :
    darwinVectorPotential q c eps0 r v i k =
      ∑ j ∈ Finset.univ.erase i, darwinPairPotential (q j) c eps0 (r j) (v j) (r i) k := by
  rw [darwinVectorPotential_def, WithLp.ofLp_sum, Finset.sum_apply]

/-- Field-point Darwin vector potential `A_D^(i)(x)` from all particles `j ≠ i`. -/
def darwinFieldVectorPotential {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i : Fin N) (x : Vec3) : Vec3 :=
  ∑ j ∈ Finset.univ.erase i, darwinPairPotential (q j) c eps0 (r j) (v j) x

theorem darwinFieldVectorPotential_def {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i : Fin N) (x : Vec3) :
    darwinFieldVectorPotential q c eps0 r v i x =
      ∑ j ∈ Finset.univ.erase i, darwinPairPotential (q j) c eps0 (r j) (v j) x := by rfl

@[simp, grind =]
theorem darwinFieldVectorPotential_apply {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i : Fin N) (x : Vec3) (k : Fin 3) :
    darwinFieldVectorPotential q c eps0 r v i x k =
      ∑ j ∈ Finset.univ.erase i, darwinPairPotential (q j) c eps0 (r j) (v j) x k := by
  rw [darwinFieldVectorPotential_def, WithLp.ofLp_sum, Finset.sum_apply]

/-- At `x = r_i`, `darwinFieldVectorPotential` specializes to `darwinVectorPotential`. -/
theorem darwinFieldVectorPotential_at_particle {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ)
    (r v : Config N) (i : Fin N) :
    darwinFieldVectorPotential q c eps0 r v i (r i) = darwinVectorPotential q c eps0 r v i := by
  rfl

/-- Exact pairing `darwinPairTerm_i_j = q_i ⟪v_i, A_D^(j)(r_i)⟫`. -/
theorem darwinPairTerm_eq_inner_darwinPairPotential {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ)
    (r v : Config N) (i j : Fin N) :
    darwinPairTerm q c eps0 r v i j =
      q i * ⟪v i, darwinPairPotential (q j) c eps0 (r j) (v j) (r i)⟫_ℝ := by
  rw [darwinPairTerm_def, darwinPairPotential_def, inner_smul_right, inner_add_right,
    inner_smul_right]
  ring

private lemma darwinPairPotential_comp_eq (qj c eps0 : ℝ) (rj vj y : Vec3) (k : Fin 3) :
    darwinPairPotential qj c eps0 rj vj y k =
      (qj / (8 * Real.pi * eps0 * c ^ 2)) *
        (vj k * ‖y - rj‖⁻¹ + ⟪vj, y - rj⟫_ℝ * (y k - rj k) * (‖y - rj‖⁻¹) ^ 3) := by
  rw [darwinPairPotential_apply, rUnit_def, inner_smul_right]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma differentiableAt_darwinPairPotential_comp (qj c eps0 : ℝ) (rj vj x : Vec3)
    (hx : x ≠ rj) (k : Fin 3) :
    DifferentiableAt ℝ (fun y : Vec3 ↦ darwinPairPotential qj c eps0 rj vj y k) x := by
  have heq : (fun y : Vec3 ↦ darwinPairPotential qj c eps0 rj vj y k) = fun y ↦
      (qj / (8 * Real.pi * eps0 * c ^ 2)) *
        (vj k * ‖y - rj‖⁻¹ + ⟪vj, y - rj⟫_ℝ * (y k - rj k) * (‖y - rj‖⁻¹) ^ 3) :=
    funext fun y ↦ darwinPairPotential_comp_eq qj c eps0 rj vj y k
  rw [heq]
  have hsub : x - rj ≠ 0 := sub_ne_zero.mpr hx
  have hinv : DifferentiableAt ℝ (fun y : Vec3 ↦ ‖y - rj‖⁻¹) x :=
    (((differentiableAt_id.sub_const rj).norm ℝ hsub).inv (norm_ne_zero_iff.mpr hsub))
  have hin : DifferentiableAt ℝ (fun y : Vec3 ↦ ⟪vj, y - rj⟫_ℝ) x :=
    (innerSL ℝ vj).differentiableAt.comp x (differentiableAt_id.sub_const rj)
  have hcoord : DifferentiableAt ℝ (fun y : Vec3 ↦ y k - rj k) x :=
    (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) k).differentiableAt.sub_const (rj k)
  exact ((hinv.const_mul (vj k)).add ((hin.mul hcoord).mul (hinv.pow 3))).const_mul _

/-- Coulomb-gauge condition `div A_D = 0` for each pairwise Darwin vector potential. -/
theorem div_darwinPairPotential_eq_zero (qj c eps0 : ℝ) (rj vj x : Vec3) (hx : x ≠ rj) :
    ∑ k : Fin 3, fderiv ℝ (fun y ↦ darwinPairPotential qj c eps0 rj vj y k) x
      (vec3Basis k) = 0 := by
  let z := x - rj
  let α := qj / (8 * Real.pi * eps0 * c ^ 2)
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have heval (k : Fin 3) :
      fderiv ℝ (fun y ↦ darwinPairPotential qj c eps0 rj vj y k) x (vec3Basis k) =
        α * (⟪vj, z⟫_ℝ * (‖z‖ ^ 3)⁻¹ - 3 * ⟪vj, z⟫_ℝ * (‖z‖ ^ 5)⁻¹ * z k ^ 2) := by
    let γ : ℝ → Vec3 := fun τ ↦ x + τ • vec3Basis k
    have hγ : HasDerivAt γ (vec3Basis k) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ • vec3Basis k) (vec3Basis k) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (vec3Basis k)
      exact h1.const_add x
    have hf : HasDerivAt (fun τ ↦ darwinPairPotential qj c eps0 rj vj (γ τ) k)
        (fderiv ℝ (fun y ↦ darwinPairPotential qj c eps0 rj vj y k) x (vec3Basis k)) 0 :=
      (differentiableAt_darwinPairPotential_comp qj c eps0 rj vj x hx k).hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hγ (by simp [γ])
    have hr2_eq (τ : ℝ) : ‖γ τ - rj‖ ^ 2 = ‖z‖ ^ 2 + 2 * z k * τ + τ ^ 2 := by
      have hzγ : γ τ - rj = z + τ • vec3Basis k := by dsimp [γ, z]; abel
      rw [hzγ, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        norm_vec3Basis, inner_vec3Basis_left, inner_vec3Basis_right]
      ring
    have hr2 : HasDerivAt (fun τ : ℝ ↦ ‖z‖ ^ 2 + 2 * z k * τ + τ ^ 2) (2 * z k) 0 := by
      have ha : HasDerivAt (fun τ : ℝ ↦ ‖z‖ ^ 2 + 2 * z k * τ) (2 * z k) 0 :=
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * z k) :
          HasDerivAt (fun τ : ℝ ↦ 2 * z k * τ) (2 * z k) 0).const_add (‖z‖ ^ 2)
      have hb : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa using ha.fun_add hb
    have hnorm : HasDerivAt (fun τ ↦ ‖γ τ - rj‖) (z k * ‖z‖⁻¹) 0 := by
      have hsq0 : ‖z‖ ^ 2 + 2 * z k * 0 + 0 ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hzn
      have hs : HasDerivAt (fun τ ↦ ‖γ τ - rj‖)
          ((2 * z k) / (2 * √(‖z‖ ^ 2 + 2 * z k * 0 + 0 ^ 2))) 0 :=
        (hr2.sqrt hsq0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
          dsimp only; rw [← hr2_eq τ, Real.sqrt_sq (norm_nonneg _)])
      refine hs.congr_deriv ?_
      have hsqz : √(‖z‖ ^ 2 + 2 * z k * 0 + 0 ^ 2) = ‖z‖ := by simp
      rw [hsqz]; field_simp [hzn]
    have hinv : HasDerivAt (fun τ ↦ ‖γ τ - rj‖⁻¹) (-(z k * (‖z‖ ^ 3)⁻¹)) 0 := by
      refine (hnorm.inv (by simpa [γ] using hzn)).congr_deriv ?_
      have hn0 : ‖γ 0 - rj‖ = ‖z‖ := by simp [γ, z]
      rw [hn0]; field_simp [hzn]
    have hinv3 : HasDerivAt (fun τ ↦ (‖γ τ - rj‖⁻¹) ^ 3) (-3 * z k * (‖z‖ ^ 5)⁻¹) 0 := by
      refine (hinv.pow 3).congr_deriv ?_
      have hn0 : ‖γ 0 - rj‖ = ‖z‖ := by simp [γ, z]
      rw [hn0, inv_pow]; field_simp [hzn]; ring
    have hin : HasDerivAt (fun τ ↦ ⟪vj, γ τ - rj⟫_ℝ) (vj k) 0 := by
      have heq : (fun τ ↦ ⟪vj, γ τ - rj⟫_ℝ) = fun τ ↦ ⟪vj, z⟫_ℝ + vj k * τ := funext fun τ ↦ by
        rw [show γ τ - rj = z + τ • vec3Basis k by dsimp [γ, z]; abel, inner_add_right,
          inner_smul_right, inner_vec3Basis_right]; ring
      rw [heq]
      exact (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (vj k) :
        HasDerivAt (fun τ : ℝ ↦ vj k * τ) (vj k) 0).const_add ⟪vj, z⟫_ℝ
    have hcoord : HasDerivAt (fun τ ↦ (γ τ) k - rj k) 1 0 := by
      have heq : (fun τ ↦ (γ τ) k - rj k) = fun τ ↦ z k + τ := funext fun τ ↦ by
        simp [γ, z, vec3Basis_apply]; ring
      rw [heq]; exact (hasDerivAt_id (0 : ℝ)).const_add (z k)
    have hcomb : HasDerivAt (fun τ ↦ darwinPairPotential qj c eps0 rj vj (γ τ) k) _ 0 :=
      (((hinv.const_mul (vj k)).fun_add ((hin.fun_mul hcoord).fun_mul hinv3)).const_mul α)
        |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun τ ↦ darwinPairPotential_comp_eq qj c eps0 rj vj (γ τ) k)
    have huniq := hf.unique hcomb
    have hn0 : ‖γ 0 - rj‖ = ‖z‖ := by simp [γ, z]
    have hin0 : ⟪vj, γ 0 - rj⟫_ℝ = ⟪vj, z⟫_ℝ := by simp [γ, z]
    have hc0 : (γ 0) k - rj k = z k := by simp [γ, z]
    rw [huniq, hn0, hin0, hc0, inv_pow]; field_simp [hzn]; ring
  simp_rw [heval, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul]
  have hnorm2 : ∑ k : Fin 3, z k ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [sq]
  rw [hnorm2]; field_simp [hzn]; ring

/-- Coulomb-gauge condition `div A_D^(i) = 0` at any field point `x` distinct from all `r_j`
(`j ≠ i`). -/
theorem div_darwinFieldVectorPotential_eq_zero {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ)
    (r v : Config N) (i : Fin N) (x : Vec3) (hx : ∀ j ∈ Finset.univ.erase i, x ≠ r j) :
    ∑ k : Fin 3, fderiv ℝ (fun y ↦ darwinFieldVectorPotential q c eps0 r v i y k) x
      (vec3Basis k) = 0 := by
  have hterm (k : Fin 3) :
      fderiv ℝ (fun y ↦ darwinFieldVectorPotential q c eps0 r v i y k) x (vec3Basis k) =
        ∑ j ∈ Finset.univ.erase i,
          fderiv ℝ (fun y ↦ darwinPairPotential (q j) c eps0 (r j) (v j) y k) x
            (vec3Basis k) := by
    have hs := HasFDerivAt.fun_sum fun j hj ↦
      (differentiableAt_darwinPairPotential_comp (q j) c eps0 (r j) (v j) x (hx j hj) k)
        |>.hasFDerivAt
    have heq : (fun y ↦ darwinFieldVectorPotential q c eps0 r v i y k) =
        fun y ↦ ∑ j ∈ Finset.univ.erase i, darwinPairPotential (q j) c eps0 (r j) (v j) y k := by
      funext y; simp [darwinFieldVectorPotential_apply]
    rw [heq, hs.fderiv, sum_apply]
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j hj ↦ div_darwinPairPotential_eq_zero (q j) c eps0 (r j) (v j) x
    (hx j hj)

/-- Coulomb-gauge condition `div A_D^(i)(r_i) = 0` for any collision-free configuration. -/
theorem div_darwinFieldVectorPotential_at_particle_eq_zero {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ)
    (r v : Config N) (i : Fin N) (hr : IsCollisionFree r) :
    ∑ k : Fin 3, fderiv ℝ (fun y ↦ darwinFieldVectorPotential q c eps0 r v i y k) (r i)
      (vec3Basis k) = 0 :=
  div_darwinFieldVectorPotential_eq_zero q c eps0 r v i (r i)
    fun j hj ↦ hr i j (Finset.ne_of_mem_erase hj).symm

/-! ### 4. Darwin Canonical Momentum (Eq. (38)) -/

/-- Darwin `O(c⁻²)` canonical momentum
`Π_i^D = m_i v_i + (m_i ‖v_i‖² / (2c²)) v_i + q_i A_D(r_i)`. -/
def darwinCanonicalMomentum {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i : Fin N) : Vec3 :=
  m i • v i + (m i * ‖v i‖ ^ 2 / (2 * c ^ 2)) • v i +
    q i • darwinVectorPotential q c eps0 r v i

theorem darwinCanonicalMomentum_def {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i : Fin N) :
    darwinCanonicalMomentum m q c eps0 r v i =
      m i • v i + (m i * ‖v i‖ ^ 2 / (2 * c ^ 2)) • v i +
        q i • darwinVectorPotential q c eps0 r v i := by rfl

@[simp, grind =]
theorem darwinCanonicalMomentum_apply {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i : Fin N) (k : Fin 3) :
    darwinCanonicalMomentum m q c eps0 r v i k =
      m i * v i k + (m i * ‖v i‖ ^ 2 / (2 * c ^ 2)) * v i k +
        q i * darwinVectorPotential q c eps0 r v i k := by
  simp [darwinCanonicalMomentum_def]

private lemma darwinPairSum_update_eq {N : ℕ} (q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (i : Fin N) (u : Vec3) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        darwinPairTerm q c eps0 r (Function.update v i u) p.1 p.2) =
      ⟪u, q i • darwinVectorPotential q c eps0 r v i⟫_ℝ +
        (1 / 2 : ℝ) * ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase a).erase i,
          darwinPairTerm q c eps0 r v a b := by
  rw [darwinPairSum_eq_half_sum_erase, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hfirst : (∑ j ∈ Finset.univ.erase i,
      darwinPairTerm q c eps0 r (Function.update v i u) i j) =
      ⟪u, q i • darwinVectorPotential q c eps0 r v i⟫_ℝ := by
    rw [darwinVectorPotential_def, Finset.smul_sum, inner_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [darwinPairTerm_eq_inner_darwinPairPotential, Function.update_self]
    simp only [darwinPairPotential_def, Function.update_of_ne (Finset.ne_of_mem_erase hj),
      inner_smul_right]
  have hrest (a : Fin N) (ha : a ∈ Finset.univ.erase i) :
      (∑ b ∈ Finset.univ.erase a, darwinPairTerm q c eps0 r (Function.update v i u) a b) =
        darwinPairTerm q c eps0 r (Function.update v i u) a i +
          ∑ b ∈ (Finset.univ.erase a).erase i, darwinPairTerm q c eps0 r v a b := by
    have hi_mem : i ∈ Finset.univ.erase a :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase ha).symm, Finset.mem_univ i⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase a) _ hi_mem]
    congr 1; refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [darwinPairTerm_def, Function.update_of_ne (Finset.ne_of_mem_erase ha),
      Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  have hsum_rest : (∑ a ∈ Finset.univ.erase i,
      ∑ b ∈ Finset.univ.erase a, darwinPairTerm q c eps0 r (Function.update v i u) a b) =
      (∑ a ∈ Finset.univ.erase i, darwinPairTerm q c eps0 r (Function.update v i u) a i) +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase a).erase i,
          darwinPairTerm q c eps0 r v a b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha ↦ hrest a ha
  have hswap : (∑ a ∈ Finset.univ.erase i,
      darwinPairTerm q c eps0 r (Function.update v i u) a i) =
      ⟪u, q i • darwinVectorPotential q c eps0 r v i⟫_ℝ := by
    rw [← hfirst]
    exact Finset.sum_congr rfl fun a _ ↦ darwinPairTerm_symm q c eps0 r _ i a
  rw [hsum_rest, hswap, hfirst]; ring

/-- Velocity gradient `∂L_D / ∂v_i` equals `darwinCanonicalMomentum`. -/
theorem gradAt_darwinLagrangian {N : ℕ} (m q : Fin N → ℝ) (c eps0 t : ℝ) (r v : Config N)
    (i : Fin N) :
    gradAt i (fun w ↦ darwinLagrangian m q c eps0 t r w) v =
      darwinCanonicalMomentum m q c eps0 r v i := by
  let Cconst : ℝ :=
    (∑ j ∈ Finset.univ.erase i,
      ((1 / 2 : ℝ) * m j * ‖v j‖ ^ 2 + m j * ‖v j‖ ^ 4 / (8 * c ^ 2))) -
    (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      q p.1 * q p.2 / (4 * Real.pi * eps0 * ‖r p.1 - r p.2‖)) +
    (1 / 2 : ℝ) * ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase a).erase i,
      darwinPairTerm q c eps0 r v a b
  have hsplit : (fun u : Vec3 ↦ darwinLagrangian m q c eps0 t r (Function.update v i u)) =
      fun u ↦ (1 / 2 : ℝ) * m i * ‖u‖ ^ 2 + m i / (8 * c ^ 2) * (⟪u, u⟫_ℝ) ^ 2 +
        ⟪u, q i • darwinVectorPotential q c eps0 r v i⟫_ℝ + Cconst := by
    funext u
    rw [darwinLagrangian_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, darwinPairSum_update_eq]
    have hsum_eq : (∑ j ∈ Finset.univ.erase i,
        ((1 / 2 : ℝ) * m j * ‖Function.update v i u j‖ ^ 2 +
          m j * ‖Function.update v i u j‖ ^ 4 / (8 * c ^ 2))) =
        ∑ j ∈ Finset.univ.erase i,
          ((1 / 2 : ℝ) * m j * ‖v j‖ ^ 2 + m j * ‖v j‖ ^ 4 / (8 * c ^ 2)) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum_eq, real_inner_self_eq_norm_sq]; dsimp [Cconst]; ring
  have h1 : HasFDerivAt (fun u : Vec3 ↦ (1 / 2 : ℝ) * m i * ‖u‖ ^ 2)
      (innerSL ℝ (m i • v i)) (v i) := by
    have hg := (TauCeti.hasGradientAt_mul_norm_sq_add (m i) 0 (v i)).hasFDerivAt
    refine (hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by dsimp; ring))
      |>.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ by simp [innerSL_apply_apply])
  have h2 : HasFDerivAt (fun u : Vec3 ↦ m i / (8 * c ^ 2) * (⟪u, u⟫_ℝ) ^ 2)
      (innerSL ℝ ((m i * ‖v i‖ ^ 2 / (2 * c ^ 2)) • v i)) (v i) := by
    have hn : HasFDerivAt (fun u : Vec3 ↦ ⟪u, u⟫_ℝ) ((2 : ℝ) • innerSL ℝ (v i)) (v i) := by
      have hg := (TauCeti.hasGradientAt_mul_norm_sq_add (2 : ℝ) 0 (v i)).hasFDerivAt
      refine (hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        dsimp; rw [real_inner_self_eq_norm_sq]; ring)).congr_fderiv
        (ContinuousLinearMap.ext fun δ ↦ by simp [innerSL_apply_apply])
    refine ((hn.pow 2).const_mul (m i / (8 * c ^ 2))).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    ring
  have h3 : HasFDerivAt (fun u : Vec3 ↦ ⟪u, q i • darwinVectorPotential q c eps0 r v i⟫_ℝ)
      (innerSL ℝ (q i • darwinVectorPotential q c eps0 r v i)) (v i) :=
    ((innerSL ℝ (q i • darwinVectorPotential q c eps0 r v i)).hasFDerivAt (x := v i))
      |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by dsimp; rw [real_inner_comm])
  have htot : HasGradientAt (fun u : Vec3 ↦ (1 / 2 : ℝ) * m i * ‖u‖ ^ 2 +
      m i / (8 * c ^ 2) * (⟪u, u⟫_ℝ) ^ 2 +
      ⟪u, q i • darwinVectorPotential q c eps0 r v i⟫_ℝ + Cconst)
      (darwinCanonicalMomentum m q c eps0 r v i) (v i) := by
    refine (((h1.add h2).add h3).add_const Cconst).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp only [add_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      darwinCanonicalMomentum_def, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [gradAt_def, hsplit]
  exact HasGradientAt.gradient htot

/-- Correspondence between the relativistic canonical 3-momentum in the Darwin vector potential
and `darwinCanonicalMomentum` to `O(c⁻⁴)`. -/
theorem relCanonicalMom3_darwin_sub_isBigO {N : ℕ} (m q : Fin N → ℝ) (eps0 : ℝ)
    (φ : ℝ → Vec3 → ℝ) (t : ℝ) (r v : Config N) (i : Fin N) :
    Asymptotics.IsBigO atTop
      (fun c : ℝ ↦ relCanonicalMom3 (m i) c (q i) φ
        (fun _ _ ↦ darwinVectorPotential q c eps0 r v i) t (r i) (v i) -
        darwinCanonicalMomentum m q c eps0 r v i)
      (fun c : ℝ ↦ c ^ (-4 : ℤ)) := by
  refine (relKineticMom_sub_darwin_isBigO (m i) (v i)).congr'
    (Filter.Eventually.of_forall fun c ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [relCanonicalMom3_def, darwinCanonicalMomentum_def]; abel

end Papers.arxiv_2610_38128

end
