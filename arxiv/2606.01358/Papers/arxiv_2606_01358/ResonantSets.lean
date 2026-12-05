module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.CollisionalInvariants

import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Nonlinear Resonant Sets and Nearest-Neighbor Dispersion Subadditivity

Formalizes Section 2.4 of Pierre Germain, Joonhyun La, and Angeliki
Menegaki, *A review on the kinetic theory of oscillator chains* (`arXiv:2606.01358v1`), under
standard Lean axioms:

* Strict positivity and strict subadditivity of $\omega_\delta(\xi) = \sqrt{1 - 2\delta\cos\xi}$
  for $0 \le \delta < 1/2$, together with subadditivity and endpoint equality for
  `PhononBoltzmann.fputDispersion`.
* Quadratic and cubic resonant sets `quadraticResonantSet` and `cubicResonantSet`, complete
  classifications of $\mathscr{R}^{\sigma_1,\sigma_2}(\omega_\delta)$ and
  $\mathscr{R}^{-,-,-}(\omega_\delta)$, $\mathscr{R}^{+,+,+}(\omega_\delta)$ for
  $0 < \delta < 1/2$ and $\delta = 1/2$.
* The trivial/effective decomposition `\eqref{ReffRtriv}` (`trivialCubicResonantSet`,
  `effectiveCubicResonantSet`) and the Lukkarinen–Spohn parameterization of
  $\mathscr{R}^{-,+,+}_{\mathrm{eff}}(\omega_{\mathrm{FPUT}})$ via
  `PhononBoltzmann.fputResonantMap`.
-/

public section
noncomputable section

open Set Filter Topology PhononBoltzmann

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local instance instFactTwoPiPosResSets : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Nearest-Neighbor Dispersion Subadditivity and Endpoint Equality -/

section DispersionSubadditivity

private lemma nearestNeighbor_radicand_eq (δ x : ℝ) :
    1 - 2 * δ * Real.cos x = (1 - 2 * δ) + 4 * δ * Real.sin (x / 2) ^ 2 := by
  have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul']
    linear_combination Real.sin_sq_add_cos_sq (x / 2)
  rw [hc]; ring

/-- For $0 \le \delta < 1/2$, `nearestNeighborDispersion δ` is strictly positive on $\mathbb{T}$.
-/
theorem nearestNeighborDispersion_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (ξ : AddCircle (2 * Real.pi)) : 0 < nearestNeighborDispersion δ ξ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  rw [nearestNeighborDispersion_coe, nearestNeighbor_radicand_eq]
  exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (Real.sin (x / 2))])

/-- `nearestNeighborDispersion δ` is continuous on `AddCircle (2 * Real.pi)`. -/
theorem continuous_nearestNeighborDispersion (δ : ℝ) :
    Continuous (nearestNeighborDispersion δ) := by
  rw [show nearestNeighborDispersion δ = (nearestNeighborDispersionReal_periodic δ).lift from
    funext (nearestNeighborDispersion_def δ)]
  refine continuous_coinduced_dom.mpr ?_
  change Continuous (nearestNeighborDispersionReal δ)
  rw [funext (nearestNeighborDispersionReal_def δ)]; fun_prop

/-- Strict subadditivity $\omega_\delta(\xi_1 + \xi_2) < \omega_\delta(\xi_1) +
\omega_\delta(\xi_2)$ for $0 \le \delta < 1/2$. -/
theorem nearestNeighborDispersion_strict_subadd {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (ξ₁ ξ₂ : AddCircle (2 * Real.pi)) :
    nearestNeighborDispersion δ (ξ₁ + ξ₂) <
      nearestNeighborDispersion δ ξ₁ + nearestNeighborDispersion δ ξ₂ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ₁
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective ξ₂
  change nearestNeighborDispersion δ ((x : T) + y) <
    nearestNeighborDispersion δ (x : T) + nearestNeighborDispersion δ (y : T)
  rw [← QuotientAddGroup.mk_add, nearestNeighborDispersion_coe, nearestNeighborDispersion_coe,
    nearestNeighborDispersion_coe]
  have hrad : ∀ z : ℝ, Real.sqrt (1 - 2 * δ * Real.cos z) ^ 2 =
      (1 - 2 * δ) + 4 * δ * |Real.sin (z / 2)| ^ 2 := fun z ↦ by
    rw [sq_abs, Real.sq_sqrt (by rw [nearestNeighbor_radicand_eq]; nlinarith),
      nearestNeighbor_radicand_eq]
  have hbd : ∀ z : ℝ, 2 * Real.sqrt δ * |Real.sin (z / 2)| ≤
      Real.sqrt (1 - 2 * δ * Real.cos z) := fun z ↦ by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt δ * |Real.sin (z / 2)|)]
    refine Real.sqrt_le_sqrt ?_
    rw [show (2 * Real.sqrt δ * |Real.sin (z / 2)|) ^ 2 =
      4 * Real.sqrt δ ^ 2 * Real.sin (z / 2) ^ 2 by rw [mul_pow, sq_abs]; ring,
      Real.sq_sqrt hδ0, nearestNeighbor_radicand_eq]; linarith
  set p := |Real.sin (x / 2)|; set q := |Real.sin (y / 2)|
  set r := |Real.sin ((x + y) / 2)|
  have hr_le : r ≤ p + q := by
    dsimp [r, p, q]; rw [show (x + y) / 2 = x / 2 + y / 2 by ring, Real.sin_add]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      have h1 := mul_le_of_le_one_right (abs_nonneg (Real.sin (x / 2)))
        (Real.abs_cos_le_one (y / 2))
      have h2 := mul_le_of_le_one_left (abs_nonneg (Real.sin (y / 2)))
        (Real.abs_cos_le_one (x / 2))
      linarith)
  have huv : 4 * δ * (p * q) ≤
      Real.sqrt (1 - 2 * δ * Real.cos x) * Real.sqrt (1 - 2 * δ * Real.cos y) := by
    calc 4 * δ * (p * q) = (2 * Real.sqrt δ * p) * (2 * Real.sqrt δ * q) := by
            rw [show (2 * Real.sqrt δ * p) * (2 * Real.sqrt δ * q) =
              4 * Real.sqrt δ ^ 2 * (p * q) by ring, Real.sq_sqrt hδ0]
      _ ≤ _ := mul_le_mul (hbd x) (hbd y) (by positivity) (Real.sqrt_nonneg _)
  have hr2 : r ^ 2 ≤ (p + q) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg (Real.sin ((x + y) / 2))]) hr_le
  have hlt_sq : Real.sqrt (1 - 2 * δ * Real.cos (x + y)) ^ 2 <
      (Real.sqrt (1 - 2 * δ * Real.cos x) + Real.sqrt (1 - 2 * δ * Real.cos y)) ^ 2 := by
    rw [add_sq, hrad x, hrad y, hrad (x + y)]; dsimp only [p, q, r] at huv hr2 ⊢; nlinarith
  nlinarith [Real.sqrt_nonneg (1 - 2 * δ * Real.cos x),
    Real.sqrt_nonneg (1 - 2 * δ * Real.cos y),
    Real.sqrt_nonneg (1 - 2 * δ * Real.cos (x + y))]

/-- Trigonometric identity $(\sin a + \sin b)^2 - \sin^2(a + b) =
4 \sin a \sin b \sin^2((a + b) / 2)$. -/
theorem sin_add_sq_sub_sin_sq (a b : ℝ) :
    (Real.sin a + Real.sin b) ^ 2 - Real.sin (a + b) ^ 2 =
      4 * Real.sin a * Real.sin b * Real.sin ((a + b) / 2) ^ 2 := by
  have hs : Real.sin ((a + b) / 2) ^ 2 = (1 - Real.cos (a + b)) / 2 := by
    conv_rhs => rw [show a + b = 2 * ((a + b) / 2) by ring, Real.cos_two_mul']
    linear_combination Real.sin_sq_add_cos_sq ((a + b) / 2) / 2
  rw [hs, Real.sin_add, Real.cos_add]
  linear_combination
    -(Real.sin a ^ 2) * Real.sin_sq_add_cos_sq b - (Real.sin b ^ 2) * Real.sin_sq_add_cos_sq a

/-- Subadditivity $\omega(\xi_1 + \xi_2) \le \omega(\xi_1) + \omega(\xi_2)$ of `fputDispersion`.
-/
theorem fputDispersion_add_le (ξ₁ ξ₂ : AddCircle (2 * Real.pi)) :
    fputDispersion (ξ₁ + ξ₂) ≤ fputDispersion ξ₁ + fputDispersion ξ₂ := by
  set x := toIcoTwoPi ξ₁; set y := toIcoTwoPi ξ₂
  have hsum : ξ₁ + ξ₂ = ((x + y : ℝ) : T) := by
    rw [QuotientAddGroup.mk_add, coe_toIcoTwoPi, coe_toIcoTwoPi]
  rw [hsum, fputDispersion_coe, fputDispersion_eq_sin_half ξ₁, fputDispersion_eq_sin_half ξ₂]
  have hx := Real.sin_nonneg_of_nonneg_of_le_pi (x := x / 2)
    (by linarith [toIcoTwoPi_nonneg ξ₁]) (by linarith [toIcoTwoPi_lt_two_pi ξ₁])
  have hy := Real.sin_nonneg_of_nonneg_of_le_pi (x := y / 2)
    (by linarith [toIcoTwoPi_nonneg ξ₂]) (by linarith [toIcoTwoPi_lt_two_pi ξ₂])
  have hid := sin_add_sq_sub_sin_sq (x / 2) (y / 2)
  rw [show x / 2 + y / 2 = (x + y) / 2 by ring] at hid
  have hsq : |Real.sin ((x + y) / 2)| ^ 2 ≤ (Real.sin (x / 2) + Real.sin (y / 2)) ^ 2 := by
    rw [sq_abs]
    have hp := mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4) hx) hy)
      (sq_nonneg (Real.sin (((x + y) / 2) / 2)))
    linarith
  nlinarith [abs_nonneg (Real.sin ((x + y) / 2))]

/-- Equality $\omega(\xi_1 + \xi_2) = \omega(\xi_1) + \omega(\xi_2)$ for `fputDispersion` holds
if and only if $\xi_1 = 0$ or $\xi_2 = 0$. -/
theorem fputDispersion_add_eq_iff (ξ₁ ξ₂ : AddCircle (2 * Real.pi)) :
    fputDispersion (ξ₁ + ξ₂) = fputDispersion ξ₁ + fputDispersion ξ₂ ↔ ξ₁ = 0 ∨ ξ₂ = 0 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  by_contra hne; push Not at hne; rcases hne with ⟨h₁, h₂⟩
  set x := toIcoTwoPi ξ₁; set y := toIcoTwoPi ξ₂
  have hx0 : 0 < x := (toIcoTwoPi_pos_iff ξ₁).mpr h₁
  have hy0 : 0 < y := (toIcoTwoPi_pos_iff ξ₂).mpr h₂
  have hx2 : x < 2 * Real.pi := toIcoTwoPi_lt_two_pi ξ₁
  have hy2 : y < 2 * Real.pi := toIcoTwoPi_lt_two_pi ξ₂
  have hsum : ξ₁ + ξ₂ = ((x + y : ℝ) : T) := by
    rw [QuotientAddGroup.mk_add, coe_toIcoTwoPi, coe_toIcoTwoPi]
  rw [hsum, fputDispersion_coe, fputDispersion_eq_sin_half ξ₁,
    fputDispersion_eq_sin_half ξ₂] at heq
  have hsq : (Real.sin (x / 2) + Real.sin (y / 2)) ^ 2 - Real.sin ((x + y) / 2) ^ 2 = 0 := by
    have h := congrArg (· ^ 2) heq; rw [sq_abs] at h; dsimp only [x, y] at h ⊢; linarith
  have hid := sin_add_sq_sub_sin_sq (x / 2) (y / 2)
  rw [show x / 2 + y / 2 = (x + y) / 2 by ring] at hid
  have hsx : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsy : 0 < Real.sin (y / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsxy : 0 < Real.sin (((x + y) / 2) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith [mul_pos (mul_pos (mul_pos (by positivity : (0 : ℝ) < 4) hsx) hsy)
    (sq_pos_of_pos hsxy)]

end DispersionSubadditivity

/-! ### 2. Nonlinear Resonant Sets -/

section ResonantSets

/-- Integer sign $\pm 1$ associated with a boolean branch tag (`true ↦ 1`, `false ↦ -1`). -/
def signInt (σ : Bool) : ℤ := if σ then 1 else -1
theorem signInt_def (σ : Bool) : signInt σ = if σ then 1 else -1 := by rfl
@[simp, grind =] theorem signInt_true : signInt true = 1 := by rfl
@[simp, grind =] theorem signInt_false : signInt false = -1 := by rfl

/-- Real sign $\pm 1$ associated with a boolean branch tag (`true ↦ 1`, `false ↦ -1`). -/
def signOfBool (σ : Bool) : ℝ := if σ then 1 else -1
theorem signOfBool_def (σ : Bool) : signOfBool σ = if σ then 1 else -1 := by rfl
@[simp, grind =] theorem signOfBool_true : signOfBool true = 1 := by rfl
@[simp, grind =] theorem signOfBool_false : signOfBool false = -1 := by rfl

/-- Quadratic three-wave resonant set $\mathscr{R}^{\sigma_1,\sigma_2}(\omega) \subseteq
\mathbb{T}^3$. -/
def quadraticResonantSet (ω : AddCircle (2 * Real.pi) → ℝ) (σ₁ σ₂ : Bool) :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  {q | q.1 = signInt σ₁ • q.2.1 + signInt σ₂ • q.2.2 ∧
    ω q.1 - signOfBool σ₁ * ω q.2.1 - signOfBool σ₂ * ω q.2.2 = 0}
theorem quadraticResonantSet_def (ω : AddCircle (2 * Real.pi) → ℝ) (σ₁ σ₂ : Bool) :
    quadraticResonantSet ω σ₁ σ₂ = {q | q.1 = signInt σ₁ • q.2.1 + signInt σ₂ • q.2.2 ∧
      ω q.1 - signOfBool σ₁ * ω q.2.1 - signOfBool σ₂ * ω q.2.2 = 0} := by rfl
@[simp, grind =] theorem mem_quadraticResonantSet {ω : AddCircle (2 * Real.pi) → ℝ}
    {σ₁ σ₂ : Bool} {ξ ξ₁ ξ₂ : AddCircle (2 * Real.pi)} :
    (ξ, ξ₁, ξ₂) ∈ quadraticResonantSet ω σ₁ σ₂ ↔
      ξ = signInt σ₁ • ξ₁ + signInt σ₂ • ξ₂ ∧
        ω ξ - signOfBool σ₁ * ω ξ₁ - signOfBool σ₂ * ω ξ₂ = 0 := by
  rw [quadraticResonantSet_def, Set.mem_ofPred]

/-- Cubic four-wave resonant set $\mathscr{R}^{\sigma_1,\sigma_2,\sigma_3}(\omega) \subseteq
\mathbb{T}^4$. -/
def cubicResonantSet (ω : AddCircle (2 * Real.pi) → ℝ) (σ₁ σ₂ σ₃ : Bool) :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ×
      AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  {q | q.1 = signInt σ₁ • q.2.1 + signInt σ₂ • q.2.2.1 + signInt σ₃ • q.2.2.2 ∧
    ω q.1 - signOfBool σ₁ * ω q.2.1 - signOfBool σ₂ * ω q.2.2.1 - signOfBool σ₃ * ω q.2.2.2 = 0}
theorem cubicResonantSet_def (ω : AddCircle (2 * Real.pi) → ℝ) (σ₁ σ₂ σ₃ : Bool) :
    cubicResonantSet ω σ₁ σ₂ σ₃ =
      {q | q.1 = signInt σ₁ • q.2.1 + signInt σ₂ • q.2.2.1 + signInt σ₃ • q.2.2.2 ∧
        ω q.1 - signOfBool σ₁ * ω q.2.1 - signOfBool σ₂ * ω q.2.2.1 -
          signOfBool σ₃ * ω q.2.2.2 = 0} := by rfl
@[simp, grind =] theorem mem_cubicResonantSet {ω : AddCircle (2 * Real.pi) → ℝ}
    {σ₁ σ₂ σ₃ : Bool} {ξ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)} :
    (ξ, ξ₁, ξ₂, ξ₃) ∈ cubicResonantSet ω σ₁ σ₂ σ₃ ↔
      ξ = signInt σ₁ • ξ₁ + signInt σ₂ • ξ₂ + signInt σ₃ • ξ₃ ∧
        ω ξ - signOfBool σ₁ * ω ξ₁ - signOfBool σ₂ * ω ξ₂ - signOfBool σ₃ * ω ξ₃ = 0 := by
  rw [cubicResonantSet_def, Set.mem_ofPred]

/-- For $0 < \delta < 1/2$, all quadratic resonant sets of `nearestNeighborDispersion δ` are empty.
-/
theorem quadraticResonantSet_nearestNeighbor_eq_empty {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (σ₁ σ₂ : Bool) : quadraticResonantSet (nearestNeighborDispersion δ) σ₁ σ₂ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨ξ, ξ₁, ξ₂⟩ hmem; rw [mem_quadraticResonantSet] at hmem
  rcases hmem with ⟨hmom, hmod⟩
  cases σ₁ <;> cases σ₂ <;> simp only [signInt_true, signInt_false, signOfBool_true,
    signOfBool_false, one_smul, neg_one_smul, one_mul, neg_one_mul] at hmom hmod
  · linarith [nearestNeighborDispersion_pos hδ0.le hδ1 ξ,
      nearestNeighborDispersion_pos hδ0.le hδ1 ξ₁, nearestNeighborDispersion_pos hδ0.le hδ1 ξ₂]
  · have h : ξ₂ = ξ + ξ₁ := by rw [hmom]; abel
    linarith [h ▸ nearestNeighborDispersion_strict_subadd hδ0.le hδ1 ξ ξ₁]
  · have h : ξ₁ = ξ + ξ₂ := by rw [hmom]; abel
    linarith [h ▸ nearestNeighborDispersion_strict_subadd hδ0.le hδ1 ξ ξ₂]
  · linarith [hmom ▸ nearestNeighborDispersion_strict_subadd hδ0.le hδ1 ξ₁ ξ₂]

private lemma quadraticResonantSet_half_eq_fput (σ₁ σ₂ : Bool) :
    quadraticResonantSet (nearestNeighborDispersion (1 / 2)) σ₁ σ₂ =
      quadraticResonantSet fputDispersion σ₁ σ₂ := by
  ext ⟨ξ, ξ₁, ξ₂⟩; simp only [mem_quadraticResonantSet, nearestNeighborDispersion_half_eq]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  exact and_congr_right fun _ ↦ ⟨fun h ↦ mul_left_cancel₀ hs2 (by linear_combination h),
    fun h ↦ by linear_combination Real.sqrt 2 * h⟩

private lemma cubicResonantSet_half_eq_fput (σ₁ σ₂ σ₃ : Bool) :
    cubicResonantSet (nearestNeighborDispersion (1 / 2)) σ₁ σ₂ σ₃ =
      cubicResonantSet fputDispersion σ₁ σ₂ σ₃ := by
  ext ⟨ξ, ξ₁, ξ₂, ξ₃⟩; simp only [mem_cubicResonantSet, nearestNeighborDispersion_half_eq]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  exact and_congr_right fun _ ↦ ⟨fun h ↦ mul_left_cancel₀ hs2 (by linear_combination h),
    fun h ↦ by linear_combination Real.sqrt 2 * h⟩

/-- At $\delta = 1/2$, $\mathscr{R}^{-,-}(\omega_{1/2}) = \{(0, 0, 0)\}$. -/
theorem quadraticResonantSet_half_false_false :
    quadraticResonantSet (nearestNeighborDispersion (1 / 2)) false false = {(0, 0, 0)} := by
  rw [quadraticResonantSet_half_eq_fput]; ext ⟨ξ, ξ₁, ξ₂⟩
  simp only [mem_quadraticResonantSet, signInt_false, signOfBool_false, neg_one_smul, neg_one_mul,
    mem_singleton_iff]
  refine ⟨fun ⟨_, hmod⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h0 := fputDispersion_nonneg ξ; have h1 := fputDispersion_nonneg ξ₁
    have h2 := fputDispersion_nonneg ξ₂
    exact Prod.ext ((fputDispersion_eq_zero_iff ξ).mp (by linarith))
      (Prod.ext ((fputDispersion_eq_zero_iff ξ₁).mp (by linarith))
        ((fputDispersion_eq_zero_iff ξ₂).mp (by linarith)))
  · rw [Prod.ext_iff, Prod.ext_iff] at h; rcases h with ⟨rfl, rfl, rfl⟩; simp

/-- At $\delta = 1/2$, $\mathscr{R}^{+,+}(\omega_{1/2}) = \{(\xi,\xi,0)\} \cup \{(\xi,0,\xi)\}$.
-/
theorem quadraticResonantSet_half_true_true :
    quadraticResonantSet (nearestNeighborDispersion (1 / 2)) true true =
      {q | ∃ ξ, q = (ξ, ξ, 0)} ∪ {q | ∃ ξ, q = (ξ, 0, ξ)} := by
  rw [quadraticResonantSet_half_eq_fput]; ext ⟨ξ, ξ₁, ξ₂⟩
  simp only [mem_quadraticResonantSet, signInt_true, signOfBool_true, one_smul, one_mul,
    mem_union, Set.mem_ofPred, Prod.mk.injEq]
  refine ⟨fun ⟨hmom, hmod⟩ ↦ ?_, fun h ↦ by
    rcases h with ⟨η, rfl, rfl, rfl⟩ | ⟨η, rfl, rfl, rfl⟩ <;> simp⟩
  rcases (fputDispersion_add_eq_iff ξ₁ ξ₂).mp (by rw [← hmom]; linarith) with rfl | rfl
  · exact Or.inr ⟨ξ₂, by simp [hmom]⟩
  · exact Or.inl ⟨ξ₁, by simp [hmom]⟩

/-- At $\delta = 1/2$, $\mathscr{R}^{+,-}(\omega_{1/2}) = \{(\xi,\xi,0)\} \cup \{(0,\xi,\xi)\}$.
-/
theorem quadraticResonantSet_half_true_false :
    quadraticResonantSet (nearestNeighborDispersion (1 / 2)) true false =
      {q | ∃ ξ, q = (ξ, ξ, 0)} ∪ {q | ∃ ξ, q = (0, ξ, ξ)} := by
  rw [quadraticResonantSet_half_eq_fput]; ext ⟨ξ, ξ₁, ξ₂⟩
  simp only [mem_quadraticResonantSet, signInt_true, signInt_false, signOfBool_true,
    signOfBool_false, one_smul, neg_one_smul, one_mul, neg_one_mul, mem_union, Set.mem_ofPred,
    Prod.mk.injEq]
  refine ⟨fun ⟨hmom, hmod⟩ ↦ ?_, fun h ↦ by
    rcases h with ⟨η, rfl, rfl, rfl⟩ | ⟨η, rfl, rfl, rfl⟩ <;> simp⟩
  have hξ₁ : ξ₁ = ξ + ξ₂ := by rw [hmom]; abel
  rcases (fputDispersion_add_eq_iff ξ ξ₂).mp (by rw [← hξ₁]; linarith) with rfl | rfl
  · exact Or.inr ⟨ξ₂, rfl, by simp [hξ₁], rfl⟩
  · exact Or.inl ⟨ξ, rfl, by simp [hξ₁], rfl⟩

/-- At $\delta = 1/2$, $\mathscr{R}^{-,+}(\omega_{1/2}) = \{(\xi,0,\xi)\} \cup \{(0,\xi,\xi)\}$.
-/
theorem quadraticResonantSet_half_false_true :
    quadraticResonantSet (nearestNeighborDispersion (1 / 2)) false true =
      {q | ∃ ξ, q = (ξ, 0, ξ)} ∪ {q | ∃ ξ, q = (0, ξ, ξ)} := by
  rw [quadraticResonantSet_half_eq_fput]; ext ⟨ξ, ξ₁, ξ₂⟩
  simp only [mem_quadraticResonantSet, signInt_true, signInt_false, signOfBool_true,
    signOfBool_false, one_smul, neg_one_smul, one_mul, neg_one_mul, mem_union, Set.mem_ofPred,
    Prod.mk.injEq]
  refine ⟨fun ⟨hmom, hmod⟩ ↦ ?_, fun h ↦ by
    rcases h with ⟨η, rfl, rfl, rfl⟩ | ⟨η, rfl, rfl, rfl⟩ <;> simp⟩
  have hξ₂ : ξ₂ = ξ + ξ₁ := by rw [hmom]; abel
  rcases (fputDispersion_add_eq_iff ξ ξ₁).mp (by rw [← hξ₂]; linarith) with rfl | rfl
  · exact Or.inr ⟨ξ₁, rfl, rfl, by simp [hξ₂]⟩
  · exact Or.inl ⟨ξ, rfl, rfl, by simp [hξ₂]⟩

/-- For $0 < \delta < 1/2$, $\mathscr{R}^{-,-,-}(\omega_\delta) = \emptyset$. -/
theorem cubicResonantSet_nearestNeighbor_false_eq_empty {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    cubicResonantSet (nearestNeighborDispersion δ) false false false = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨ξ, ξ₁, ξ₂, ξ₃⟩ hmem; rw [mem_cubicResonantSet] at hmem; rcases hmem with ⟨_, hmod⟩
  simp only [signOfBool_false, neg_one_mul] at hmod
  linarith [nearestNeighborDispersion_pos hδ0.le hδ1 ξ,
    nearestNeighborDispersion_pos hδ0.le hδ1 ξ₁,
    nearestNeighborDispersion_pos hδ0.le hδ1 ξ₂,
    nearestNeighborDispersion_pos hδ0.le hδ1 ξ₃]

/-- For $0 < \delta < 1/2$, $\mathscr{R}^{+,+,+}(\omega_\delta) = \emptyset$. -/
theorem cubicResonantSet_nearestNeighbor_true_eq_empty {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    cubicResonantSet (nearestNeighborDispersion δ) true true true = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨ξ, ξ₁, ξ₂, ξ₃⟩ hmem; rw [mem_cubicResonantSet] at hmem; rcases hmem with ⟨hmom, hmod⟩
  simp only [signInt_true, signOfBool_true, one_smul, one_mul] at hmom hmod
  have h1 := nearestNeighborDispersion_strict_subadd hδ0.le hδ1 (ξ₁ + ξ₂) ξ₃
  rw [← hmom] at h1; linarith [nearestNeighborDispersion_strict_subadd hδ0.le hδ1 ξ₁ ξ₂]

/-- At $\delta = 1/2$, $\mathscr{R}^{-,-,-}(\omega_{1/2}) = \{(0, 0, 0, 0)\}$. -/
theorem cubicResonantSet_half_false_false_false :
    cubicResonantSet (nearestNeighborDispersion (1 / 2)) false false false = {(0, 0, 0, 0)} := by
  rw [cubicResonantSet_half_eq_fput]; ext ⟨ξ, ξ₁, ξ₂, ξ₃⟩
  simp only [mem_cubicResonantSet, signInt_false, signOfBool_false, neg_one_smul, neg_one_mul,
    mem_singleton_iff]
  refine ⟨fun ⟨_, hmod⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h0 := fputDispersion_nonneg ξ; have h1 := fputDispersion_nonneg ξ₁
    have h2 := fputDispersion_nonneg ξ₂; have h3 := fputDispersion_nonneg ξ₃
    exact Prod.ext ((fputDispersion_eq_zero_iff ξ).mp (by linarith))
      (Prod.ext ((fputDispersion_eq_zero_iff ξ₁).mp (by linarith))
        (Prod.ext ((fputDispersion_eq_zero_iff ξ₂).mp (by linarith))
          ((fputDispersion_eq_zero_iff ξ₃).mp (by linarith))))
  · rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp

/-- At $\delta = 1/2$, $\mathscr{R}^{+,+,+}(\omega_{1/2}) = \{(\xi,\xi,0,0)\} \cup
\{(\xi,0,\xi,0)\} \cup \{(\xi,0,0,\xi)\}$. -/
theorem cubicResonantSet_half_true_true_true :
    cubicResonantSet (nearestNeighborDispersion (1 / 2)) true true true =
      {q | ∃ ξ, q = (ξ, ξ, 0, 0)} ∪ {q | ∃ ξ, q = (ξ, 0, ξ, 0)} ∪
        {q | ∃ ξ, q = (ξ, 0, 0, ξ)} := by
  rw [cubicResonantSet_half_eq_fput]; ext ⟨ξ, ξ₁, ξ₂, ξ₃⟩
  simp only [mem_cubicResonantSet, signInt_true, signOfBool_true, one_smul, one_mul,
    mem_union, Set.mem_ofPred, Prod.mk.injEq]
  refine ⟨fun ⟨hmom, hmod⟩ ↦ ?_, fun h ↦ by
    rcases h with (⟨η, rfl, rfl, rfl, rfl⟩ | ⟨η, rfl, rfl, rfl, rfl⟩) |
      ⟨η, rfl, rfl, rfl, rfl⟩ <;> simp⟩
  have hle1 := hmom ▸ fputDispersion_add_le (ξ₁ + ξ₂) ξ₃
  have hle2 := fputDispersion_add_le ξ₁ ξ₂
  have heq1 : fputDispersion ((ξ₁ + ξ₂) + ξ₃) =
      fputDispersion (ξ₁ + ξ₂) + fputDispersion ξ₃ := by rw [← hmom]; linarith
  rcases (fputDispersion_add_eq_iff ξ₁ ξ₂).mp (by linarith) with rfl | rfl
  · simp only [zero_add] at heq1 hmom
    rcases (fputDispersion_add_eq_iff ξ₂ ξ₃).mp heq1 with rfl | rfl
    · exact Or.inr ⟨ξ₃, by simp [hmom]⟩
    · exact Or.inl (Or.inr ⟨ξ₂, by simp [hmom]⟩)
  · simp only [add_zero] at heq1 hmom
    rcases (fputDispersion_add_eq_iff ξ₁ ξ₃).mp heq1 with rfl | rfl
    · exact Or.inr ⟨ξ₃, by simp [hmom]⟩
    · exact Or.inl (Or.inl ⟨ξ₁, by simp [hmom]⟩)

/-- Trivial $(-,+,+)$ cubic resonant manifold $\mathscr{R}^{-,+,+}_{\mathrm{triv}}$. -/
def trivialCubicResonantSet :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ×
      AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  {q | (q.2.2.1 = q.1 ∧ q.2.2.2 = q.2.1) ∨ (q.2.2.1 = q.2.1 ∧ q.2.2.2 = q.1)}
theorem trivialCubicResonantSet_def : trivialCubicResonantSet =
    {q | (q.2.2.1 = q.1 ∧ q.2.2.2 = q.2.1) ∨ (q.2.2.1 = q.2.1 ∧ q.2.2.2 = q.1)} := by rfl
@[simp, grind =] theorem mem_trivialCubicResonantSet {ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)} :
    (ξ₀, ξ₁, ξ₂, ξ₃) ∈ trivialCubicResonantSet ↔
      (ξ₂ = ξ₀ ∧ ξ₃ = ξ₁) ∨ (ξ₂ = ξ₁ ∧ ξ₃ = ξ₀) := by
  rw [trivialCubicResonantSet_def, Set.mem_ofPred]

/-- Effective $(-,+,+)$ cubic resonant manifold $\mathscr{R}^{-,+,+}_{\mathrm{eff}}(\omega) =
\mathscr{R}^{-,+,+}(\omega) \setminus \mathscr{R}^{-,+,+}_{\mathrm{triv}}$. -/
def effectiveCubicResonantSet (ω : AddCircle (2 * Real.pi) → ℝ) :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ×
      AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  cubicResonantSet ω false true true \ trivialCubicResonantSet
theorem effectiveCubicResonantSet_def (ω : AddCircle (2 * Real.pi) → ℝ) :
    effectiveCubicResonantSet ω =
      cubicResonantSet ω false true true \ trivialCubicResonantSet := by rfl
@[simp, grind =] theorem mem_effectiveCubicResonantSet {ω : AddCircle (2 * Real.pi) → ℝ}
    {ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)} :
    (ξ₀, ξ₁, ξ₂, ξ₃) ∈ effectiveCubicResonantSet ω ↔
      (ξ₀, ξ₁, ξ₂, ξ₃) ∈ cubicResonantSet ω false true true ∧
        ¬ ((ξ₂ = ξ₀ ∧ ξ₃ = ξ₁) ∨ (ξ₂ = ξ₁ ∧ ξ₃ = ξ₀)) := by
  rw [effectiveCubicResonantSet_def, Set.mem_sdiff, mem_trivialCubicResonantSet]

/-- Every trivial $(-,+,+)$ quadruple belongs to $\mathscr{R}^{-,+,+}(\omega)$ for any $\omega$.
-/
theorem trivialCubicResonantSet_subset (ω : AddCircle (2 * Real.pi) → ℝ) :
    trivialCubicResonantSet ⊆ cubicResonantSet ω false true true := by
  rintro ⟨ξ₀, ξ₁, ξ₂, ξ₃⟩ htriv; rw [mem_trivialCubicResonantSet] at htriv
  rw [mem_cubicResonantSet]
  simp only [signInt_false, signInt_true, signOfBool_false, signOfBool_true, neg_one_smul,
    one_smul, neg_one_mul, one_mul]
  rcases htriv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by abel, by ring⟩

/-- Decomposition $\mathscr{R}^{-,+,+}(\omega) = \mathscr{R}^{-,+,+}_{\mathrm{triv}} \cup
\mathscr{R}^{-,+,+}_{\mathrm{eff}}(\omega)$. -/
theorem cubicResonantSet_eq_trivial_union_effective (ω : AddCircle (2 * Real.pi) → ℝ) :
    cubicResonantSet ω false true true =
      trivialCubicResonantSet ∪ effectiveCubicResonantSet ω := by
  rw [effectiveCubicResonantSet_def]
  exact (Set.union_sdiff_cancel (trivialCubicResonantSet_subset ω)).symm

/-- For $\xi \neq 0$, `toIcoTwoPi ξ / 4` lies in $(0, \pi/2)$. -/
theorem quarter_toIco_mem {ξ : AddCircle (2 * Real.pi)} (hξ : ξ ≠ 0) :
    toIcoTwoPi ξ / 4 ∈ Ioo 0 (Real.pi / 2) :=
  ⟨by linarith [(toIcoTwoPi_pos_iff ξ).mpr hξ], by linarith [toIcoTwoPi_lt_two_pi ξ]⟩

/-- Any quadruple in $\mathscr{R}^{-,+,+}_{\mathrm{eff}}(\omega_{\mathrm{FPUT}})$ has all four
wavenumbers nonzero and distinct across incoming and outgoing pairs. -/
theorem effective_fput_nonzero_and_distinct {ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)}
    (heff : (ξ₀, ξ₁, ξ₂, ξ₃) ∈ effectiveCubicResonantSet fputDispersion) :
    ξ₀ ≠ 0 ∧ ξ₁ ≠ 0 ∧ ξ₂ ≠ 0 ∧ ξ₃ ≠ 0 ∧ ξ₀ ≠ ξ₂ ∧ ξ₀ ≠ ξ₃ ∧ ξ₁ ≠ ξ₂ := by
  rw [mem_effectiveCubicResonantSet, mem_cubicResonantSet] at heff
  rcases heff with ⟨⟨hmom, hmod⟩, hnt⟩
  simp only [signInt_false, signInt_true, signOfBool_false, signOfBool_true, neg_one_smul,
    one_smul, neg_one_mul, one_mul] at hmom hmod
  have hsum : ξ₀ + ξ₁ = ξ₂ + ξ₃ := by rw [hmom]; abel
  have henergy : fputDispersion ξ₀ + fputDispersion ξ₁ =
      fputDispersion ξ₂ + fputDispersion ξ₃ := by linarith
  have hne02 : ξ₀ ≠ ξ₂ := fun h ↦ by
    subst h; exact hnt (Or.inl ⟨rfl, (add_left_cancel hsum).symm⟩)
  have hne03 : ξ₀ ≠ ξ₃ := fun h ↦ by
    subst h; exact hnt (Or.inr ⟨(add_left_cancel (by rw [hsum, add_comm])).symm, rfl⟩)
  have hne12 : ξ₁ ≠ ξ₂ := fun h ↦ by
    subst h; exact hne03 (add_left_cancel (by rw [add_comm, hsum]))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, hne02, hne03, hne12⟩
  · subst h; simp only [zero_add, fputDispersion_zero] at hsum henergy
    exact ((fputDispersion_add_eq_iff ξ₂ ξ₃).mp (hsum ▸ henergy)).elim
      (fun h ↦ hne02 h.symm) (fun h ↦ hne03 h.symm)
  · subst h; simp only [add_zero, fputDispersion_zero] at hsum henergy
    exact ((fputDispersion_add_eq_iff ξ₂ ξ₃).mp (hsum ▸ henergy)).elim
      (fun h ↦ hne12 h.symm) (fun h ↦ hnt (Or.inl ⟨by rw [hsum, h, add_zero], h⟩))
  · subst h; simp only [zero_add, fputDispersion_zero] at hsum henergy
    exact ((fputDispersion_add_eq_iff ξ₀ ξ₁).mp (hsum.symm ▸ henergy.symm)).elim hne02 hne12
  · subst h; simp only [add_zero, fputDispersion_zero] at hsum henergy
    exact ((fputDispersion_add_eq_iff ξ₀ ξ₁).mp (hsum.symm ▸ henergy.symm)).elim
      hne03 (fun h ↦ hnt (Or.inl ⟨by rw [← hsum, h, add_zero], h.symm⟩))

/-- On $\mathscr{R}^{-,+,+}_{\mathrm{eff}}(\omega_{\mathrm{FPUT}})$, the canonical $[0,2\pi)$
representatives satisfy $x_0 + x_1 - (x_2 + x_3) = \pm 2\pi$. -/
theorem effective_fput_sum_diff_two_pi {ξ₀ ξ₁ ξ₂ ξ₃ : AddCircle (2 * Real.pi)}
    (heff : (ξ₀, ξ₁, ξ₂, ξ₃) ∈ effectiveCubicResonantSet fputDispersion) :
    toIcoTwoPi ξ₀ + toIcoTwoPi ξ₁ - (toIcoTwoPi ξ₂ + toIcoTwoPi ξ₃) = -2 * Real.pi ∨
      toIcoTwoPi ξ₀ + toIcoTwoPi ξ₁ - (toIcoTwoPi ξ₂ + toIcoTwoPi ξ₃) = 2 * Real.pi := by
  obtain ⟨h0, h1, h2, h3, h02, _, h12⟩ := effective_fput_nonzero_and_distinct heff
  rw [mem_effectiveCubicResonantSet, mem_cubicResonantSet] at heff
  rcases heff with ⟨⟨hmom, hmod⟩, _⟩
  simp only [signInt_false, signInt_true, signOfBool_false, signOfBool_true, neg_one_smul,
    one_smul, neg_one_mul, one_mul] at hmom hmod
  set x₀ := toIcoTwoPi ξ₀; set x₁ := toIcoTwoPi ξ₁
  set x₂ := toIcoTwoPi ξ₂; set x₃ := toIcoTwoPi ξ₃
  have hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi) :=
    ⟨(toIcoTwoPi_pos_iff ξ₀).mpr h0, toIcoTwoPi_lt_two_pi ξ₀⟩
  have hx₁ : x₁ ∈ Ioo 0 (2 * Real.pi) :=
    ⟨(toIcoTwoPi_pos_iff ξ₁).mpr h1, toIcoTwoPi_lt_two_pi ξ₁⟩
  have hx₂ : x₂ ∈ Ioo 0 (2 * Real.pi) :=
    ⟨(toIcoTwoPi_pos_iff ξ₂).mpr h2, toIcoTwoPi_lt_two_pi ξ₂⟩
  have hx₃ : x₃ ∈ Ioo 0 (2 * Real.pi) :=
    ⟨(toIcoTwoPi_pos_iff ξ₃).mpr h3, toIcoTwoPi_lt_two_pi ξ₃⟩
  have hzero : (((x₀ + x₁ - (x₂ + x₃) : ℝ) : T)) = 0 := by
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add,
      coe_toIcoTwoPi, coe_toIcoTwoPi, coe_toIcoTwoPi, coe_toIcoTwoPi, hmom]; abel
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hzero
  rw [zsmul_eq_mul] at hk
  have hk1 : (-2 : ℤ) < k := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by linarith [hx₀.1, hx₁.1, hx₂.2, hx₃.2] :
        (-2 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi))
      Real.two_pi_pos.le
  have hk2 : k < (2 : ℤ) := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by linarith [hx₀.2, hx₁.2, hx₂.1, hx₃.1] :
        (k : ℝ) * (2 * Real.pi) < 2 * (2 * Real.pi))
      Real.two_pi_pos.le
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exact Or.inl (by push_cast at hk; linarith)
  · exfalso; push_cast at hk
    set S := (x₀ + x₁) / 4
    have hS : 0 < Real.sin S := Real.sin_pos_of_pos_of_lt_pi
      (by dsimp [S]; linarith [hx₀.1, hx₁.1]) (by dsimp [S]; linarith [hx₀.2, hx₁.2])
    have henergy : Real.sin (x₀ / 2) + Real.sin (x₁ / 2) =
        Real.sin (x₂ / 2) + Real.sin (x₃ / 2) := by
      dsimp only [x₀, x₁, x₂, x₃]; simp only [← fputDispersion_eq_sin_half]; linarith
    have hs1 : Real.sin (x₀ / 2) + Real.sin (x₁ / 2) =
        2 * Real.sin S * Real.cos ((x₀ - x₁) / 4) := by
      rw [show x₀ / 2 = S + (x₀ - x₁) / 4 by dsimp [S]; ring,
        show x₁ / 2 = S - (x₀ - x₁) / 4 by dsimp [S]; ring, Real.sin_add, Real.sin_sub]; ring
    have hs2 : Real.sin (x₂ / 2) + Real.sin (x₃ / 2) =
        2 * Real.sin S * Real.cos ((x₂ - x₃) / 4) := by
      rw [show x₂ / 2 = S + (x₂ - x₃) / 4 by dsimp [S]; linarith,
        show x₃ / 2 = S - (x₂ - x₃) / 4 by dsimp [S]; linarith, Real.sin_add, Real.sin_sub]; ring
    have hcos_eq : Real.cos (|x₀ - x₁| / 4) = Real.cos (|x₂ - x₃| / 4) := by
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 4), ← abs_div, ← abs_div, Real.cos_abs,
        Real.cos_abs]
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hS.ne') (by linarith)
    have hle1 : |x₀ - x₁| / 4 ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity), abs_le]
      constructor <;> linarith [hx₀.1, hx₀.2, hx₁.1, hx₁.2]
    have hle2 : |x₂ - x₃| / 4 ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity), abs_le]
      constructor <;> linarith [hx₂.1, hx₂.2, hx₃.1, hx₃.2]
    have habs : |x₀ - x₁| / 4 = |x₂ - x₃| / 4 := Real.strictAntiOn_cos.injOn
      ⟨div_nonneg (abs_nonneg _) (by positivity), hle1⟩
      ⟨div_nonneg (abs_nonneg _) (by positivity), hle2⟩ hcos_eq
    have habs2 : (x₀ - x₁) ^ 2 = (x₂ - x₃) ^ 2 := by
      rw [← sq_abs (x₀ - x₁), ← sq_abs (x₂ - x₃), show |x₀ - x₁| = |x₂ - x₃| by linarith]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp habs2 with hd | hd
    · exact h02 (by rw [← coe_toIcoTwoPi ξ₀, ← coe_toIcoTwoPi ξ₂,
        show toIcoTwoPi ξ₀ = toIcoTwoPi ξ₂ by dsimp [x₀, x₂] at hd hk; linarith])
    · exact h12 (by rw [← coe_toIcoTwoPi ξ₁, ← coe_toIcoTwoPi ξ₂,
        show toIcoTwoPi ξ₁ = toIcoTwoPi ξ₂ by dsimp [x₀, x₁, x₂, x₃] at hd hk; linarith])
  · exact Or.inr (by push_cast at hk; linarith)

/-- Exact parameterization of $\mathscr{R}^{-,+,+}_{\mathrm{eff}}(\omega_{\mathrm{FPUT}})$ via
`PhononBoltzmann.fputResonantMap`. -/
theorem effectiveCubicResonantSet_fputDispersion_eq :
    effectiveCubicResonantSet fputDispersion =
      (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2)) ''
        {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2} := by
  ext ⟨ξ₀, ξ₁, ξ₂, ξ₃⟩
  constructor
  · intro heff
    obtain ⟨h0, h1, h2, h3, h02, _, _⟩ := effective_fput_nonzero_and_distinct heff
    have htwo_pi := effective_fput_sum_diff_two_pi heff
    rw [mem_effectiveCubicResonantSet, mem_cubicResonantSet] at heff
    rcases heff with ⟨⟨hmom, hmod⟩, _⟩
    simp only [signInt_false, signInt_true, signOfBool_false, signOfBool_true, neg_one_smul,
      one_smul, neg_one_mul, one_mul] at hmom hmod
    refine ⟨(ξ₀, ξ₂), ⟨h0, h2, h02⟩, ?_⟩
    suffices h1_eq : ξ₁ = fputResonantMap ξ₀ ξ₂ by
      dsimp only
      exact Prod.ext rfl (Prod.ext h1_eq.symm
        (Prod.ext rfl (by rw [fputFourthFreq_def, ← h1_eq, hmom]; abel_nf)))
    set x₀ := toIcoTwoPi ξ₀; set x₁ := toIcoTwoPi ξ₁
    set x₂ := toIcoTwoPi ξ₂; set x₃ := toIcoTwoPi ξ₃
    have hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi) :=
      ⟨(toIcoTwoPi_pos_iff ξ₀).mpr h0, toIcoTwoPi_lt_two_pi ξ₀⟩
    have hx₁ : x₁ ∈ Ioo 0 (2 * Real.pi) :=
      ⟨(toIcoTwoPi_pos_iff ξ₁).mpr h1, toIcoTwoPi_lt_two_pi ξ₁⟩
    have hx₂ : x₂ ∈ Ioo 0 (2 * Real.pi) :=
      ⟨(toIcoTwoPi_pos_iff ξ₂).mpr h2, toIcoTwoPi_lt_two_pi ξ₂⟩
    have hx₃ : x₃ ∈ Ioo 0 (2 * Real.pi) :=
      ⟨(toIcoTwoPi_pos_iff ξ₃).mpr h3, toIcoTwoPi_lt_two_pi ξ₃⟩
    have henergy : Real.sin (x₀ / 2) + Real.sin (x₁ / 2) =
        Real.sin (x₂ / 2) + Real.sin (x₃ / 2) := by
      dsimp only [x₀, x₁, x₂, x₃]; simp only [← fputDispersion_eq_sin_half]; linarith
    set A := (x₂ - x₀) / 4; set B := (x₀ + x₂) / 4
    have hcosA : 0 < Real.cos A := Real.cos_pos_of_mem_Ioo
      ⟨by dsimp [A]; linarith [hx₀.2, hx₂.1], by dsimp [A]; linarith [hx₀.1, hx₂.2]⟩
    have hrhs : Real.sin (x₂ / 2) - Real.sin (x₀ / 2) = 2 * Real.sin A * Real.cos B := by
      rw [show x₂ / 2 = B + A by dsimp [A, B]; ring,
        show x₀ / 2 = B - A by dsimp [A, B]; ring, Real.sin_add, Real.sin_sub]; ring
    rcases htwo_pi with hneg | hpos
    · have hx0_lt_x2 : x₀ < x₂ := by linarith [hx₁.1, hx₃.2]
      set φ := (x₁ - (x₂ - x₀) / 2) / 2
      have hlhs : Real.sin (x₁ / 2) - Real.sin (x₃ / 2) = 2 * Real.sin φ * Real.cos A := by
        rw [show x₁ / 2 = φ + A by dsimp [φ, A]; ring,
          show x₃ / 2 = φ - A + Real.pi by dsimp [φ, A]; linarith,
          Real.sin_add_pi, Real.sin_add, Real.sin_sub]; ring
      have hsinφ : Real.sin φ = Real.tan (|x₂ - x₀| / 4) * Real.cos B := by
        rw [abs_of_pos (sub_pos.mpr hx0_lt_x2), show (x₂ - x₀) / 4 = A from rfl,
          Real.tan_eq_sin_div_cos]; field_simp [hcosA.ne']; linarith
      have hφ_eq : φ = Real.arcsin (Real.tan (|x₂ - x₀| / 4) * Real.cos B) := by
        rw [← hsinφ, Real.arcsin_sin (by dsimp [φ]; linarith [hx₁.1, hx₀.1, hx₂.2])
          (by dsimp [φ]; linarith [hx₃.2, hx₀.1, hx₂.2, hneg])]
      have hx1_val : toIcoTwoPi ξ₁ = fputResonantReal (toIcoTwoPi ξ₀) (toIcoTwoPi ξ₂) := by
        change x₁ = fputResonantReal x₀ x₂
        rw [fputResonantReal_def, ← hφ_eq]; dsimp [φ]; ring
      rw [← coe_toIcoTwoPi ξ₁, hx1_val, ← fputResonantMap_def]
    · have hx2_lt_x0 : x₂ < x₀ := by linarith [hx₁.2, hx₃.1]
      set φ := (x₁ - 2 * Real.pi - (x₂ - x₀) / 2) / 2
      have hlhs : Real.sin (x₁ / 2) - Real.sin (x₃ / 2) = -2 * Real.sin φ * Real.cos A := by
        rw [show x₁ / 2 = φ + A + Real.pi by dsimp [φ, A]; ring,
          show x₃ / 2 = φ - A by dsimp [φ, A]; linarith,
          Real.sin_add_pi, Real.sin_add, Real.sin_sub]; ring
      have hsinφ : Real.sin φ = Real.tan (|x₂ - x₀| / 4) * Real.cos B := by
        rw [abs_of_neg (sub_neg.mpr hx2_lt_x0), show -(x₂ - x₀) / 4 = -A by ring,
          Real.tan_neg, Real.tan_eq_sin_div_cos]; field_simp [hcosA.ne']; linarith
      have hφ_eq : φ = Real.arcsin (Real.tan (|x₂ - x₀| / 4) * Real.cos B) := by
        rw [← hsinφ, Real.arcsin_sin (by dsimp [φ]; linarith [hx₃.1, hx₀.2, hx₂.1, hpos])
          (by dsimp [φ]; linarith [hx₁.2, hx₀.2, hx₂.1])]
      have hx1_val : toIcoTwoPi ξ₁ =
          fputResonantReal (toIcoTwoPi ξ₀) (toIcoTwoPi ξ₂) + 2 * Real.pi := by
        change x₁ = fputResonantReal x₀ x₂ + 2 * Real.pi
        rw [fputResonantReal_def, ← hφ_eq]; dsimp [φ]; ring
      rw [← coe_toIcoTwoPi ξ₁, hx1_val, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero,
        ← fputResonantMap_def]
  · rintro ⟨⟨p₀, p₂⟩, ⟨hp0, hp2, hp02⟩, hEq⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa [Prod.ext_iff] using hEq
    rw [mem_effectiveCubicResonantSet, mem_cubicResonantSet]
    simp only [signInt_false, signInt_true, signOfBool_false, signOfBool_true, neg_one_smul,
      one_smul, neg_one_mul, one_mul]
    refine ⟨⟨by rw [fputFourthFreq_def]; abel,
      by linarith [fputResonantMap_energy_conservation p₀ p₂]⟩, ?_⟩
    rintro (⟨h20, _⟩ | ⟨h21, h30⟩)
    · exact hp02 h20.symm
    · have hx₀ := (toIcoTwoPi_pos_iff p₀).mpr hp0; have hx₂ := (toIcoTwoPi_pos_iff p₂).mpr hp2
      have hx₀_lt := toIcoTwoPi_lt_two_pi p₀; have hx₂_lt := toIcoTwoPi_lt_two_pi p₂
      rcases lt_trichotomy (toIcoTwoPi p₂) (toIcoTwoPi p₀) with hlt | heq | hgt
      · have hb := (fputBranchGt_bounds_on_triangle hx₂ hlt hx₀_lt).1
        have hm : fputResonantMap p₀ p₂ =
            ((fputBranchGt (toIcoTwoPi p₀) (toIcoTwoPi p₂) + 2 * Real.pi : ℝ) : T) := by
          rw [fputResonantMap_def, ← fputBranchGt_eq_fputResonantReal hlt.le,
            QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
        have ht := congrArg toIcoTwoPi (h21.trans hm)
        rw [toIcoTwoPi_coe_of_mem ⟨by linarith, hb.2⟩] at ht; linarith [hb.1]
      · exact hp02 (by rw [← coe_toIcoTwoPi p₀, ← coe_toIcoTwoPi p₂, heq])
      · have hb := (fputBranchGt_bounds_on_triangle hx₀ hgt hx₂_lt).1
        have hm : fputFourthFreq p₀ p₂ =
            ((fputBranchGt (toIcoTwoPi p₂) (toIcoTwoPi p₀) + 2 * Real.pi : ℝ) : T) := by
          rw [fputFourthFreq_eq_swap, fputResonantMap_def,
            ← fputBranchGt_eq_fputResonantReal hgt.le,
            QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
        have ht := congrArg toIcoTwoPi (h30.symm.trans hm)
        rw [toIcoTwoPi_coe_of_mem ⟨by linarith, hb.2⟩] at ht; linarith [hb.1]

/-- Full parameterization of $\mathscr{R}^{-,+,+}(\omega_{\mathrm{FPUT}})$ as the union of
trivial resonances and the graph of `fputResonantMap`. -/
theorem cubicResonantSet_fputDispersion_false_true_true :
    cubicResonantSet fputDispersion false true true =
      trivialCubicResonantSet ∪
        Set.range (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
          (p.1, fputResonantMap p.1 p.2, p.2, fputFourthFreq p.1 p.2)) := by
  refine Set.Subset.antisymm ?_ (Set.union_subset (trivialCubicResonantSet_subset _) ?_)
  · rw [cubicResonantSet_eq_trivial_union_effective, effectiveCubicResonantSet_fputDispersion_eq]
    exact Set.union_subset_union_right _ (Set.image_subset_range _ _)
  · rintro _ ⟨⟨ξ₀, ξ₂⟩, rfl⟩; rw [mem_cubicResonantSet]
    simp only [signInt_false, signInt_true, signOfBool_false, signOfBool_true, neg_one_smul,
      one_smul, neg_one_mul, one_mul]
    exact ⟨by rw [fputFourthFreq_def]; abel,
      by linarith [fputResonantMap_energy_conservation ξ₀ ξ₂]⟩

end ResonantSets

end Papers.arxiv_2606_01358

end
end
