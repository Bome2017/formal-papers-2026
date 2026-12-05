module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abreu, Geng Chen, Faris El-Katri,
   Erivaldo Lima, "Complex Dynamics of Wave-Character Transitions in Radially Symmetric
   Isentropic Euler Flows: Theory and Numerics", arXiv:2603.09929 (v1),
   https://arxiv.org/abs/2603.09929. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09929.FiniteTimeSingularity
public import Papers.arxiv_2603_09929.SubsonicInward

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Concrete Intended-Domain PDE, Characteristic-Flow, and Initial-Data Witnesses

Establishes joint intended-domain non-vacuity of the main theorems of Abreu, Chen, El-Katri, and
Lima (`arXiv:2603.09929v1`) on concrete smooth radially symmetric $\gamma = 3$ Euler solutions:

1. **Expanding self-similar Hubble family** ($m = 1, K = 1/3, \gamma = 3$,
   $\rho(r, t) = \rho_0 / (t + 1)^2$, $u(r, t) = r / (t + 1)$) with exact closed-form
   characteristic flows $\xi, \psi$:
   - Instantiates Remark 3.1, Theorem 3.1, and Theorem 3.3 (Case 1, $\alpha > 0, \beta > 0$) on
     $[2, 3] \times [0, 1]$ at $\rho_0 = 1/2$.
   - Instantiates Theorem 3.2 (Rule 3) at an exact wave-character crossing point
     $\rho_0 = 1, r^* = 2, t^* = 0$ where $\alpha > 0, \beta = 0$.
   - Witnesses the subsonic regime ($c_1 < 0 < c_2$) at $\rho_0 = 5, (r, t) = (1, 0)$.
2. **Time-reversed imploding family** ($m = 1, K = 1/3, \gamma = 3$,
   $\rho(r, t) = \rho_0 / (1 - t)^2$, $u(r, t) = -r / (1 - t)$) with exact closed-form
   characteristic flows:
   - Instantiates Theorem 3.6 (Rule 2) at an exact inward supersonic crossing point
     $\rho_0 = 1, r^* = 2, t^* = 0$ where $\beta < 0, \alpha = 0$.
   - Instantiates Theorem 3.7 (Case 1, $\alpha > 0, \beta < 0$) on $D([2, 11/5], 1/20)$ at
     $\rho_0 = 3/2$.
3. **Strong-compression initial-data family** on $[1, \infty)$ satisfying all initial-data
   hypotheses of Theorem 3.4 simultaneously for every $m > 0, K > 0$.

## Main declarations

* `hubbleDomain`, `hubbleRho`, `hubbleU`, `hubbleXi`, `hubblePsi`,
  `isRadialEulerSolution_hubble`, `witness_outward_supersonic_rarefaction`,
  `witness_outward_supersonic_crossing`, `witness_subsonic_regime`: expanding Hubble witnesses.
* `implodingDomain`, `implodingRho`, `implodingU`, `implodingXi`, `implodingPsi`,
  `isRadialEulerSolution_imploding`, `witness_inward_supersonic_crossing`,
  `witness_inward_supersonic_invariant_domain`: imploding witnesses.
* `strongCompRho`, `strongCompU`, `witness_strong_compression_initialData`: Theorem 3.4 witness.

## Source correspondence

Source: `msVersion02Mar26.tex` (`arXiv:2603.09929v1`).
- Non-vacuity instantiations of Remark 3.1 and Theorems 3.1–3.7 on smooth radially symmetric
  $\gamma = 3$ Euler solutions and initial data.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_09929

open Set Filter Topology

/-! ### 1. Expanding Hubble Family (`m = 1, K = 1/3, γ = 3`) and Outward / Subsonic Witnesses -/

section HubbleWitnesses

/-- Open space-time domain `{(r, t) | 0 < r ∧ -1 < t}` for the expanding Hubble family. -/
def hubbleDomain : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ -1 < p.2}

/-- Openness of `hubbleDomain`. -/
theorem isOpen_hubbleDomain : IsOpen hubbleDomain :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

/-- Expanding self-similar density $\rho(r, t) = \rho_0 / (t + 1)^2$. -/
def hubbleRho (ρ₀ : ℝ) (p : ℝ × ℝ) : ℝ := ρ₀ / (p.2 + 1) ^ 2

/-- Expanding self-similar radial velocity $u(r, t) = r / (t + 1)$. -/
def hubbleU (p : ℝ × ℝ) : ℝ := p.1 / (p.2 + 1)

/-- Exact closed-form 1-characteristic flow $\xi(r_0, t) = (r_0 - \rho_0/2)(t + 1) +
\frac{\rho_0/2}{t + 1}$ for `(hubbleRho ρ₀, hubbleU)` at `m = 1, K = 1/3, γ = 3`. -/
def hubbleXi (ρ₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 - ρ₀ / 2) * (p.2 + 1) + (ρ₀ / 2) / (p.2 + 1)

/-- Exact closed-form 2-characteristic flow $\psi(r_0, t) = (r_0 + \rho_0/2)(t + 1) -
\frac{\rho_0/2}{t + 1}$ for `(hubbleRho ρ₀, hubbleU)` at `m = 1, K = 1/3, γ = 3`. -/
def hubblePsi (ρ₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 + ρ₀ / 2) * (p.2 + 1) - (ρ₀ / 2) / (p.2 + 1)

/-- Smoothness (`ContDiffOn ℝ 2`) of `(hubbleRho ρ₀, hubbleU)` on `hubbleDomain`. -/
theorem contDiffOn_hubble (ρ₀ : ℝ) :
    ContDiffOn ℝ 2 (hubbleRho ρ₀) hubbleDomain ∧ ContDiffOn ℝ 2 hubbleU hubbleDomain := by
  have hne : ∀ p ∈ hubbleDomain, p.2 + 1 ≠ 0 := fun p hp ↦ by linarith [hp.2]
  constructor
  · exact contDiffOn_const.div ((contDiffOn_snd.add contDiffOn_const).pow 2)
      (fun p hp ↦ pow_ne_zero 2 (hne p hp))
  · exact contDiffOn_fst.div (contDiffOn_snd.add contDiffOn_const) hne

/-- The expanding Hubble family `(hubbleRho ρ₀, hubbleU)` is a classical solution to the
radially symmetric Euler system (`m = 1, K = 1/3, γ = 3`) on `hubbleDomain` for every `ρ₀ > 0`. -/
theorem isRadialEulerSolution_hubble {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    IsRadialEulerSolution 1 (1 / 3) 3 hubbleDomain (hubbleRho ρ₀) hubbleU := by
  intro ⟨r, t⟩ ⟨hr, ht⟩
  have ht1 : t + 1 ≠ 0 := by linarith
  have hρ_pos : 0 < hubbleRho ρ₀ (r, t) := div_pos hρ₀ (sq_pos_of_ne_zero ht1)
  have hdt_base : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id' t).add_const 1
  have hdt_inv2 : HasDerivAt (fun s : ℝ ↦ ρ₀ / (s + 1) ^ 2) (-2 * ρ₀ / (t + 1) ^ 3) t := by
    have h1 := (hasDerivAt_const t ρ₀).fun_div (hdt_base.fun_pow 2) (pow_ne_zero 2 ht1)
    refine h1.congr_deriv ?_; field_simp [ht1]; ring
  have hdt_inv3 : HasDerivAt (fun s : ℝ ↦ ρ₀ / (s + 1) ^ 3) (-3 * ρ₀ / (t + 1) ^ 4) t := by
    have h1 := (hasDerivAt_const t ρ₀).fun_div (hdt_base.fun_pow 3) (pow_ne_zero 3 ht1)
    refine h1.congr_deriv ?_; field_simp [ht1]; ring
  have hmass_t : partialT (fun q ↦ q.1 ^ (1 : ℝ) * hubbleRho ρ₀ q) (r, t) =
      r * (-2 * ρ₀ / (t + 1) ^ 3) := by
    have heq : (fun s ↦ r ^ (1 : ℝ) * hubbleRho ρ₀ (r, s)) =
        (fun s ↦ r * (ρ₀ / (s + 1) ^ 2)) := by
      ext s; simp only [Real.rpow_one, hubbleRho]
    rw [partialT_apply, heq]
    exact (hdt_inv2.const_mul r).deriv
  have hmass_r : partialR (fun q ↦ q.1 ^ (1 : ℝ) * hubbleRho ρ₀ q * hubbleU q) (r, t) =
      2 * r * (ρ₀ / (t + 1) ^ 3) := by
    have heq : (fun r' ↦ r' ^ (1 : ℝ) * hubbleRho ρ₀ (r', t) * hubbleU (r', t)) =
        (fun r' ↦ (ρ₀ / (t + 1) ^ 3) * r' ^ 2) := by
      ext r'; simp only [Real.rpow_one, hubbleRho, hubbleU]; field_simp [ht1]
    rw [partialR_apply, heq]
    have hd : HasDerivAt (fun r' : ℝ ↦ (ρ₀ / (t + 1) ^ 3) * r' ^ 2)
        ((ρ₀ / (t + 1) ^ 3) * (2 * r)) r := by
      simpa using ((hasDerivAt_id' r).fun_pow 2).const_mul (ρ₀ / (t + 1) ^ 3)
    rw [hd.deriv]; ring
  have hmom_t : partialT (fun q ↦ q.1 ^ (1 : ℝ) * hubbleRho ρ₀ q * hubbleU q) (r, t) =
      r ^ 2 * (-3 * ρ₀ / (t + 1) ^ 4) := by
    have heq : (fun s ↦ r ^ (1 : ℝ) * hubbleRho ρ₀ (r, s) * hubbleU (r, s)) =
        (fun s ↦ r ^ 2 * (ρ₀ / (s + 1) ^ 3)) := by
      ext s; simp only [Real.rpow_one, hubbleRho, hubbleU]; field_simp [ht1]
    rw [partialT_apply, heq]
    exact (hdt_inv3.const_mul (r ^ 2)).deriv
  have hmom_r : partialR (fun q ↦ q.1 ^ (1 : ℝ) * hubbleRho ρ₀ q * (hubbleU q) ^ 2) (r, t) =
      3 * r ^ 2 * (ρ₀ / (t + 1) ^ 4) := by
    have heq : (fun r' ↦ r' ^ (1 : ℝ) * hubbleRho ρ₀ (r', t) * (hubbleU (r', t)) ^ 2) =
        (fun r' ↦ (ρ₀ / (t + 1) ^ 4) * r' ^ 3) := by
      ext r'; simp only [Real.rpow_one, hubbleRho, hubbleU]; field_simp [ht1]
    rw [partialR_apply, heq]
    have hd : HasDerivAt (fun r' : ℝ ↦ (ρ₀ / (t + 1) ^ 4) * r' ^ 3)
        ((ρ₀ / (t + 1) ^ 4) * (3 * r ^ 2)) r := by
      simpa using ((hasDerivAt_id' r).fun_pow 3).const_mul (ρ₀ / (t + 1) ^ 4)
    rw [hd.deriv]; ring
  have hp_r : partialR (pressure (1 / 3) 3 (hubbleRho ρ₀)) (r, t) = 0 := by
    rw [partialR_apply]
    exact hasDerivAt_const r ((1 / 3 : ℝ) * (ρ₀ / (t + 1) ^ 2) ^ (3 : ℝ)) |>.deriv
  refine ⟨hr, hρ_pos, ?_, ?_⟩
  · rw [hmass_t, hmass_r]; ring
  · rw [hmom_t, hmom_r, hp_r]; ring

/-- Closed-form characteristic speeds and gradient variables for the expanding Hubble family at
`m = 1, K = 1/3, γ = 3` (where $\sqrt{3 K} = 1$). -/
theorem hubble_speeds_and_grads {ρ₀ : ℝ} {p : ℝ × ℝ} (hp : p ∈ hubbleDomain) :
    charSpeed1 (1 / 3) 3 (hubbleRho ρ₀) hubbleU p = p.1 / (p.2 + 1) - ρ₀ / (p.2 + 1) ^ 2 ∧
    charSpeed2 (1 / 3) 3 (hubbleRho ρ₀) hubbleU p = p.1 / (p.2 + 1) + ρ₀ / (p.2 + 1) ^ 2 ∧
    gradAlpha 1 (1 / 3) 3 (hubbleRho ρ₀) hubbleU p =
      1 / (p.2 + 1) + (ρ₀ / (p.2 + 1) ^ 3) / (p.1 / (p.2 + 1) + ρ₀ / (p.2 + 1) ^ 2) ∧
    gradBeta 1 (1 / 3) 3 (hubbleRho ρ₀) hubbleU p =
      1 / (p.2 + 1) - (ρ₀ / (p.2 + 1) ^ 3) / (p.1 / (p.2 + 1) - ρ₀ / (p.2 + 1) ^ 2) := by
  rcases p with ⟨r, t⟩
  have hr : 0 < r := hp.1
  have ht1 : t + 1 ≠ 0 := by linarith [hp.2]
  have hsqrt : Real.sqrt ((1 / 3 : ℝ) * 3) = 1 := by norm_num
  have hc1 : charSpeed1 (1 / 3) 3 (hubbleRho ρ₀) hubbleU (r, t) =
      r / (t + 1) - ρ₀ / (t + 1) ^ 2 := by
    rw [charSpeed1_apply, soundSpeed_gamma_three, hsqrt, one_mul, hubbleU, hubbleRho]
  have hc2 : charSpeed2 (1 / 3) 3 (hubbleRho ρ₀) hubbleU (r, t) =
      r / (t + 1) + ρ₀ / (t + 1) ^ 2 := by
    rw [charSpeed2_apply, soundSpeed_gamma_three, hsqrt, one_mul, hubbleU, hubbleRho]
  have hρ_d : DifferentiableAt ℝ (hubbleRho ρ₀) (r, t) :=
    ((contDiffOn_hubble ρ₀).1.contDiffAt (isOpen_hubbleDomain.mem_nhds hp)).differentiableAt
      (by simp)
  have hu_d : DifferentiableAt ℝ hubbleU (r, t) :=
    ((contDiffOn_hubble ρ₀).2.contDiffAt (isOpen_hubbleDomain.mem_nhds hp)).differentiableAt
      (by simp)
  have hdc1 : partialR (charSpeed1 (1 / 3) 3 (hubbleRho ρ₀) hubbleU) (r, t) = 1 / (t + 1) := by
    have heq : (fun r' ↦ charSpeed1 (1 / 3) 3 (hubbleRho ρ₀) hubbleU (r', t)) =
        (fun r' ↦ r' / (t + 1) - ρ₀ / (t + 1) ^ 2) := by
      ext r'; rw [charSpeed1_apply, soundSpeed_gamma_three, hsqrt, one_mul, hubbleU, hubbleRho]
    rw [partialR_apply, heq]
    exact (((hasDerivAt_id' r).div_const (t + 1)).sub_const (ρ₀ / (t + 1) ^ 2)).deriv
  have hdc2 : partialR (charSpeed2 (1 / 3) 3 (hubbleRho ρ₀) hubbleU) (r, t) = 1 / (t + 1) := by
    have heq : (fun r' ↦ charSpeed2 (1 / 3) 3 (hubbleRho ρ₀) hubbleU (r', t)) =
        (fun r' ↦ r' / (t + 1) + ρ₀ / (t + 1) ^ 2) := by
      ext r'; rw [charSpeed2_apply, soundSpeed_gamma_three, hsqrt, one_mul, hubbleU, hubbleRho]
    rw [partialR_apply, heq]
    exact (((hasDerivAt_id' r).div_const (t + 1)).add_const (ρ₀ / (t + 1) ^ 2)).deriv
  refine ⟨hc1, hc2, ?_, ?_⟩
  · rw [gradAlpha_gamma_three hρ_d hu_d, hdc2, hc1, hc2]
    have hdiff : (r / (t + 1) + ρ₀ / (t + 1) ^ 2) ^ 2 - (r / (t + 1) - ρ₀ / (t + 1) ^ 2) ^ 2 =
        4 * r * (ρ₀ / (t + 1) ^ 3) := by field_simp [ht1]; ring
    rw [hdiff]
    have h4r : 4 * r ≠ 0 := by linarith
    have hsimp : (1 : ℝ) / (4 * r) * (4 * r * (ρ₀ / (t + 1) ^ 3) /
        (r / (t + 1) + ρ₀ / (t + 1) ^ 2)) =
        (ρ₀ / (t + 1) ^ 3) / (r / (t + 1) + ρ₀ / (t + 1) ^ 2) := by field_simp [h4r]
    rw [hsimp]
  · rw [gradBeta_gamma_three hρ_d hu_d, hdc1, hc1, hc2]
    have hdiff : (r / (t + 1) + ρ₀ / (t + 1) ^ 2) ^ 2 - (r / (t + 1) - ρ₀ / (t + 1) ^ 2) ^ 2 =
        4 * r * (ρ₀ / (t + 1) ^ 3) := by field_simp [ht1]; ring
    rw [hdiff]
    have h4r : 4 * r ≠ 0 := by linarith
    have hsimp : (1 : ℝ) / (4 * r) * (4 * r * (ρ₀ / (t + 1) ^ 3) /
        (r / (t + 1) - ρ₀ / (t + 1) ^ 2)) =
        (ρ₀ / (t + 1) ^ 3) / (r / (t + 1) - ρ₀ / (t + 1) ^ 2) := by field_simp [h4r]
    rw [hsimp]

/-- Exact characteristic flow verification for `hubbleXi` and `hubblePsi` on `[a, b] × [0, T]`
when `0 < ρ₀` and `ρ₀ / 2 < a`. -/
theorem isCharFlow_hubble {ρ₀ a b T : ℝ} (hρ₀ : 0 < ρ₀) (ha : ρ₀ / 2 < a) :
    IsCharFlow (charSpeed1 (1 / 3) 3 (hubbleRho ρ₀) hubbleU) (Icc a b) T hubbleDomain
      (hubbleXi ρ₀) ∧
    IsCharFlow (charSpeed2 (1 / 3) 3 (hubbleRho ρ₀) hubbleU) (Icc a b) T hubbleDomain
      (hubblePsi ρ₀) := by
  have hne : ∀ p ∈ Icc a b ×ˢ Icc 0 T, p.2 + 1 ≠ 0 := fun p hp ↦ by linarith [hp.2.1]
  constructor
  · refine ⟨?_, fun r₀ hr₀ ↦ ⟨by simp [hubbleXi], fun t ht ↦ ?_⟩⟩
    · exact ((continuousOn_fst.sub continuousOn_const).mul
        (continuousOn_snd.add continuousOn_const)).add
        (continuousOn_const.div (continuousOn_snd.add continuousOn_const) hne)
    · have ht1 : 0 < t + 1 := by linarith [ht.1]
      have hpos : 0 < hubbleXi ρ₀ (r₀, t) := by
        dsimp only [hubbleXi]
        have h1 : 0 < (r₀ - ρ₀ / 2) * (t + 1) := mul_pos (by linarith [hr₀.1]) ht1
        have h2 : 0 < (ρ₀ / 2) / (t + 1) := div_pos (by linarith) ht1
        linarith
      have hmem : (hubbleXi ρ₀ (r₀, t), t) ∈ hubbleDomain := ⟨hpos, by linarith [ht.1]⟩
      refine ⟨hmem, ?_⟩
      have hd1 : HasDerivAt (fun s : ℝ ↦ (r₀ - ρ₀ / 2) * (s + 1)) (r₀ - ρ₀ / 2) t := by
        simpa using ((hasDerivAt_id' t).add_const 1).const_mul (r₀ - ρ₀ / 2)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (ρ₀ / 2) / (s + 1)) (-(ρ₀ / 2) / (t + 1) ^ 2) t := by
        have h := (hasDerivAt_const t (ρ₀ / 2)).fun_div ((hasDerivAt_id' t).add_const 1) ht1.ne'
        refine h.congr_deriv ?_; field_simp [ht1.ne']; ring
      refine (hd1.fun_add hd2).congr_deriv ?_
      rw [(hubble_speeds_and_grads hmem).1]
      dsimp only [hubbleXi]; field_simp [ht1.ne']; ring
  · refine ⟨?_, fun r₀ hr₀ ↦ ⟨by simp [hubblePsi], fun t ht ↦ ?_⟩⟩
    · exact ((continuousOn_fst.add continuousOn_const).mul
        (continuousOn_snd.add continuousOn_const)).sub
        (continuousOn_const.div (continuousOn_snd.add continuousOn_const) hne)
    · have ht1 : 0 < t + 1 := by linarith [ht.1]
      have hpos : 0 < hubblePsi ρ₀ (r₀, t) := by
        dsimp only [hubblePsi]
        have h1 : (ρ₀ / 2) / (t + 1) ≤ ρ₀ / 2 :=
          div_le_self (by linarith) (by linarith [ht.1])
        have h2 : r₀ + ρ₀ / 2 ≤ (r₀ + ρ₀ / 2) * (t + 1) :=
          le_mul_of_one_le_right (by linarith [hr₀.1]) (by linarith [ht.1])
        linarith [hr₀.1]
      have hmem : (hubblePsi ρ₀ (r₀, t), t) ∈ hubbleDomain := ⟨hpos, by linarith [ht.1]⟩
      refine ⟨hmem, ?_⟩
      have hd1 : HasDerivAt (fun s : ℝ ↦ (r₀ + ρ₀ / 2) * (s + 1)) (r₀ + ρ₀ / 2) t := by
        simpa using ((hasDerivAt_id' t).add_const 1).const_mul (r₀ + ρ₀ / 2)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (ρ₀ / 2) / (s + 1)) (-(ρ₀ / 2) / (t + 1) ^ 2) t := by
        have h := (hasDerivAt_const t (ρ₀ / 2)).fun_div ((hasDerivAt_id' t).add_const 1) ht1.ne'
        refine h.congr_deriv ?_; field_simp [ht1.ne']; ring
      refine (hd1.fun_sub hd2).congr_deriv ?_
      rw [(hubble_speeds_and_grads hmem).2.1]
      dsimp only [hubblePsi]; field_simp [ht1.ne']; ring

/-- **Joint intended-domain witness for outward supersonic pure rarefaction**:
On `[2, 3] × [0, 1]` with `ρ₀ = 1/2`, `(hubbleRho (1/2), hubbleU)` is a smooth outward supersonic
pure-rarefaction Euler solution whose domain of influence is nonempty (`(2, 0) ∈ D([2, 3], 1)`)
and satisfies both the invariant velocity bounds and `α > 0, β > 0` on `D([2, 3], 1)`. -/
theorem witness_outward_supersonic_rarefaction :
    (2, 0) ∈ domainOfInfluence (hubbleXi (1 / 2)) (hubblePsi (1 / 2)) (Icc 2 3) 1 ∧
    ∀ p ∈ domainOfInfluence (hubbleXi (1 / 2)) (hubblePsi (1 / 2)) (Icc 2 3) 1,
      (3 / 2 : ℝ) ≤ charSpeed1 (1 / 3) 3 (hubbleRho (1 / 2)) hubbleU p ∧
      charSpeed2 (1 / 3) 3 (hubbleRho (1 / 2)) hubbleU p ≤ 7 / 2 ∧
      0 < gradAlpha 1 (1 / 3) 3 (hubbleRho (1 / 2)) hubbleU p ∧
      0 < gradBeta 1 (1 / 3) 3 (hubbleRho (1 / 2)) hubbleU p := by
  have hsol := isRadialEulerSolution_hubble (ρ₀ := 1 / 2) (by norm_num)
  have hcd := contDiffOn_hubble (1 / 2)
  have hfl := isCharFlow_hubble (ρ₀ := 1 / 2) (a := 2) (b := 3) (T := 1)
    (by norm_num) (by norm_num)
  have hinit_sup : ∀ r ∈ Icc (2 : ℝ) 3,
      0 < charSpeed1 (1 / 3) 3 (hubbleRho (1 / 2)) hubbleU (r, 0) := fun r hr ↦ by
    have hmem : (r, (0 : ℝ)) ∈ hubbleDomain := ⟨by linarith [hr.1], by norm_num⟩
    rw [(hubble_speeds_and_grads hmem).1]; norm_num; linarith [hr.1]
  have hα_init : ∀ r ∈ Icc (2 : ℝ) 3,
      0 < gradAlpha 1 (1 / 3) 3 (hubbleRho (1 / 2)) hubbleU (r, 0) := fun r hr ↦ by
    have hmem : (r, (0 : ℝ)) ∈ hubbleDomain := ⟨by linarith [hr.1], by norm_num⟩
    rw [(hubble_speeds_and_grads hmem).2.2.1]; norm_num
    have hden : 0 < r + 1 / 2 := by linarith [hr.1]
    positivity
  have hβ_init : ∀ r ∈ Icc (2 : ℝ) 3,
      0 < gradBeta 1 (1 / 3) 3 (hubbleRho (1 / 2)) hubbleU (r, 0) := fun r hr ↦ by
    have hmem : (r, (0 : ℝ)) ∈ hubbleDomain := ⟨by linarith [hr.1], by norm_num⟩
    rw [(hubble_speeds_and_grads hmem).2.2.2]; norm_num
    have hden : 1 < r - 1 / 2 := by linarith [hr.1]
    have hlt : (2 : ℝ)⁻¹ / (r - 2⁻¹) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hvel := outward_supersonic_velocity_invariant_domain (by norm_num : (2 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) ≤ 1) isOpen_hubbleDomain (by norm_num) (by norm_num)
    hsol (hcd.1.of_le (by norm_num)) (hcd.2.of_le (by norm_num)) hfl.1 hfl.2 hinit_sup
  have hrar := outward_supersonic_invariant_rarefaction (by norm_num : (2 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) ≤ 1) isOpen_hubbleDomain (by norm_num) (by norm_num)
    hsol hcd.1 hcd.2 hfl.1 hfl.2 hinit_sup hα_init hβ_init
  have hmem0 : (2, 0) ∈ domainOfInfluence (hubbleXi (1 / 2)) (hubblePsi (1 / 2)) (Icc 2 3) 1 := by
    refine ⟨⟨by norm_num, by norm_num⟩, 2, ⟨le_rfl, by norm_num⟩, 2, ⟨le_rfl, by norm_num⟩,
      by simp [hubblePsi], by simp [hubbleXi]⟩
  have hsInf_ge : (3 / 2 : ℝ) ≤
      sInf ((fun r ↦ charSpeed1 (1 / 3) 3 (hubbleRho (1 / 2)) hubbleU (r, 0)) '' Icc 2 3) := by
    refine le_csInf ⟨_, 2, ⟨le_rfl, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    dsimp only
    have hmem : (r, (0 : ℝ)) ∈ hubbleDomain := ⟨by linarith [hr.1], by norm_num⟩
    rw [(hubble_speeds_and_grads hmem).1]; norm_num; linarith [hr.1]
  have hsSup_le :
      sSup ((fun r ↦ charSpeed2 (1 / 3) 3 (hubbleRho (1 / 2)) hubbleU (r, 0)) '' Icc 2 3) ≤
        7 / 2 := by
    refine csSup_le ⟨_, 2, ⟨le_rfl, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    dsimp only
    have hmem : (r, (0 : ℝ)) ∈ hubbleDomain := ⟨by linarith [hr.1], by norm_num⟩
    rw [(hubble_speeds_and_grads hmem).2.1]; norm_num; linarith [hr.2]
  refine ⟨hmem0, fun p hp ↦ ⟨hsInf_ge.trans (hvel.2 p hp).1, (hvel.2 p hp).2.2.trans hsSup_le,
    (hrar p hp).1, (hrar p hp).2⟩⟩

/-- **Joint intended-domain witness for outward supersonic 1-wave crossing (`C → R`)**:
At `ρ₀ = 1, r* = 2, t* = 0`, the smooth expanding Hubble solution is outward supersonic
(`c₁ = 1 > 0, c₂ = 3`), has `α(2, 0) = 4/3 > 0` (`IsTwoRarefaction`), and `β(2, 0) = 0`, so the
1-wave strictly transitions from compression to rarefaction (`C → R`) along
`t ↦ hubbleXi 1 (2, t)` and cannot transition from `R` to `C`. -/
theorem witness_outward_supersonic_crossing :
    ChangesCToR
      (fun t ↦ gradBeta 1 (1 / 3) 3 (hubbleRho 1) hubbleU (hubbleXi 1 (2, t), t)) 0 ∧
    ¬ ChangesRToC
      (fun t ↦ gradBeta 1 (1 / 3) 3 (hubbleRho 1) hubbleU (hubbleXi 1 (2, t), t)) 0 := by
  have hsol := isRadialEulerSolution_hubble (ρ₀ := 1) (by norm_num)
  have hcd := contDiffOn_hubble 1
  have hfl := isCharFlow_hubble (ρ₀ := 1) (a := 2) (b := 2) (T := 1)
    (by norm_num) (by norm_num)
  have hxi0 : hubbleXi 1 (2, 0) = 2 := by simp [hubbleXi]
  have hmem : (hubbleXi 1 (2, 0), (0 : ℝ)) ∈ hubbleDomain := by
    rw [hxi0]; exact ⟨by norm_num, by norm_num⟩
  have hγ := ((hfl.1.2 2 ⟨le_rfl, le_rfl⟩).2 0 ⟨le_rfl, by norm_num⟩).2
  have hsp := hubble_speeds_and_grads (ρ₀ := 1) hmem
  rw [hxi0] at hsp
  exact outward_supersonic_oneWave_CToR_of_twoRarefaction isOpen_hubbleDomain (by norm_num)
    (by norm_num) hsol hcd.1 hcd.2 hmem hγ
    (by rw [hxi0, hsp.1]; norm_num)
    (by rw [isTwoRarefaction_iff, hxi0, hsp.2.2.1]; norm_num)
    (by rw [hxi0, hsp.2.2.2]; norm_num)

/-- **Joint intended-domain witness for the subsonic regime (`c₁ < 0 < c₂`)**:
With `ρ₀ = 5`, `(hubbleRho 5, hubbleU)` is a smooth radially symmetric `γ = 3` Euler solution
satisfying `c₁(1, 0) = -4 < 0 < 6 = c₂(1, 0)`. -/
theorem witness_subsonic_regime :
    IsRadialEulerSolution 1 (1 / 3) 3 hubbleDomain (hubbleRho 5) hubbleU ∧
    charSpeed1 (1 / 3) 3 (hubbleRho 5) hubbleU (1, 0) < 0 ∧
    0 < charSpeed2 (1 / 3) 3 (hubbleRho 5) hubbleU (1, 0) := by
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ hubbleDomain := ⟨by norm_num, by norm_num⟩
  have hsp := hubble_speeds_and_grads (ρ₀ := 5) hmem
  exact ⟨isRadialEulerSolution_hubble (by norm_num),
    by rw [hsp.1]; norm_num, by rw [hsp.2.1]; norm_num⟩

end HubbleWitnesses

/-! ### 2. Time-Reversed Imploding Family and Inward Supersonic Witnesses -/

section ImplodingWitnesses

/-- Open space-time domain `{(r, t) | 0 < r ∧ t < 1}` for the imploding family. -/
def implodingDomain : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 < 1}

/-- Openness of `implodingDomain`. -/
theorem isOpen_implodingDomain : IsOpen implodingDomain :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)

/-- Imploding density $\rho(r, t) = \rho_0 / (1 - t)^2$. -/
def implodingRho (ρ₀ : ℝ) (p : ℝ × ℝ) : ℝ := ρ₀ / (1 - p.2) ^ 2

/-- Imploding radial velocity $u(r, t) = -r / (1 - t)$. -/
def implodingU (p : ℝ × ℝ) : ℝ := -p.1 / (1 - p.2)

/-- Exact closed-form 1-characteristic flow $\xi(r_0, t) = (r_0 + \rho_0/2)(1 - t) -
\frac{\rho_0/2}{1 - t}$ for `(implodingRho ρ₀, implodingU)`. -/
def implodingXi (ρ₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 + ρ₀ / 2) * (1 - p.2) - (ρ₀ / 2) / (1 - p.2)

/-- Exact closed-form 2-characteristic flow $\psi(r_0, t) = (r_0 - \rho_0/2)(1 - t) +
\frac{\rho_0/2}{1 - t}$ for `(implodingRho ρ₀, implodingU)`. -/
def implodingPsi (ρ₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 - ρ₀ / 2) * (1 - p.2) + (ρ₀ / 2) / (1 - p.2)

/-- Smoothness (`ContDiffOn ℝ 2`) of `(implodingRho ρ₀, implodingU)` on `implodingDomain`. -/
theorem contDiffOn_imploding (ρ₀ : ℝ) :
    ContDiffOn ℝ 2 (implodingRho ρ₀) implodingDomain ∧
    ContDiffOn ℝ 2 implodingU implodingDomain := by
  have hne : ∀ p ∈ implodingDomain, 1 - p.2 ≠ 0 := fun p hp ↦ by linarith [hp.2]
  constructor
  · exact contDiffOn_const.div ((contDiffOn_const.sub contDiffOn_snd).pow 2)
      (fun p hp ↦ pow_ne_zero 2 (hne p hp))
  · exact contDiffOn_fst.neg.div (contDiffOn_const.sub contDiffOn_snd) hne

/-- The imploding family `(implodingRho ρ₀, implodingU)` is a classical solution to the radially
symmetric Euler system (`m = 1, K = 1/3, γ = 3`) on `implodingDomain` for every `ρ₀ > 0`. -/
theorem isRadialEulerSolution_imploding {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    IsRadialEulerSolution 1 (1 / 3) 3 implodingDomain (implodingRho ρ₀) implodingU := by
  intro ⟨r, t⟩ ⟨hr, ht⟩
  have ht1 : 1 - t ≠ 0 := by linarith
  have hρ_pos : 0 < implodingRho ρ₀ (r, t) := div_pos hρ₀ (sq_pos_of_ne_zero ht1)
  have hdt_base : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub 1
  have hdt_inv2 : HasDerivAt (fun s : ℝ ↦ ρ₀ / (1 - s) ^ 2) (2 * ρ₀ / (1 - t) ^ 3) t := by
    have h1 := (hasDerivAt_const t ρ₀).fun_div (hdt_base.fun_pow 2) (pow_ne_zero 2 ht1)
    refine h1.congr_deriv ?_; field_simp [ht1]; ring
  have hdt_inv3 : HasDerivAt (fun s : ℝ ↦ ρ₀ / (1 - s) ^ 3) (3 * ρ₀ / (1 - t) ^ 4) t := by
    have h1 := (hasDerivAt_const t ρ₀).fun_div (hdt_base.fun_pow 3) (pow_ne_zero 3 ht1)
    refine h1.congr_deriv ?_; field_simp [ht1]; ring
  have hmass_t : partialT (fun q ↦ q.1 ^ (1 : ℝ) * implodingRho ρ₀ q) (r, t) =
      r * (2 * ρ₀ / (1 - t) ^ 3) := by
    have heq : (fun s ↦ r ^ (1 : ℝ) * implodingRho ρ₀ (r, s)) =
        (fun s ↦ r * (ρ₀ / (1 - s) ^ 2)) := by
      ext s; simp only [Real.rpow_one, implodingRho]
    rw [partialT_apply, heq]
    exact (hdt_inv2.const_mul r).deriv
  have hmass_r : partialR (fun q ↦ q.1 ^ (1 : ℝ) * implodingRho ρ₀ q * implodingU q) (r, t) =
      -(2 * r * (ρ₀ / (1 - t) ^ 3)) := by
    have heq : (fun r' ↦ r' ^ (1 : ℝ) * implodingRho ρ₀ (r', t) * implodingU (r', t)) =
        (fun r' ↦ -(ρ₀ / (1 - t) ^ 3) * r' ^ 2) := by
      ext r'; simp only [Real.rpow_one, implodingRho, implodingU]; field_simp [ht1]
    rw [partialR_apply, heq]
    have hd : HasDerivAt (fun r' : ℝ ↦ -(ρ₀ / (1 - t) ^ 3) * r' ^ 2)
        (-(ρ₀ / (1 - t) ^ 3) * (2 * r)) r := by
      simpa using ((hasDerivAt_id' r).fun_pow 2).const_mul (-(ρ₀ / (1 - t) ^ 3))
    rw [hd.deriv]; ring
  have hmom_t : partialT (fun q ↦ q.1 ^ (1 : ℝ) * implodingRho ρ₀ q * implodingU q) (r, t) =
      -(r ^ 2 * (3 * ρ₀ / (1 - t) ^ 4)) := by
    have heq : (fun s ↦ r ^ (1 : ℝ) * implodingRho ρ₀ (r, s) * implodingU (r, s)) =
        (fun s ↦ -(r ^ 2) * (ρ₀ / (1 - s) ^ 3)) := by
      ext s; simp only [Real.rpow_one, implodingRho, implodingU]; field_simp [ht1]
    rw [partialT_apply, heq]
    rw [(hdt_inv3.const_mul (-(r ^ 2))).deriv]; ring
  have hmom_r :
      partialR (fun q ↦ q.1 ^ (1 : ℝ) * implodingRho ρ₀ q * (implodingU q) ^ 2) (r, t) =
      3 * r ^ 2 * (ρ₀ / (1 - t) ^ 4) := by
    have heq : (fun r' ↦ r' ^ (1 : ℝ) * implodingRho ρ₀ (r', t) * (implodingU (r', t)) ^ 2) =
        (fun r' ↦ (ρ₀ / (1 - t) ^ 4) * r' ^ 3) := by
      ext r'; simp only [Real.rpow_one, implodingRho, implodingU]; field_simp [ht1]
    rw [partialR_apply, heq]
    have hd : HasDerivAt (fun r' : ℝ ↦ (ρ₀ / (1 - t) ^ 4) * r' ^ 3)
        ((ρ₀ / (1 - t) ^ 4) * (3 * r ^ 2)) r := by
      simpa using ((hasDerivAt_id' r).fun_pow 3).const_mul (ρ₀ / (1 - t) ^ 4)
    rw [hd.deriv]; ring
  have hp_r : partialR (pressure (1 / 3) 3 (implodingRho ρ₀)) (r, t) = 0 := by
    rw [partialR_apply]
    exact hasDerivAt_const r ((1 / 3 : ℝ) * (ρ₀ / (1 - t) ^ 2) ^ (3 : ℝ)) |>.deriv
  refine ⟨hr, hρ_pos, ?_, ?_⟩
  · rw [hmass_t, hmass_r]; ring
  · rw [hmom_t, hmom_r, hp_r]; ring

/-- Closed-form characteristic speeds and gradient variables for the imploding family at
`m = 1, K = 1/3, γ = 3`. -/
theorem imploding_speeds_and_grads {ρ₀ : ℝ} {p : ℝ × ℝ} (hp : p ∈ implodingDomain) :
    charSpeed1 (1 / 3) 3 (implodingRho ρ₀) implodingU p =
      -p.1 / (1 - p.2) - ρ₀ / (1 - p.2) ^ 2 ∧
    charSpeed2 (1 / 3) 3 (implodingRho ρ₀) implodingU p =
      -p.1 / (1 - p.2) + ρ₀ / (1 - p.2) ^ 2 ∧
    gradAlpha 1 (1 / 3) 3 (implodingRho ρ₀) implodingU p =
      -1 / (1 - p.2) - (ρ₀ / (1 - p.2) ^ 3) / (-p.1 / (1 - p.2) + ρ₀ / (1 - p.2) ^ 2) ∧
    gradBeta 1 (1 / 3) 3 (implodingRho ρ₀) implodingU p =
      -1 / (1 - p.2) + (ρ₀ / (1 - p.2) ^ 3) / (-p.1 / (1 - p.2) - ρ₀ / (1 - p.2) ^ 2) := by
  rcases p with ⟨r, t⟩
  have hr : 0 < r := hp.1
  have ht1 : 1 - t ≠ 0 := by linarith [hp.2]
  have hsqrt : Real.sqrt ((1 / 3 : ℝ) * 3) = 1 := by norm_num
  have hc1 : charSpeed1 (1 / 3) 3 (implodingRho ρ₀) implodingU (r, t) =
      -r / (1 - t) - ρ₀ / (1 - t) ^ 2 := by
    rw [charSpeed1_apply, soundSpeed_gamma_three, hsqrt, one_mul, implodingU, implodingRho]
  have hc2 : charSpeed2 (1 / 3) 3 (implodingRho ρ₀) implodingU (r, t) =
      -r / (1 - t) + ρ₀ / (1 - t) ^ 2 := by
    rw [charSpeed2_apply, soundSpeed_gamma_three, hsqrt, one_mul, implodingU, implodingRho]
  have hρ_d : DifferentiableAt ℝ (implodingRho ρ₀) (r, t) :=
    ((contDiffOn_imploding ρ₀).1.contDiffAt (isOpen_implodingDomain.mem_nhds hp)).differentiableAt
      (by simp)
  have hu_d : DifferentiableAt ℝ implodingU (r, t) :=
    ((contDiffOn_imploding ρ₀).2.contDiffAt (isOpen_implodingDomain.mem_nhds hp)).differentiableAt
      (by simp)
  have hdc1 : partialR (charSpeed1 (1 / 3) 3 (implodingRho ρ₀) implodingU) (r, t) =
      -1 / (1 - t) := by
    have heq : (fun r' ↦ charSpeed1 (1 / 3) 3 (implodingRho ρ₀) implodingU (r', t)) =
        (fun r' ↦ -r' / (1 - t) - ρ₀ / (1 - t) ^ 2) := by
      ext r'
      rw [charSpeed1_apply, soundSpeed_gamma_three, hsqrt, one_mul, implodingU, implodingRho]
    rw [partialR_apply, heq]
    exact ((((hasDerivAt_id' r).neg).div_const (1 - t)).sub_const (ρ₀ / (1 - t) ^ 2)).deriv
  have hdc2 : partialR (charSpeed2 (1 / 3) 3 (implodingRho ρ₀) implodingU) (r, t) =
      -1 / (1 - t) := by
    have heq : (fun r' ↦ charSpeed2 (1 / 3) 3 (implodingRho ρ₀) implodingU (r', t)) =
        (fun r' ↦ -r' / (1 - t) + ρ₀ / (1 - t) ^ 2) := by
      ext r'
      rw [charSpeed2_apply, soundSpeed_gamma_three, hsqrt, one_mul, implodingU, implodingRho]
    rw [partialR_apply, heq]
    exact ((((hasDerivAt_id' r).neg).div_const (1 - t)).add_const (ρ₀ / (1 - t) ^ 2)).deriv
  refine ⟨hc1, hc2, ?_, ?_⟩
  · rw [gradAlpha_gamma_three hρ_d hu_d, hdc2, hc1, hc2]
    have hdiff : (-r / (1 - t) + ρ₀ / (1 - t) ^ 2) ^ 2 - (-r / (1 - t) - ρ₀ / (1 - t) ^ 2) ^ 2 =
        -(4 * r * (ρ₀ / (1 - t) ^ 3)) := by field_simp [ht1]; ring
    rw [hdiff]
    have h4r : 4 * r ≠ 0 := by linarith
    have hsimp : (1 : ℝ) / (4 * r) * (-(4 * r * (ρ₀ / (1 - t) ^ 3)) /
        (-r / (1 - t) + ρ₀ / (1 - t) ^ 2)) =
        -((ρ₀ / (1 - t) ^ 3) / (-r / (1 - t) + ρ₀ / (1 - t) ^ 2)) := by field_simp [h4r]
    rw [hsimp]; ring
  · rw [gradBeta_gamma_three hρ_d hu_d, hdc1, hc1, hc2]
    have hdiff : (-r / (1 - t) + ρ₀ / (1 - t) ^ 2) ^ 2 - (-r / (1 - t) - ρ₀ / (1 - t) ^ 2) ^ 2 =
        -(4 * r * (ρ₀ / (1 - t) ^ 3)) := by field_simp [ht1]; ring
    rw [hdiff]
    have h4r : 4 * r ≠ 0 := by linarith
    have hsimp : (1 : ℝ) / (4 * r) * (-(4 * r * (ρ₀ / (1 - t) ^ 3)) /
        (-r / (1 - t) - ρ₀ / (1 - t) ^ 2)) =
        -((ρ₀ / (1 - t) ^ 3) / (-r / (1 - t) - ρ₀ / (1 - t) ^ 2)) := by field_simp [h4r]
    rw [hsimp]; ring

/-- Exact characteristic flow verification for `implodingXi` and `implodingPsi` on `[a, b] × [0, T]`
under positivity of both flow curves (`T < 1`). -/
theorem isCharFlow_imploding {ρ₀ a b T : ℝ} (hT1 : T < 1)
    (hxi_pos : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < implodingXi ρ₀ p)
    (hpsi_pos : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < implodingPsi ρ₀ p) :
    IsCharFlow (charSpeed1 (1 / 3) 3 (implodingRho ρ₀) implodingU) (Icc a b) T implodingDomain
      (implodingXi ρ₀) ∧
    IsCharFlow (charSpeed2 (1 / 3) 3 (implodingRho ρ₀) implodingU) (Icc a b) T implodingDomain
      (implodingPsi ρ₀) := by
  have hne : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 1 - p.2 ≠ 0 := fun p hp ↦ by linarith [hp.2.2]
  constructor
  · refine ⟨?_, fun r₀ hr₀ ↦ ⟨by simp [implodingXi], fun t ht ↦ ?_⟩⟩
    · exact ((continuousOn_fst.add continuousOn_const).mul
        (continuousOn_const.sub continuousOn_snd)).sub
        (continuousOn_const.div (continuousOn_const.sub continuousOn_snd) hne)
    · have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hmem : (implodingXi ρ₀ (r₀, t), t) ∈ implodingDomain :=
        ⟨hxi_pos (r₀, t) ⟨hr₀, ht⟩, by linarith [ht.2]⟩
      refine ⟨hmem, ?_⟩
      have hd1 : HasDerivAt (fun s : ℝ ↦ (r₀ + ρ₀ / 2) * (1 - s)) (-(r₀ + ρ₀ / 2)) t := by
        have h := ((hasDerivAt_id' t).const_sub 1).const_mul (r₀ + ρ₀ / 2)
        refine h.congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ (ρ₀ / 2) / (1 - s)) ((ρ₀ / 2) / (1 - t) ^ 2) t := by
        have h := (hasDerivAt_const t (ρ₀ / 2)).fun_div ((hasDerivAt_id' t).const_sub 1) ht1.ne'
        refine h.congr_deriv ?_; field_simp [ht1.ne']; ring
      refine (hd1.fun_sub hd2).congr_deriv ?_
      rw [(imploding_speeds_and_grads hmem).1]
      dsimp only [implodingXi]; field_simp [ht1.ne']; ring
  · refine ⟨?_, fun r₀ hr₀ ↦ ⟨by simp [implodingPsi], fun t ht ↦ ?_⟩⟩
    · exact ((continuousOn_fst.sub continuousOn_const).mul
        (continuousOn_const.sub continuousOn_snd)).add
        (continuousOn_const.div (continuousOn_const.sub continuousOn_snd) hne)
    · have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hmem : (implodingPsi ρ₀ (r₀, t), t) ∈ implodingDomain :=
        ⟨hpsi_pos (r₀, t) ⟨hr₀, ht⟩, by linarith [ht.2]⟩
      refine ⟨hmem, ?_⟩
      have hd1 : HasDerivAt (fun s : ℝ ↦ (r₀ - ρ₀ / 2) * (1 - s)) (-(r₀ - ρ₀ / 2)) t := by
        have h := ((hasDerivAt_id' t).const_sub 1).const_mul (r₀ - ρ₀ / 2)
        refine h.congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ (ρ₀ / 2) / (1 - s)) ((ρ₀ / 2) / (1 - t) ^ 2) t := by
        have h := (hasDerivAt_const t (ρ₀ / 2)).fun_div ((hasDerivAt_id' t).const_sub 1) ht1.ne'
        refine h.congr_deriv ?_; field_simp [ht1.ne']; ring
      refine (hd1.fun_add hd2).congr_deriv ?_
      rw [(imploding_speeds_and_grads hmem).2.1]
      dsimp only [implodingPsi]; field_simp [ht1.ne']; ring

/-- **Joint intended-domain witness for inward supersonic 2-wave crossing (`C → R`)**:
At `ρ₀ = 1, r* = 2, t* = 0`, the smooth imploding solution is inward supersonic (`c₁ = -3`,
`c₂ = -1`), has `β(2, 0) = -4/3 < 0` (`IsOneCompression`), and `α(2, 0) = 0`, so the 2-wave
strictly transitions from compression to rarefaction (`C → R`) along `t ↦ implodingPsi 1 (2, t)`
and cannot transition from `R` to `C`. -/
theorem witness_inward_supersonic_crossing :
    ChangesCToR
      (fun t ↦ gradAlpha 1 (1 / 3) 3 (implodingRho 1) implodingU (implodingPsi 1 (2, t), t)) 0 ∧
    ¬ ChangesRToC
      (fun t ↦ gradAlpha 1 (1 / 3) 3 (implodingRho 1) implodingU (implodingPsi 1 (2, t), t)) 0 := by
  have hsol := isRadialEulerSolution_imploding (ρ₀ := 1) (by norm_num)
  have hcd := contDiffOn_imploding 1
  have hfl := isCharFlow_imploding (ρ₀ := 1) (a := 2) (b := 2) (T := 1 / 4) (by norm_num)
    (fun ⟨r, t⟩ ⟨hr, ht⟩ ↦ by
      dsimp only [implodingXi]
      have h1 : (1 / 2 : ℝ) / (1 - t) ≤ 2 / 3 := by
        rw [div_le_iff₀ (by linarith [ht.2])]; linarith [ht.2]
      have h2 : (r + 1 / 2) * (1 - t) ≥ (5 / 2) * (3 / 4) := by nlinarith [hr.1, ht.2]
      linarith)
    (fun ⟨r, t⟩ ⟨hr, ht⟩ ↦ by
      dsimp only [implodingPsi]
      have h1 : 0 < (1 / 2 : ℝ) / (1 - t) := div_pos (by norm_num) (by linarith [ht.2])
      have h2 : 0 < (r - 1 / 2) * (1 - t) := mul_pos (by linarith [hr.1]) (by linarith [ht.2])
      linarith)
  have hpsi0 : implodingPsi 1 (2, 0) = 2 := by simp [implodingPsi]
  have hmem : (implodingPsi 1 (2, 0), (0 : ℝ)) ∈ implodingDomain := by
    rw [hpsi0]; exact ⟨by norm_num, by norm_num⟩
  have hγ := ((hfl.2.2 2 ⟨le_rfl, le_rfl⟩).2 0 ⟨le_rfl, by norm_num⟩).2
  have hsp := imploding_speeds_and_grads (ρ₀ := 1) hmem
  rw [hpsi0] at hsp
  exact inward_supersonic_twoWave_CToR_of_oneCompression isOpen_implodingDomain (by norm_num)
    (by norm_num) hsol hcd.1 hcd.2 hmem hγ
    (by rw [hpsi0, hsp.2.1]; norm_num)
    (by rw [isOneCompression_iff, hpsi0, hsp.2.2.2]; norm_num)
    (by rw [hpsi0, hsp.2.2.1]; norm_num)

/-- **Joint intended-domain witness for inward supersonic mixed-character invariance**:
On `[2, 11/5] × [0, 1/20]` with `ρ₀ = 3/2`, the smooth imploding solution remains strictly inward
supersonic (`c₁ < c₂ < 0`) throughout `D([2, 11/5], 1/20)` and preserves `α > 0, β < 0` on
`D([2, 11/5], 1/20)`. -/
theorem witness_inward_supersonic_invariant_domain :
    (2, 0) ∈ domainOfInfluence (implodingXi (3 / 2)) (implodingPsi (3 / 2))
      (Icc 2 (11 / 5)) (1 / 20) ∧
    ∀ p ∈ domainOfInfluence (implodingXi (3 / 2)) (implodingPsi (3 / 2))
      (Icc 2 (11 / 5)) (1 / 20),
      charSpeed2 (1 / 3) 3 (implodingRho (3 / 2)) implodingU p < 0 ∧
      0 < gradAlpha 1 (1 / 3) 3 (implodingRho (3 / 2)) implodingU p ∧
      gradBeta 1 (1 / 3) 3 (implodingRho (3 / 2)) implodingU p < 0 := by
  have hsol := isRadialEulerSolution_imploding (ρ₀ := 3 / 2) (by norm_num)
  have hcd := contDiffOn_imploding (3 / 2)
  have hfl := isCharFlow_imploding (ρ₀ := 3 / 2) (a := 2) (b := 11 / 5) (T := 1 / 20) (by norm_num)
    (fun ⟨r, t⟩ ⟨hr, ht⟩ ↦ by
      dsimp only [implodingXi]
      have h1 : (3 / 2 / 2 : ℝ) / (1 - t) ≤ 1 := by
        rw [div_le_iff₀ (by linarith [ht.2])]; linarith [ht.2]
      have h2 : (r + 3 / 2 / 2) * (1 - t) ≥ (11 / 4) * (19 / 20) := by nlinarith [hr.1, ht.2]
      linarith)
    (fun ⟨r, t⟩ ⟨hr, ht⟩ ↦ by
      dsimp only [implodingPsi]
      have h1 : 0 < (3 / 2 / 2 : ℝ) / (1 - t) := div_pos (by norm_num) (by linarith [ht.2])
      have h2 : 0 < (r - 3 / 2 / 2) * (1 - t) := mul_pos (by linarith [hr.1]) (by linarith [ht.2])
      linarith)
  have hspeed : ∀ p ∈ implodingDomain,
      charSpeed1 (1 / 3) 3 (implodingRho (3 / 2)) implodingU p <
      charSpeed2 (1 / 3) 3 (implodingRho (3 / 2)) implodingU p := fun p hp ↦
    charSpeed1_lt_charSpeed2 (by norm_num) (by norm_num : (0 : ℝ) < 3) (hsol p hp).2.1
  have hinward : ∀ p ∈ domainOfInfluence (implodingXi (3 / 2)) (implodingPsi (3 / 2))
      (Icc 2 (11 / 5)) (1 / 20),
      charSpeed2 (1 / 3) 3 (implodingRho (3 / 2)) implodingU p < 0 := by
    intro ⟨r, t⟩ hpD
    have hmem : (r, t) ∈ implodingDomain := domainOfInfluence_subset_of_isCharFlow hfl.1 hpD
    rw [domainOfInfluence_Icc_eq (by norm_num) isOpen_implodingDomain
      ((contDiffOn_charSpeed1_gamma_three hcd.1 hcd.2).of_le (by norm_num))
      ((contDiffOn_charSpeed2_gamma_three hcd.1 hcd.2).of_le (by norm_num))
      hspeed hfl.1 hfl.2] at hpD
    obtain ⟨ht, hlo, _⟩ := hpD
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have hpsi_lb : (31 / 16 : ℝ) ≤ implodingPsi (3 / 2) (2, t) := by
      dsimp only [implodingPsi]
      have h1 : (3 / 4 : ℝ) ≤ (3 / 2 / 2 : ℝ) / (1 - t) := by
        rw [le_div_iff₀ ht1]; linarith [ht.1]
      nlinarith [ht.2]
    have hr_lb : (31 / 16 : ℝ) ≤ r := hpsi_lb.trans hlo
    rw [(imploding_speeds_and_grads hmem).2.1]
    have heq : -r / (1 - t) + (3 / 2) / (1 - t) ^ 2 =
        (-r * (1 - t) + 3 / 2) / (1 - t) ^ 2 := by field_simp [ht1.ne']
    rw [heq]
    exact div_neg_of_neg_of_pos (by nlinarith [ht.2]) (sq_pos_of_pos ht1)
  have hα_init : ∀ r ∈ Icc (2 : ℝ) (11 / 5),
      0 < gradAlpha 1 (1 / 3) 3 (implodingRho (3 / 2)) implodingU (r, 0) := fun r hr ↦ by
    have hmem : (r, (0 : ℝ)) ∈ implodingDomain := ⟨by linarith [hr.1], by norm_num⟩
    rw [(imploding_speeds_and_grads hmem).2.2.1]; norm_num
    have hden_neg : -r + 3 / 2 < 0 := by linarith [hr.1]
    have hlt : (3 / 2 : ℝ) / (-r + 3 / 2) < -1 := by
      rw [div_lt_iff_of_neg hden_neg]; linarith [hr.2]
    linarith
  have hβ_init : ∀ r ∈ Icc (2 : ℝ) (11 / 5),
      gradBeta 1 (1 / 3) 3 (implodingRho (3 / 2)) implodingU (r, 0) < 0 := fun r hr ↦ by
    have hmem : (r, (0 : ℝ)) ∈ implodingDomain := ⟨by linarith [hr.1], by norm_num⟩
    rw [(imploding_speeds_and_grads hmem).2.2.2]; norm_num
    have hneg : (3 / 2 : ℝ) / (-r - 3 / 2) < 0 :=
      div_neg_of_pos_of_neg (by norm_num) (by linarith [hr.1])
    linarith
  have hinv := inward_supersonic_invariant_twoRarefaction_oneCompression (by norm_num)
    (by norm_num) isOpen_implodingDomain (by norm_num) (by norm_num) hsol hcd.1 hcd.2
    hfl.1 hfl.2 hinward hα_init hβ_init
  have hmem0 : (2, 0) ∈ domainOfInfluence (implodingXi (3 / 2)) (implodingPsi (3 / 2))
      (Icc 2 (11 / 5)) (1 / 20) := by
    refine ⟨⟨by norm_num, by norm_num⟩, 2, ⟨le_rfl, by norm_num⟩, 2, ⟨le_rfl, by norm_num⟩,
      by simp [implodingPsi], by simp [implodingXi]⟩
  exact ⟨hmem0, fun p hp ↦ ⟨hinward p hp, (hinv p hp).1, (hinv p hp).2⟩⟩

end ImplodingWitnesses

/-! ### 3. Strong-Compression Initial-Data Witness for Theorem 3.4 -/

section StrongCompressionWitness

/-- Smooth positive strongly compressive initial-density profile on `[1, ∞)`:
$\rho(r, t) = \frac{\exp(-3 m (r - 1))}{2 \sqrt{3 K}}$. -/
def strongCompRho (m K : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-3 * m * (p.1 - 1)) / (2 * Real.sqrt (K * 3))

/-- Smooth strongly compressive initial-velocity profile on `[1, ∞)`:
$u(r, t) = 1 + \frac{1}{2} \exp(-3 m (r - 1))$. -/
def strongCompU (m : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 + (1 / 2 : ℝ) * Real.exp (-3 * m * (p.1 - 1))

/-- **Initial-data non-vacuity witness for strong outward supersonic compression**:
For every `m > 0` and `K > 0`, the smooth profiles `(strongCompRho m K, strongCompU m)` on
`[1, ∞)` simultaneously satisfy all outward supersonic strong-compression initial-data bounds
with `S₁ = 1`, `S₂ = 2`, and `r* = 1`:
- `0 < strongCompRho m K (r, 0)`,
- `1 ≤ c₁(r, 0) < c₂(r, 0) ≤ 2` for all `r ∈ [1, ∞)`,
- `α(r, 0) < 0` and `β(r, 0) < 0` for all `r ∈ [1, ∞)`,
- strong compression `α(1, 0) = -(21 / 8) * m < -(m * 2^2 / (2 * 1 * 1))`. -/
theorem witness_strong_compression_initialData {m K : ℝ} (hm : 0 < m) (hK : 0 < K) :
    (∀ r ∈ Ici (1 : ℝ), 0 < strongCompRho m K (r, 0)) ∧
    (∀ r ∈ Ici (1 : ℝ), (1 : ℝ) ≤ charSpeed1 K 3 (strongCompRho m K) (strongCompU m) (r, 0)) ∧
    (∀ r ∈ Ici (1 : ℝ), charSpeed2 K 3 (strongCompRho m K) (strongCompU m) (r, 0) ≤ 2) ∧
    (∀ r ∈ Ici (1 : ℝ), gradAlpha m K 3 (strongCompRho m K) (strongCompU m) (r, 0) < 0) ∧
    (∀ r ∈ Ici (1 : ℝ), gradBeta m K 3 (strongCompRho m K) (strongCompU m) (r, 0) < 0) ∧
    gradAlpha m K 3 (strongCompRho m K) (strongCompU m) (1, 0) <
      -(m * (2 : ℝ) ^ 2 / (2 * 1 * 1)) := by
  have hsq_pos : 0 < Real.sqrt (K * 3) := Real.sqrt_pos.mpr (by positivity)
  have hc1_eq : ∀ q : ℝ × ℝ, charSpeed1 K 3 (strongCompRho m K) (strongCompU m) q = 1 := fun q ↦ by
    rw [charSpeed1_apply, soundSpeed_gamma_three, strongCompRho, strongCompU]
    field_simp [hsq_pos.ne']; ring
  have hc2_eq : ∀ q : ℝ × ℝ, charSpeed2 K 3 (strongCompRho m K) (strongCompU m) q =
      1 + Real.exp (-3 * m * (q.1 - 1)) := fun q ↦ by
    rw [charSpeed2_apply, soundSpeed_gamma_three, strongCompRho, strongCompU]
    field_simp [hsq_pos.ne']; ring
  have hexp_diff : ∀ q : ℝ × ℝ,
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Real.exp (-3 * m * (p.1 - 1))) q := fun q ↦
    Real.differentiableAt_exp.comp q
      (((differentiableAt_fst (𝕜 := ℝ)).sub (differentiableAt_const (1 : ℝ))).const_mul (-3 * m))
  have hρ_diff : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (strongCompRho m K) q := fun q ↦ by
    have heq : strongCompRho m K =
        fun p : ℝ × ℝ ↦ Real.exp (-3 * m * (p.1 - 1)) * (2 * Real.sqrt (K * 3))⁻¹ := by
      ext p; rw [strongCompRho, div_eq_mul_inv]
    rw [heq]; exact (hexp_diff q).mul_const (2 * Real.sqrt (K * 3))⁻¹
  have hu_diff : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (strongCompU m) q := fun q ↦ by
    unfold strongCompU; exact ((hexp_diff q).const_mul (1 / 2 : ℝ)).const_add (1 : ℝ)
  have hdc1 : ∀ q : ℝ × ℝ,
      partialR (charSpeed1 K 3 (strongCompRho m K) (strongCompU m)) q = 0 := fun q ↦ by
    rw [partialR_apply]
    have heq : (fun r' ↦ charSpeed1 K 3 (strongCompRho m K) (strongCompU m) (r', q.2)) =
        fun _ ↦ (1 : ℝ) := by ext r'; exact hc1_eq (r', q.2)
    rw [heq]; exact (hasDerivAt_const q.1 (1 : ℝ)).deriv
  have hdc2 : ∀ q : ℝ × ℝ,
      partialR (charSpeed2 K 3 (strongCompRho m K) (strongCompU m)) q =
        -3 * m * Real.exp (-3 * m * (q.1 - 1)) := fun q ↦ by
    rw [partialR_apply]
    have heq : (fun r' ↦ charSpeed2 K 3 (strongCompRho m K) (strongCompU m) (r', q.2)) =
        fun r' ↦ 1 + Real.exp (-3 * m * (r' - 1)) := by ext r'; exact hc2_eq (r', q.2)
    rw [heq]
    have hlin : HasDerivAt (fun r' : ℝ ↦ -3 * m * (r' - 1)) (-3 * m) q.1 := by
      simpa using ((hasDerivAt_id' q.1).sub_const 1).const_mul (-3 * m)
    rw [(hlin.exp.const_add 1).deriv]; ring
  have hα_val : ∀ r : ℝ,
      gradAlpha m K 3 (strongCompRho m K) (strongCompU m) (r, 0) =
        -3 * m * Real.exp (-3 * m * (r - 1)) +
          (m / (4 * r)) *
            (((1 + Real.exp (-3 * m * (r - 1))) ^ 2 - 1) / (1 + Real.exp (-3 * m * (r - 1)))) :=
    fun r ↦ by
      rw [gradAlpha_gamma_three (hρ_diff (r, 0)) (hu_diff (r, 0)), hdc2, hc1_eq, hc2_eq]
      norm_num
  have hβ_val : ∀ r : ℝ,
      gradBeta m K 3 (strongCompRho m K) (strongCompU m) (r, 0) =
        -(m / (4 * r)) * ((1 + Real.exp (-3 * m * (r - 1))) ^ 2 - 1) := fun r ↦ by
    rw [gradBeta_gamma_three (hρ_diff (r, 0)) (hu_diff (r, 0)), hdc1, hc1_eq, hc2_eq]
    ring
  refine ⟨fun r _ ↦ div_pos (Real.exp_pos _) (by positivity),
    fun r _ ↦ by rw [hc1_eq],
    fun r hr ↦ by
      rw [hc2_eq]
      have hexp_le : Real.exp (-3 * m * (r - 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hr])
      linarith,
    fun r hr ↦ by
      rw [hα_val r]
      set e := Real.exp (-3 * m * (r - 1))
      have he_pos : 0 < e := Real.exp_pos _
      have hr1 : 1 ≤ r := mem_Ici.mp hr
      have hfrac_le : ((1 + e) ^ 2 - 1) / (1 + e) ≤ 2 * e := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hm_le : m / (4 * r) ≤ m / 4 :=
        div_le_div_of_nonneg_left hm.le (by norm_num) (by linarith)
      have hterm_le : (m / (4 * r)) * (((1 + e) ^ 2 - 1) / (1 + e)) ≤ (m / 4) * (2 * e) :=
        mul_le_mul hm_le hfrac_le (div_nonneg (by nlinarith) (by linarith)) (by positivity)
      nlinarith,
    fun r hr ↦ by
      rw [hβ_val r]
      set e := Real.exp (-3 * m * (r - 1))
      have he_pos : 0 < e := Real.exp_pos _
      have hr1 : 1 ≤ r := mem_Ici.mp hr
      have hpos1 : 0 < m / (4 * r) := div_pos hm (by linarith)
      have hpos2 : 0 < (1 + e) ^ 2 - 1 := by nlinarith
      nlinarith,
    ?_⟩
  rw [hα_val 1]
  norm_num
  linarith

end StrongCompressionWitness

end Papers.arxiv_2603_09929
