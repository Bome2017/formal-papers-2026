module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Rigidity and
   stability for biased cross-intersecting families", arXiv:2607.26871,
   https://arxiv.org/abs/2607.26871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26871.BellmanEnvelope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LocalExtr
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Sharp Two-Section Bellman Inequality and Equality Characterization

Formalization of the sharp two-section numerical inequality and the complete open-range and
boundary equality characterization from `arXiv:2607.26871` (`arXiv:2607.26871v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_26871.bellman_two_section_le`: sharp two-section inequality
  $((1 - p) x + p y)(q u + (1 - q) v) \le \max\{d_1, p q\}$.
- `Papers.arxiv_2607_26871.bellman_two_section_eq_d1`,
  `Papers.arxiv_2607_26871.bellman_two_section_eq_d1_of_lt`: complete equality
  characterization across the closed parameter range
  $\frac{1}{2(K+1)} \le d_1 \le \frac{1}{(1+\sqrt{K})^2}$.

## Source correspondence

- `Rigidity_and_stability.tex` (`arXiv:2607.26871v1`):
  - Section 2.3, , ,
    , ,  (lines
    1340–1968).
  - Section 2.4 equality characterization  (lines
    2127–2379).
  - Section 2.5 closed-range boundary equality analysis ,
     (lines 2541–2723).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_26871

open Filter Topology

/-! ### Convexity, second-derivative, and six-region helpers -/

private lemma bellmanUpper_denom_pos {K t : ℝ} (hK : 1 < K) (ht : 0 ≤ t) :
    0 < 1 + (K - 1) * t := by
  nlinarith

private def bellmanG (K d₁ p q x v : ℝ) : ℝ :=
  ((1 - p) * x + p * bellmanPhi K d₁ v) * ((1 - q) * v + q * bellmanPhi K d₁ x)

private def bellmanGRat (K p q x v : ℝ) : ℝ :=
  ((1 - p) * x + p * bellmanUpper K v) * ((1 - q) * v + q * bellmanUpper K x)

private lemma bellmanGRat_symm (K p q x v : ℝ) :
    bellmanGRat K p q x v = bellmanGRat K q p v x := by
  simp only [bellmanGRat]; ring

private lemma bellmanG_symm (K d₁ p q x v : ℝ) :
    bellmanG K d₁ p q x v = bellmanG K d₁ q p v x := by
  simp only [bellmanG]; ring

private lemma affine_add_div_le_and_eq {α β γ z₀ z₁ z d : ℝ}
    (hz₀ : 0 < z₀) (hlo : z₀ ≤ z) (hhi : z ≤ z₁) (hγ : 0 < γ)
    (h0 : α * z₀ + β + γ / z₀ ≤ d) (h1 : α * z₁ + β + γ / z₁ ≤ d) :
    α * z + β + γ / z ≤ d ∧
      (α * z + β + γ / z = d →
        (z = z₀ ∧ α * z₀ + β + γ / z₀ = d) ∨ (z = z₁ ∧ α * z₁ + β + γ / z₁ = d)) := by
  rcases eq_or_lt_of_le (hlo.trans hhi) with rfl | hz01
  · have hzz : z = z₀ := le_antisymm hhi hlo
    subst hzz; exact ⟨h0, fun hd ↦ Or.inl ⟨rfl, hd⟩⟩
  · have hz_pos : 0 < z := lt_of_lt_of_le hz₀ hlo
    have hz₁_pos : 0 < z₁ := lt_trans hz₀ hz01
    have hid : (z₁ - z) * (α * z₀ + β + γ / z₀) + (z - z₀) * (α * z₁ + β + γ / z₁) -
        (z₁ - z₀) * (α * z + β + γ / z) =
          (z₁ - z₀) * γ * (z - z₀) * (z₁ - z) / (z₀ * z₁ * z) := by
      field_simp [hz₀.ne', hz₁_pos.ne', hz_pos.ne']; ring
    have hrem_nn : 0 ≤ (z₁ - z₀) * γ * (z - z₀) * (z₁ - z) / (z₀ * z₁ * z) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hγ.le) (by linarith))
        (by linarith)) (by positivity)
    have hcomb_le : (z₁ - z) * (α * z₀ + β + γ / z₀) + (z - z₀) * (α * z₁ + β + γ / z₁) ≤
        (z₁ - z₀) * d := by nlinarith
    have hmain : α * z + β + γ / z ≤ d := by nlinarith
    refine ⟨hmain, fun hd ↦ ?_⟩
    have hrem_eq : (z₁ - z₀) * γ * (z - z₀) * (z₁ - z) / (z₀ * z₁ * z) = 0 := by
      rw [hd] at hid; linarith
    have hnum_eq : (z₁ - z₀) * γ * (z - z₀) * (z₁ - z) = 0 :=
      (div_eq_zero_iff.mp hrem_eq).resolve_right (by positivity)
    have hprod_eq : (z - z₀) * (z₁ - z) = 0 := by
      rcases mul_eq_zero.mp hnum_eq with hl | hr
      · exact mul_eq_zero_of_left ((mul_eq_zero.mp hl).resolve_left (by nlinarith)) _
      · exact mul_eq_zero_of_right _ hr
    rcases mul_eq_zero.mp hprod_eq with hz_eq | hz_eq
    · have hzz : z = z₀ := by linarith
      subst hzz; exact Or.inl ⟨rfl, hd⟩
    · have hzz : z = z₁ := by linarith
      subst hzz; exact Or.inr ⟨rfl, hd⟩

private lemma second_deriv_nonpos_of_isLocalMax {g g' : ℝ → ℝ} {g'' : ℝ}
    (hmax : IsLocalMax g 0) (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t)
    (hg'' : HasDerivAt g' g'' 0) :
    g' 0 = 0 ∧ g'' ≤ 0 := by
  have hg0 : HasDerivAt g (g' 0) 0 := hg.self_of_nhds
  have hg'0 : g' 0 = 0 := hg0.deriv ▸ hmax.deriv_eq_zero
  have hcongr : deriv g =ᶠ[𝓝 (0 : ℝ)] g' := hg.mono fun _ ht ↦ ht.deriv
  have hd2 : deriv (deriv g) 0 = g'' := (hg''.congr_of_eventuallyEq hcongr).deriv
  exact ⟨hg'0, hd2 ▸ TauCeti.deriv_deriv_nonpos_of_isLocalMax hg0.continuousAt hmax⟩

private lemma quad_disc_nonneg {a b c : ℝ}
    (h : ∀ ξ η : ℝ, a * ξ ^ 2 + 2 * b * ξ * η + c * η ^ 2 ≤ 0) :
    0 ≤ a * c - b ^ 2 := by
  have ha : a ≤ 0 := by simpa using h 1 0
  rcases eq_or_lt_of_le ha with rfl | ha_neg
  · by_contra hb
    have hb2 : 0 < b ^ 2 := by nlinarith
    have h1 := h ((1 - c) / (2 * b)) 1
    have h2 : 2 * b * ((1 - c) / (2 * b)) * 1 = 1 - c := by
      have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0] at hb2; norm_num at hb2
      field_simp [hb0]
    linarith
  · nlinarith [h b (-a)]

private lemma not_isLocalMax_bellmanGRat {K p q x₀ v₀ : ℝ} (hK : 1 < K)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hx0 : 0 < x₀) (hx1 : x₀ < 1) (hv0 : 0 < v₀) (hv1 : v₀ < 1) :
    ¬ IsLocalMax (fun z : ℝ × ℝ ↦ bellmanGRat K p q z.1 z.2) (x₀, v₀) := by
  intro hmax
  set Ex := 1 + (K - 1) * x₀; set Ev := 1 + (K - 1) * v₀
  have hEx : 1 < Ex := by simp only [Ex]; nlinarith
  have hEv : 1 < Ev := by simp only [Ev]; nlinarith
  set hx_val := bellmanUpper K x₀; set hv_val := bellmanUpper K v₀
  have hhx_pos : 0 < hx_val := bellmanUpper_pos hK hx0.le hx1
  have hhv_pos : 0 < hv_val := bellmanUpper_pos hK hv0.le hv1
  set A₀ := (1 - p) * x₀ + p * hv_val; set B₀ := (1 - q) * v₀ + q * hx_val
  have hA₀_pos : 0 < A₀ := by simp only [A₀]; nlinarith
  have hB₀_pos : 0 < B₀ := by simp only [B₀]; nlinarith
  set dhx := -K / Ex ^ 2; set dhv := -K / Ev ^ 2
  set d2hx := 2 * K * (K - 1) / Ex ^ 3; set d2hv := 2 * K * (K - 1) / Ev ^ 3
  set Gx := (1 - p) * B₀ + A₀ * q * dhx; set Gv := p * dhv * B₀ + A₀ * (1 - q)
  set Gxx := A₀ * q * d2hx + 2 * (1 - p) * q * dhx
  set Gvv := p * d2hv * B₀ + 2 * p * (1 - q) * dhv
  set Gxv := (1 - p) * (1 - q) + p * q * dhx * dhv
  have hdir : ∀ ξ η : ℝ, Gx * ξ + Gv * η = 0 ∧
      Gxx * ξ ^ 2 + 2 * Gxv * ξ * η + Gvv * η ^ 2 ≤ 0 := by
    intro ξ η
    have hmax1 : IsLocalMax (fun t : ℝ ↦ bellmanGRat K p q (x₀ + t * ξ) (v₀ + t * η)) 0 := by
      have hcont : ContinuousAt (fun t : ℝ ↦ (x₀ + t * ξ, v₀ + t * η)) 0 := by fun_prop
      have h0 : (x₀, v₀) = (x₀ + (0 : ℝ) * ξ, v₀ + (0 : ℝ) * η) := by simp
      exact IsLocalMax.comp_continuous (h0 ▸ hmax) hcont
    have hU : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + (K - 1) * (x₀ + t * ξ) ∧
        0 < 1 + (K - 1) * (v₀ + t * η) :=
      Eventually.and ((isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp; linarith))
        ((isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp; linarith))
    let A (t : ℝ) := (1 - p) * (x₀ + t * ξ) + p * bellmanUpper K (v₀ + t * η)
    let B (t : ℝ) := (1 - q) * (v₀ + t * η) + q * bellmanUpper K (x₀ + t * ξ)
    let dA (t : ℝ) := (1 - p) * ξ + p * (-K * η / (1 + (K - 1) * (v₀ + t * η)) ^ 2)
    let dB (t : ℝ) := (1 - q) * η + q * (-K * ξ / (1 + (K - 1) * (x₀ + t * ξ)) ^ 2)
    let g' (t : ℝ) := dA t * B t + A t * dB t
    have hbu_deriv : ∀ (z₀ ζ t : ℝ), 0 < 1 + (K - 1) * (z₀ + t * ζ) →
        HasDerivAt (fun s ↦ bellmanUpper K (z₀ + s * ζ))
          (-K * ζ / (1 + (K - 1) * (z₀ + t * ζ)) ^ 2) t := by
      intro z₀ ζ t hpos
      have hl : HasDerivAt (fun s ↦ z₀ + s * ζ) ζ t := by
        simpa using ((hasDerivAt_id t).mul_const ζ).const_add z₀
      have hnum : HasDerivAt (fun s ↦ 1 - (z₀ + s * ζ)) (-ζ) t := by simpa using hl.const_sub 1
      have hden : HasDerivAt (fun s ↦ 1 + (K - 1) * (z₀ + s * ζ)) ((K - 1) * ζ) t := by
        simpa using (hl.const_mul (K - 1)).const_add 1
      have hEq : (fun s ↦ bellmanUpper K (z₀ + s * ζ)) =
          fun s ↦ (1 - (z₀ + s * ζ)) / (1 + (K - 1) * (z₀ + s * ζ)) := by
        ext s; rw [bellmanUpper_def]
      rw [hEq]
      convert hnum.div hden hpos.ne' using 1
      field_simp [hpos.ne']; ring
    have hbu_deriv2 : ∀ (z₀ ζ : ℝ), 0 < 1 + (K - 1) * z₀ →
        HasDerivAt (fun s ↦ -K * ζ / (1 + (K - 1) * (z₀ + s * ζ)) ^ 2)
          (2 * K * (K - 1) * ζ ^ 2 / (1 + (K - 1) * z₀) ^ 3) 0 := by
      intro z₀ ζ hpos
      have hl : HasDerivAt (fun s ↦ z₀ + s * ζ) ζ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ζ).const_add z₀
      have hden : HasDerivAt (fun s ↦ 1 + (K - 1) * (z₀ + s * ζ)) ((K - 1) * ζ) 0 := by
        simpa using (hl.const_mul (K - 1)).const_add 1
      have hden0 : 1 + (K - 1) * (z₀ + (0 : ℝ) * ζ) = 1 + (K - 1) * z₀ := by ring
      have hpow : HasDerivAt (fun s ↦ (1 + (K - 1) * (z₀ + s * ζ)) ^ 2)
          (2 * (1 + (K - 1) * z₀) * ((K - 1) * ζ)) 0 := by
        convert hden.pow 2 using 1
        rw [hden0]; push_cast; ring
      convert (hasDerivAt_const (0 : ℝ) (-K * ζ)).div hpow (by rw [hden0]; positivity) using 1
      rw [hden0]; field_simp [hpos.ne']; ring
    have hg : ∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (fun s ↦ bellmanGRat K p q (x₀ + s * ξ) (v₀ + s * η)) (g' t) t := by
      filter_upwards [hU] with t ⟨hpx, hpv⟩
      have hdA : HasDerivAt A (dA t) t := by
        have h1 : HasDerivAt (fun s ↦ (1 - p) * (x₀ + s * ξ)) ((1 - p) * ξ) t := by
          simpa [mul_assoc] using (((hasDerivAt_id t).mul_const ξ).const_add x₀).const_mul (1 - p)
        exact h1.add ((hbu_deriv v₀ η t hpv).const_mul p)
      have hdB : HasDerivAt B (dB t) t := by
        have h1 : HasDerivAt (fun s ↦ (1 - q) * (v₀ + s * η)) ((1 - q) * η) t := by
          simpa [mul_assoc] using (((hasDerivAt_id t).mul_const η).const_add v₀).const_mul (1 - q)
        exact h1.add ((hbu_deriv x₀ ξ t hpx).const_mul q)
      exact hdA.mul hdB
    have hdA0 : HasDerivAt A (dA 0) 0 := by
      have h1 : HasDerivAt (fun s ↦ (1 - p) * (x₀ + s * ξ)) ((1 - p) * ξ) 0 := by
        simpa [mul_assoc] using
          (((hasDerivAt_id (0 : ℝ)).mul_const ξ).const_add x₀).const_mul (1 - p)
      exact h1.add ((hbu_deriv v₀ η 0 (by simp; linarith)).const_mul p)
    have hdB0 : HasDerivAt B (dB 0) 0 := by
      have h1 : HasDerivAt (fun s ↦ (1 - q) * (v₀ + s * η)) ((1 - q) * η) 0 := by
        simpa [mul_assoc] using
          (((hasDerivAt_id (0 : ℝ)).mul_const η).const_add v₀).const_mul (1 - q)
      exact h1.add ((hbu_deriv x₀ ξ 0 (by simp; linarith)).const_mul q)
    have hd2A : HasDerivAt dA (p * (d2hv * η ^ 2)) 0 := by
      convert (hasDerivAt_const (0 : ℝ) ((1 - p) * ξ)).add
        ((hbu_deriv2 v₀ η (by linarith)).const_mul p) using 1
      simp only [d2hv, Ev]; ring
    have hd2B : HasDerivAt dB (q * (d2hx * ξ ^ 2)) 0 := by
      convert (hasDerivAt_const (0 : ℝ) ((1 - q) * η)).add
        ((hbu_deriv2 x₀ ξ (by linarith)).const_mul q) using 1
      simp only [d2hx, Ex]; ring
    have hg'' : HasDerivAt g' (Gxx * ξ ^ 2 + 2 * Gxv * ξ * η + Gvv * η ^ 2) 0 := by
      convert (hd2A.mul hdB0).add (hdA0.mul hd2B) using 1
      simp only [A, B, dA, dB, Gxx, Gxv, Gvv, A₀, B₀, hx_val, hv_val, dhx, dhv, Ex, Ev,
        zero_mul, add_zero]; ring
    have ⟨h0_eq, h0_le⟩ := second_deriv_nonpos_of_isLocalMax hmax1 hg hg''
    refine ⟨?_, h0_le⟩
    have hg'0 : g' 0 = Gx * ξ + Gv * η := by
      simp only [g', A, B, dA, dB, Gx, Gv, A₀, B₀, hx_val, hv_val, dhx, dhv, Ex, Ev,
        zero_mul, add_zero]; ring
    linarith only [h0_eq, hg'0]
  have hGx : Gx = 0 := by simpa using (hdir 1 0).1
  have hGxx : Gxx ≤ 0 := by simpa using (hdir 1 0).2
  have hGv : Gv = 0 := by simpa using (hdir 0 1).1
  have hGvv : Gvv ≤ 0 := by simpa using (hdir 0 1).2
  have hdisc : 0 ≤ Gxx * Gvv - Gxv ^ 2 := quad_disc_nonneg fun ξ η ↦ (hdir ξ η).2
  set L := (1 - p) * (1 - q)
  have hL_pos : 0 < L := mul_pos (by linarith) (by linarith)
  have hL_eq : p * q * dhx * dhv = L := by
    have h1 : (1 - p) * B₀ = -(A₀ * q * dhx) := by linarith only [hGx]
    have h2 : A₀ * (1 - q) = -(p * dhv * B₀) := by linarith only [hGv]
    have hmul : A₀ * B₀ * L = A₀ * B₀ * (p * q * dhx * dhv) := by
      calc A₀ * B₀ * L = ((1 - p) * B₀) * (A₀ * (1 - q)) := by simp only [L]; ring
        _ = (-(A₀ * q * dhx)) * (-(p * dhv * B₀)) := by rw [h1, h2]
        _ = A₀ * B₀ * (p * q * dhx * dhv) := by ring
    exact (mul_right_inj' (mul_pos hA₀_pos hB₀_pos).ne').mp hmul.symm
  have hL_val : L = p * q * K ^ 2 / (Ex ^ 2 * Ev ^ 2) := by
    rw [← hL_eq]; simp only [dhx, dhv]; field_simp [hEx.ne', hEv.ne']
  have hGxv : Gxv = 2 * L := by simp only [Gxv, L]; linarith only [hL_eq]
  set Δp := (1 - p) - (K - 1) * p * hv_val
  set Δq := (1 - q) - (K - 1) * q * hx_val
  have hGxx_eq : Gxx = -(2 * q * K / Ex ^ 3) * Δp := by
    simp only [Gxx, A₀, d2hx, dhx, Δp]
    have hEx_def : Ex = 1 + (K - 1) * x₀ := rfl
    field_simp [(by positivity : Ex ≠ 0)]; rw [hEx_def]; ring
  have hGvv_eq : Gvv = -(2 * p * K / Ev ^ 3) * Δq := by
    simp only [Gvv, B₀, d2hv, dhv, Δq]
    have hEv_def : Ev = 1 + (K - 1) * v₀ := rfl
    field_simp [(by positivity : Ev ≠ 0)]; rw [hEv_def]; ring
  have hΔp_nn : 0 ≤ Δp := by
    by_contra! h
    have hpos : 0 < Gxx := by
      rw [hGxx_eq]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) h
    linarith only [hpos, hGxx]
  have hΔq_nn : 0 ≤ Δq := by
    by_contra! h
    have hpos : 0 < Gvv := by
      rw [hGvv_eq]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) h
    linarith only [hpos, hGvv]
  have hΔp_lt : Δp < 1 - p :=
    sub_lt_self _ (mul_pos (mul_pos (by linarith only [hK]) hp0) hhv_pos)
  have hΔq_lt : Δq < 1 - q :=
    sub_lt_self _ (mul_pos (mul_pos (by linarith only [hK]) hq0) hhx_pos)
  have hΔ_prod_lt : Δp * Δq < L := mul_lt_mul'' hΔp_lt hΔq_lt hΔp_nn hΔq_nn
  have hprod_eq : Gxx * Gvv = 4 * L * (Δp * Δq) / (Ex * Ev) := by
    rw [hGxx_eq, hGvv_eq, hL_val]
    field_simp [(by positivity : Ex ≠ 0), (by positivity : Ev ≠ 0)]; ring
  have hExEv : 1 < Ex * Ev := by nlinarith only [hEx, hEv]
  have hExEv_pos : 0 < Ex * Ev := by positivity
  have hstrict : Gxx * Gvv < Gxv ^ 2 := by
    rw [hprod_eq, hGxv, div_lt_iff₀ hExEv_pos]
    have h1 : 4 * L * (Δp * Δq) < 4 * L * L := mul_lt_mul_of_pos_left hΔ_prod_lt (by positivity)
    have h2 : 4 * L * L ≤ (2 * L) ^ 2 * (Ex * Ev) := by
      calc 4 * L * L = (2 * L) ^ 2 * 1 := by ring
        _ ≤ (2 * L) ^ 2 * (Ex * Ev) := mul_le_mul_of_nonneg_left hExEv.le (by positivity)
    linarith only [h1, h2]
  linarith only [hdisc, hstrict]

/-! ### Critical-product six-region analysis ($p q = d_1$) -/

private lemma region_I1_I1 {K d₁ p q x v : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (hp_half : p ≤ 1 / 2) (hq_half : q ≤ 1 / 2) (hpq : p * q = d₁)
    (hx : x ∈ Set.Icc (bellmanRootA K d₁) (bellmanRootB K d₁))
    (hv : v ∈ Set.Icc (bellmanRootA K d₁) (bellmanRootB K d₁)) (hxv : x * v ≤ d₁) :
    bellmanG K d₁ p q x v ≤ d₁ ∧ (bellmanG K d₁ p q x v = d₁ → x * v = d₁) := by
  set a := bellmanRootA K d₁; set b := bellmanRootB K d₁
  have ha_pos : 0 < a := bellmanRootA_pos hK hd_lo hd_hi
  have hab : a ≤ b := bellmanRootA_le_bellmanRootB K d₁
  have hprod : a * b = d₁ := bellmanRootA_mul_bellmanRootB hK hd_lo hd_hi
  have hd_pos : 0 < d₁ := bellmanParam_pos hK hd_lo
  have hsign : 2 * b * (a + b) - 1 < 0 := bellmanRoot_boundary_sign hK hd_lo hd_hi
  have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
  have hv_pos : 0 < v := lt_of_lt_of_le ha_pos hv.1
  set z := x * v
  have hz_lo : a ^ 2 ≤ z := by simp only [z]; nlinarith [hx.1, hv.1]
  have hG_eq : bellmanG K d₁ p q x v =
      (1 - p) * (1 - q) * z + ((1 - p) * q + p * (1 - q)) * d₁ + d₁ ^ 3 / z := by
    simp only [bellmanG, bellmanPhi_eq_div_of_mem_Icc_roots hK hd_lo hd_hi hx,
      bellmanPhi_eq_div_of_mem_Icc_roots hK hd_lo hd_hi hv, z]
    rw [← hpq]; field_simp [hx_pos.ne', hv_pos.ne']; ring
  have hHd : (1 - p) * (1 - q) * d₁ + ((1 - p) * q + p * (1 - q)) * d₁ + d₁ ^ 3 / d₁ = d₁ := by
    field_simp [hd_pos.ne']; rw [← hpq]; ring
  have hHa_val : (1 - p) * (1 - q) * a ^ 2 + ((1 - p) * q + p * (1 - q)) * d₁ +
      d₁ ^ 3 / a ^ 2 = (a + p * (b - a)) * (a + q * (b - a)) := by
    field_simp [ha_pos.ne']; rw [← hprod]
    linear_combination -a ^ 2 * b ^ 2 * (hpq.trans hprod.symm)
  have hHa_diff : d₁ - (a + p * (b - a)) * (a + q * (b - a)) =
      a * (b - a) * (1 - p - q - b * (b - a)) := by
    linear_combination -hprod - (b - a) ^ 2 * (hpq.trans hprod.symm)
  have hpq_sum : p + q ≤ 1 / 2 + 2 * a * b := by
    have : 0 ≤ (1 - 2 * p) * (1 - 2 * q) := mul_nonneg (by linarith) (by linarith)
    nlinarith [hpq, hprod]
  have hbrack_pos : 0 < 1 - p - q - b * (b - a) := by
    have : 1 - p - q - b * (b - a) ≥ 1 / 2 - a * b - b ^ 2 := by linarith only [hpq_sum]
    linarith only [this, hsign]
  have hHa_le : (1 - p) * (1 - q) * a ^ 2 + ((1 - p) * q + p * (1 - q)) * d₁ +
      d₁ ^ 3 / a ^ 2 ≤ d₁ := by
    rw [hHa_val]
    have : 0 ≤ a * (b - a) * (1 - p - q - b * (b - a)) :=
      mul_nonneg (mul_nonneg ha_pos.le (by linarith)) hbrack_pos.le
    linarith only [hHa_diff, this]
  have ⟨hle, heq_end⟩ := affine_add_div_le_and_eq (sq_pos_of_pos ha_pos) hz_lo hxv
    (by positivity : 0 < d₁ ^ 3) hHa_le hHd.le
  rw [hG_eq]
  refine ⟨hle, fun heq ↦ ?_⟩
  rcases heq_end heq with ⟨hz_a2, hHa_eq⟩ | ⟨hz_d1, _⟩
  · rw [hHa_val] at hHa_eq
    have h0 : a * (b - a) * (1 - p - q - b * (b - a)) = 0 := by linarith only [hHa_diff, hHa_eq]
    have hba0 : b - a = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hbrack_pos.ne')).resolve_left ha_pos.ne'
    have hab_eq : a = b := by linarith only [hba0]
    rw [hz_a2, ← hprod, ← hab_eq]; ring
  · exact hz_d1

private lemma endpoint_I0_I1_bounds {K d₁ p q x : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hq_half : q ≤ 1 / 2) (hpq : p * q = d₁)
    (hx : x ∈ Set.Icc 0 (bellmanRootA K d₁)) :
    (bellmanG K d₁ p q x (bellmanRootA K d₁) ≤ d₁ ∧
      (bellmanG K d₁ p q x (bellmanRootA K d₁) = d₁ → x = bellmanRootB K d₁)) ∧
    (bellmanG K d₁ p q x (bellmanRootB K d₁) ≤ d₁ ∧
      (bellmanG K d₁ p q x (bellmanRootB K d₁) = d₁ → x = bellmanRootA K d₁)) := by
  set a := bellmanRootA K d₁; set b := bellmanRootB K d₁
  have ha_pos : 0 < a := bellmanRootA_pos hK hd_lo hd_hi
  have hb_pos : 0 < b := bellmanRootB_pos hK hd_lo hd_hi
  have ha_lt : a < 1 / 2 := bellmanRootA_lt_half hK hd_lo hd_hi
  have hb_le : b ≤ 1 / 2 := bellmanRootB_le_half hK hd_lo hd_hi
  have hab : a ≤ b := bellmanRootA_le_bellmanRootB K d₁
  have hprod : a * b = d₁ := bellmanRootA_mul_bellmanRootB hK hd_lo hd_hi
  have hsum : a + b = 1 - (K - 1) * d₁ := bellmanRootA_add_bellmanRootB K d₁
  have hd_pos : 0 < d₁ := bellmanParam_pos hK hd_lo
  have hd_lt : d₁ < 1 / 4 := bellmanParam_lt_quarter hK hd_hi
  have hsign : 2 * b * (a + b) - 1 < 0 := bellmanRoot_boundary_sign hK hd_lo hd_hi
  have hp_lo : 2 * d₁ ≤ p := by
    have : 2 * p * q ≤ p := by
      calc 2 * p * q = p * (2 * q) := by ring
        _ ≤ p * 1 := mul_le_mul_of_nonneg_left (by linarith only [hq_half]) hp0.le
        _ = p := mul_one p
    linarith only [this, hpq]
  set c := 1 - a - b
  have hc_eq : c = (K - 1) * d₁ := by simp only [c]; linarith only [hsum]
  have hc_pos : 0 < c := by rw [hc_eq]; exact mul_pos (by linarith only [hK]) hd_pos
  set Dx := d₁ + c * x
  have hDx_pos : 0 < Dx := by
    simp only [Dx]; linarith only [hd_pos, mul_nonneg hc_pos.le hx.1]
  have hphi_x : bellmanPhi K d₁ x = d₁ * (1 - x) / Dx := by
    rw [bellmanPhi_eq_bellmanUpper_of_le_rootA hK hd_lo hd_hi hx, bellmanUpper_def]
    have hd_den : 0 < 1 + (K - 1) * x := bellmanUpper_denom_pos hK hx.1
    have hDx_def : Dx = d₁ * (1 + (K - 1) * x) := by simp only [Dx, hc_eq]; ring
    rw [hDx_def]; field_simp [hd_pos.ne', hd_den.ne']
  set Ra := p ^ 2 + p * (b ^ 2 - a * b - 1) + a * b
  set Rb := (1 - a) * p * (1 - p) - a * b * (1 - b)
  set p₀ := 2 * a * b
  have hp₀_eq : p₀ = 2 * d₁ := by simp only [p₀]; rw [mul_assoc, hprod]
  have hp₀_lt : p₀ < 1 / 2 := by linarith only [hp₀_eq, hd_lt]
  have hp_ge : p₀ ≤ p := by linarith only [hp₀_eq, hp_lo]
  have hRa_neg : Ra < 0 := by
    have hid : (1 / 2 - p₀) * Ra = (1 / 2 - p) * (a * b * (2 * b * (a + b) - 1)) +
        (p - p₀) * ((2 * b * (a + b) - 1) / 4) - (1 / 2 - p₀) * (p - p₀) * (1 / 2 - p) := by
      simp only [Ra, p₀]; ring
    have h1 : a * b * (2 * b * (a + b) - 1) < 0 := mul_neg_of_pos_of_neg (by positivity) hsign
    have h2 : (2 * b * (a + b) - 1) / 4 < 0 := by linarith only [hsign]
    have ht1 : (1 / 2 - p) * (a * b * (2 * b * (a + b) - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hp_half]) h1.le
    have ht2 : (p - p₀) * ((2 * b * (a + b) - 1) / 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hp_ge]) h2.le
    have ht3 : 0 ≤ (1 / 2 - p₀) * (p - p₀) * (1 / 2 - p) :=
      mul_nonneg (mul_nonneg (by linarith only [hp₀_lt]) (by linarith only [hp_ge]))
        (by linarith only [hp_half])
    have hstrict : (1 / 2 - p) * (a * b * (2 * b * (a + b) - 1)) +
        (p - p₀) * ((2 * b * (a + b) - 1) / 4) < 0 := by
      rcases eq_or_lt_of_le hp_half with hp_eq | hp_lt
      · exact add_neg_of_nonpos_of_neg ht1
          (mul_neg_of_pos_of_neg (show 0 < p - p₀ by linarith only [hp_eq, hp₀_lt]) h2)
      · exact add_neg_of_neg_of_nonpos
          (mul_neg_of_pos_of_neg (show 0 < 1 / 2 - p by linarith only [hp_lt]) h1) ht2
    have hlhs : (1 / 2 - p₀) * Ra < 0 := by linarith only [hid, hstrict, ht3]
    exact ((mul_neg_iff.mp hlhs).resolve_right fun h ↦ by linarith only [h.1, hp₀_lt]).2
  have hRb_pos : 0 < Rb := by
    have hid : (1 / 2 - p₀) * Rb = (1 / 2 - p) * (a * b * (2 * a - 1) * (2 * a * b - b - 1)) +
        (p - p₀) * ((1 - 2 * a + a * (1 - 2 * b) ^ 2) / 4) +
        (1 / 2 - p₀) * (1 - a) * (p - p₀) * (1 / 2 - p) := by simp only [Rb, p₀]; ring
    have h1 : 0 < a * b * (2 * a - 1) * (2 * a * b - b - 1) := by
      have hab1 : 2 * a * b - b - 1 < 0 := by
        have : 2 * a * b < b := by
          calc 2 * a * b = (2 * a) * b := by ring
            _ < 1 * b := mul_lt_mul_of_pos_right (by linarith only [ha_lt]) hb_pos
            _ = b := one_mul b
        linarith only [this]
      have hfac : 0 < (2 * a - 1) * (2 * a * b - b - 1) :=
        mul_pos_of_neg_of_neg (by linarith only [ha_lt]) hab1
      have : a * b * (2 * a - 1) * (2 * a * b - b - 1) =
          (a * b) * ((2 * a - 1) * (2 * a * b - b - 1)) := by ring
      rw [this]; exact mul_pos (mul_pos ha_pos hb_pos) hfac
    have h2 : 0 < (1 - 2 * a + a * (1 - 2 * b) ^ 2) / 4 := by
      linarith only [ha_lt, (by positivity : 0 ≤ a * (1 - 2 * b) ^ 2)]
    have ht1 : 0 ≤ (1 / 2 - p) * (a * b * (2 * a - 1) * (2 * a * b - b - 1)) :=
      mul_nonneg (by linarith only [hp_half]) h1.le
    have ht2 : 0 ≤ (p - p₀) * ((1 - 2 * a + a * (1 - 2 * b) ^ 2) / 4) :=
      mul_nonneg (by linarith only [hp_ge]) h2.le
    have ht3 : 0 ≤ (1 / 2 - p₀) * (1 - a) * (p - p₀) * (1 / 2 - p) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hp₀_lt]) (by linarith only [ha_lt]))
        (by linarith only [hp_ge])) (by linarith only [hp_half])
    have hstrict : 0 < (1 / 2 - p) * (a * b * (2 * a - 1) * (2 * a * b - b - 1)) +
        (p - p₀) * ((1 - 2 * a + a * (1 - 2 * b) ^ 2) / 4) := by
      rcases eq_or_lt_of_le hp_half with hp_eq | hp_lt
      · exact add_pos_of_nonneg_of_pos ht1
          (mul_pos (show 0 < p - p₀ by linarith only [hp_eq, hp₀_lt]) h2)
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (show 0 < 1 / 2 - p by linarith only [hp_lt]) h1) ht2
    have hlhs : 0 < (1 / 2 - p₀) * Rb := by linarith only [hid, hstrict, ht3]
    exact ((mul_pos_iff.mp hlhs).resolve_right fun h ↦ by linarith only [h.1, hp₀_lt]).2
  set Qa := (a - x) * b * p * (1 - b - p + a * b) + x * (a - 1) * Ra
  set Qb := (a - x) * b * p * (1 - a - p + a * b) + x * Rb
  have hQa_pos : 0 < Qa := by
    have ht1 : 0 < b * p * (1 - b - p + a * b) :=
      mul_pos (mul_pos hb_pos hp0) (by linarith only [hb_le, hp_half, hprod, hd_pos])
    have ht2 : 0 < (a - 1) * Ra := mul_pos_of_neg_of_neg (by linarith only [ha_lt]) hRa_neg
    have h1 : 0 ≤ (a - x) * (b * p * (1 - b - p + a * b)) :=
      mul_nonneg (by linarith only [hx.2]) ht1.le
    have h2 : 0 ≤ x * ((a - 1) * Ra) := mul_nonneg hx.1 ht2.le
    have hrew : Qa = (a - x) * (b * p * (1 - b - p + a * b)) + x * ((a - 1) * Ra) := by
      simp only [Qa]; ring
    rw [hrew]
    rcases eq_or_lt_of_le hx.1 with hx0 | hx_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [ha_pos, hx0]) ht1) h2
    · exact add_pos_of_nonneg_of_pos h1 (mul_pos hx_pos ht2)
  have hQb_pos : 0 < Qb := by
    have ht1 : 0 < b * p * (1 - a - p + a * b) :=
      mul_pos (mul_pos hb_pos hp0) (by linarith only [ha_lt, hp_half, hprod, hd_pos])
    have h1 : 0 ≤ (a - x) * (b * p * (1 - a - p + a * b)) :=
      mul_nonneg (by linarith only [hx.2]) ht1.le
    have h2 : 0 ≤ x * Rb := mul_nonneg hx.1 hRb_pos.le
    have hrew : Qb = (a - x) * (b * p * (1 - a - p + a * b)) + x * Rb := by simp only [Qb]; ring
    rw [hrew]
    rcases eq_or_lt_of_le hx.1 with hx0 | hx_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [ha_pos, hx0]) ht1) h2
    · exact add_pos_of_nonneg_of_pos h1 (mul_pos hx_pos hRb_pos)
  have hphi_a : bellmanPhi K d₁ a = b := bellmanPhi_bellmanRootA hK hd_lo hd_hi
  have hphi_b : bellmanPhi K d₁ b = a := bellmanPhi_bellmanRootB hK hd_lo hd_hi
  have hGa_id : p * Dx * (d₁ - bellmanG K d₁ p q x a) = a * (b - x) * Qa := by
    simp only [bellmanG, hphi_a, hphi_x]; field_simp [hDx_pos.ne']
    simp only [Dx, c, Qa, Ra]; rw [← hprod]
    linear_combination
      -((1 - p) * x + p * b) * (-a * (a * b + (1 - a - b) * x) + a * b * (1 - x)) *
        (hpq.trans hprod.symm)
  have hGb_id : p * Dx * (d₁ - bellmanG K d₁ p q x b) = b * (a - x) * Qb := by
    simp only [bellmanG, hphi_b, hphi_x]; field_simp [hDx_pos.ne']
    simp only [Dx, c, Qb, Rb]; rw [← hprod]
    linear_combination
      -((1 - p) * x + p * a) * (-b * (a * b + (1 - a - b) * x) + a * b * (1 - x)) *
        (hpq.trans hprod.symm)
  have hpDx_pos : 0 < p * Dx := mul_pos hp0 hDx_pos
  constructor
  · have hrhs : 0 ≤ a * (b - x) * Qa :=
      mul_nonneg (mul_nonneg ha_pos.le (by linarith only [hx.2, hab])) hQa_pos.le
    refine ⟨by nlinarith only [hGa_id, hpDx_pos, hrhs], fun heq ↦ ?_⟩
    rw [heq, sub_self, mul_zero] at hGa_id
    have hba : b - x = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hGa_id.symm).resolve_right hQa_pos.ne')).resolve_left
        ha_pos.ne'
    linarith only [hba]
  · have hrhs : 0 ≤ b * (a - x) * Qb :=
      mul_nonneg (mul_nonneg hb_pos.le (by linarith only [hx.2])) hQb_pos.le
    refine ⟨by nlinarith only [hGb_id, hpDx_pos, hrhs], fun heq ↦ ?_⟩
    rw [heq, sub_self, mul_zero] at hGb_id
    have hax : a - x = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hGb_id.symm).resolve_right hQb_pos.ne')).resolve_left
        hb_pos.ne'
    linarith only [hax]

private lemma region_I0_I1 {K d₁ p q x v : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hq0 : 0 < q) (hq_half : q ≤ 1 / 2) (hpq : p * q = d₁)
    (hx : x ∈ Set.Icc 0 (bellmanRootA K d₁))
    (hv : v ∈ Set.Icc (bellmanRootA K d₁) (bellmanRootB K d₁)) :
    bellmanG K d₁ p q x v ≤ d₁ ∧
      (bellmanG K d₁ p q x v = d₁ →
        x ∈ Set.Icc (bellmanRootA K d₁) (bellmanRootB K d₁) ∧
          v ∈ Set.Icc (bellmanRootA K d₁) (bellmanRootB K d₁) ∧ x * v = d₁) := by
  set a := bellmanRootA K d₁; set b := bellmanRootB K d₁
  have ha_pos : 0 < a := bellmanRootA_pos hK hd_lo hd_hi
  have ha_lt : a < 1 / 2 := bellmanRootA_lt_half hK hd_lo hd_hi
  have hab : a ≤ b := bellmanRootA_le_bellmanRootB K d₁
  have hprod : a * b = d₁ := bellmanRootA_mul_bellmanRootB hK hd_lo hd_hi
  have hd_pos : 0 < d₁ := bellmanParam_pos hK hd_lo
  have hhx_pos : 0 < bellmanPhi K d₁ x := by
    rw [bellmanPhi_eq_bellmanUpper_of_le_rootA hK hd_lo hd_hi hx]
    exact bellmanUpper_pos hK hx.1 (by linarith [hx.2])
  let α := (1 - p) * (1 - q) * x
  let β := (1 - p) * x * q * bellmanPhi K d₁ x + p * (1 - q) * d₁
  let γ := p * q * d₁ * bellmanPhi K d₁ x
  have hγ_pos : 0 < γ := by positivity
  have hG_form : ∀ w ∈ Set.Icc a b, bellmanG K d₁ p q x w = α * w + β + γ / w := by
    intro w hw
    have hw_pos : 0 < w := lt_of_lt_of_le ha_pos hw.1
    simp only [bellmanG, bellmanPhi_eq_div_of_mem_Icc_roots hK hd_lo hd_hi hw, α, β, γ]
    field_simp [hw_pos.ne']; ring
  have ⟨⟨ha_le, ha_eq⟩, ⟨hb_le, hb_eq⟩⟩ :=
    endpoint_I0_I1_bounds hK hd_lo hd_hi hp0 hp_half hq_half hpq hx
  rw [hG_form a ⟨le_rfl, hab⟩] at ha_le ha_eq
  rw [hG_form b ⟨hab, le_rfl⟩] at hb_le hb_eq
  have ⟨hle, heq_end⟩ := affine_add_div_le_and_eq ha_pos hv.1 hv.2 hγ_pos ha_le hb_le
  rw [hG_form v hv]
  refine ⟨hle, fun heq ↦ ?_⟩
  rcases heq_end heq with ⟨hv_a, hGa_eq⟩ | ⟨hv_b, hGb_eq⟩
  · have hxb : x = b := ha_eq hGa_eq
    have hxa : x = a := le_antisymm hx.2 (hxb ▸ hab)
    exact ⟨⟨by linarith, by linarith⟩, hv, by rw [hxb, hv_a, mul_comm, hprod]⟩
  · have hxa : x = a := hb_eq hGb_eq
    exact ⟨⟨by linarith, by linarith⟩, hv, by rw [hxa, hv_b, hprod]⟩

private lemma axis_v_zero_bound {K d₁ p q x : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hq_half : q ≤ 1 / 2)
    (hpq : p * q = d₁) (hx0 : 0 ≤ x) :
    bellmanGRat K p q x 0 ≤ d₁ ∧ (bellmanGRat K p q x 0 = d₁ → x = 0) := by
  set a := bellmanRootA K d₁; set b := bellmanRootB K d₁
  have ha_lt : a < 1 / 2 := bellmanRootA_lt_half hK hd_lo hd_hi
  have hb_le : b ≤ 1 / 2 := bellmanRootB_le_half hK hd_lo hd_hi
  have hsum : a + b = 1 - (K - 1) * d₁ := bellmanRootA_add_bellmanRootB K d₁
  have hprod : a * b = d₁ := bellmanRootA_mul_bellmanRootB hK hd_lo hd_hi
  have hd_pos : 0 < d₁ := bellmanParam_pos hK hd_lo
  have hden : 0 < 1 + (K - 1) * x := bellmanUpper_denom_pos hK hx0
  set c := (K - 1) * d₁
  have hc_sum : c = 1 - a - b := by simp only [c]; linarith
  have hid : p * (1 + (K - 1) * x) * (d₁ - bellmanGRat K p q x 0) =
      x * (p * c - d₁ * (1 - 2 * p) + d₁ * (1 - p) * x) := by
    simp only [bellmanGRat, bellmanUpper_def, c]; field_simp [hden.ne']
    linear_combination -((1 - p) * x + p) * (1 - x) * hpq
  have hc_ge : 1 / 2 - 2 * d₁ ≤ c := by
    nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - a by linarith) (show 0 ≤ 1 / 2 - b by linarith),
      hc_sum, hprod]
  have hpc_ge : d₁ * (1 - 2 * p) ≤ p * c := by
    have : q * (1 - 2 * p) ≤ c := by nlinarith [hpq]
    have : p * (q * (1 - 2 * p)) ≤ p * c := mul_le_mul_of_nonneg_left this hp0.le
    nlinarith [hpq]
  have hp_den : 0 < p * (1 + (K - 1) * x) := mul_pos hp0 hden
  have hterm_nn : 0 ≤ p * c - d₁ * (1 - 2 * p) + d₁ * (1 - p) * x := by
    linarith [mul_nonneg (mul_nonneg hd_pos.le (show 0 ≤ 1 - p by linarith)) hx0]
  refine ⟨by nlinarith [mul_nonneg hx0 hterm_nn], fun heq ↦ ?_⟩
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rfl
  · exfalso; rw [heq, sub_self, mul_zero] at hid
    have hpos_term : 0 < d₁ * (1 - p) * x := mul_pos (mul_pos hd_pos (by linarith)) hx_pos
    nlinarith

private lemma bellmanGRat_continuousOn {K : ℝ} (hK : 1 < K) (p q : ℝ)
    {S : Set (ℝ × ℝ)} (hS : ∀ z ∈ S, 0 ≤ z.1 ∧ 0 ≤ z.2) :
    ContinuousOn (fun z : ℝ × ℝ ↦ bellmanGRat K p q z.1 z.2) S := by
  have hbu1 : ContinuousOn (fun z : ℝ × ℝ ↦ bellmanUpper K z.1) S := by
    have hEq : (fun z : ℝ × ℝ ↦ bellmanUpper K z.1) =
        fun z ↦ (1 - z.1) / (1 + (K - 1) * z.1) := by ext z; rw [bellmanUpper_def]
    rw [hEq]
    exact (continuousOn_const.sub continuous_fst.continuousOn).div
      (continuousOn_const.add (continuousOn_const.mul continuous_fst.continuousOn))
      fun z hz ↦ (bellmanUpper_denom_pos hK (hS z hz).1).ne'
  have hbu2 : ContinuousOn (fun z : ℝ × ℝ ↦ bellmanUpper K z.2) S := by
    have hEq : (fun z : ℝ × ℝ ↦ bellmanUpper K z.2) =
        fun z ↦ (1 - z.2) / (1 + (K - 1) * z.2) := by ext z; rw [bellmanUpper_def]
    rw [hEq]
    exact (continuousOn_const.sub continuous_snd.continuousOn).div
      (continuousOn_const.add (continuousOn_const.mul continuous_snd.continuousOn))
      fun z hz ↦ (bellmanUpper_denom_pos hK (hS z hz).2).ne'
  exact ((continuousOn_const.mul continuous_fst.continuousOn).add
      (continuousOn_const.mul hbu2)).mul
    ((continuousOn_const.mul continuous_snd.continuousOn).add
      (continuousOn_const.mul hbu1))

private lemma region_I0_I0 {K d₁ p q x v : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hq0 : 0 < q) (hq_half : q ≤ 1 / 2) (hpq : p * q = d₁)
    (hx : x ∈ Set.Icc 0 (bellmanRootA K d₁)) (hv : v ∈ Set.Icc 0 (bellmanRootA K d₁)) :
    bellmanG K d₁ p q x v ≤ d₁ ∧
      (bellmanG K d₁ p q x v = d₁ →
        (x = 0 ∧ v = 0) ∨
          (x ∈ Set.Icc (bellmanRootA K d₁) (bellmanRootB K d₁) ∧
            v ∈ Set.Icc (bellmanRootA K d₁) (bellmanRootB K d₁) ∧ x * v = d₁)) := by
  set a := bellmanRootA K d₁; set b := bellmanRootB K d₁
  have ha_pos : 0 < a := bellmanRootA_pos hK hd_lo hd_hi
  have ha_lt : a < 1 / 2 := bellmanRootA_lt_half hK hd_lo hd_hi
  have hab : a ≤ b := bellmanRootA_le_bellmanRootB K d₁
  let S : Set (ℝ × ℝ) := Set.Icc 0 a ×ˢ Set.Icc 0 a
  let f : ℝ × ℝ → ℝ := fun z ↦ bellmanGRat K p q z.1 z.2
  have hf_eq : ∀ z ∈ S, bellmanG K d₁ p q z.1 z.2 = f z := by
    intro z hz
    simp only [bellmanG, f, bellmanGRat,
      bellmanPhi_eq_bellmanUpper_of_le_rootA hK hd_lo hd_hi hz.1,
      bellmanPhi_eq_bellmanUpper_of_le_rootA hK hd_lo hd_hi hz.2]
  have hbdry : ∀ z ∈ S, (z.1 = 0 ∨ z.1 = a ∨ z.2 = 0 ∨ z.2 = a) →
      f z ≤ d₁ ∧ (f z = d₁ → (z.1 = 0 ∧ z.2 = 0) ∨
        (z.1 ∈ Set.Icc a b ∧ z.2 ∈ Set.Icc a b ∧ z.1 * z.2 = d₁)) := by
    intro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩ hb_or
    dsimp only at hb_or ⊢
    rcases hb_or with rfl | rfl | rfl | rfl
    · have h0 := axis_v_zero_bound hK hd_lo hd_hi hq0 hq_half hp_half
        (by rw [mul_comm, hpq]) hz₂.1
      rw [← bellmanGRat_symm] at h0; exact ⟨h0.1, fun heq ↦ Or.inl ⟨rfl, h0.2 heq⟩⟩
    · have hsym := region_I0_I1 hK hd_lo hd_hi hq0 hq_half hp0 hp_half
        (by rw [mul_comm, hpq]) hz₂ ⟨le_rfl, hab⟩
      rw [← bellmanG_symm, hf_eq (a, z₂) ⟨⟨ha_pos.le, le_rfl⟩, hz₂⟩] at hsym
      exact ⟨hsym.1, fun heq ↦ by
        obtain ⟨h1, h2, h3⟩ := hsym.2 heq; exact Or.inr ⟨h2, h1, by rw [mul_comm, h3]⟩⟩
    · have h0 := axis_v_zero_bound hK hd_lo hd_hi hp0 hp_half hq_half hpq hz₁.1
      exact ⟨h0.1, fun heq ↦ Or.inl ⟨h0.2 heq, rfl⟩⟩
    · have htop := region_I0_I1 hK hd_lo hd_hi hp0 hp_half hq0 hq_half hpq hz₁ ⟨le_rfl, hab⟩
      rw [hf_eq (z₁, a) ⟨hz₁, ⟨ha_pos.le, le_rfl⟩⟩] at htop
      exact ⟨htop.1, fun heq ↦ Or.inr (htop.2 heq)⟩
  have hno_int : ∀ z ∈ S, IsMaxOn f S z → z.1 = 0 ∨ z.1 = a ∨ z.2 = 0 ∨ z.2 = a := by
    intro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩ hmax
    dsimp only; by_contra hnot; push Not at hnot
    obtain ⟨hn0₁, hna₁, hn0₂, hna₂⟩ := hnot
    have hz₁_pos : 0 < z₁ := lt_of_le_of_ne hz₁.1 hn0₁.symm
    have hz₁_lt : z₁ < a := lt_of_le_of_ne hz₁.2 hna₁
    have hz₂_pos : 0 < z₂ := lt_of_le_of_ne hz₂.1 hn0₂.symm
    have hz₂_lt : z₂ < a := lt_of_le_of_ne hz₂.2 hna₂
    have hnhds : S ∈ 𝓝 (z₁, z₂) := Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hz₁_pos, hz₁_lt⟩, ⟨hz₂_pos, hz₂_lt⟩⟩)
      fun w hw ↦ ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩
    exact not_isLocalMax_bellmanGRat hK hp0 (by linarith) hq0 (by linarith)
      hz₁_pos (by linarith) hz₂_pos (by linarith) (hmax.isLocalMax hnhds)
  have hcpt : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hne : S.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, ha_pos.le⟩, ⟨le_rfl, ha_pos.le⟩⟩⟩
  have hcont : ContinuousOn f S := bellmanGRat_continuousOn hK p q fun z hz ↦ ⟨hz.1.1, hz.2.1⟩
  obtain ⟨z_max, hz_max_mem, hz_max⟩ := hcpt.exists_isMaxOn hne hcont
  have hmax_le : f z_max ≤ d₁ := (hbdry z_max hz_max_mem (hno_int z_max hz_max_mem hz_max)).1
  have hall_le : ∀ w ∈ S, f w ≤ d₁ := fun w hw ↦ (hz_max hw).trans hmax_le
  have hxv_mem : (x, v) ∈ S := ⟨hx, hv⟩
  rw [hf_eq (x, v) hxv_mem]
  refine ⟨hall_le (x, v) hxv_mem, fun heq ↦ ?_⟩
  have hmax_xv : IsMaxOn f S (x, v) := fun w hw ↦ (hall_le w hw).trans_eq heq.symm
  exact (hbdry (x, v) hxv_mem (hno_int (x, v) hxv_mem hmax_xv)).2 heq

private lemma region_I0_I2 {K d₁ p q x v : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hq0 : 0 < q) (hq_half : q ≤ 1 / 2) (hpq : p * q = d₁)
    (hx : x ∈ Set.Icc 0 (bellmanRootA K d₁)) (hv : v ∈ Set.Icc (bellmanRootB K d₁) 1)
    (hv_le : v ≤ bellmanUpper K x) :
    bellmanG K d₁ p q x v ≤ d₁ ∧
      (bellmanG K d₁ p q x v = d₁ →
        (x = 0 ∧ v = 0) ∨
          (x ∈ Set.Icc (bellmanRootA K d₁) (bellmanRootB K d₁) ∧
            v ∈ Set.Icc (bellmanRootA K d₁) (bellmanRootB K d₁) ∧ x * v = d₁)) := by
  set a := bellmanRootA K d₁; set b := bellmanRootB K d₁
  have ha_pos : 0 < a := bellmanRootA_pos hK hd_lo hd_hi
  have hb_pos : 0 < b := bellmanRootB_pos hK hd_lo hd_hi
  have ha_lt : a < 1 / 2 := bellmanRootA_lt_half hK hd_lo hd_hi
  have hb_le : b ≤ 1 / 2 := bellmanRootB_le_half hK hd_lo hd_hi
  have hab : a ≤ b := bellmanRootA_le_bellmanRootB K d₁
  have hprod : a * b = d₁ := bellmanRootA_mul_bellmanRootB hK hd_lo hd_hi
  let S : Set (ℝ × ℝ) := (Set.Icc 0 a ×ˢ Set.Icc b 1) ∩
    {z : ℝ × ℝ | z.2 * (1 + (K - 1) * z.1) ≤ 1 - z.1}
  let f : ℝ × ℝ → ℝ := fun z ↦ bellmanGRat K p q z.1 z.2
  have hS_iff : ∀ z : ℝ × ℝ, z ∈ S ↔
      z.1 ∈ Set.Icc 0 a ∧ z.2 ∈ Set.Icc b 1 ∧ z.2 ≤ bellmanUpper K z.1 := by
    intro z
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, ?_⟩⟩
    · rw [bellmanUpper_def, le_div_iff₀ (bellmanUpper_denom_pos hK h1.1)]; exact h3
    · rw [bellmanUpper_def, le_div_iff₀ (bellmanUpper_denom_pos hK h1.1)] at h3; exact h3
  have hf_eq : ∀ z ∈ S, bellmanG K d₁ p q z.1 z.2 = f z := by
    intro z hz
    obtain ⟨hz1, hz2, _⟩ := (hS_iff z).mp hz
    simp only [bellmanG, f, bellmanGRat,
      bellmanPhi_eq_bellmanUpper_of_le_rootA hK hd_lo hd_hi hz1,
      bellmanPhi_eq_bellmanUpper_of_rootB_le hK hd_lo hd_hi hz2]
  have hbdry : ∀ z ∈ S, (z.1 = 0 ∨ z.2 = b ∨ z.2 = bellmanUpper K z.1) →
      f z ≤ d₁ ∧ (f z = d₁ → (z.1 = 0 ∧ z.2 = 0) ∨
        (z.1 ∈ Set.Icc a b ∧ z.2 ∈ Set.Icc a b ∧ z.1 * z.2 = d₁)) := by
    intro ⟨z₁, z₂⟩ hz hb_or
    obtain ⟨hz₁, hz₂, hz_le⟩ := (hS_iff (z₁, z₂)).mp hz
    dsimp only at hz₁ hz₂ hz_le hb_or ⊢
    rcases hb_or with rfl | rfl | hcurv
    · have h0 := axis_v_zero_bound hK hd_lo hd_hi hq0 hq_half hp_half
        (by rw [mul_comm, hpq]) (le_trans hb_pos.le hz₂.1)
      rw [← bellmanGRat_symm] at h0
      exact ⟨h0.1, fun heq ↦ by exfalso; linarith [h0.2 heq, hz₂.1]⟩
    · have hbot := region_I0_I1 hK hd_lo hd_hi hp0 hp_half hq0 hq_half hpq hz₁ ⟨hab, le_rfl⟩
      rw [hf_eq (z₁, b) hz] at hbot; exact ⟨hbot.1, fun heq ↦ Or.inr (hbot.2 heq)⟩
    · have hz₁_Icc : z₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hz₁.1, by linarith [hz₁.2]⟩
      have hinv : bellmanUpper K z₂ = z₁ := by rw [hcurv, bellmanUpper_involutive hK hz₁_Icc]
      have hfz : f (z₁, z₂) = z₁ * bellmanUpper K z₁ := by
        simp only [f, bellmanGRat, hinv, ← hcurv]; ring
      have hsub := d1_sub_mul_bellmanUpper hK hd_lo hd_hi hz₁.1
      have hden_pos : 0 < 1 + (K - 1) * z₁ := bellmanUpper_denom_pos hK hz₁.1
      have hdiv_nn : 0 ≤ (z₁ - a) * (z₁ - b) / (1 + (K - 1) * z₁) :=
        div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [hz₁.2]) (by linarith [hz₁.2]))
          hden_pos.le
      rw [hfz]
      refine ⟨by linarith, fun heq ↦ ?_⟩
      rw [heq, sub_self] at hsub
      have hnum_zero : (z₁ - a) * (z₁ - b) = 0 :=
        (div_eq_zero_iff.mp hsub.symm).resolve_right hden_pos.ne'
      have hz₁_a : z₁ = a := by rcases mul_eq_zero.mp hnum_zero with h1 | h2 <;> linarith [hz₁.2]
      have hz₂_b : z₂ = b := by rw [hcurv, hz₁_a, bellmanUpper_bellmanRootA hK hd_lo hd_hi]
      exact Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        by rw [hz₁_a, hz₂_b, hprod]⟩
  have hno_int : ∀ z ∈ S, IsMaxOn f S z →
      z.1 = 0 ∨ z.2 = b ∨ z.2 = bellmanUpper K z.1 := by
    intro ⟨z₁, z₂⟩ hz hmax
    obtain ⟨hz₁, hz₂, hz_le⟩ := (hS_iff (z₁, z₂)).mp hz
    dsimp only at hz₁ hz₂ hz_le ⊢
    by_contra hnot; push Not at hnot
    obtain ⟨hn0, hnb, hncurv⟩ := hnot
    have hz₁_pos : 0 < z₁ := lt_of_le_of_ne hz₁.1 hn0.symm
    have hz₂_gt : b < z₂ := lt_of_le_of_ne hz₂.1 hnb.symm
    have hz_lt : z₂ < bellmanUpper K z₁ := lt_of_le_of_ne hz_le hncurv
    have hz₁_lt_a : z₁ < a := by
      refine lt_of_le_of_ne hz₁.2 fun hza ↦ ?_
      rw [hza, bellmanUpper_bellmanRootA hK hd_lo hd_hi] at hz_lt; linarith
    have hz₂_lt_one : z₂ < 1 := by
      have hbu_lt : bellmanUpper K z₁ < bellmanUpper K 0 :=
        bellmanUpper_strictAntiOn hK le_rfl hz₁.1 hz₁_pos
      rw [bellmanUpper_zero] at hbu_lt; linarith
    let U : Set (ℝ × ℝ) := (Set.Ioo 0 a ×ˢ Set.Ioo b 1) ∩
      {w : ℝ × ℝ | w.2 * (1 + (K - 1) * w.1) < 1 - w.1}
    have hU_open : IsOpen U :=
      (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt (by fun_prop) (by fun_prop))
    have hz_mem_U : (z₁, z₂) ∈ U := by
      refine ⟨⟨⟨hz₁_pos, hz₁_lt_a⟩, ⟨hz₂_gt, hz₂_lt_one⟩⟩, ?_⟩
      rw [bellmanUpper_def, lt_div_iff₀ (bellmanUpper_denom_pos hK hz₁.1)] at hz_lt; exact hz_lt
    have hU_sub : U ⊆ S := fun w hw ↦
      ⟨⟨⟨hw.1.1.1.le, hw.1.1.2.le⟩, ⟨hw.1.2.1.le, hw.1.2.2.le⟩⟩,
        show w.2 * (1 + (K - 1) * w.1) ≤ 1 - w.1 from hw.2.le⟩
    exact not_isLocalMax_bellmanGRat hK hp0 (by linarith) hq0 (by linarith)
      hz₁_pos (by linarith) (lt_trans hb_pos hz₂_gt) hz₂_lt_one
      (hmax.isLocalMax (Filter.mem_of_superset (hU_open.mem_nhds hz_mem_U) hU_sub))
  have hcpt : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have hne : S.Nonempty := ⟨(a, b), (hS_iff (a, b)).mpr
    ⟨⟨ha_pos.le, le_rfl⟩, ⟨le_rfl, by linarith⟩,
      (bellmanUpper_bellmanRootA hK hd_lo hd_hi).symm.le⟩⟩
  have hcont : ContinuousOn f S :=
    bellmanGRat_continuousOn hK p q fun z hz ↦ ⟨hz.1.1.1, le_trans hb_pos.le hz.1.2.1⟩
  obtain ⟨z_max, hz_max_mem, hz_max⟩ := hcpt.exists_isMaxOn hne hcont
  have hmax_le : f z_max ≤ d₁ := (hbdry z_max hz_max_mem (hno_int z_max hz_max_mem hz_max)).1
  have hall_le : ∀ w ∈ S, f w ≤ d₁ := fun w hw ↦ (hz_max hw).trans hmax_le
  have hxv_mem : (x, v) ∈ S := (hS_iff (x, v)).mpr ⟨hx, hv, hv_le⟩
  rw [hf_eq (x, v) hxv_mem]
  refine ⟨hall_le (x, v) hxv_mem, fun heq ↦ ?_⟩
  have hmax_xv : IsMaxOn f S (x, v) := fun w hw ↦ (hall_le w hw).trans_eq heq.symm
  exact (hbdry (x, v) hxv_mem (hno_int (x, v) hxv_mem hmax_xv)).2 heq

private lemma bellmanG_le_and_eq_of_mul_eq {K d₁ p q x v : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hq0 : 0 < q) (hq_half : q ≤ 1 / 2) (hpq : p * q = d₁)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (hv_le : v ≤ bellmanPhi K d₁ x) :
    bellmanG K d₁ p q x v ≤ d₁ ∧
      (bellmanG K d₁ p q x v = d₁ →
        (x = 0 ∧ v = 0) ∨
          (x ∈ Set.Icc (bellmanRootA K d₁) (bellmanRootB K d₁) ∧
            v ∈ Set.Icc (bellmanRootA K d₁) (bellmanRootB K d₁) ∧ x * v = d₁)) := by
  set a := bellmanRootA K d₁; set b := bellmanRootB K d₁
  have ha_pos : 0 < a := bellmanRootA_pos hK hd_lo hd_hi
  have hab : a ≤ b := bellmanRootA_le_bellmanRootB K d₁
  have hprod : a * b = d₁ := bellmanRootA_mul_bellmanRootB hK hd_lo hd_hi
  have hd_pos : 0 < d₁ := bellmanParam_pos hK hd_lo
  have hqp : q * p = d₁ := by rw [mul_comm, hpq]
  have hx_le_phi : x ≤ bellmanPhi K d₁ v := by
    calc x = bellmanPhi K d₁ (bellmanPhi K d₁ x) :=
          (bellmanPhi_involutive hK hd_lo hd_hi hx).symm
      _ ≤ bellmanPhi K d₁ v :=
          bellmanPhi_antitoneOn hK hd_lo hv (bellmanPhi_mem_Icc hK hd_lo hx) hv_le
  by_cases hxa : x ≤ a
  · by_cases hva : v ≤ a
    · exact region_I0_I0 hK hd_lo hd_hi hp0 hp_half hq0 hq_half hpq ⟨hx.1, hxa⟩ ⟨hv.1, hva⟩
    · push Not at hva
      by_cases hvb : v ≤ b
      · have hres := region_I0_I1 hK hd_lo hd_hi hp0 hp_half hq0 hq_half hpq
          ⟨hx.1, hxa⟩ ⟨hva.le, hvb⟩
        exact ⟨hres.1, fun heq ↦ Or.inr (hres.2 heq)⟩
      · push Not at hvb
        rw [bellmanPhi_eq_bellmanUpper_of_le_rootA hK hd_lo hd_hi ⟨hx.1, hxa⟩] at hv_le
        exact region_I0_I2 hK hd_lo hd_hi hp0 hp_half hq0 hq_half hpq
          ⟨hx.1, hxa⟩ ⟨hvb.le, hv.2⟩ hv_le
  · push Not at hxa
    by_cases hxb : x ≤ b
    · have hx_pos : 0 < x := lt_trans ha_pos hxa
      rw [bellmanPhi_eq_div_of_mem_Icc_roots hK hd_lo hd_hi ⟨hxa.le, hxb⟩] at hv_le
      have hxv : x * v ≤ d₁ := by rw [mul_comm]; exact (le_div_iff₀ hx_pos).mp hv_le
      have hvb : v ≤ b := by
        calc v ≤ d₁ / x := hv_le
          _ ≤ d₁ / a := div_le_div_of_nonneg_left hd_pos.le ha_pos hxa.le
          _ = b := by rw [← hprod, mul_div_cancel_left₀ b ha_pos.ne']
      by_cases hva : v ≤ a
      · have hsym := region_I0_I1 hK hd_lo hd_hi hq0 hq_half hp0 hp_half hqp
          ⟨hv.1, hva⟩ ⟨hxa.le, hxb⟩
        rw [← bellmanG_symm] at hsym
        exact ⟨hsym.1, fun heq ↦ by
          obtain ⟨h1, h2, h3⟩ := hsym.2 heq; exact Or.inr ⟨h2, h1, by rw [mul_comm, h3]⟩⟩
      · push Not at hva
        have hres := region_I1_I1 hK hd_lo hd_hi hp_half hq_half hpq
          ⟨hxa.le, hxb⟩ ⟨hva.le, hvb⟩ hxv
        exact ⟨hres.1, fun heq ↦ Or.inr ⟨⟨hxa.le, hxb⟩, ⟨hva.le, hvb⟩, hres.2 heq⟩⟩
    · push Not at hxb
      rw [bellmanPhi_eq_bellmanUpper_of_rootB_le hK hd_lo hd_hi ⟨hxb.le, hx.2⟩] at hv_le
      have hva : v ≤ a := by
        calc v ≤ bellmanUpper K x := hv_le
          _ ≤ bellmanUpper K b := bellmanUpper_antitoneOn hK
              ⟨(lt_of_lt_of_le ha_pos hab).le, (bellmanRootB_le_half hK hd_lo hd_hi).trans
                (by norm_num)⟩ hx hxb.le
          _ = a := bellmanUpper_bellmanRootB hK hd_lo hd_hi
      rw [bellmanPhi_eq_bellmanUpper_of_le_rootA hK hd_lo hd_hi ⟨hv.1, hva⟩] at hx_le_phi
      have hsym := region_I0_I2 hK hd_lo hd_hi hq0 hq_half hp0 hp_half hqp
        ⟨hv.1, hva⟩ ⟨hxb.le, hx.2⟩ hx_le_phi
      rw [← bellmanG_symm] at hsym
      exact ⟨hsym.1, fun heq ↦ by
        rcases hsym.2 heq with ⟨hv0, hx0⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨hx0, hv0⟩
        · exact Or.inr ⟨h2, h1, by rw [mul_comm, h3]⟩⟩

/-! ### Parameter reduction, sharp two-section inequality, and equality characterization -/

private lemma le_bellmanPhi_of_mul_le {K d₁ t w : ℝ} (ht : 0 ≤ t)
    (htw : t * w ≤ d₁) (hw : w ≤ bellmanUpper K t) :
    w ≤ bellmanPhi K d₁ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using hw
  · rw [bellmanPhi_of_pos ht_pos]; exact le_min hw ((le_div_iff₀' ht_pos).mpr htw)

private lemma exists_saturated_pq {K d₁ p q : ℝ} (hK : 1 < K)
    (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) (hp_half : p ≤ 1 / 2) (hq_half : q ≤ 1 / 2)
    (hpq_le : p * q ≤ d₁) :
    ∃ p' q' : ℝ, p ≤ p' ∧ p' ≤ 1 / 2 ∧ q ≤ q' ∧ q' ≤ 1 / 2 ∧ p' * q' = d₁ := by
  have hd_lt : d₁ < 1 / 4 := bellmanParam_lt_quarter hK hd_hi
  let g : ℝ → ℝ := fun t ↦ (p + t * (1 / 2 - p)) * (q + t * (1 / 2 - q))
  have hg_cont : Continuous g := by fun_prop
  have hd_mem : d₁ ∈ Set.Icc (g 0) (g 1) := by
    refine ⟨by simpa [g] using hpq_le, ?_⟩
    have hg1 : g 1 = 1 / 4 := by simp only [g]; ring
    linarith
  obtain ⟨t₀, ht₀, hgt₀⟩ := intermediate_value_Icc (zero_le_one' ℝ) hg_cont.continuousOn hd_mem
  refine ⟨p + t₀ * (1 / 2 - p), q + t₀ * (1 / 2 - q), ?_, ?_, ?_, ?_, hgt₀⟩ <;>
    nlinarith [ht₀.1, ht₀.2]

private lemma bellmanG_mono_pq {K d₁ p p' q q' x v : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hp0 : 0 ≤ p) (hpp' : p ≤ p') (hp'1 : p' ≤ 1)
    (hq0 : 0 ≤ q) (hqq' : q ≤ q') (hq'1 : q' ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hx_le : x ≤ bellmanPhi K d₁ v) (hv_le : v ≤ bellmanPhi K d₁ x) :
    bellmanG K d₁ p q x v ≤ bellmanG K d₁ p' q' x v := by
  have hphi_x : 0 ≤ bellmanPhi K d₁ x := (bellmanPhi_mem_Icc hK hd_lo hx).1
  have hphi_v : 0 ≤ bellmanPhi K d₁ v := (bellmanPhi_mem_Icc hK hd_lo hv).1
  have hA : (1 - p) * x + p * bellmanPhi K d₁ v ≤ (1 - p') * x + p' * bellmanPhi K d₁ v := by
    linarith only [mul_nonneg (show 0 ≤ p' - p by linarith only [hpp'])
      (show 0 ≤ bellmanPhi K d₁ v - x by linarith only [hx_le])]
  have hB : (1 - q) * v + q * bellmanPhi K d₁ x ≤ (1 - q') * v + q' * bellmanPhi K d₁ x := by
    linarith only [mul_nonneg (show 0 ≤ q' - q by linarith only [hqq'])
      (show 0 ≤ bellmanPhi K d₁ x - v by linarith only [hv_le])]
  have hA' : 0 ≤ (1 - p') * x + p' * bellmanPhi K d₁ v :=
    add_nonneg (mul_nonneg (by linarith only [hp'1]) hx.1) (mul_nonneg (hp0.trans hpp') hphi_v)
  have hB0 : 0 ≤ (1 - q) * v + q * bellmanPhi K d₁ x :=
    add_nonneg (mul_nonneg (by linarith only [hqq', hq'1]) hv.1) (mul_nonneg hq0 hphi_x)
  exact mul_le_mul hA hB hB0 hA'

/-- Sharp two-section inequality: under $K > 1$,
$\frac{1}{2(K+1)} \le d_1 \le \frac{1}{(1 + \sqrt{K})^2}$, $0 \le x \le y \le 1$,
$0 \le v \le u \le 1$, $x u \le d_1$, $y v \le d_1$, $u \le h_K(x)$, $v \le h_K(y)$,
and $0 < p, q \le 1 / 2$, one has $((1 - p) x + p y)(q u + (1 - q) v) \le \max\{d_1, p q\}$. -/
theorem bellman_two_section_le {K d₁ x y u v p q : ℝ}
    (hK : 1 < K) (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) (hv0 : 0 ≤ v) (hvu : v ≤ u) (hu1 : u ≤ 1)
    (hxu : x * u ≤ d₁) (hyv : y * v ≤ d₁)
    (hu_le : u ≤ bellmanUpper K x) (hv_le : v ≤ bellmanUpper K y)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hq0 : 0 < q) (hq_half : q ≤ 1 / 2) :
    ((1 - p) * x + p * y) * (q * u + (1 - q) * v) ≤ max d₁ (p * q) := by
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hxy.trans hy1⟩
  have hy_Icc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.trans hxy, hy1⟩
  have hv_Icc : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv0, hvu.trans hu1⟩
  have hu_phi : u ≤ bellmanPhi K d₁ x := le_bellmanPhi_of_mul_le hx0 hxu hu_le
  have hv_phi_y : v ≤ bellmanPhi K d₁ y := le_bellmanPhi_of_mul_le hy_Icc.1 hyv hv_le
  have hy_phi : y ≤ bellmanPhi K d₁ v := by
    calc y = bellmanPhi K d₁ (bellmanPhi K d₁ y) :=
          (bellmanPhi_involutive hK hd_lo hd_hi hy_Icc).symm
      _ ≤ bellmanPhi K d₁ v :=
          bellmanPhi_antitoneOn hK hd_lo hv_Icc (bellmanPhi_mem_Icc hK hd_lo hy_Icc) hv_phi_y
  have hv_phi_x : v ≤ bellmanPhi K d₁ x :=
    hv_phi_y.trans (bellmanPhi_antitoneOn hK hd_lo hx_Icc hy_Icc hxy)
  have hx_phi_v : x ≤ bellmanPhi K d₁ v := hxy.trans hy_phi
  have hLHS_le_G : ((1 - p) * x + p * y) * (q * u + (1 - q) * v) ≤ bellmanG K d₁ p q x v := by
    have hu0 : 0 ≤ u := hv0.trans hvu
    have hphi_v0 : 0 ≤ bellmanPhi K d₁ v := (bellmanPhi_mem_Icc hK hd_lo hv_Icc).1
    simp only [bellmanG]
    exact mul_le_mul (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  rcases le_total (p * q) d₁ with hpq_le | hd_le_pq
  · obtain ⟨p', q', hpp', hp'h, hqq', hq'h, hp'q'⟩ :=
      exists_saturated_pq hK hd_hi hp_half hq_half hpq_le
    have hG_le : bellmanG K d₁ p q x v ≤ bellmanG K d₁ p' q' x v :=
      bellmanG_mono_pq hK hd_lo hp0.le hpp' (by linarith) hq0.le hqq' (by linarith)
        hx_Icc hv_Icc hx_phi_v hv_phi_x
    have hcrit := (bellmanG_le_and_eq_of_mul_eq hK hd_lo hd_hi
      (lt_of_lt_of_le hp0 hpp') hp'h (lt_of_lt_of_le hq0 hqq') hq'h
      hp'q' hx_Icc hv_Icc hv_phi_x).1
    exact (hLHS_le_G.trans (hG_le.trans hcrit)).trans (le_max_left d₁ (p * q))
  · have hd_pos : 0 < d₁ := bellmanParam_pos hK hd_lo
    set q' := d₁ / p
    have hq'_pos : 0 < q' := div_pos hd_pos hp0
    have hq'_le_q : q' ≤ q := (div_le_iff₀' hp0).mpr hd_le_pq
    have hq'_half : q' ≤ 1 / 2 := hq'_le_q.trans hq_half
    have hpq' : p * q' = d₁ := mul_div_cancel₀ d₁ hp0.ne'
    have hcrit : bellmanG K d₁ p q' x v ≤ p * q' := by
      rw [hpq']
      exact (bellmanG_le_and_eq_of_mul_eq hK hd_lo hd_hi hp0 hp_half hq'_pos hq'_half
        hpq' hx_Icc hv_Icc hv_phi_x).1
    have hnorm : q * bellmanG K d₁ p q' x v - q' * bellmanG K d₁ p q x v =
        ((1 - p) * x + p * bellmanPhi K d₁ v) * (q - q') * v := by simp only [bellmanG]; ring
    have hphi_v0 : 0 ≤ bellmanPhi K d₁ v := (bellmanPhi_mem_Icc hK hd_lo hv_Icc).1
    have hdiff_nn : 0 ≤ ((1 - p) * x + p * bellmanPhi K d₁ v) * (q - q') * v :=
      mul_nonneg (mul_nonneg (by nlinarith) (by linarith)) hv0
    have hG_pq : bellmanG K d₁ p q x v ≤ p * q := by nlinarith
    exact (hLHS_le_G.trans hG_pq).trans (le_max_right d₁ (p * q))

/-- Complete equality characterization for the two-section inequality across the closed range
$\frac{1}{2(K+1)} \le d_1 \le \frac{1}{(1 + \sqrt{K})^2}$ when $p q \le d_1$: equality
$((1 - p) x + p y)(q u + (1 - q) v) = d_1$ holds only when either
$(x, v, y, u) = (0, 0, 1, 1)$ with $p q = d_1$, or $x = y$, $u = v$, and $x u = d_1$. -/
theorem bellman_two_section_eq_d1 {K d₁ x y u v p q : ℝ}
    (hK : 1 < K) (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) (hv0 : 0 ≤ v) (hvu : v ≤ u) (hu1 : u ≤ 1)
    (hxu : x * u ≤ d₁) (hyv : y * v ≤ d₁)
    (hu_le : u ≤ bellmanUpper K x) (hv_le : v ≤ bellmanUpper K y)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hq0 : 0 < q) (hq_half : q ≤ 1 / 2)
    (hpq_le : p * q ≤ d₁)
    (heq : ((1 - p) * x + p * y) * (q * u + (1 - q) * v) = d₁) :
    (x = 0 ∧ v = 0 ∧ y = 1 ∧ u = 1 ∧ p * q = d₁) ∨ (x = y ∧ u = v ∧ x * u = d₁) := by
  have hd_pos : 0 < d₁ := bellmanParam_pos hK hd_lo
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hxy.trans hy1⟩
  have hy_Icc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.trans hxy, hy1⟩
  have hv_Icc : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv0, hvu.trans hu1⟩
  have hu0 : 0 ≤ u := hv0.trans hvu
  have hu_phi : u ≤ bellmanPhi K d₁ x := le_bellmanPhi_of_mul_le hx0 hxu hu_le
  have hv_phi_y : v ≤ bellmanPhi K d₁ y := le_bellmanPhi_of_mul_le hy_Icc.1 hyv hv_le
  have hy_phi : y ≤ bellmanPhi K d₁ v := by
    calc y = bellmanPhi K d₁ (bellmanPhi K d₁ y) :=
          (bellmanPhi_involutive hK hd_lo hd_hi hy_Icc).symm
      _ ≤ bellmanPhi K d₁ v :=
          bellmanPhi_antitoneOn hK hd_lo hv_Icc (bellmanPhi_mem_Icc hK hd_lo hy_Icc) hv_phi_y
  have hv_phi_x : v ≤ bellmanPhi K d₁ x :=
    hv_phi_y.trans (bellmanPhi_antitoneOn hK hd_lo hx_Icc hy_Icc hxy)
  have hx_phi_v : x ≤ bellmanPhi K d₁ v := hxy.trans hy_phi
  set L₁ := (1 - p) * x + p * y; set L₂ := q * u + (1 - q) * v
  set A := (1 - p) * x + p * bellmanPhi K d₁ v; set B := (1 - q) * v + q * bellmanPhi K d₁ x
  have hL₁_nn : 0 ≤ L₁ :=
    add_nonneg (mul_nonneg (by linarith only [hp_half]) hx0) (mul_nonneg hp0.le hy_Icc.1)
  have hL₂_nn : 0 ≤ L₂ :=
    add_nonneg (mul_nonneg hq0.le hu0) (mul_nonneg (by linarith only [hq_half]) hv0)
  have hL₁_pos : 0 < L₁ := by
    by_contra h; have h0 : L₁ = 0 := le_antisymm (not_lt.mp h) hL₁_nn
    rw [h0, zero_mul] at heq; linarith only [heq, hd_pos]
  have hL₂_pos : 0 < L₂ := by
    by_contra h; have h0 : L₂ = 0 := le_antisymm (not_lt.mp h) hL₂_nn
    rw [h0, mul_zero] at heq; linarith only [heq, hd_pos]
  have hL₁_le : L₁ ≤ A := by
    simp only [L₁, A]; linarith only [mul_le_mul_of_nonneg_left hy_phi hp0.le]
  have hL₂_le : L₂ ≤ B := by
    simp only [L₂, B]; linarith only [mul_le_mul_of_nonneg_left hu_phi hq0.le]
  have hL_le_G : L₁ * L₂ ≤ bellmanG K d₁ p q x v := by
    simpa only [bellmanG] using mul_le_mul hL₁_le hL₂_le hL₂_nn (hL₁_pos.le.trans hL₁_le)
  obtain ⟨p', q', hpp', hp'h, hqq', hq'h, hp'q'⟩ :=
    exists_saturated_pq hK hd_hi hp_half hq_half hpq_le
  have hG_mono : bellmanG K d₁ p q x v ≤ bellmanG K d₁ p' q' x v :=
    bellmanG_mono_pq hK hd_lo hp0.le hpp' (by linarith only [hp'h]) hq0.le hqq'
      (by linarith only [hq'h]) hx_Icc hv_Icc hx_phi_v hv_phi_x
  have ⟨hcrit_le, hcrit_eq⟩ := bellmanG_le_and_eq_of_mul_eq hK hd_lo hd_hi
    (lt_of_lt_of_le hp0 hpp') hp'h (lt_of_lt_of_le hq0 hqq') hq'h
    hp'q' hx_Icc hv_Icc hv_phi_x
  have hAB_eq : A * B = L₁ * L₂ := by
    have hAB_def : A * B = bellmanG K d₁ p q x v := rfl
    linarith only [heq, hL_le_G, hG_mono, hcrit_le, hAB_def]
  have hAL₁ : A = L₁ := by
    have hle1 : L₁ * B ≤ A * B := mul_le_mul_of_nonneg_right hL₁_le (hL₂_pos.le.trans hL₂_le)
    have hle2 : L₁ * L₂ ≤ L₁ * B := mul_le_mul_of_nonneg_left hL₂_le hL₁_pos.le
    have hmul : A * B = L₁ * B := by linarith only [hAB_eq, hle1, hle2]
    exact (mul_left_inj' (lt_of_lt_of_le hL₂_pos hL₂_le).ne').mp hmul
  have hBL₂ : B = L₂ := by
    have hmul : L₁ * B = L₁ * L₂ := by rw [← hAL₁] at hAB_eq ⊢; exact hAB_eq
    exact (mul_right_inj' hL₁_pos.ne').mp hmul
  have hy_eq : y = bellmanPhi K d₁ v := by
    have : p * bellmanPhi K d₁ v = p * y := by simp only [A, L₁] at hAL₁; linarith only [hAL₁]
    exact ((mul_right_inj' hp0.ne').mp this).symm
  have hu_eq : u = bellmanPhi K d₁ x := by
    have : q * bellmanPhi K d₁ x = q * u := by simp only [B, L₂] at hBL₂; linarith only [hBL₂]
    exact ((mul_right_inj' hq0.ne').mp this).symm
  have hG'_eq : bellmanG K d₁ p' q' x v = d₁ := by
    linarith only [heq, hL_le_G, hG_mono, hcrit_le]
  rcases hcrit_eq hG'_eq with ⟨rfl, rfl⟩ | ⟨hx_ab, hv_ab, hxv_eq⟩
  · rw [bellmanPhi_zero] at hy_eq hu_eq; subst hy_eq; subst hu_eq
    have hpq_eq : p * q = d₁ := by
      have : L₁ * L₂ = p * q := by simp only [L₁, L₂]; ring
      linarith only [heq, this]
    exact Or.inl ⟨rfl, rfl, rfl, rfl, hpq_eq⟩
  · have ha_pos : 0 < bellmanRootA K d₁ := bellmanRootA_pos hK hd_lo hd_hi
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx_ab.1
    have hv_pos : 0 < v := lt_of_lt_of_le ha_pos hv_ab.1
    rw [bellmanPhi_eq_div_of_mem_Icc_roots hK hd_lo hd_hi hx_ab] at hu_eq
    rw [bellmanPhi_eq_div_of_mem_Icc_roots hK hd_lo hd_hi hv_ab] at hy_eq
    have huv : u = v := by rw [hu_eq, ← hxv_eq, mul_div_cancel_left₀ v hx_pos.ne']
    have hyx : y = x := by rw [hy_eq, ← hxv_eq, mul_div_cancel_right₀ x hv_pos.ne']
    exact Or.inr ⟨hyx.symm, huv, by rw [huv, hxv_eq]⟩

/-- Strict-product equality specialization: when $p q < d_1$, equality
$((1 - p) x + p y)(q u + (1 - q) v) = d_1$ forces $x = y$, $u = v$, and $x u = d_1$. -/
theorem bellman_two_section_eq_d1_of_lt {K d₁ x y u v p q : ℝ}
    (hK : 1 < K) (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) (hv0 : 0 ≤ v) (hvu : v ≤ u) (hu1 : u ≤ 1)
    (hxu : x * u ≤ d₁) (hyv : y * v ≤ d₁)
    (hu_le : u ≤ bellmanUpper K x) (hv_le : v ≤ bellmanUpper K y)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hq0 : 0 < q) (hq_half : q ≤ 1 / 2)
    (hpq_lt : p * q < d₁)
    (heq : ((1 - p) * x + p * y) * (q * u + (1 - q) * v) = d₁) :
    x = y ∧ u = v ∧ x * u = d₁ := by
  rcases bellman_two_section_eq_d1 hK hd_lo hd_hi hx0 hxy hy1 hv0 hvu hu1 hxu hyv hu_le hv_le
      hp0 hp_half hq0 hq_half hpq_lt.le heq with ⟨_, _, _, _, hpq_eq⟩ | h2
  · exfalso; linarith
  · exact h2

end Papers.arxiv_2607_26871
end
