module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aakriti Sharma, "Commutants of complex
   symmetric weighted composition operators on Fock space", arXiv:2606.25544,
   https://arxiv.org/abs/2606.25544. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25544.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Commutants of Complex Symmetric Weighted Composition Operators

Formalizes Section 3 of Aakriti Sharma, *Commutants of complex symmetric weighted composition
operators on Fock space* (`arXiv:2606.25544v1`, 2026) on the planar Bargmann–Fock Hilbert space
`FockSpace`.

## Main declarations

- `Papers.arxiv_2606_25544.lemma1_commutant_symbols_of_suff`,
  `Papers.arxiv_2606_25544.lemma1_commutant_iff`: symbol equations characterizing when a
  weighted composition operator $W_{f,g}$ belongs to the commutant $\{W_{\psi,\varphi}\}'$.
- `Papers.arxiv_2606_25544.lemma2_shared_fixed_point`,
  `Papers.arxiv_2606_25544.lemma2_shared_fixed_point_unique`,
  `Papers.arxiv_2606_25544.lemma2_fixed_point_div`: fixed-point sharing between $\varphi$ and
  $g$ when $\varphi$ has a unique fixed point $d$.
- `Papers.arxiv_2606_25544.lemma3_identities`: algebraic symbol identities relating
  $d = B/(1-A)$, $\alpha_0 = D/(1-A)$, and $\eta = \alpha_0(1-\beta)$.
- `Papers.arxiv_2606_25544.isWeightedCompSymbol_of_commutant_form`,
  `Papers.arxiv_2606_25544.theorem3_commutant_iff_of_params`,
  `Papers.arxiv_2606_25544.theorem3_commutant_iff`,
  `Papers.arxiv_2606_25544.theorem3_commutant_iff_of_norm_lt_one`: repaired characterization of
  bounded weighted composition operators $W_{f,g} \in \{W_{\psi,\varphi}\}'$ when $W_{\psi,\varphi}$
  is $J_{a,b,c}$-symmetric and the slope $A$ of $\varphi$ is not a root of unity.

## Source correspondence

From `main.tex` (`arXiv:2606.25544v1`), Section 3:

- Lemma 1: `lemma1_commutant_symbols_of_suff` and `lemma1_commutant_iff` (making
  explicit the nonvanishing hypothesis `∃ z₀, f z₀ * ψ (g z₀) ≠ 0` needed for the forward
  direction).
- Lemma 2: `lemma2_shared_fixed_point`, `lemma2_shared_fixed_point_unique`, and
  `lemma2_fixed_point_div`.
- Lemma 3: `lemma3_identities`.
- Theorem 3: `theorem3_commutant_iff_of_params`, `theorem3_commutant_iff`, and
  `theorem3_commutant_iff_of_norm_lt_one` (see `README.md` Formalization Notes for the repaired
  exponent sign, boundedness condition, and non-root-of-unity slope hypothesis).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2606_25544

open Asymptotics Bornology Filter Topology
open scoped ComplexConjugate

/-! ### 1. Commuting Symbols and Shared Fixed Points -/

/-- Unconditional sufficiency for commuting weighted composition operators on `FockSpace`:
if $f \cdot (\psi \circ g) = \psi \cdot (f \circ \varphi)$ and $\varphi \circ g = g \circ \varphi$
everywhere on $\mathbb{C}$, then $W_{f,g} \in \{W_{\psi,\varphi}\}'$. -/
theorem lemma1_commutant_symbols_of_suff {f g ψ φ : ℂ → ℂ}
    (hfg : IsWeightedCompSymbol f g) (hψφ : IsWeightedCompSymbol ψ φ)
    (h₁ : ∀ z : ℂ, f z * ψ (g z) = ψ z * f (φ z))
    (h₂ : ∀ z : ℂ, φ (g z) = g (φ z)) :
    weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) := by
  rw [mem_commutant_iff]
  ext h z
  change weightedComp f g hfg (weightedComp ψ φ hψφ h) z =
    weightedComp ψ φ hψφ (weightedComp f g hfg h) z
  simp only [Complex.fockWeightedComp_apply, ← mul_assoc, h₁ z, h₂ z]

/-- Commutant symbol equivalence on `FockSpace` under nonvanishing of $f \cdot (\psi \circ g)$:
$W_{f,g} \in \{W_{\psi,\varphi}\}'$ if and only if
$f \cdot (\psi \circ g) = \psi \cdot (f \circ \varphi)$ and $\varphi \circ g = g \circ \varphi$. -/
theorem lemma1_commutant_iff {f g ψ φ : ℂ → ℂ}
    (hne : ∃ z₀ : ℂ, f z₀ * ψ (g z₀) ≠ 0)
    (hfg : IsWeightedCompSymbol f g) (hψφ : IsWeightedCompSymbol ψ φ) :
    weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) ↔
      (∀ z : ℂ, f z * ψ (g z) = ψ z * f (φ z)) ∧ (∀ z : ℂ, φ (g z) = g (φ z)) := by
  refine ⟨fun hcomm ↦ ?_, fun ⟨h₁, h₂⟩ ↦ lemma1_commutant_symbols_of_suff hfg hψφ h₁ h₂⟩
  rw [mem_commutant_iff] at hcomm
  have h₁ : ∀ z : ℂ, f z * ψ (g z) = ψ z * f (φ z) := by
    intro z
    have h0 := congrArg (fun T : FockSpace →L[ℂ] FockSpace ↦ T (fockKernel 0) z) hcomm
    change weightedComp f g hfg (weightedComp ψ φ hψφ (fockKernel 0)) z =
      weightedComp ψ φ hψφ (weightedComp f g hfg (fockKernel 0)) z at h0
    simpa [Complex.fockWeightedComp_apply, Complex.fockKernel_apply, mul_assoc] using h0
  refine ⟨h₁, fun z ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ := hne
  have hexp_eq : ∀ ζ w : ℂ,
      (f ζ * ψ (g ζ)) * Complex.exp (starRingEnd ℂ w * φ (g ζ)) =
        (f ζ * ψ (g ζ)) * Complex.exp (starRingEnd ℂ w * g (φ ζ)) := by
    intro ζ w
    have hw := congrArg (fun T : FockSpace →L[ℂ] FockSpace ↦ T (fockKernel w) ζ) hcomm
    change weightedComp f g hfg (weightedComp ψ φ hψφ (fockKernel w)) ζ =
      weightedComp ψ φ hψφ (weightedComp f g hfg (fockKernel w)) ζ at hw
    simp only [Complex.fockWeightedComp_apply, Complex.fockKernel_apply, Complex.ofReal_one,
      one_mul] at hw
    rw [← mul_assoc, ← mul_assoc, ← h₁ ζ] at hw
    exact hw
  have hcont : Continuous (fun ζ : ℂ ↦ f ζ * ψ (g ζ)) :=
    hfg.1.continuous.mul (hψφ.1.continuous.comp hfg.2.1.continuous)
  have hne_nhds : ∀ᶠ ζ in 𝓝 z₀, f ζ * ψ (g ζ) ≠ 0 :=
    hcont.continuousAt.eventually_ne hz₀
  have hloc : ∀ᶠ ζ in 𝓝 z₀, (fun ξ ↦ φ (g ξ) - g (φ ξ)) ζ = 0 := by
    filter_upwards [hne_nhds] with ζ hζ
    have hcexp : ∀ w : ℂ, Complex.exp (w * φ (g ζ)) = Complex.exp (w * g (φ ζ)) := by
      intro w
      have hw := mul_left_cancel₀ hζ (hexp_eq ζ (starRingEnd ℂ w))
      simpa only [RCLike.conj_conj] using hw
    have hd := congrArg (fun u : ℂ → ℂ ↦ deriv u 0) (funext hcexp)
    have hd_val : ∀ a : ℂ, deriv (fun w : ℂ ↦ Complex.exp (w * a)) 0 = a := by
      intro a
      have hda : HasDerivAt (fun w : ℂ ↦ w * a) a 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).mul_const a
      simp [hda.cexp.deriv]
    rw [hd_val, hd_val] at hd
    exact sub_eq_zero.mpr hd
  have hdiff : Differentiable ℂ (fun ξ : ℂ ↦ φ (g ξ) - g (φ ξ)) :=
    (hψφ.2.1.comp hfg.2.1).sub (hfg.2.1.comp hψφ.2.1)
  have hana : AnalyticOnNhd ℂ (fun ξ : ℂ ↦ φ (g ξ) - g (φ ξ)) Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff
  have heq_univ := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z₀) hloc
  exact sub_eq_zero.mp (heq_univ (Set.mem_univ z))

private lemma exists_mul_comp_ne_zero {f g ψ : ℂ → ℂ} (hfne : ∃ z₁ : ℂ, f z₁ ≠ 0)
    {C D : ℂ} (hC : C ≠ 0) (hψ : ∀ z : ℂ, ψ z = C * Complex.exp (D * z)) :
    ∃ z₀ : ℂ, f z₀ * ψ (g z₀) ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := hfne
  refine ⟨z₁, mul_ne_zero hz₁ ?_⟩
  rw [hψ (g z₁)]
  exact mul_ne_zero hC (Complex.exp_ne_zero _)

/-- If $W_{\psi,\varphi}$ is $J_{a,b,c}$-complex symmetric with $\psi \not\equiv 0$ and $\varphi$
has a unique fixed point $d$, then any operator $W_{f,g} \in \{W_{\psi,\varphi}\}'$ with
$f \not\equiv 0$ also fixes $d$. -/
theorem lemma2_shared_fixed_point {f g ψ φ : ℂ → ℂ} (hfne : ∃ z₁ : ℂ, f z₁ ≠ 0)
    (hψne : ∃ z₀ : ℂ, ψ z₀ ≠ 0) (hfg : IsWeightedCompSymbol f g)
    (hψφ : IsWeightedCompSymbol ψ φ) {a b c : ℂ} (hp : IsConjParams a b c)
    (hsymm : IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ))
    (huniq : ∃! d : ℂ, φ d = d)
    (hcomm : weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ)) :
    ∀ d : ℂ, φ d = d → g d = d := by
  obtain ⟨_, _, C, D, hC, _, hψ, _, _⟩ := (theorem1_complexSymmetric_iff hψne hψφ hp).mp hsymm
  have hcomm_eq := ((lemma1_commutant_iff (exists_mul_comp_ne_zero hfne hC hψ) hfg hψφ).mp hcomm).2
  intro d hd
  obtain ⟨d₀, _, hd₀_uniq⟩ := huniq
  have hd_eq : d = d₀ := hd₀_uniq d hd
  have hgd : φ (g d) = g d := by rw [hcomm_eq d, hd]
  exact (hd₀_uniq (g d) hgd).trans hd_eq.symm

/-- Unique shared fixed point form: under the assumptions of `lemma2_shared_fixed_point`, there
exists a unique $d \in \mathbb{C}$ satisfying both $\varphi(d) = d$ and $g(d) = d$. -/
theorem lemma2_shared_fixed_point_unique {f g ψ φ : ℂ → ℂ} (hfne : ∃ z₁ : ℂ, f z₁ ≠ 0)
    (hψne : ∃ z₀ : ℂ, ψ z₀ ≠ 0) (hfg : IsWeightedCompSymbol f g)
    (hψφ : IsWeightedCompSymbol ψ φ) {a b c : ℂ} (hp : IsConjParams a b c)
    (hsymm : IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ))
    (huniq : ∃! d : ℂ, φ d = d)
    (hcomm : weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ)) :
    ∃! d : ℂ, φ d = d ∧ g d = d := by
  have hshared := lemma2_shared_fixed_point hfne hψne hfg hψφ hp hsymm huniq hcomm
  obtain ⟨d₀, hd₀, hd₀_uniq⟩ := huniq
  exact ⟨d₀, ⟨hd₀, hshared d₀ hd₀⟩, fun d ⟨hd, _⟩ ↦ hd₀_uniq d hd⟩

/-- Direct fixed-point sharing for affine-exponential symbols: when $\varphi(z) = A z + B$ with
$A \neq 1$, $\psi(z) = C e^{D z}$ with $C \neq 0$, and $W_{f,g} \in \{W_{\psi,\varphi}\}'$ with
$f \not\equiv 0$, $g$ fixes $d = B / (1 - A)$. -/
theorem lemma2_fixed_point_div {f g ψ φ : ℂ → ℂ} (hfne : ∃ z₁ : ℂ, f z₁ ≠ 0)
    (hfg : IsWeightedCompSymbol f g) (hψφ : IsWeightedCompSymbol ψ φ) {A B C D : ℂ}
    (hC : C ≠ 0) (hφ : ∀ z : ℂ, φ z = A * z + B)
    (hψ : ∀ z : ℂ, ψ z = C * Complex.exp (D * z)) (hA1 : A ≠ 1)
    (hcomm : weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ)) :
    g (B / (1 - A)) = B / (1 - A) := by
  have hcomm_eq := ((lemma1_commutant_iff (exists_mul_comp_ne_zero hfne hC hψ) hfg hψφ).mp hcomm).2
  have h1A : 1 - A ≠ 0 := sub_ne_zero.mpr hA1.symm
  have hfix : φ (B / (1 - A)) = B / (1 - A) := by
    rw [hφ]
    field_simp [h1A]
    ring
  have hφg := hcomm_eq (B / (1 - A))
  rw [hfix, hφ] at hφg
  have hlin : (1 - A) * g (B / (1 - A)) = B := by linear_combination -hφg
  calc g (B / (1 - A)) = ((1 - A) * g (B / (1 - A))) / (1 - A) := by field_simp [h1A]
    _ = B / (1 - A) := by rw [hlin]

/-! ### 2. Algebraic Symbol Identities -/

/-- Algebraic identities linking $d = B / (1 - A)$, $\alpha_0 = D / (1 - A)$, and
$\eta = \alpha_0 (1 - \beta)$ whenever $A \neq 1$. -/
theorem lemma3_identities {A B D β : ℂ} (hA1 : A ≠ 1) :
    let d : ℂ := B / (1 - A)
    let α₀ : ℂ := D / (1 - A)
    let η : ℂ := α₀ * (1 - β)
    (D + α₀ * A = α₀ ∧ α₀ * B = d * D) ∧
      (η + D * β = D + η * A) ∧
      (D * (1 - β) * d = η * B) ∧
      (A * (1 - β) * d + B = (1 - β) * d + B * β) := by
  have h1A : 1 - A ≠ 0 := sub_ne_zero.mpr hA1.symm
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> field_simp [h1A] <;> ring

/-! ### 3. Characterization of the Commutant -/

/-- Admissibility of the affine-exponential symbol pair $(f, g)$ with
$g(z) = \beta z + (1 - \beta) d$ and $f(z) = c e^{\alpha_0 (1 - \beta)(z - d)}$ under the
Carswell–Hammond / Hai–Khoi boundedness condition on $\beta$. -/
theorem isWeightedCompSymbol_of_commutant_form {c d α₀ β : ℂ}
    (hβ : ‖β‖ < 1 ∨ (‖β‖ = 1 ∧ α₀ * (1 - β) + β * starRingEnd ℂ ((1 - β) * d) = 0)) :
    IsWeightedCompSymbol (fun z : ℂ ↦ c * Complex.exp (α₀ * (1 - β) * (z - d)))
      (fun z : ℂ ↦ β * z + (1 - β) * d) := by
  let η : ℂ := α₀ * (1 - β)
  let Cf : ℂ := c * Complex.exp (-η * d)
  have hcond : ‖β‖ < 1 ∨ (‖β‖ = 1 ∧ η + (1 : ℂ) * β * starRingEnd ℂ ((1 - β) * d) = 0) := by
    simpa only [one_mul, η] using hβ
  have hsym := Complex.isFockWeightedCompSymbol_affine_exp 1 β ((1 - β) * d) Cf η hcond
  refine Complex.isFockWeightedCompSymbol_congr (fun z ↦ ?_) (fun _ ↦ rfl) hsym
  dsimp only [Cf, η]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private lemma pow_ne_pow_of_ne {A : ℂ} (hA0 : A ≠ 0)
    (hA_nroot : ∀ n : ℕ, 0 < n → A ^ n ≠ 1) {n k : ℕ} (hnk : n ≠ k) :
    A ^ n ≠ A ^ k := by
  rcases lt_or_gt_of_ne hnk with hlt | hgt
  · intro heq
    have heq' : A ^ n * 1 = A ^ n * A ^ (k - n) := by
      rw [mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
    have h1 := mul_left_cancel₀ (pow_ne_zero n hA0) heq'
    exact hA_nroot (k - n) (Nat.sub_pos_of_lt hlt) h1.symm
  · intro heq
    have heq' : A ^ k * A ^ (n - k) = A ^ k * 1 := by
      rw [mul_one, ← pow_add, Nat.add_sub_cancel' hgt.le, heq]
    have h1 := mul_left_cancel₀ (pow_ne_zero k hA0) heq'
    exact hA_nroot (n - k) (Nat.sub_pos_of_lt hgt) h1

private lemma eigenspace_eq_span_eigenvecOmega {ψ φ : ℂ → ℂ} (hψφ : IsWeightedCompSymbol ψ φ)
    {A B C D : ℂ} (hC : C ≠ 0) (hφ : ∀ z : ℂ, φ z = A * z + B)
    (hψ : ∀ z : ℂ, ψ z = C * Complex.exp (D * z)) (hA0 : A ≠ 0) (hA1 : A ≠ 1)
    (hA_nroot : ∀ n : ℕ, 0 < n → A ^ n ≠ 1) {u : FockSpace} {k : ℕ}
    (hu : weightedComp ψ φ hψφ u = (A ^ k * ψ (B / (1 - A))) • u) :
    ∃ γ : ℂ, u = γ • eigenvecOmega (B / (1 - A)) (D / (1 - A)) k := by
  let d : ℂ := B / (1 - A)
  let α₀ : ℂ := D / (1 - A)
  have h1A : 1 - A ≠ 0 := sub_ne_zero.mpr hA1.symm
  have hfix : A * d + B = d := by
    dsimp only [d]
    field_simp [h1A]
    ring
  have hD_α : D + α₀ * A = α₀ := by
    dsimp only [α₀]
    field_simp [h1A]
    ring
  let v : ℂ → ℂ := fun w ↦ u (d + w) * Complex.exp (-α₀ * (d + w))
  have hv_diff : Differentiable ℂ v := (u.differentiable.comp (by fun_prop)).mul (by fun_prop)
  have hv_scale : ∀ w : ℂ, v (A * w) = A ^ k * v w := by
    intro w
    have huw := congrArg (fun f : FockSpace ↦ f (d + w)) hu
    rw [Complex.fockWeightedComp_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      hψ (d + w), hψ d, hφ (d + w)] at huw
    have harg : A * (d + w) + B = d + A * w := by
      calc A * (d + w) + B = (A * d + B) + A * w := by ring
        _ = d + A * w := by rw [hfix]
    rw [harg] at huw
    have hL : C * Complex.exp (D * (d + w)) * u (d + A * w) =
        (C * Complex.exp (D * d)) * (Complex.exp (D * w) * u (d + A * w)) := by
      rw [mul_add, Complex.exp_add]
      ring
    have hR : A ^ k * (C * Complex.exp (D * d)) * u (d + w) =
        (C * Complex.exp (D * d)) * (A ^ k * u (d + w)) := by ring
    rw [hL, hR] at huw
    have hcu := mul_left_cancel₀ (mul_ne_zero hC (Complex.exp_ne_zero _)) huw
    have hexp_mul : Complex.exp (-α₀ * (d + A * w)) =
        Complex.exp (D * w) * Complex.exp (-α₀ * (d + w)) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination -(w * hD_α)
    calc v (A * w)
        = u (d + A * w) * Complex.exp (-α₀ * (d + A * w)) := rfl
      _ = (Complex.exp (D * w) * u (d + A * w)) * Complex.exp (-α₀ * (d + w)) := by
          rw [hexp_mul]
          ring
      _ = (A ^ k * u (d + w)) * Complex.exp (-α₀ * (d + w)) := by rw [hcu]
      _ = A ^ k * v w := by dsimp only [v]; ring
  have hderiv_zero : ∀ n : ℕ, n ≠ k → iteratedDeriv n v 0 = 0 := by
    intro n hnk
    have h1 : iteratedDeriv n (fun w ↦ v (A * w)) 0 = A ^ n * iteratedDeriv n v 0 := by
      simpa [mul_zero] using congrArg (fun f : ℂ → ℂ ↦ f 0)
        (iteratedDeriv_comp_const_mul (hv_diff.contDiff (n := n)) A)
    have h2 : iteratedDeriv n (fun w ↦ v (A * w)) 0 = A ^ k * iteratedDeriv n v 0 := by
      rw [show (fun w ↦ v (A * w)) = (fun w ↦ A ^ k * v w) from funext hv_scale]
      exact iteratedDeriv_const_mul_field (A ^ k) v
    rw [h1] at h2
    have hdiff_pow : (A ^ n - A ^ k) * iteratedDeriv n v 0 = 0 := by linear_combination h2
    have hne_pow : A ^ n - A ^ k ≠ 0 := sub_ne_zero.mpr (pow_ne_pow_of_ne hA0 hA_nroot hnk)
    exact (mul_eq_zero.mp hdiff_pow).resolve_left hne_pow
  let γ : ℂ := (k.factorial : ℂ)⁻¹ * iteratedDeriv k v 0
  refine ⟨γ, ?_⟩
  have hv_eq : ∀ w : ℂ, v w = γ * w ^ k := by
    intro w
    have ht := Complex.taylorSeries_eq_of_entire' 0 w hv_diff
    have hsingle : (∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n v 0 * (w - 0) ^ n) =
        (k.factorial : ℂ)⁻¹ * iteratedDeriv k v 0 * (w - 0) ^ k :=
      tsum_eq_single k fun n hnk ↦ by simp [hderiv_zero n hnk]
    rw [hsingle, sub_zero] at ht
    simpa [γ, mul_assoc] using ht.symm
  ext z
  rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, eigenvecOmega_apply]
  have hvz := hv_eq (z - d)
  dsimp only [v] at hvz
  rw [show d + (z - d) = z by ring] at hvz
  calc u z = (u z * Complex.exp (-α₀ * z)) * Complex.exp (α₀ * z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = (γ * (z - d) ^ k) * Complex.exp (α₀ * z) := by rw [hvz]
    _ = γ * ((z - d) ^ k * Complex.exp (α₀ * z)) := by ring

private lemma commutant_suff_of_affine_exp {f g ψ φ : ℂ → ℂ} (hfg : IsWeightedCompSymbol f g)
    (hψφ : IsWeightedCompSymbol ψ φ) {A B C D β : ℂ} (hφ : ∀ z : ℂ, φ z = A * z + B)
    (hψ : ∀ z : ℂ, ψ z = C * Complex.exp (D * z)) (hA1 : A ≠ 1)
    (hg : ∀ z : ℂ, g z = β * z + (1 - β) * (B / (1 - A)))
    (hf : ∀ z : ℂ,
      f z = f (B / (1 - A)) * Complex.exp (D / (1 - A) * (1 - β) * (z - B / (1 - A)))) :
    weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) := by
  let d : ℂ := B / (1 - A)
  let α₀ : ℂ := D / (1 - A)
  let η : ℂ := α₀ * (1 - β)
  obtain ⟨_, h2, h3, h4⟩ := lemma3_identities (A := A) (B := B) (D := D) (β := β) hA1
  refine lemma1_commutant_symbols_of_suff hfg hψφ (fun z ↦ ?_) (fun z ↦ ?_)
  · rw [hf z, hf (φ z), hψ (g z), hψ z, hg z, hφ z]
    have hL : f d * Complex.exp (η * (z - d)) * (C * Complex.exp (D * (β * z + (1 - β) * d))) =
        C * f d * Complex.exp ((η + D * β) * z + (D * (1 - β) * d - η * d)) := by
      calc f d * Complex.exp (η * (z - d)) * (C * Complex.exp (D * (β * z + (1 - β) * d)))
          = C * f d * (Complex.exp (η * (z - d)) *
              Complex.exp (D * (β * z + (1 - β) * d))) := by ring
        _ = C * f d * Complex.exp ((η + D * β) * z + (D * (1 - β) * d - η * d)) := by
            rw [← Complex.exp_add]
            congr 2
            ring
    have hR : C * Complex.exp (D * z) * (f d * Complex.exp (η * (A * z + B - d))) =
        C * f d * Complex.exp ((D + η * A) * z + (η * B - η * d)) := by
      calc C * Complex.exp (D * z) * (f d * Complex.exp (η * (A * z + B - d)))
          = C * f d * (Complex.exp (D * z) * Complex.exp (η * (A * z + B - d))) := by ring
        _ = C * f d * Complex.exp ((D + η * A) * z + (η * B - η * d)) := by
            rw [← Complex.exp_add]
            congr 2
            ring
    rw [hL, hR, h2, h3]
  · rw [hφ (g z), hg z, hφ z, hg (A * z + B)]
    linear_combination h4

private lemma beta_cond_of_affine_g_and_exp_f {f g : ℂ → ℂ} (hfg : IsWeightedCompSymbol f g)
    {d α₀ β : ℂ} (hfd0 : f d ≠ 0) (hg : ∀ z : ℂ, g z = β * z + (1 - β) * d)
    (hf_rel : ∀ z : ℂ, f z * Complex.exp (α₀ * g z) = f d * Complex.exp (α₀ * z)) :
    (∀ z : ℂ, f z = f d * Complex.exp (α₀ * (1 - β) * (z - d))) ∧
      (‖β‖ < 1 ∨ (‖β‖ = 1 ∧ α₀ * (1 - β) + β * starRingEnd ℂ ((1 - β) * d) = 0)) := by
  have hf : ∀ z : ℂ, f z = f d * Complex.exp (α₀ * (1 - β) * (z - d)) := by
    intro z
    have hz := hf_rel z
    rw [hg z] at hz
    calc f z = (f z * Complex.exp (α₀ * (β * z + (1 - β) * d))) *
          Complex.exp (-(α₀ * (β * z + (1 - β) * d))) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = (f d * Complex.exp (α₀ * z)) * Complex.exp (-(α₀ * (β * z + (1 - β) * d))) := by
          rw [hz]
      _ = f d * Complex.exp (α₀ * (1 - β) * (z - d)) := by
          rw [mul_assoc, ← Complex.exp_add]
          congr 2
          ring
  let η : ℂ := α₀ * (1 - β)
  let Cf : ℂ := f d * Complex.exp (-η * d)
  have hCf : Cf ≠ 0 := mul_ne_zero hfd0 (Complex.exp_ne_zero _)
  have hfg' : Complex.IsFockWeightedCompSymbol 1
      (fun z ↦ Cf * Complex.exp (η * z)) (fun z ↦ β * z + (1 - β) * d) := by
    refine Complex.isFockWeightedCompSymbol_congr (fun z ↦ ?_) hg hfg
    rw [hf z]
    dsimp only [Cf, η]
    rw [mul_assoc (f d), ← Complex.exp_add]
    congr 2
    ring
  have hcond := (Complex.isFockWeightedCompSymbol_affine_exp_iff (α := 1) hCf).mp hfg'
  rcases hcond with hlt | ⟨heq, hE⟩
  · exact ⟨hf, Or.inl hlt⟩
  · refine ⟨hf, Or.inr ⟨heq, ?_⟩⟩
    simpa only [Complex.ofReal_one, one_mul, η] using hE

private lemma linear_growth_of_constant_comp {f g : ℂ → ℂ} (hfg : IsWeightedCompSymbol f g)
    {B D : ℂ} (hfd0 : f B ≠ 0)
    (hf_rel : ∀ z : ℂ, f z * Complex.exp (D * g z) = f B * Complex.exp (D * z)) :
    g =O[cobounded ℂ] (· ^ 1) := by
  let M : ℝ := ‖weightedComp f g hfg‖
  have hfb_pos : 0 < ‖f B‖ := norm_pos_iff.mpr hfd0
  let K₀ : ℝ := Real.log ((M + 1) / ‖f B‖)
  have hK₀_exp : (M + 1) / ‖f B‖ = Real.exp K₀ := by
    dsimp only [K₀]
    rw [Real.exp_log (div_pos (by linarith [norm_nonneg (weightedComp f g hfg)]) hfb_pos)]
  let R : ℝ := max 0 (2 * K₀ + ‖D‖ ^ 2)
  have hR_nonneg : 0 ≤ R := le_max_left _ _
  have hgrowth : ∀ w : ℂ, ‖g w‖ ≤ ‖w‖ + (2 * ‖D‖ + √R) := by
    intro w
    have hnorm_w := Complex.norm_mul_exp_le_of_isFockWeightedCompSymbol hfg w
    have hfw_eq : f w = f B * Complex.exp (D * (w - g w)) := by
      have hw := hf_rel w
      calc f w = (f w * Complex.exp (D * g w)) * Complex.exp (-(D * g w)) := by
            rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        _ = (f B * Complex.exp (D * w)) * Complex.exp (-(D * g w)) := by rw [hw]
        _ = f B * Complex.exp (D * (w - g w)) := by
            rw [mul_assoc, ← Complex.exp_add]
            congr 2
            ring
    have hfw_norm : ‖f w‖ = ‖f B‖ * Real.exp ((D * (w - g w)).re) := by
      rw [hfw_eq, norm_mul, Complex.norm_exp]
    rw [hfw_norm, mul_assoc, ← Real.exp_add] at hnorm_w
    have hle1 : ‖f B‖ * Real.exp ((D * (w - g w)).re + (1 : ℝ) / 2 * ‖g w‖ ^ 2) ≤
        (M + 1) * Real.exp ((1 : ℝ) / 2 * ‖w‖ ^ 2) :=
      hnorm_w.trans (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (Real.exp_pos _).le)
    have hle2 : Real.exp ((D * (w - g w)).re + (1 : ℝ) / 2 * ‖g w‖ ^ 2) ≤
        Real.exp (K₀ + (1 : ℝ) / 2 * ‖w‖ ^ 2) := by
      rw [Real.exp_add K₀, ← hK₀_exp]
      exact (le_div_iff₀' hfb_pos).mpr hle1 |>.trans_eq (by ring)
    have hlin : (D * (w - g w)).re + (1 : ℝ) / 2 * ‖g w‖ ^ 2 ≤ K₀ + (1 : ℝ) / 2 * ‖w‖ ^ 2 :=
      Real.exp_le_exp.mp hle2
    have hre_bound : -(D * (w - g w)).re ≤ ‖D‖ * (‖w‖ + ‖g w‖) := by
      calc -(D * (w - g w)).re = (-(D * (w - g w))).re := by simp
        _ ≤ ‖-(D * (w - g w))‖ := Complex.re_le_norm _
        _ = ‖D‖ * ‖w - g w‖ := by rw [norm_neg, norm_mul]
        _ ≤ ‖D‖ * (‖w‖ + ‖g w‖) := by gcongr; exact norm_sub_le w (g w)
    have hsq_bound : (‖g w‖ - ‖D‖) ^ 2 ≤ (‖w‖ + ‖D‖ + √R) ^ 2 := by
      have h1 : (‖g w‖ - ‖D‖) ^ 2 ≤ (‖w‖ + ‖D‖) ^ 2 + R := by
        have h2KR : 2 * K₀ + ‖D‖ ^ 2 ≤ R := le_max_right _ _
        nlinarith
      have h2 : (‖w‖ + ‖D‖) ^ 2 + R ≤ (‖w‖ + ‖D‖ + √R) ^ 2 := by
        have hsqrt : √R ^ 2 = R := Real.sq_sqrt hR_nonneg
        have hnonneg : 0 ≤ (‖w‖ + ‖D‖) * √R := mul_nonneg (by positivity) (Real.sqrt_nonneg R)
        nlinarith
      exact h1.trans h2
    have habs : |‖g w‖ - ‖D‖| ≤ |‖w‖ + ‖D‖ + √R| := sq_le_sq.mp hsq_bound
    have hrhs_pos : 0 ≤ ‖w‖ + ‖D‖ + √R := by positivity
    rw [abs_of_nonneg hrhs_pos] at habs
    linarith [(le_abs_self (‖g w‖ - ‖D‖)).trans habs]
  let C₀ : ℝ := 2 * ‖D‖ + √R
  have hC₀_nonneg : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine isBigO_iff.mpr ⟨1 + C₀, ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with w hw
  rw [pow_one]
  calc ‖g w‖ ≤ ‖w‖ + C₀ := hgrowth w
    _ ≤ ‖w‖ + C₀ * ‖w‖ := by gcongr; exact le_mul_of_one_le_right hC₀_nonneg hw
    _ = (1 + C₀) * ‖w‖ := by ring

/-- Parametric characterization of weighted composition operators in the commutant of an
affine-exponential operator $W_{\psi,\varphi}$ whose slope $A$ is not a root of unity:
$W_{f,g} \in \{W_{\psi,\varphi}\}'$ if and only if $g(z) = \beta z + (1-\beta) d$ and
$f(z) = f(d) e^{\alpha_0 (1-\beta)(z - d)}$ for some $\beta \in \mathbb{C}$ satisfying the
Fock boundedness condition. -/
theorem theorem3_commutant_iff_of_params {f g ψ φ : ℂ → ℂ} (hfne : ∃ z₁ : ℂ, f z₁ ≠ 0)
    (hfg : IsWeightedCompSymbol f g) (hψφ : IsWeightedCompSymbol ψ φ) {A B C D : ℂ}
    (hC : C ≠ 0) (hφ : ∀ z : ℂ, φ z = A * z + B)
    (hψ : ∀ z : ℂ, ψ z = C * Complex.exp (D * z)) (hA1 : A ≠ 1)
    (hA_nroot : ∀ n : ℕ, 0 < n → A ^ n ≠ 1) :
    let d : ℂ := B / (1 - A)
    let α₀ : ℂ := D / (1 - A)
    weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) ↔
      ∃ β : ℂ,
        (‖β‖ < 1 ∨
          (‖β‖ = 1 ∧ α₀ * (1 - β) + β * starRingEnd ℂ ((1 - β) * d) = 0)) ∧
        (∀ z : ℂ, g z = β * z + (1 - β) * d) ∧
        (∀ z : ℂ, f z = f d * Complex.exp (α₀ * (1 - β) * (z - d))) := by
  dsimp only
  refine ⟨fun hcomm ↦ ?_, ?_⟩
  · have hgd : g (B / (1 - A)) = B / (1 - A) :=
      lemma2_fixed_point_div hfne hfg hψφ hC hφ hψ hA1 hcomm
    by_cases hA0 : A = 0
    · subst hA0
      simp only [sub_zero, div_one] at hgd ⊢
      have hsym_eq :=
        ((lemma1_commutant_iff (exists_mul_comp_ne_zero hfne hC hψ) hfg hψφ).mp hcomm).1
      have hf_rel : ∀ z : ℂ, f z * Complex.exp (D * g z) = f B * Complex.exp (D * z) := by
        intro z
        have hz := hsym_eq z
        rw [hψ (g z), hψ z, hφ z, zero_mul, zero_add] at hz
        have hL : f z * (C * Complex.exp (D * g z)) = C * (f z * Complex.exp (D * g z)) := by ring
        have hR : C * Complex.exp (D * z) * f B = C * (f B * Complex.exp (D * z)) := by ring
        rw [hL, hR] at hz
        exact mul_left_cancel₀ hC hz
      have hfd0 : f B ≠ 0 := by
        obtain ⟨z₁, hz₁⟩ := hfne
        intro h0
        have hz1 := hf_rel z₁
        rw [h0, zero_mul] at hz1
        exact mul_ne_zero hz₁ (Complex.exp_ne_zero _) hz1
      have hbigO : g =O[cobounded ℂ] (· ^ 1) := linear_growth_of_constant_comp hfg hfd0 hf_rel
      obtain ⟨p, hpdeg, hgp⟩ := hfg.2.1.exists_eq_polynomial_eval_of_isBigO_pow hbigO
      obtain ⟨β, b₀, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hpdeg
      have hg_aff : ∀ z : ℂ, g z = β * z + b₀ := fun z ↦ by
        rw [hgp]
        simp
      have hb₀ : b₀ = (1 - β) * B := by
        have hB := hg_aff B
        rw [hgd] at hB
        linear_combination -hB
      have hg : ∀ z : ℂ, g z = β * z + (1 - β) * B := fun z ↦ by rw [hg_aff z, hb₀]
      obtain ⟨hf, hβ⟩ := beta_cond_of_affine_g_and_exp_f hfg hfd0 hg hf_rel
      exact ⟨β, hβ, hg, hf⟩
    · let d : ℂ := B / (1 - A)
      let α₀ : ℂ := D / (1 - A)
      have heig0 : weightedComp ψ φ hψφ (eigenvecOmega d α₀ 0) =
          (A ^ 0 * ψ d) • eigenvecOmega d α₀ 0 :=
        (theorem2_eigenvectors hψφ hφ hψ hA1 0).2
      have heig1 : weightedComp ψ φ hψφ (eigenvecOmega d α₀ 1) =
          (A ^ 1 * ψ d) • eigenvecOmega d α₀ 1 :=
        (theorem2_eigenvectors hψφ hφ hψ hA1 1).2
      have hu0 : weightedComp ψ φ hψφ (weightedComp f g hfg (eigenvecOmega d α₀ 0)) =
          (A ^ 0 * ψ d) • weightedComp f g hfg (eigenvecOmega d α₀ 0) := by
        have hcomp := congrArg
          (fun T : FockSpace →L[ℂ] FockSpace ↦ T (eigenvecOmega d α₀ 0))
          ((mem_commutant_iff).mp hcomm)
        change weightedComp f g hfg (weightedComp ψ φ hψφ (eigenvecOmega d α₀ 0)) =
          weightedComp ψ φ hψφ (weightedComp f g hfg (eigenvecOmega d α₀ 0)) at hcomp
        rw [← hcomp, heig0, map_smul]
      have hu1 : weightedComp ψ φ hψφ (weightedComp f g hfg (eigenvecOmega d α₀ 1)) =
          (A ^ 1 * ψ d) • weightedComp f g hfg (eigenvecOmega d α₀ 1) := by
        have hcomp := congrArg
          (fun T : FockSpace →L[ℂ] FockSpace ↦ T (eigenvecOmega d α₀ 1))
          ((mem_commutant_iff).mp hcomm)
        change weightedComp f g hfg (weightedComp ψ φ hψφ (eigenvecOmega d α₀ 1)) =
          weightedComp ψ φ hψφ (weightedComp f g hfg (eigenvecOmega d α₀ 1)) at hcomp
        rw [← hcomp, heig1, map_smul]
      obtain ⟨γ₀, hγ₀⟩ :=
        eigenspace_eq_span_eigenvecOmega hψφ hC hφ hψ hA0 hA1 hA_nroot hu0
      obtain ⟨γ₁, hγ₁⟩ :=
        eigenspace_eq_span_eigenvecOmega hψφ hC hφ hψ hA0 hA1 hA_nroot hu1
      have hγ₀_eval : ∀ z : ℂ, f z * Complex.exp (α₀ * g z) = γ₀ * Complex.exp (α₀ * z) := by
        intro z
        have hz := congrArg (fun u : FockSpace ↦ u z) hγ₀
        simpa [Complex.fockWeightedComp_apply, eigenvecOmega_apply] using hz
      have hγ₀_eq : γ₀ = f d := by
        have hd_eval := hγ₀_eval d
        rw [hgd] at hd_eval
        exact (mul_right_cancel₀ (Complex.exp_ne_zero _) hd_eval).symm
      have hf_rel : ∀ z : ℂ, f z * Complex.exp (α₀ * g z) = f d * Complex.exp (α₀ * z) := by
        intro z
        rw [← hγ₀_eq]
        exact hγ₀_eval z
      have hfd0 : f d ≠ 0 := by
        obtain ⟨z₁, hz₁⟩ := hfne
        intro h0
        have hz1 := hf_rel z₁
        rw [h0, zero_mul] at hz1
        exact mul_ne_zero hz₁ (Complex.exp_ne_zero _) hz1
      have hγ₁_eval : ∀ z : ℂ, f d * (g z - d) = γ₁ * (z - d) := by
        intro z
        have hz := congrArg (fun u : FockSpace ↦ u z) hγ₁
        rw [Complex.fockWeightedComp_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
          eigenvecOmega_apply, eigenvecOmega_apply, pow_one, pow_one] at hz
        have hL : f z * ((g z - d) * Complex.exp (α₀ * g z)) =
            (f z * Complex.exp (α₀ * g z)) * (g z - d) := by ring
        have hR : γ₁ * ((z - d) * Complex.exp (α₀ * z)) =
            (γ₁ * (z - d)) * Complex.exp (α₀ * z) := by ring
        rw [hL, hR, hf_rel z] at hz
        rw [mul_assoc (f d), mul_comm (Complex.exp (α₀ * z)), ← mul_assoc] at hz
        exact mul_right_cancel₀ (Complex.exp_ne_zero _) hz
      let β : ℂ := γ₁ / f d
      have hg : ∀ z : ℂ, g z = β * z + (1 - β) * d := by
        intro z
        have hz := hγ₁_eval z
        have hdiv : g z - d = β * (z - d) := by
          dsimp only [β]
          field_simp [hfd0]
          linear_combination hz
        linear_combination hdiv
      obtain ⟨hf, hβ⟩ := beta_cond_of_affine_g_and_exp_f hfg hfd0 hg hf_rel
      exact ⟨β, hβ, hg, hf⟩
  · rintro ⟨β, _, hg, hf⟩
    exact commutant_suff_of_affine_exp hfg hψφ hφ hψ hA1 hg hf

/-- Intrinsic characterization of the commutant $\{W_{\psi,\varphi}\}'$ for a
$J_{a,b,c}$-complex symmetric weighted composition operator $W_{\psi,\varphi}$ whose
composition symbol $\varphi$ has a unique fixed point and whose slope $A = \varphi(1) - \varphi(0)$
is not a root of unity. -/
theorem theorem3_commutant_iff {f g ψ φ : ℂ → ℂ} (hfne : ∃ z₁ : ℂ, f z₁ ≠ 0)
    (hψne : ∃ z₀ : ℂ, ψ z₀ ≠ 0) (hfg : IsWeightedCompSymbol f g)
    (hψφ : IsWeightedCompSymbol ψ φ) {a b c : ℂ} (hp : IsConjParams a b c)
    (hsymm : IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ))
    (huniq : ∃! d : ℂ, φ d = d)
    (hslope : ∀ n : ℕ, 0 < n → (φ 1 - φ 0) ^ n ≠ 1) :
    let A : ℂ := φ 1 - φ 0
    let d : ℂ := φ 0 / (1 - A)
    let α₀ : ℂ := (deriv ψ 0 / ψ 0) / (1 - A)
    weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) ↔
      ∃ β : ℂ,
        (‖β‖ < 1 ∨
          (‖β‖ = 1 ∧ α₀ * (1 - β) + β * starRingEnd ℂ ((1 - β) * d) = 0)) ∧
        (∀ z : ℂ, g z = β * z + (1 - β) * d) ∧
        (∀ z : ℂ, f z = f d * Complex.exp (α₀ * (1 - β) * (z - d))) := by
  obtain ⟨A, B, C, D, hC, hφ, hψ, _, _, hA1, _⟩ :=
    theorem2_eigenvectors_of_isCSymmetric hψne hψφ hp hsymm huniq
  have hA_eq : φ 1 - φ 0 = A := by rw [hφ 1, hφ 0]; ring
  have hB_eq : φ 0 = B := by rw [hφ 0]; ring
  have hD_eq : deriv ψ 0 / ψ 0 = D := by
    have hψ_fun : ψ = fun z : ℂ ↦ C * Complex.exp (D * z) := funext hψ
    have harg : DifferentiableAt ℂ (fun z : ℂ ↦ D * z) 0 := by fun_prop
    have hderiv0 : deriv ψ 0 = C * D := by
      rw [hψ_fun, deriv_const_mul _ harg.cexp, deriv_cexp harg,
        deriv_const_mul _ differentiableAt_id, deriv_id'']
      simp
    have hψ0 : ψ 0 = C := by rw [hψ 0]; simp
    rw [hderiv0, hψ0]
    exact mul_div_cancel_left₀ D hC
  have hA_nroot : ∀ n : ℕ, 0 < n → A ^ n ≠ 1 := by
    intro n hn
    rw [← hA_eq]
    exact hslope n hn
  dsimp only
  rw [hA_eq, hB_eq, hD_eq]
  exact theorem3_commutant_iff_of_params hfne hfg hψφ hC hφ hψ hA1 hA_nroot

/-- Strict contraction specialization of `theorem3_commutant_iff`: when
`‖φ 1 - φ 0‖ < 1`, both the unique fixed point of $\varphi$ and the non-root-of-unity condition on
its slope hold automatically. -/
theorem theorem3_commutant_iff_of_norm_lt_one {f g ψ φ : ℂ → ℂ} (hfne : ∃ z₁ : ℂ, f z₁ ≠ 0)
    (hψne : ∃ z₀ : ℂ, ψ z₀ ≠ 0) (hfg : IsWeightedCompSymbol f g)
    (hψφ : IsWeightedCompSymbol ψ φ) {a b c : ℂ} (hp : IsConjParams a b c)
    (hsymm : IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ))
    (hAnorm : ‖φ 1 - φ 0‖ < 1) :
    let A : ℂ := φ 1 - φ 0
    let d : ℂ := φ 0 / (1 - A)
    let α₀ : ℂ := (deriv ψ 0 / ψ 0) / (1 - A)
    weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) ↔
      ∃ β : ℂ,
        (‖β‖ < 1 ∨
          (‖β‖ = 1 ∧ α₀ * (1 - β) + β * starRingEnd ℂ ((1 - β) * d) = 0)) ∧
        (∀ z : ℂ, g z = β * z + (1 - β) * d) ∧
        (∀ z : ℂ, f z = f d * Complex.exp (α₀ * (1 - β) * (z - d))) := by
  obtain ⟨A, B, _, _, _, hφ, _, _, _⟩ := (theorem1_complexSymmetric_iff hψne hψφ hp).mp hsymm
  have hA_eq : φ 1 - φ 0 = A := by rw [hφ 1, hφ 0]; ring
  have hA1 : A ≠ 1 := by
    intro h1
    rw [hA_eq, h1, norm_one] at hAnorm
    exact lt_irrefl _ hAnorm
  have h1A : 1 - A ≠ 0 := sub_ne_zero.mpr hA1.symm
  have huniq : ∃! d : ℂ, φ d = d := by
    refine ⟨B / (1 - A), ?_, fun d hd ↦ ?_⟩
    · dsimp only
      rw [hφ]
      field_simp [h1A]
      ring
    · dsimp only at hd
      rw [hφ] at hd
      have hlin : (1 - A) * d = B := by linear_combination -hd
      calc d = ((1 - A) * d) / (1 - A) := by field_simp [h1A]
        _ = B / (1 - A) := by rw [hlin]
  have hslope : ∀ n : ℕ, 0 < n → (φ 1 - φ 0) ^ n ≠ 1 := by
    intro n hn heq
    have hnorm := congrArg norm heq
    rw [norm_pow, norm_one] at hnorm
    exact (pow_lt_one₀ (norm_nonneg _) hAnorm hn.ne').ne hnorm
  exact theorem3_commutant_iff hfne hψne hfg hψφ hp hsymm huniq hslope

end Papers.arxiv_2606_25544
