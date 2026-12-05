module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "An
   extension of Ramanujan-Guinand identity for the Dedekind zeta function and a new formula for
   $\zeta_\mathbb{F}(2)$ and $\zeta_\mathbb{F}(2m+1)$", arXiv:2608.07094,
   https://arxiv.org/abs/2608.07094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexMellin
public import PaperLib.Analysis.SpecialFunctions.SteenFunction
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Number-Field Steen Kernel $V_{\mathbb{F}, z}$ and Mellin–Barnes Identities

Formalization of the number-field Steen kernel $V_{\mathbb{F}, z}$ (Eqs. 1.14–1.15), its
analyticity, rapid decay, locally uniform bounds, and continuity in $z$, the duplicated
Mellin–Barnes representation and forward Mellin transform (Eq. 3.5 and Lemma 3.1), parameter
reflection symmetry (Lemma 3.2), and Legendre duplication reduction at $z = 1$ from Bansal–Maji
(`arXiv:2608.07094v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_07094.steenLog_pair_eq_besselKC`, `steenV_pair_eq_besselKC`: two-parameter
  Steen evaluations via `Complex.besselKC`.
* `Papers.arxiv_2608_07094.steenParamsF`, `steenVFLog`, `steenVF`: number-field parameter
  multiset, logarithmic-chart kernel, and principal-branch kernel.
* `Papers.arxiv_2608_07094.steenVFLog_two_mul_eq_verticalLineIntegral`, `mellin_steenVF_sq`,
  `steenVFLog_two_mul_eq`, `steenVF_sq_eq`, `steenVFLog_one_two_mul`, `steenVF_one_sq_eq`.

## Source correspondence

* Section 1 (`arXiv:2608.07094v1`): `\label{Bessel fn formula}`, `\label{Short notation}`.
* Section 3 (`arXiv:2608.07094v1`): `\label{Inverse Mellin}`,
  `\label{Lemma reln bw V_z and V_-z}`.
* Section 4 (`arXiv:2608.07094v1`): Legendre duplication reduction of $V_{\mathbb{F}, 1}$ in
  proof of `\label{Case z=1 F}`.

## Formalization Notes

* Lemma 3.2 states $|\mathrm{Arg}(x)| < \pi d / 2$ for the
  principal-branch square $V_{\mathbb{F}, z}(x^2) = x^z V_{\mathbb{F}, -z}(x^2)$; this holds on
  the right half-plane $\mathrm{Re}(x) > 0$ (`steenVF_sq_eq`) and on the full universal cover
  $|\mathrm{Im}(u)| < \pi d / 2$ (`steenVFLog_two_mul_eq`), while for $d \ge 2$ and
  $\mathrm{Re}(x) \le 0$ the principal logarithm of $x^2$ crosses the branch cut.
-/

public section

open Filter MeasureTheory NumberField.InfinitePlace Set
open scoped Topology

namespace Papers.arxiv_2608_07094

/-! ### Two-parameter Steen function in terms of $K_\nu$ -/

/-- The logarithmic-chart Steen function for `{a, b}` evaluates on `|u.im| < π` to
`2 * exp (((a + b) / 2) * u) * K_{a - b}(2 * exp (u / 2))`. -/
theorem steenLog_pair_eq_besselKC (a b : ℂ) {u : ℂ} (hu : |u.im| < Real.pi) :
    Complex.steenLog ({a, b} : Multiset ℂ) u =
      2 * Complex.exp (((a + b) / 2) * u) *
        Complex.besselKC (a - b) (2 * Complex.exp (u / 2)) := by
  rw [Complex.steenLog_apply]
  refine Eq.trans (verticalLineIntegral_congr fun _ ↦ by simp [Multiset.insert_eq_cons])
    (Complex.verticalLineIntegral_Gamma_mul_Gamma_eq_besselKC a b
      (Complex.neg_re_lt_steenCutoff (by simp)) (Complex.neg_re_lt_steenCutoff (by simp)) hu)

/-- On `Complex.slitPlane`, `steenV {a, b} w` evaluates to
`2 * w ^ ((a + b) / 2) * K_{a - b}(2 * w ^ (1 / 2))`. -/
theorem steenV_pair_eq_besselKC (a b : ℂ) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    Complex.steenV ({a, b} : Multiset ℂ) w =
      2 * w ^ ((a + b) / 2) * Complex.besselKC (a - b) (2 * w ^ (1 / 2 : ℂ)) := by
  let p : Multiset ℂ := {a, b}
  have hp : p ≠ 0 := by simp [p, Multiset.insert_eq_cons]
  have harg_ne : w.arg ≠ Real.pi := fun hpi ↦ by
    obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp hpi
    exact (Complex.mem_slitPlane_iff.mp hw).elim (fun hpos ↦ by linarith) fun hne ↦ hne him
  have harg : |w.arg| < Real.pi * (p.card : ℝ) / 2 := by
    rw [show p.card = 2 by simp [p, Multiset.insert_eq_cons], Nat.cast_ofNat,
      mul_div_cancel_right₀ _ two_ne_zero]
    exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg w, lt_of_le_of_ne (Complex.arg_le_pi w) harg_ne⟩
  rw [Complex.steenV_eq_holomorphicMellinInv hp (fun _ hz ↦ Complex.neg_re_lt_steenCutoff hz)
      (Complex.slitPlane_ne_zero hw) harg,
    show (fun s : ℂ ↦ (p.map fun z ↦ Complex.Gamma (s + z)).prod) =
        fun s : ℂ ↦ Complex.Gamma (s + a) * Complex.Gamma (s + b) by
      ext s; simp [p, Multiset.insert_eq_cons]]
  exact Complex.holomorphicMellinInv_Gamma_mul_Gamma_eq_besselKC a b
    (Complex.neg_re_lt_steenCutoff (by simp [p]))
    (Complex.neg_re_lt_steenCutoff (by simp [p])) hw

/-! ### Number-field Steen parameter multiset and $V_{\mathbb{F}, z}$ -/

/-- Parameter multiset `(0)_{r₁ + r₂} + (z / 2)_{r₁ + r₂} + (1 / 2)_{r₂} + ((1 + z) / 2)_{r₂}`
of cardinality `2 * [F : ℚ]` defining the number-field Steen kernel for `F`. -/
noncomputable def steenParamsF (F : Type*) [Field F] [NumberField F] (z : ℂ) : Multiset ℂ :=
  Multiset.replicate (nrRealPlaces F + nrComplexPlaces F) 0 +
    Multiset.replicate (nrRealPlaces F + nrComplexPlaces F) (z / 2) +
    Multiset.replicate (nrComplexPlaces F) (1 / 2) +
    Multiset.replicate (nrComplexPlaces F) ((1 + z) / 2)

/-- Unfolding equation for `steenParamsF`. -/
theorem steenParamsF_def (F : Type*) [Field F] [NumberField F] (z : ℂ) :
    steenParamsF F z =
      Multiset.replicate (nrRealPlaces F + nrComplexPlaces F) 0 +
        Multiset.replicate (nrRealPlaces F + nrComplexPlaces F) (z / 2) +
        Multiset.replicate (nrComplexPlaces F) (1 / 2) +
        Multiset.replicate (nrComplexPlaces F) ((1 + z) / 2) := by rfl

/-- The number-field Steen parameter multiset has cardinality `2 * Module.finrank ℚ F`. -/
@[simp]
theorem card_steenParamsF (F : Type*) [Field F] [NumberField F] (z : ℂ) :
    (steenParamsF F z).card = 2 * Module.finrank ℚ F := by
  have := card_add_two_mul_card_eq_rank F
  rw [steenParamsF_def]; simp only [Multiset.card_add, Multiset.card_replicate]; omega

/-- The parameter multiset `steenParamsF F z` is nonempty for every number field `F`. -/
theorem steenParamsF_ne_zero (F : Type*) [Field F] [NumberField F] (z : ℂ) :
    steenParamsF F z ≠ 0 := by
  have : 0 < Module.finrank ℚ F := Module.finrank_pos
  exact Multiset.card_pos.mp (by rw [card_steenParamsF]; omega)

/-- Over `ℚ`, the number-field Steen parameter multiset reduces to `{0, z / 2}`. -/
@[simp]
theorem steenParamsF_rat (z : ℂ) : steenParamsF ℚ z = {0, z / 2} := by
  rw [steenParamsF_def, nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ),
    nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)]
  simp [Multiset.insert_eq_cons]

/-- Universal-cover number-field Steen kernel `V_{F, z}(exp u)` in logarithmic coordinates `u`. -/
noncomputable def steenVFLog (F : Type*) [Field F] [NumberField F] (z u : ℂ) : ℂ :=
  Complex.steenLog (steenParamsF F z) u

/-- Function-level unfolding equation for `steenVFLog`. -/
theorem steenVFLog_def (F : Type*) [Field F] [NumberField F] :
    steenVFLog F = fun z u ↦ Complex.steenLog (steenParamsF F z) u := by rfl

/-- Pointwise evaluation equation for `steenVFLog`. -/
@[simp]
theorem steenVFLog_apply (F : Type*) [Field F] [NumberField F] (z u : ℂ) :
    steenVFLog F z u = Complex.steenLog (steenParamsF F z) u := by rfl

/-- Principal-branch number-field Steen kernel `V_{F, z}(w)`, totalized to `0` at `w = 0`. -/
noncomputable def steenVF (F : Type*) [Field F] [NumberField F] (z w : ℂ) : ℂ :=
  Complex.steenV (steenParamsF F z) w

/-- Function-level unfolding equation for `steenVF`. -/
theorem steenVF_def (F : Type*) [Field F] [NumberField F] :
    steenVF F = fun z w ↦ Complex.steenV (steenParamsF F z) w := by rfl

/-- Pointwise evaluation equation for `steenVF`. -/
@[simp]
theorem steenVF_apply (F : Type*) [Field F] [NumberField F] (z w : ℂ) :
    steenVF F z w = Complex.steenV (steenParamsF F z) w := by rfl

private lemma mem_steenParamsF_cases (F : Type*) [Field F] [NumberField F] {z w : ℂ}
    (hw : w ∈ steenParamsF F z) :
    w = 0 ∨ w = z / 2 ∨ w = 1 / 2 ∨ w = (1 + z) / 2 := by
  rw [steenParamsF_def, Multiset.mem_add, Multiset.mem_add, Multiset.mem_add] at hw
  rcases hw with ((h1 | h2) | h3) | h4
  · exact Or.inl (Multiset.eq_of_mem_replicate h1)
  · exact Or.inr (Or.inl (Multiset.eq_of_mem_replicate h2))
  · exact Or.inr (Or.inr (Or.inl (Multiset.eq_of_mem_replicate h3)))
  · exact Or.inr (Or.inr (Or.inr (Multiset.eq_of_mem_replicate h4)))

private lemma neg_re_lt_of_mem_steenParamsF (F : Type*) [Field F] [NumberField F] {z : ℂ} {c : ℝ}
    (hc0 : 0 < c) (hcz : -z.re / 2 < c) {w : ℂ} (hw : w ∈ steenParamsF F z) : -w.re < c := by
  rcases mem_steenParamsF_cases F hw with rfl | rfl | rfl | rfl
  · simpa using hc0
  · simpa [div_eq_mul_inv] using hcz
  · linarith [show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num]
  · linarith [show (((1 + z) / 2 : ℂ)).re = (1 + z.re) / 2 by simp [add_div]]

private lemma log_sq_of_re_pos {x : ℂ} (hx : 0 < x.re) :
    Complex.log (x ^ 2) = 2 * Complex.log x := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  have hsq : x ^ 2 = Complex.exp (2 * Complex.log x) := calc
    x ^ 2 = x * x := sq x
    _ = Complex.exp (Complex.log x) * Complex.exp (Complex.log x) := by rw [Complex.exp_log hx0]
    _ = Complex.exp (2 * Complex.log x) := by rw [← Complex.exp_add, two_mul]
  have him : (2 * Complex.log x).im = 2 * x.arg := by simp [Complex.log_im]
  rw [hsq, Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith)]

private lemma half_pi_mul_two_finrank (F : Type*) [Field F] [NumberField F] :
    Real.pi * ((2 * Module.finrank ℚ F : ℕ) : ℝ) / 2 = Real.pi * (Module.finrank ℚ F : ℝ) := by
  push_cast; ring

private lemma abs_im_log_lt_pi_mul_finrank_div_two (F : Type*) [Field F] [NumberField F] {x : ℂ}
    (hx : 0 < x.re) : |(Complex.log x).im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2 := by
  have hd1 : (1 : ℝ) ≤ Module.finrank ℚ F :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne')
  rw [Complex.log_im]
  exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)).trans_le (by nlinarith [Real.pi_pos])

/-- For `w ≠ 0`, `steenVF F z w` agrees with `steenVFLog F z (Complex.log w)`. -/
theorem steenVF_of_ne_zero (F : Type*) [Field F] [NumberField F] (z : ℂ) {w : ℂ} (hw : w ≠ 0) :
    steenVF F z w = steenVFLog F z (Complex.log w) := by
  rw [steenVF_apply, steenVFLog_apply, Complex.steenV_of_ne_zero _ hw]

/-- On `0 < x.re`, `steenVF F z (x ^ 2)` equals `steenVFLog F z (2 * Complex.log x)`. -/
theorem steenVF_sq_eq_steenVFLog (F : Type*) [Field F] [NumberField F] (z : ℂ) {x : ℂ}
    (hx : 0 < x.re) : steenVF F z (x ^ 2) = steenVFLog F z (2 * Complex.log x) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  rw [steenVF_of_ne_zero F z (pow_ne_zero 2 hx0), log_sq_of_re_pos hx]

/-- Over `ℚ`, `steenVFLog ℚ z (2 * u)` simplifies on `|u.im| < π / 2` to
`2 * exp ((z / 2) * u) * K_{z / 2}(2 * exp u)`. -/
theorem steenVFLog_rat_two_mul (z : ℂ) {u : ℂ} (hu : |u.im| < Real.pi / 2) :
    steenVFLog ℚ z (2 * u) =
      2 * Complex.exp ((z / 2) * u) * Complex.besselKC (z / 2) (2 * Complex.exp u) := by
  have hu2 : |(2 * u).im| < Real.pi := by
    rw [show (2 * u).im = 2 * u.im by simp, abs_mul, abs_of_pos two_pos]; linarith
  rw [steenVFLog_apply, steenParamsF_rat, steenLog_pair_eq_besselKC 0 (z / 2) hu2, zero_sub,
    Complex.besselKC_neg_left, show (0 + z / 2) / 2 * (2 * u) = z / 2 * u by ring,
    show 2 * u / 2 = u by ring]

/-- Over `ℚ`, `steenVF ℚ z (x ^ 2)` simplifies on `0 < x.re` to
`2 * x ^ (z / 2) * K_{z / 2}(2 * x)`. -/
theorem steenVF_rat_sq (z : ℂ) {x : ℂ} (hx : 0 < x.re) :
    steenVF ℚ z (x ^ 2) = 2 * x ^ (z / 2) * Complex.besselKC (z / 2) (2 * x) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have harg : |(Complex.log x).im| < Real.pi / 2 := by
    simpa only [Complex.log_im] using Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  rw [steenVF_sq_eq_steenVFLog ℚ z hx, steenVFLog_rat_two_mul z harg, Complex.exp_log hx0,
    Complex.cpow_def_of_ne_zero hx0, mul_comm (Complex.log x) (z / 2)]

/-- `steenVFLog F z` is complex-analytic on `{u : ℂ | |u.im| < π * Module.finrank ℚ F}`. -/
theorem analyticOnNhd_steenVFLog (F : Type*) [Field F] [NumberField F] (z : ℂ) :
    AnalyticOnNhd ℂ (steenVFLog F z) {u : ℂ | |u.im| < Real.pi * (Module.finrank ℚ F : ℝ)} := by
  have h := Complex.analyticOnNhd_steenLog (steenParamsF_ne_zero F z)
  rwa [card_steenParamsF, half_pi_mul_two_finrank] at h

/-- Rapid exponential decay of `steenVFLog F z u` on closed sub-strips `|u.im| ≤ θ`
(`θ < π * Module.finrank ℚ F`) along any abscissa `c > max(0, -z.re / 2)`. -/
theorem exists_norm_steenVFLog_le_exp_neg_mul (F : Type*) [Field F] [NumberField F] (z : ℂ)
    {c θ : ℝ} (hc0 : 0 < c) (hcz : -z.re / 2 < c)
    (hθ : θ < Real.pi * (Module.finrank ℚ F : ℝ)) :
    ∃ M > 0, ∀ u : ℂ, |u.im| ≤ θ → ‖steenVFLog F z u‖ ≤ M * Real.exp (-c * u.re) := by
  refine Complex.exists_norm_steenLog_le_exp_neg_mul (steenParamsF_ne_zero F z)
    (fun _ hw ↦ neg_re_lt_of_mem_steenParamsF F hc0 hcz hw) ?_
  rwa [card_steenParamsF, half_pi_mul_two_finrank]

/-! ### Locally uniform bounds and continuity in the parameter $z$ -/

private lemma norm_prod_map_le_pow {s : Multiset ℂ} {f : ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ w ∈ s, ‖f w‖ ≤ B) : ‖(s.map f).prod‖ ≤ B ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s' ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
    exact mul_le_mul (hf a (Multiset.mem_cons_self a s'))
      (ih fun w hw ↦ hf w (Multiset.mem_cons_of_mem hw)) (norm_nonneg _) hB

private lemma exists_norm_steenIntegrand_le (F : Type*) [Field F] [NumberField F]
    {R c δ : ℝ} (hR : 0 ≤ R) (hc : R / 2 < c) (hδ0 : 0 < δ)
    (hδ : δ < Real.pi * (Module.finrank ℚ F : ℝ)) :
    ∃ M > 0, ∀ z : ℂ, ‖z‖ ≤ R → ∀ {u : ℂ} {θ : ℝ}, |u.im| ≤ θ → ∀ t : ℝ,
      ‖((steenParamsF F z).map fun w ↦
          Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + w)).prod *
        Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * u)‖ ≤
      M * Real.exp (-c * u.re) * Real.exp (-(δ - θ) * |t|) := by
  let d : ℕ := Module.finrank ℚ F
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  let δ₁ : ℝ := δ / (2 * (d : ℝ))
  have hδ₁_pos : 0 < δ₁ := div_pos hδ0 (by positivity)
  have hδ₁_lt : δ₁ < Real.pi * (({0} : Multiset ℂ).card : ℝ) / 2 := by
    simp only [Multiset.card_singleton, Nat.cast_one, mul_one, δ₁]
    rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have ha₀ : ∀ w ∈ ({0} : Multiset ℂ), -w.re < c - R / 2 := fun w hw ↦ by
    rw [Multiset.mem_singleton.mp hw]; simp; linarith
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := Complex.exists_norm_prod_Gamma_le_exp_neg_mul
    (Multiset.singleton_ne_zero (0 : ℂ)) ha₀ (c₂ := c + (1 + R) / 2) (by linarith) hδ₁_lt
  let B₁ : ℝ := M₁ * Real.exp (δ₁ * R)
  have hB₁_pos : 0 < B₁ := mul_pos hM₁_pos (Real.exp_pos _)
  refine ⟨B₁ ^ (2 * d), pow_pos hB₁_pos _, fun z hz {u θ} hu_im t ↦ ?_⟩
  have hz_re := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hz_im := (Complex.abs_im_le_norm z).trans hz
  have hfactor : ∀ w ∈ steenParamsF F z,
      ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + w)‖ ≤ B₁ * Real.exp (-δ₁ * |t|) := by
    intro w hw
    have hw_bd : -R / 2 ≤ w.re ∧ w.re ≤ (1 + R) / 2 ∧ |w.im| ≤ R := by
      rcases mem_steenParamsF_cases F hw with rfl | rfl | rfl | rfl
      · exact ⟨by simp; linarith, by simp only [Complex.zero_re]; positivity, by simp [hR]⟩
      · refine ⟨by simp; linarith, by simp; linarith, ?_⟩
        rw [Complex.div_ofNat_im, abs_div, Nat.abs_ofNat]; linarith
      · exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; exact hR⟩
      · refine ⟨by simp [add_div]; linarith, by simp [add_div]; linarith, ?_⟩
        rw [show (((1 + z) / 2 : ℂ)).im = z.im / 2 by simp [add_div], abs_div, Nat.abs_ofNat]
        linarith
    have hsingle := hM₁ (c + w.re) ⟨by linarith [hw_bd.1], by linarith [hw_bd.2.1]⟩ (t + w.im)
    simp only [Multiset.map_singleton, Multiset.prod_singleton, add_zero] at hsingle
    rw [show (c : ℂ) + (t : ℂ) * Complex.I + w =
        ((c + w.re : ℝ) : ℂ) + ((t + w.im : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp]
    have htri : |t| ≤ |w.im| + |t + w.im| := by simpa using abs_sub_le t (t + w.im) 0
    have hexp : -δ₁ * |t + w.im| ≤ δ₁ * R + (-δ₁ * |t|) := by nlinarith [hw_bd.2.2]
    exact hsingle.trans <| by
      dsimp only [B₁]; rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hM₁_pos.le
  have hprod := norm_prod_map_le_pow (mul_nonneg hB₁_pos.le (Real.exp_pos _).le) hfactor
  have hd_ne : (Module.finrank ℚ F : ℝ) ≠ 0 := hd_pos.ne'
  have hprod' : ‖((steenParamsF F z).map fun w ↦
        Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + w)).prod‖ ≤
      B₁ ^ (2 * d) * Real.exp (-δ * |t|) := by
    rw [card_steenParamsF F z, mul_pow, ← Real.exp_nat_mul] at hprod
    exact hprod.trans_eq (by congr 2; dsimp only [δ₁, d]; push_cast; field_simp [hd_ne])
  have him : t * u.im ≤ θ * |t| := (le_abs_self _).trans <| by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hu_im (abs_nonneg t)
  rw [norm_mul, Complex.norm_exp,
    show (-((c : ℂ) + (t : ℂ) * Complex.I) * u).re = -c * u.re + t * u.im by simp, Real.exp_add]
  refine (mul_le_mul hprod'
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him) (Real.exp_pos _).le)
    (by positivity) (by positivity)).trans_eq ?_
  rw [show B₁ ^ (2 * d) * Real.exp (-δ * |t|) * (Real.exp (-c * u.re) * Real.exp (θ * |t|)) =
      B₁ ^ (2 * d) * Real.exp (-c * u.re) * (Real.exp (-δ * |t|) * Real.exp (θ * |t|)) by ring,
    ← Real.exp_add]
  congr 2; ring

private lemma integrable_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_mul_Iic hη 0).congr_fun
    (fun _ ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hη) 0).congr_fun
      (fun _ ht ↦ by simp [abs_of_pos ht]) measurableSet_Ioi)

/-- Uniform exponential decay of `steenVFLog F z u` over bounded parameter disks `‖z‖ ≤ R` and
closed horizontal strips `|u.im| ≤ θ` (`θ < π * Module.finrank ℚ F`) along any `c > R / 2`. -/
theorem exists_norm_steenVFLog_le_of_norm_z_le (F : Type*) [Field F] [NumberField F]
    {R c θ : ℝ} (hc : R / 2 < c) (hθ : θ < Real.pi * (Module.finrank ℚ F : ℝ)) :
    ∃ M > 0, ∀ z : ℂ, ‖z‖ ≤ R → ∀ u : ℂ, |u.im| ≤ θ →
      ‖steenVFLog F z u‖ ≤ M * Real.exp (-c * u.re) := by
  rcases lt_or_ge R 0 with hR_neg | hR
  · exact ⟨1, zero_lt_one, fun z hz _ _ ↦ absurd ((norm_nonneg z).trans hz) hR_neg.not_ge⟩
  have hc0 : 0 < c := by linarith
  have hd_pos : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  let θ' : ℝ := max θ 0
  have hθ'_lt : θ' < Real.pi * (Module.finrank ℚ F : ℝ) := max_lt hθ (by positivity)
  let δ : ℝ := (θ' + Real.pi * (Module.finrank ℚ F : ℝ)) / 2
  have hη : 0 < δ - θ' := by dsimp only [δ]; linarith
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_norm_steenIntegrand_le F (δ := δ) hR hc
    (by dsimp only [δ]; positivity) (by dsimp only [δ]; linarith)
  let I_η : ℝ := ∫ t : ℝ, Real.exp (-(δ - θ') * |t|)
  have hI_nn : 0 ≤ I_η := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨(2 * Real.pi)⁻¹ * M₀ * I_η + 1, by positivity, fun z hz u hu ↦ ?_⟩
  have hcz : -z.re / 2 < c := by linarith [abs_le.mp ((Complex.abs_re_le_norm z).trans hz)]
  have hu_θ' : |u.im| ≤ θ' := hu.trans (le_max_left _ _)
  have hu_card : |u.im| < Real.pi * ((steenParamsF F z).card : ℝ) / 2 := by
    rw [card_steenParamsF, half_pi_mul_two_finrank]; exact hu_θ'.trans_lt hθ'_lt
  rw [steenVFLog_apply,
    Complex.steenLog_eq_verticalLineIntegral (steenParamsF_ne_zero F z)
      (fun _ hw ↦ neg_re_lt_of_mem_steenParamsF F hc0 hcz hw) hu_card,
    verticalLineIntegral_def, norm_mul,
    show ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ by
      rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]]
  have hint_le : (∫ t : ℝ, ‖((steenParamsF F z).map fun w ↦
        Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + w)).prod *
      Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * u)‖) ≤
      M₀ * Real.exp (-c * u.re) * I_η := by
    rw [← integral_const_mul]
    exact integral_mono
      (Complex.verticalIntegrable_steenIntegrand (steenParamsF_ne_zero F z)
        (fun _ hw ↦ neg_re_lt_of_mem_steenParamsF F hc0 hcz hw) hu_card).norm
      ((integrable_exp_neg_mul_abs hη).const_mul _) (hM₀ z hz hu_θ')
  exact (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hint_le)
    (by positivity)).trans (by have := Real.exp_pos (-c * u.re); nlinarith)

private lemma prod_Gamma_steenParamsF (F : Type*) [Field F] [NumberField F] (z s : ℂ) :
    ((steenParamsF F z).map fun w ↦ Complex.Gamma (s + w)).prod =
      Complex.Gamma s ^ (nrRealPlaces F + nrComplexPlaces F) *
        Complex.Gamma (s + z / 2) ^ (nrRealPlaces F + nrComplexPlaces F) *
        Complex.Gamma (s + 1 / 2) ^ nrComplexPlaces F *
        Complex.Gamma (s + (1 + z) / 2) ^ nrComplexPlaces F := by
  rw [steenParamsF_def]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    add_zero]

private lemma differentiableAt_Gamma_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ Complex.Gamma w :=
  Complex.differentiableAt_Gamma w fun m hm ↦ by
    linarith [show w.re = -(m : ℝ) by simpa using congrArg Complex.re hm,
      Nat.cast_nonneg (α := ℝ) m]

/-- For `|u.im| < π * Module.finrank ℚ F`, `z ↦ steenVFLog F z u` is continuous on `ℂ`. -/
theorem continuous_steenVFLog_left (F : Type*) [Field F] [NumberField F] {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ)) :
    Continuous (fun z : ℂ ↦ steenVFLog F z u) := by
  rw [continuous_iff_continuousAt]; intro z₀
  let R : ℝ := ‖z₀‖ + 1
  let c : ℝ := R / 2 + 1
  have hc0 : 0 < c := by dsimp only [c, R]; positivity
  let δ : ℝ := (|u.im| + Real.pi * (Module.finrank ℚ F : ℝ)) / 2
  obtain ⟨M₀, _, hM₀⟩ := exists_norm_steenIntegrand_le F (R := R) (c := c) (δ := δ)
    (by dsimp only [R]; positivity) (by dsimp only [c]; linarith)
    (by dsimp only [δ]; linarith [abs_nonneg u.im]) (by dsimp only [δ]; linarith)
  let Φ : ℂ → ℝ → ℂ := fun z t ↦
    ((steenParamsF F z).map fun w ↦ Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + w)).prod *
      Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * u)
  have hball_le : ∀ z ∈ Metric.ball z₀ 1, ‖z‖ ≤ R := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri := norm_add_le (z - z₀) z₀
    rw [sub_add_cancel] at htri; dsimp only [R]; linarith
  have hcz_of_le : ∀ z : ℂ, ‖z‖ ≤ R → -z.re / 2 < c := fun z hz ↦ by
    dsimp only [c]; linarith [abs_le.mp ((Complex.abs_re_le_norm z).trans hz)]
  have hu_card : ∀ z : ℂ, |u.im| < Real.pi * ((steenParamsF F z).card : ℝ) / 2 := fun z ↦ by
    rw [card_steenParamsF, half_pi_mul_two_finrank]; exact hu
  have hmeas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (Φ z) volume := by
    filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
    exact (Complex.verticalIntegrable_steenIntegrand (steenParamsF_ne_zero F z)
      (fun _ hw ↦ neg_re_lt_of_mem_steenParamsF F hc0 (hcz_of_le z (hball_le z hz)) hw)
      (hu_card z)).aestronglyMeasurable
  have hbound : ∀ᶠ z in 𝓝 z₀, ∀ᵐ t : ℝ,
      ‖Φ z t‖ ≤ M₀ * Real.exp (-c * u.re) * Real.exp (-(δ - |u.im|) * |t|) := by
    filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
    exact .of_forall (hM₀ z (hball_le z hz) le_rfl)
  have hcont_pt : ∀ᵐ t : ℝ, ContinuousAt (fun z ↦ Φ z t) z₀ := .of_forall fun t ↦ by
    let s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = c := by simp [s]
    have hz₀_c := hcz_of_le z₀ (by dsimp only [R]; linarith)
    have hc1 : ContinuousAt (fun z : ℂ ↦ Complex.Gamma (s + z / 2)) z₀ :=
      ContinuousAt.comp (g := Complex.Gamma) (f := fun z : ℂ ↦ s + z / 2)
        (differentiableAt_Gamma_of_re_pos
          (by rw [Complex.add_re, Complex.div_ofNat_re, hs_re]; linarith)).continuousAt
        (by fun_prop : Continuous fun z : ℂ ↦ s + z / 2).continuousAt
    have hc2 : ContinuousAt (fun z : ℂ ↦ Complex.Gamma (s + (1 + z) / 2)) z₀ :=
      ContinuousAt.comp (g := Complex.Gamma) (f := fun z : ℂ ↦ s + (1 + z) / 2)
        (differentiableAt_Gamma_of_re_pos (by
          rw [Complex.add_re, hs_re, show ((1 + z₀) / 2).re = (1 + z₀.re) / 2 by simp [add_div]]
          linarith)).continuousAt
        (by fun_prop : Continuous fun z : ℂ ↦ s + (1 + z) / 2).continuousAt
    rw [show (fun z : ℂ ↦ Φ z t) = fun z : ℂ ↦
        (Complex.Gamma s ^ (nrRealPlaces F + nrComplexPlaces F) *
          Complex.Gamma (s + z / 2) ^ (nrRealPlaces F + nrComplexPlaces F) *
          Complex.Gamma (s + 1 / 2) ^ nrComplexPlaces F *
          Complex.Gamma (s + (1 + z) / 2) ^ nrComplexPlaces F) * Complex.exp (-s * u) by
      ext z; dsimp only [Φ, s]; rw [prod_Gamma_steenParamsF]]
    exact (((continuousAt_const.mul (hc1.pow _)).mul continuousAt_const).mul (hc2.pow _)).mul
      continuousAt_const
  have hint_cont : ContinuousAt (fun z : ℂ ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, Φ z t) z₀ :=
    continuousAt_const.mul (MeasureTheory.continuousAt_of_dominated hmeas hbound
      ((integrable_exp_neg_mul_abs (by dsimp only [δ]; linarith)).const_mul _) hcont_pt)
  refine hint_cont.congr ?_
  filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
  rw [steenVFLog_apply,
    Complex.steenLog_eq_verticalLineIntegral (steenParamsF_ne_zero F z)
      (fun _ hw ↦ neg_re_lt_of_mem_steenParamsF F hc0 (hcz_of_le z (hball_le z hz)) hw)
      (hu_card z),
    verticalLineIntegral_def]

/-- Pointwise continuity of `w ↦ steenVFLog F w u` at any `z : ℂ` when
`|u.im| < π * Module.finrank ℚ F`. -/
theorem continuousAt_steenVFLog_left (F : Type*) [Field F] [NumberField F] (z : ℂ) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ)) :
    ContinuousAt (fun w : ℂ ↦ steenVFLog F w u) z :=
  (continuous_steenVFLog_left F hu).continuousAt

/-! ### Duplicated Mellin–Barnes representation and forward Mellin transform -/

private lemma ofReal_cpow_pow_nat {a : ℝ} (ha : 0 ≤ a) (w : ℂ) (n : ℕ) :
    ((a : ℂ) ^ w) ^ n = ((a ^ n : ℝ) : ℂ) ^ w := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (pow_nonneg ha k) ha]

private lemma discr_natAbs_pos (F : Type*) [Field F] [NumberField F] :
    0 < ((NumberField.discr F).natAbs : ℝ) :=
  Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))

private lemma cpow_neg_mul_cpow_neg_eq_inv_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a : ℝ) : ℂ) ^ (-s) * ((b : ℝ) : ℂ) ^ (-s) = (((a * b)⁻¹ : ℝ) : ℂ) ^ s := by
  have hab : 0 < a * b := mul_pos ha hb
  rw [← Complex.mul_cpow_ofReal_nonneg ha.le hb.le, ← Complex.ofReal_mul, Complex.cpow_neg]
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hab.le) hab.le, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hab.ne', Complex.ofReal_one, Complex.one_cpow]

private lemma prod_Gamma_steenParamsF_scaled (F : Type*) [Field F] [NumberField F] (z s : ℂ) :
    ((steenParamsF F z).map fun a ↦ Complex.Gamma (s / 2 + a)).prod *
        ((Real.pi ^ Module.finrank ℚ F / ((NumberField.discr F).natAbs : ℝ) : ℝ) : ℂ) ^ (-s) =
      ((4 * Real.pi : ℂ) ^ nrComplexPlaces F * ((2 : ℂ) ^ ((nrComplexPlaces F : ℂ) * z))⁻¹) *
        (((((NumberField.discr F).natAbs : ℝ) /
            ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^ s *
          Complex.Gamma (s / 2) ^ nrRealPlaces F *
          Complex.Gamma ((s + z) / 2) ^ nrRealPlaces F *
          Complex.Gamma s ^ nrComplexPlaces F * Complex.Gamma (s + z) ^ nrComplexPlaces F) := by
  let d := Module.finrank ℚ F; let r₁ := nrRealPlaces F; let r₂ := nrComplexPlaces F
  let D : ℝ := ((NumberField.discr F).natAbs : ℝ)
  have hdup : ∀ w : ℂ, Complex.Gamma (w / 2) * Complex.Gamma (w / 2 + 1 / 2) =
      Complex.Gamma w * (2 * (2 : ℂ) ^ (-w) * (Real.sqrt Real.pi : ℂ)) := fun w ↦ by
    have h := Complex.Gamma_mul_Gamma_add_half (w / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, show (1 : ℂ) - w = 1 + (-w) by ring,
      Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one] at h
    rw [h]; ring
  have hsqrt : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have h24 : (2 : ℂ) ^ (-s) * (2 : ℂ) ^ (-s) = ((4 : ℝ) : ℂ) ^ (-s) := calc
    (2 : ℂ) ^ (-s) * (2 : ℂ) ^ (-s) = ((2 : ℝ) : ℂ) ^ (-s) * ((2 : ℝ) : ℂ) ^ (-s) := by norm_num
    _ = (((2 : ℝ) * 2 : ℝ) : ℂ) ^ (-s) := by
        rw [← Complex.mul_cpow_ofReal_nonneg zero_le_two zero_le_two, Complex.ofReal_mul]
    _ = ((4 : ℝ) : ℂ) ^ (-s) := by norm_num
  have hpair : (Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2)) *
        (Complex.Gamma ((s + z) / 2) * Complex.Gamma ((s + z) / 2 + 1 / 2)) =
      (4 * Real.pi : ℂ) * (2 : ℂ) ^ (-z) * ((4 : ℝ) : ℂ) ^ (-s) *
        Complex.Gamma s * Complex.Gamma (s + z) := by
    rw [hdup s, hdup (s + z), show -(s + z) = -z + -s by ring, Complex.cpow_add _ _ two_ne_zero]
    linear_combination Complex.Gamma s * Complex.Gamma (s + z) * 4 * (2 : ℂ) ^ (-z) *
      (((2 : ℂ) ^ (-s) * (2 : ℂ) ^ (-s)) * hsqrt + (Real.pi : ℂ) * h24)
  have hz_pow : ((2 : ℂ) ^ (-z)) ^ r₂ = ((2 : ℂ) ^ ((r₂ : ℂ) * z))⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.exp_nat_mul,
      show (r₂ : ℂ) * (Complex.log 2 * -z) = Complex.log 2 * -((r₂ : ℂ) * z) by ring,
      ← Complex.cpow_def_of_ne_zero two_ne_zero, Complex.cpow_neg]
  have h4_pow : (((4 : ℝ) : ℂ) ^ (-s)) ^ r₂ = (((4 : ℝ) ^ r₂ : ℝ) : ℂ) ^ (-s) :=
    ofReal_cpow_pow_nat (by norm_num) (-s) r₂
  have hα : 0 < Real.pi ^ d / D := div_pos (pow_pos Real.pi_pos d) (discr_natAbs_pos F)
  have hsp : (((4 : ℝ) ^ r₂ : ℝ) : ℂ) ^ (-s) * ((Real.pi ^ d / D : ℝ) : ℂ) ^ (-s) =
      ((D / ((4 : ℝ) ^ r₂ * Real.pi ^ d) : ℝ) : ℂ) ^ s := by
    rw [cpow_neg_mul_cpow_neg_eq_inv_cpow (by positivity) hα s]; congr 2; field_simp
  have hprod : ((steenParamsF F z).map fun a ↦ Complex.Gamma (s / 2 + a)).prod =
      (4 * Real.pi : ℂ) ^ r₂ * ((2 : ℂ) ^ ((r₂ : ℂ) * z))⁻¹ * (((4 : ℝ) ^ r₂ : ℝ) : ℂ) ^ (-s) *
        Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma ((s + z) / 2) ^ r₁ *
        Complex.Gamma s ^ r₂ * Complex.Gamma (s + z) ^ r₂ := by
    rw [prod_Gamma_steenParamsF F z (s / 2), show s / 2 + z / 2 = (s + z) / 2 by ring,
      show s / 2 + (1 + z) / 2 = (s + z) / 2 + 1 / 2 by ring, pow_add, pow_add]
    change Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma (s / 2) ^ r₂ *
        (Complex.Gamma ((s + z) / 2) ^ r₁ * Complex.Gamma ((s + z) / 2) ^ r₂) *
        Complex.Gamma (s / 2 + 1 / 2) ^ r₂ * Complex.Gamma ((s + z) / 2 + 1 / 2) ^ r₂ = _
    calc _ = Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma ((s + z) / 2) ^ r₁ *
            ((Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2)) *
              (Complex.Gamma ((s + z) / 2) * Complex.Gamma ((s + z) / 2 + 1 / 2))) ^ r₂ := by
          simp only [mul_pow]; ring
      _ = _ := by rw [hpair, mul_pow, mul_pow, mul_pow, mul_pow, hz_pow, h4_pow]; ring
  rw [hprod]
  linear_combination (4 * Real.pi : ℂ) ^ r₂ * ((2 : ℂ) ^ ((r₂ : ℂ) * z))⁻¹ *
    Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma ((s + z) / 2) ^ r₁ *
    Complex.Gamma s ^ r₂ * Complex.Gamma (s + z) ^ r₂ * hsp

/-- Duplicated vertical-line Mellin–Barnes representation of
`steenVFLog F z (2 * (log (π^d / |Δ_F|) + u))` along any abscissa `c > max(0, -z.re)` for
`|u.im| < π * Module.finrank ℚ F / 2`. -/
theorem steenVFLog_two_mul_eq_verticalLineIntegral (F : Type*) [Field F] [NumberField F] (z : ℂ)
    {c : ℝ} (hc0 : 0 < c) (hcz : -z.re < c) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    steenVFLog F z
        (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F / ((NumberField.discr F).natAbs : ℝ)) : ℂ) +
          u)) =
      ((4 * Real.pi : ℂ) ^ nrComplexPlaces F / (2 : ℂ) ^ ((nrComplexPlaces F : ℂ) * z + 1)) *
        verticalLineIntegral c
          (fun s : ℂ ↦
            (((((NumberField.discr F).natAbs : ℝ) /
                  ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^ s *
              Complex.Gamma (s / 2) ^ nrRealPlaces F *
              Complex.Gamma ((s + z) / 2) ^ nrRealPlaces F *
              Complex.Gamma s ^ nrComplexPlaces F * Complex.Gamma (s + z) ^ nrComplexPlaces F) *
            Complex.exp (-s * u)) := by
  let d := Module.finrank ℚ F; let r₁ := nrRealPlaces F; let r₂ := nrComplexPlaces F
  let D : ℝ := ((NumberField.discr F).natAbs : ℝ)
  let α : ℝ := Real.pi ^ d / D
  have hα : 0 < α := div_pos (pow_pos Real.pi_pos d) (discr_natAbs_pos F)
  let U : ℂ := 2 * ((Real.log α : ℂ) + u)
  have hU : |U.im| < Real.pi * ((steenParamsF F z).card : ℝ) / 2 := by
    rw [show U.im = 2 * u.im by simp [U], abs_mul, abs_of_pos two_pos, card_steenParamsF,
      half_pi_mul_two_finrank]; linarith
  let K : ℂ := (4 * Real.pi : ℂ) ^ r₂ * ((2 : ℂ) ^ ((r₂ : ℂ) * z))⁻¹
  let G : ℂ → ℂ := fun w ↦
    (((D / ((4 : ℝ) ^ r₂ * Real.pi ^ d) : ℝ) : ℂ) ^ w *
      Complex.Gamma (w / 2) ^ r₁ * Complex.Gamma ((w + z) / 2) ^ r₁ *
      Complex.Gamma w ^ r₂ * Complex.Gamma (w + z) ^ r₂) * Complex.exp (-w * u)
  have hint : (fun s : ℂ ↦
        ((steenParamsF F z).map fun a ↦ Complex.Gamma (s + a)).prod * Complex.exp (-s * U)) =
      fun s : ℂ ↦ K * G ((2 : ℝ) * s) := by
    ext s
    have hexp : Complex.exp (-s * U) = (α : ℂ) ^ (-(2 * s)) * Complex.exp (-(2 * s) * u) := by
      dsimp only [U]
      rw [show -s * (2 * ((Real.log α : ℂ) + u)) = -(2 * s) * (Real.log α : ℂ) + -(2 * s) * u
          by ring, Complex.exp_add,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne'),
        Complex.ofReal_log hα.le, mul_comm (Complex.log (α : ℂ))]
    have hsc := prod_Gamma_steenParamsF_scaled F z (2 * s)
    rw [mul_div_cancel_left₀ s (two_ne_zero : (2 : ℂ) ≠ 0)] at hsc
    simp only [Complex.ofReal_ofNat]
    dsimp only [K, G, α, d, r₁, r₂, D] at hexp hsc ⊢
    rw [mul_div_cancel_left₀ s (two_ne_zero : (2 : ℂ) ≠ 0), hexp, ← mul_assoc, hsc]; ring
  rw [steenVFLog_apply]
  change Complex.steenLog (steenParamsF F z) U = _
  rw [Complex.steenLog_eq_verticalLineIntegral (steenParamsF_ne_zero F z)
      (fun _ hw ↦ neg_re_lt_of_mem_steenParamsF F (half_pos hc0) (by linarith) hw) hU,
    hint, verticalLineIntegral_const_mul, verticalLineIntegral_scale two_pos G,
    mul_div_cancel₀ c two_ne_zero, Complex.ofReal_ofNat, ← mul_assoc]
  congr 1; dsimp only [K]
  rw [Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one, div_eq_mul_inv, mul_inv]; ring

/-- Bochner integrability of `x ↦ x ^ (s - 1) * V_{F, z}((π^d x / |Δ_F|)^2)` on `(0, ∞)` for
`s.re > max(0, -z.re)`. -/
theorem integrableOn_cpow_mul_steenVF_sq (F : Type*) [Field F] [NumberField F] {s z : ℂ}
    (hs0 : 0 < s.re) (hsz : -z.re < s.re) :
    IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * steenVF F z
        (((Real.pi ^ Module.finrank ℚ F * x / ((NumberField.discr F).natAbs : ℝ)) ^ 2 : ℝ) : ℂ))
      (Ioi 0) := by
  let α : ℝ := Real.pi ^ Module.finrank ℚ F / ((NumberField.discr F).natAbs : ℝ)
  have hα : 0 < α := div_pos (pow_pos Real.pi_pos _) (discr_natAbs_pos F)
  let f₀ : ℝ → ℂ := fun t ↦ Complex.steenV (steenParamsF F z) (t : ℂ)
  have hsz' : -z.re / 2 < (s / (2 : ℝ)).re := by
    linarith [show (s / (2 : ℝ)).re = s.re / 2 by simp]
  have hmc₀ : MellinConvergent f₀ (s / (2 : ℝ)) :=
    (Complex.hasMellin_steenV (steenParamsF_ne_zero F z) fun _ hw ↦
      neg_re_lt_of_mem_steenParamsF F (by simp [div_pos hs0 two_pos]) hsz' hw).1
  have hmc₂ : MellinConvergent (fun x : ℝ ↦ f₀ ((α * x) ^ (2 : ℝ))) s :=
    (MellinConvergent.comp_mul_left hα).mpr ((MellinConvergent.comp_rpow two_ne_zero).mpr hmc₀)
  refine hmc₂.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [f₀, α, smul_eq_mul]; rw [steenVF_apply, Real.rpow_two, div_mul_eq_mul_div]

/-- Forward Mellin transform of `x ↦ V_{F, z}((π^d x / |Δ_F|)^2)` on `s.re > max(0, -z.re)`,
evaluating to the completed Dedekind-zeta product Gamma factor. -/
theorem mellin_steenVF_sq (F : Type*) [Field F] [NumberField F] {s z : ℂ}
    (hs0 : 0 < s.re) (hsz : -z.re < s.re) :
    ((2 : ℂ) ^ ((nrComplexPlaces F : ℂ) * z + 1) / ((4 * Real.pi : ℂ) ^ nrComplexPlaces F)) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * steenVF F z
        (((Real.pi ^ Module.finrank ℚ F * x / ((NumberField.discr F).natAbs : ℝ)) ^ 2 : ℝ) : ℂ) =
    ((((NumberField.discr F).natAbs : ℝ) /
        ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^ s *
      Complex.Gamma (s / 2) ^ nrRealPlaces F * Complex.Gamma ((s + z) / 2) ^ nrRealPlaces F *
      Complex.Gamma s ^ nrComplexPlaces F * Complex.Gamma (s + z) ^ nrComplexPlaces F := by
  let d := Module.finrank ℚ F; let r₁ := nrRealPlaces F; let r₂ := nrComplexPlaces F
  let D : ℝ := ((NumberField.discr F).natAbs : ℝ)
  let α : ℝ := Real.pi ^ d / D
  have hα : 0 < α := div_pos (pow_pos Real.pi_pos d) (discr_natAbs_pos F)
  let f₀ : ℝ → ℂ := fun t ↦ Complex.steenV (steenParamsF F z) (t : ℂ)
  have hsz' : -z.re / 2 < (s / 2).re := by linarith [show (s / 2).re = s.re / 2 by simp]
  have hm₀ : mellin f₀ (s / 2) =
      ((steenParamsF F z).map fun a ↦ Complex.Gamma (s / 2 + a)).prod :=
    Complex.mellin_steenV (steenParamsF_ne_zero F z) fun _ hw ↦
      neg_re_lt_of_mem_steenParamsF F (by simp [div_pos hs0 two_pos]) hsz' hw
  have hint_eq : (∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * steenVF F z (((Real.pi ^ d * x / D) ^ 2 : ℝ) : ℂ)) =
      mellin (fun x : ℝ ↦ f₀ ((α * x) ^ (2 : ℝ))) s :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      dsimp only [f₀, α, smul_eq_mul]; rw [steenVF_apply, Real.rpow_two, div_mul_eq_mul_div]
  have hsc := prod_Gamma_steenParamsF_scaled F z s
  have h4pi_ne : (4 * Real.pi : ℂ) ^ r₂ ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  have h2z_ne : (2 : ℂ) ^ ((r₂ : ℂ) * z) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
  rw [hint_eq, mellin_comp_mul_left (fun y : ℝ ↦ f₀ (y ^ (2 : ℝ))) s hα,
    mellin_comp_rpow f₀ s 2, abs_of_pos two_pos, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat, smul_eq_mul, hm₀,
    show (α : ℂ) ^ (-s) * ((2 : ℂ)⁻¹ *
        ((steenParamsF F z).map fun a ↦ Complex.Gamma (s / 2 + a)).prod) =
      (2 : ℂ)⁻¹ * (((steenParamsF F z).map fun a ↦ Complex.Gamma (s / 2 + a)).prod *
        (α : ℂ) ^ (-s)) by ring,
    hsc, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  field_simp [h4pi_ne, h2z_ne]

/-! ### Reflection symmetry between $V_{\mathbb{F}, z}$ and $V_{\mathbb{F}, -z}$ -/

/-- Universal-cover parameter-reflection identity: on `|u.im| < π * Module.finrank ℚ F / 2`,
`steenVFLog F z (2 * u) = exp (z * u) * steenVFLog F (-z) (2 * u)`. -/
theorem steenVFLog_two_mul_eq (F : Type*) [Field F] [NumberField F] (z : ℂ) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    steenVFLog F z (2 * u) = Complex.exp (z * u) * steenVFLog F (-z) (2 * u) := by
  have hmap : (steenParamsF F (-z)).map (· + z / 2) = steenParamsF F z := by
    rw [steenParamsF_def, steenParamsF_def]
    simp only [Multiset.map_add, Multiset.map_replicate, zero_add]
    rw [show -z / 2 + z / 2 = (0 : ℂ) by ring, show (1 : ℂ) / 2 + z / 2 = (1 + z) / 2 by ring,
      show (1 + -z) / 2 + z / 2 = (1 : ℂ) / 2 by ring, add_comm (Multiset.replicate _ (z / 2)),
      add_assoc _ (Multiset.replicate _ ((1 + z) / 2)),
      add_comm (Multiset.replicate _ ((1 + z) / 2)), ← add_assoc]
  have hu2 : |(2 * u).im| < Real.pi * ((steenParamsF F (-z)).card : ℝ) / 2 := by
    rw [show (2 * u).im = 2 * u.im by simp, abs_mul, abs_of_pos two_pos, card_steenParamsF,
      half_pi_mul_two_finrank]; linarith
  rw [steenVFLog_apply, steenVFLog_apply, ← hmap,
    Complex.steenLog_map_add (steenParamsF_ne_zero F (-z)) (z / 2) hu2]
  congr 2; ring

/-- Principal-branch parameter-reflection identity on `0 < x.re`:
`steenVF F z (x ^ 2) = x ^ z * steenVF F (-z) (x ^ 2)`. -/
theorem steenVF_sq_eq (F : Type*) [Field F] [NumberField F] (z : ℂ) {x : ℂ} (hx : 0 < x.re) :
    steenVF F z (x ^ 2) = x ^ z * steenVF F (-z) (x ^ 2) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  rw [steenVF_sq_eq_steenVFLog F z hx, steenVF_sq_eq_steenVFLog F (-z) hx,
    steenVFLog_two_mul_eq F z (abs_im_log_lt_pi_mul_finrank_div_two F hx),
    Complex.cpow_def_of_ne_zero hx0, mul_comm (Complex.log x) z]

/-! ### Legendre duplication simplification at $z = 1$ -/

private lemma multiset_add_add_comm (a b c d : Multiset ℂ) :
    (a + b) + (c + d) = a + c + b + d := by
  rw [add_assoc a b, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc, ← add_assoc]

/-- Universal-cover Legendre duplication reduction of `steenVFLog F 1 (2 * u)` on
`|u.im| < π * Module.finrank ℚ F / 2` to parameters `(0)_{r₁ + r₂} + (1)_{r₂}`. -/
theorem steenVFLog_one_two_mul (F : Type*) [Field F] [NumberField F] {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    steenVFLog F 1 (2 * u) =
      (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F - 1) *
        ((Real.pi ^ ((Module.finrank ℚ F : ℝ) / 2) : ℝ) : ℂ) *
        Complex.steenLog
          (Multiset.replicate (nrRealPlaces F + nrComplexPlaces F) 0 +
            Multiset.replicate (nrComplexPlaces F) 1)
          (u + (Module.finrank ℚ F : ℂ) * (Real.log 2 : ℂ)) := by
  let d := Module.finrank ℚ F; let r₁ := nrRealPlaces F; let r₂ := nrComplexPlaces F
  have hrank : r₁ + 2 * r₂ = d := card_add_two_mul_card_eq_rank F
  have hd_pos : 0 < d := Module.finrank_pos
  let b : Multiset ℂ := Multiset.replicate (r₁ + r₂) 0 + Multiset.replicate r₂ (1 / 2)
  have hb_card : b.card = d := by
    dsimp only [b]; simp only [Multiset.card_add, Multiset.card_replicate]; omega
  have hb_ne : b ≠ 0 := Multiset.card_pos.mp (by rw [hb_card]; exact hd_pos)
  have hb_dup : b + b.map (· + 1 / 2) = steenParamsF F 1 := by
    dsimp only [b]; rw [steenParamsF_def]
    simp only [Multiset.map_add, Multiset.map_replicate, zero_add]
    rw [show (1 : ℂ) / 2 + 1 / 2 = (1 + 1) / 2 by ring]; exact multiset_add_add_comm _ _ _ _
  have hb_two : b.map (2 * ·) = Multiset.replicate (r₁ + r₂) 0 + Multiset.replicate r₂ 1 := by
    dsimp only [b]; simp only [Multiset.map_add, Multiset.map_replicate, mul_zero]
    rw [show (2 : ℂ) * (1 / 2) = 1 by ring]
  have hb_sum : -2 * b.sum = -(r₂ : ℂ) := by
    dsimp only [b]
    rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_zero, zero_add,
      nsmul_eq_mul]; ring
  rw [steenVFLog_apply, ← hb_dup,
    Complex.steenLog_add_map_add_half hb_ne (by rw [hb_card]; exact hu), hb_two, hb_card, hb_sum]
  have hsqrt_pow : ((Real.sqrt Real.pi : ℂ)) ^ d = ((Real.pi ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul Real.pi_pos.le]; congr 2; ring
  have h2d : (2 : ℂ) ^ d = (2 : ℂ) ^ (r₁ + r₂ - 1) * 2 * (2 : ℂ) ^ r₂ := by
    rw [show d = (r₁ + r₂ - 1) + 1 + r₂ by omega, pow_add, pow_add, pow_one]
  have h2r : (2 : ℂ) ^ r₂ ≠ 0 := pow_ne_zero _ two_ne_zero
  congr 1; rw [mul_pow, hsqrt_pow, h2d, Complex.cpow_neg, Complex.cpow_natCast]
  field_simp [h2r]; rfl

/-- Principal-branch Legendre duplication reduction of `steenVF F 1 (x ^ 2)` on `0 < x.re`. -/
theorem steenVF_one_sq_eq (F : Type*) [Field F] [NumberField F] {x : ℂ} (hx : 0 < x.re) :
    steenVF F 1 (x ^ 2) =
      (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F - 1) *
        ((Real.pi ^ ((Module.finrank ℚ F : ℝ) / 2) : ℝ) : ℂ) *
        Complex.steenV
          (Multiset.replicate (nrRealPlaces F + nrComplexPlaces F) 0 +
            Multiset.replicate (nrComplexPlaces F) 1)
          ((2 : ℂ) ^ Module.finrank ℚ F * x) := by
  let d := Module.finrank ℚ F
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have h2x_ne : (2 : ℂ) ^ d * x ≠ 0 := mul_ne_zero (pow_ne_zero d two_ne_zero) hx0
  have hlog_2x : Complex.log ((2 : ℂ) ^ d * x) = Complex.log x + (d : ℂ) * (Real.log 2 : ℂ) := by
    rw [show (2 : ℂ) ^ d = (((2 : ℝ) ^ d : ℝ) : ℂ) by push_cast; rfl,
      Complex.log_ofReal_mul (pow_pos two_pos d) hx0, Real.log_pow, Complex.ofReal_mul,
      Complex.ofReal_natCast, add_comm]
  rw [steenVF_sq_eq_steenVFLog F 1 hx,
    steenVFLog_one_two_mul F (abs_im_log_lt_pi_mul_finrank_div_two F hx),
    Complex.steenV_of_ne_zero _ h2x_ne, hlog_2x]

end Papers.arxiv_2608_07094
