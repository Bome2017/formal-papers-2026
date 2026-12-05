module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Philipp Petersen,
   "Compositional Approximation Can Strictly Outperform Superpositional Approximation",
   arXiv:2606.08727, https://arxiv.org/abs/2606.08727. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08727.Defs
public import Papers.arxiv_2606_08727.NeuralNets

import Papers.arxiv_2606_08727.NeuralNetLinComb
import Papers.arxiv_2606_08727.ReachBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

/-!
# Excessive Orthogonality Example: Superpositional Collapse vs. Neural Network Rate

Formalizes Appendix A of Elbrächter and Petersen (arXiv:2606.08727):
for an orthonormal sequence `(e_k)_{k ≥ 1}` in a real Hilbert space `H`, an increasing sequence
`(s_k)` with `1 ≤ s_k < c_3 (log k)^a`, and a decreasing sequence `(δ_k)` with
`c_1 (log k)^(-b) < δ_k < c_2 (log k)^(-b)` (`0 < a < b`), the excessive orthogonality class
`\mathcal{C}_{s,δ}` exhibits an arbitrarily large gap between superpositional and compositional
approximation:

1. `superApproxRate_excessiveOrthClass_eq_bot`: every
   superpositional scheme has trivial approximation rate, so `superApproxRate C_{s,δ} = ⊥` (`-∞`).
2. `nnApproxRateFun_excessiveOrthClass_ge`: when each `e_k` is
   approximated in `H` to accuracy `ε` by a ReLU neural network of connectivity
   `O(ε^(-q) (log k)^p)`, logarithmic depth, and polynomial weights, the ReLU neural network
   approximation rate satisfies `(b - a) / (a + p + q * b) ≤ nnApproxRateFun ... C_{s,δ}`.

## Main declarations

- `Papers.arxiv_2606_08727.excessiveOrthClass`: the excessive orthogonality function class
  `\mathcal{C}_{s,δ}` in a real Hilbert space.
- `Papers.arxiv_2606_08727.smul_mem_excessiveOrthClass`, `excessiveOrthClass_mono_s`,
  `excessiveOrthClass_mono_δ`: basic membership and monotonicity properties.
- `Papers.arxiv_2606_08727.superApproxRate_excessiveOrthClass_eq_bot`: collapse of the
  superpositional approximation rate (`\gamma^{\mathrm{super}}(\mathcal{C}_{s,\delta}) = -\infty`).
- `Papers.arxiv_2606_08727.nnApproxRateFun_excessiveOrthClass_ge`: positive lower bound on the
  ReLU neural network approximation rate (`\gamma_{\rho}^{\mathcal{N}}(\mathcal{C}_{s,\delta})`).

## Source correspondence

- `arxiv_version.tex`:
  - Appendix A: `excessiveOrthClass`.
  - `\label{eq:sgamma_minusinfty}`: `superApproxRate_excessiveOrthClass_eq_bot`.
  - `\label{eq:Ngamma_pos}`: `nnApproxRateFun_excessiveOrthClass_ge`.

## Formalization Notes

None in this module. (In `arxiv_version.tex`, the proof of `\label{eq:Ngamma_pos}` writes
`c_2 c_3^{1/a} s^{-b/a}` instead of `c_2 c_3^{b/a} s^{-b/a}` when inverting `s < c_3 (log j)^a`
and raising to `-b`, and uses `log(1)^p` at `k = 1`; the exact constant and explicit `k = 1`
case are formalized directly.)
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal Finset RealInnerProductSpace

namespace Papers.arxiv_2606_08727

/-! ### 1. The Excessive Orthogonality Class `\mathcal{C}_{s,\delta}` -/

section ExcessiveOrthClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The excessive orthogonality class `\mathcal{C}_{s,\delta}` (`sec:lower_end`): elements
`f = ∑_{k ≥ 1} α_k e_k` in a real Hilbert space `H` whose first `k` coefficients have at most
`s k` nonzero entries and satisfy `|α k| ≤ δ k` for all `k ≥ 1`. -/
@[expose] def excessiveOrthClass (e : ℕ → H) (s δ : ℕ → ℝ) : Set H :=
  { f : H | ∃ α : ℕ → ℝ,
    HasSum (fun k : ℕ ↦ α (k + 1) • e (k + 1)) f ∧
    (∀ k : ℕ, 1 ≤ k →
      (((Finset.Icc 1 k).filter fun i ↦ α i ≠ 0).card : ℝ) ≤ s k ∧
      |α k| ≤ δ k) }

/-- Definitional equation for `excessiveOrthClass`. -/
theorem excessiveOrthClass_def (e : ℕ → H) (s δ : ℕ → ℝ) :
    excessiveOrthClass e s δ =
      { f : H | ∃ α : ℕ → ℝ,
        HasSum (fun k : ℕ ↦ α (k + 1) • e (k + 1)) f ∧
        (∀ k : ℕ, 1 ≤ k →
          (((Finset.Icc 1 k).filter fun i ↦ α i ≠ 0).card : ℝ) ≤ s k ∧
          |α k| ≤ δ k) } := rfl

/-- Membership characterization for `excessiveOrthClass`. -/
@[simp, grind =]
theorem mem_excessiveOrthClass {e : ℕ → H} {s δ : ℕ → ℝ} {f : H} :
    f ∈ excessiveOrthClass e s δ ↔
      ∃ α : ℕ → ℝ,
        HasSum (fun k : ℕ ↦ α (k + 1) • e (k + 1)) f ∧
        (∀ k : ℕ, 1 ≤ k →
          (((Finset.Icc 1 k).filter fun i ↦ α i ≠ 0).card : ℝ) ≤ s k ∧
          |α k| ≤ δ k) := Iff.rfl

/-- Zero belongs to `excessiveOrthClass e s δ` whenever `0 ≤ s k` and `0 ≤ δ k` for all `k ≥ 1`. -/
theorem zero_mem_excessiveOrthClass (e : ℕ → H) {s δ : ℕ → ℝ}
    (hs : ∀ k : ℕ, 1 ≤ k → 0 ≤ s k) (hδ : ∀ k : ℕ, 1 ≤ k → 0 ≤ δ k) :
    (0 : H) ∈ excessiveOrthClass e s δ :=
  ⟨0, by simp, fun k hk ↦ by simp [hs k hk, hδ k hk]⟩

/-- Any single scaled basis element `t • e k` (`k ≥ 1`) with `|t| ≤ δ k` belongs to
`excessiveOrthClass e s δ` whenever `1 ≤ s m` and `0 ≤ δ m` for all `m ≥ 1`. -/
theorem smul_mem_excessiveOrthClass {e : ℕ → H} {s δ : ℕ → ℝ}
    (hs : ∀ m : ℕ, 1 ≤ m → 1 ≤ s m) (hδ : ∀ m : ℕ, 1 ≤ m → 0 ≤ δ m)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : |t| ≤ δ k) :
    t • e k ∈ excessiveOrthClass e s δ := by
  classical
  refine ⟨fun j ↦ if j = k then t else 0, ?_, fun m hm ↦ ⟨?_, ?_⟩⟩
  · have hsingle :
        HasSum (fun j : ℕ ↦ (if j + 1 = k then t else 0) • e (j + 1))
          ((if (k - 1) + 1 = k then t else 0) • e ((k - 1) + 1)) :=
      hasSum_single (k - 1) fun j hj ↦ by
        have hne : j + 1 ≠ k := by omega
        simp [hne]
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    simpa [hk_eq] using hsingle
  · have hsub : ((Finset.Icc 1 m).filter fun i ↦ (if i = k then t else 0) ≠ 0) ⊆ {k} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢
      by_contra hik
      simp [hik] at hi
    have hcard :
        (((Finset.Icc 1 m).filter fun i ↦ (if i = k then t else 0) ≠ 0).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    exact hcard.trans (hs m hm)
  · dsimp only
    split_ifs with hmk
    · subst hmk; exact ht
    · rw [abs_zero]; exact hδ m hm

/-- `excessiveOrthClass e s δ` is monotone in the sparsity bound `s`. -/
theorem excessiveOrthClass_mono_s (e : ℕ → H) {s' s δ : ℕ → ℝ}
    (hs : ∀ k : ℕ, 1 ≤ k → s' k ≤ s k) :
    excessiveOrthClass e s' δ ⊆ excessiveOrthClass e s δ :=
  fun _ ⟨α, hsum, hbound⟩ ↦ ⟨α, hsum, fun k hk ↦ ⟨(hbound k hk).1.trans (hs k hk), (hbound k hk).2⟩⟩

/-- `excessiveOrthClass e s δ` is monotone in the coefficient decay bound `δ`. -/
theorem excessiveOrthClass_mono_δ (e : ℕ → H) (s : ℕ → ℝ) {δ' δ : ℕ → ℝ}
    (hδ : ∀ k : ℕ, 1 ≤ k → δ' k ≤ δ k) :
    excessiveOrthClass e s δ' ⊆ excessiveOrthClass e s δ :=
  fun _ ⟨α, hsum, hbound⟩ ↦ ⟨α, hsum, fun k hk ↦ ⟨(hbound k hk).1, (hbound k hk).2.trans (hδ k hk)⟩⟩

end ExcessiveOrthClass

/-! ### 2. Superpositional Rate Collapse -/

section SuperpositionalCollapse

/-- Superpolynomial growth: for `B > 0`, `s > 0`, `C₀ ≥ 0`, and `τ : ℕ`, eventually
`C₀ * (M : ℝ) ^ τ + 1 < Real.exp (B * (M : ℝ) ^ s)` as `M → ∞`. -/
private lemma eventually_poly_lt_exp_rpow {B s C₀ : ℝ} (hB : 0 < B) (hs : 0 < s) (hC₀ : 0 ≤ C₀)
    (τ : ℕ) :
    ∀ᶠ M : ℕ in Filter.atTop, C₀ * (M : ℝ) ^ τ + 1 < Real.exp (B * (M : ℝ) ^ s) := by
  let N : ℕ := Nat.ceil ((τ : ℝ) / s)
  have hNs : (τ : ℝ) ≤ (N : ℝ) * s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have hm_top : Filter.Tendsto (fun M : ℕ ↦ B * (M : ℝ) ^ s) Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).const_mul_atTop hB
  have hexp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp hm_top
  have hcoeff_pos : 0 < (C₀ + 1) / B ^ N := div_pos (by linarith) (pow_pos hB N)
  have hev_small : ∀ᶠ M : ℕ in Filter.atTop,
      (B * (M : ℝ) ^ s) ^ N * Real.exp (-(B * (M : ℝ) ^ s)) < ((C₀ + 1) / B ^ N)⁻¹ :=
    hexp.eventually (Iio_mem_nhds (inv_pos.mpr hcoeff_pos))
  filter_upwards [hev_small, Filter.eventually_ge_atTop (1 : ℕ)] with M hM hM1
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans_le hM_ge1
  have hBN_pos : 0 < B ^ N := pow_pos hB N
  have hexp_pos : 0 < Real.exp (B * (M : ℝ) ^ s) := Real.exp_pos _
  have hpow_ge : (M : ℝ) ^ τ ≤ ((M : ℝ) ^ s) ^ N := by
    rw [← Real.rpow_natCast (M : ℝ) τ, ← Real.rpow_natCast ((M : ℝ) ^ s) N,
      ← Real.rpow_mul hM_pos.le, mul_comm s (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 hNs
  have h1 : B ^ N * (M : ℝ) ^ τ ≤ (B * (M : ℝ) ^ s) ^ N := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hpow_ge hBN_pos.le
  have h2 : ((C₀ + 1) / B ^ N) * ((B * (M : ℝ) ^ s) ^ N * Real.exp (-(B * (M : ℝ) ^ s))) < 1 := by
    have hmul := mul_lt_mul_of_pos_left hM hcoeff_pos
    rwa [mul_inv_cancel₀ hcoeff_pos.ne'] at hmul
  have h3 : (C₀ + 1) * (M : ℝ) ^ τ * Real.exp (-(B * (M : ℝ) ^ s)) < 1 := by
    have hmul : ((C₀ + 1) / B ^ N) * (B ^ N * (M : ℝ) ^ τ) = (C₀ + 1) * (M : ℝ) ^ τ := by
      field_simp [hBN_pos.ne']
    have hle : (C₀ + 1) * (M : ℝ) ^ τ * Real.exp (-(B * (M : ℝ) ^ s)) ≤
        ((C₀ + 1) / B ^ N) * ((B * (M : ℝ) ^ s) ^ N * Real.exp (-(B * (M : ℝ) ^ s))) := by
      rw [← hmul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (div_nonneg (by linarith) hBN_pos.le)
    exact hle.trans_lt h2
  have h4 : (C₀ + 1) * (M : ℝ) ^ τ < Real.exp (B * (M : ℝ) ^ s) := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ hexp_pos, one_mul] at h3
    exact h3
  have hMtau_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ τ := one_le_pow₀ hM_ge1
  nlinarith

/-- Every element of `superApproxScheme D π M` lies in the finite-dimensional subspace spanned
by `{D 1, …, D ⌊π(M)⌋}`, which has `finrank` at most `⌊π(M)⌋`. -/
private lemma mem_span_Icc_of_mem_superApproxScheme {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (D : ℕ → H) {π : Polynomial ℝ} (hπ : IsNonnegPoly π) (M : ℕ) :
    let d := Nat.floor (π.eval (M : ℝ))
    let S := Submodule.span ℝ (D '' ((Finset.Icc 1 d : Finset ℕ) : Set ℕ))
    (∀ u ∈ superApproxScheme D π M, u ∈ S) ∧ Module.finrank ℝ S ≤ d := by
  intro d S
  have hπ_nonneg : 0 ≤ π.eval (M : ℝ) := hπ.eval_nonneg (Nat.cast_nonneg M)
  refine ⟨?_, ?_⟩
  · rintro u ⟨I, c, hI_idx, _, _, rfl⟩
    refine Submodule.sum_mem S fun i hi ↦ S.smul_mem (c i) (Submodule.subset_span ?_)
    refine ⟨i, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨(hI_idx i hi).1, ?_⟩), rfl⟩
    exact (Nat.le_floor_iff hπ_nonneg).mpr (hI_idx i hi).2
  · have hrange : D '' ((Finset.Icc 1 d : Finset ℕ) : Set ℕ) =
        Set.range (fun i : Finset.Icc 1 d ↦ D i.1) := by
      ext y
      simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists, exists_prop]
    have hsub : S = Submodule.span ℝ (Set.range (fun i : Finset.Icc 1 d ↦ D i.1)) :=
      congrArg (Submodule.span ℝ) hrange
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hsub)]
    exact (finrank_range_le_card _).trans (by simp)

/-- For any dictionary `D` and `π ∈ \cP_+`, the superpositional approximation rate of
`excessiveOrthClass e s δ` equals `⊥` (`-∞`). -/
private lemma approxRate_superApproxScheme_excessiveOrthClass_eq_bot
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ℕ → H} (he : Orthonormal ℝ e) {s δ : ℕ → ℝ}
    (hδ_anti : ∀ j k : ℕ, 1 ≤ j → j ≤ k → δ k ≤ δ j)
    {a b c₁ : ℝ} (ha : 0 < a) (hab : a < b) (hc₁ : 0 < c₁)
    (hδ_lower : ∀ k : ℕ, 2 ≤ k → c₁ * (Real.log (k : ℝ)) ^ (-b) < δ k)
    (hs_lower : ∀ k : ℕ, 1 ≤ k → 1 ≤ s k)
    (D : ℕ → H) {π : Polynomial ℝ} (hπ : IsNonnegPoly π) :
    approxRate (excessiveOrthClass e s δ) (superApproxScheme D π) = ⊥ := by
  by_contra hne
  have hbot_lt : (⊥ : EReal) < approxRate (excessiveOrthClass e s δ) (superApproxScheme D π) :=
    bot_lt_iff_ne_bot.mpr hne
  rw [approxRate_def] at hbot_lt
  obtain ⟨r, hr_lt⟩ := lt_iSup_iff.mp hbot_lt
  obtain ⟨⟨hr_pos, C, hC_pos, hev⟩, _⟩ := lt_iSup_iff.mp hr_lt
  have hb_pos : 0 < b := ha.trans hab
  let τ : ℕ := π.natDegree
  let C_π : ℝ := 2 * π.eval 1 + 1
  have hC_π_pos : 0 < C_π := by
    have := hπ.eval_nonneg zero_le_one
    dsimp [C_π]; linarith
  let A : ℝ := c₁ / (4 * C)
  have hA_pos : 0 < A := by positivity
  let B : ℝ := A ^ (1 / b)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hA_pos _
  let x : ℕ → ℝ := fun M ↦ (A * (M : ℝ) ^ r) ^ (1 / b)
  let k : ℕ → ℕ := fun M ↦ Nat.floor (Real.exp (x M))
  have hx_eq : ∀ M : ℕ, x M = B * (M : ℝ) ^ (r / b) := fun M ↦ by
    dsimp [x, B]
    rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg (Nat.cast_nonneg M) r),
      ← Real.rpow_mul (Nat.cast_nonneg M), mul_one_div]
  have hx_top : Filter.Tendsto x Filter.atTop Filter.atTop := by
    have h1 :
        Filter.Tendsto (fun M : ℕ ↦ B * (M : ℝ) ^ (r / b)) Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop (div_pos hr_pos hb_pos)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hB_pos
    exact h1.congr fun M ↦ (hx_eq M).symm
  have hexp_ge3 : ∀ᶠ M : ℕ in Filter.atTop, (3 : ℝ) ≤ Real.exp (x M) :=
    (Real.tendsto_exp_atTop.comp hx_top).eventually (Filter.eventually_ge_atTop (3 : ℝ))
  have hno_growth := eventually_poly_lt_exp_rpow hB_pos (div_pos hr_pos hb_pos)
    (by positivity : 0 ≤ 4 * C_π) τ
  have hcontra : ∀ᶠ M : ℕ in Filter.atTop, False := by
    filter_upwards [hev, Filter.eventually_ge_atTop (2 : ℕ), hexp_ge3, hno_growth] with
      M hM_err hM2 hexp3 hpoly_lt
    have hM1 : 1 ≤ M := by omega
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
    have hM_pos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans_le hM_ge1
    have hk_ge3 : 3 ≤ k M := (Nat.le_floor_iff (by positivity)).mpr hexp3
    have hk_ge2 : 2 ≤ k M := by omega
    have hk_pos : (0 : ℝ) < (k M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_le_exp : (k M : ℝ) ≤ Real.exp (x M) := Nat.floor_le (Real.exp_nonneg _)
    have hlog_pos : 0 < Real.log (k M : ℝ) := Real.log_pos (by exact_mod_cast hk_ge2)
    have hlog_le : Real.log (k M : ℝ) ≤ x M := by
      calc
        Real.log (k M : ℝ) ≤ Real.log (Real.exp (x M)) := Real.log_le_log hk_pos hk_le_exp
        _ = x M := Real.log_exp _
    have hlog_pow_le : (Real.log (k M : ℝ)) ^ b ≤ A * (M : ℝ) ^ r := by
      calc
        (Real.log (k M : ℝ)) ^ b ≤ (x M) ^ b :=
              Real.rpow_le_rpow hlog_pos.le hlog_le hb_pos.le
        _ = ((A * (M : ℝ) ^ r) ^ (1 / b)) ^ b := rfl
        _ = A * (M : ℝ) ^ r := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hb_pos.ne', Real.rpow_one]
    have hπ_le : π.eval (M : ℝ) ≤ C_π * (M : ℝ) ^ τ := by
      have h1 := hπ.eval_le_const_mul hM_pos.le
      have h2 : (1 : ℝ) ≤ (M : ℝ) ^ τ := one_le_pow₀ hM_ge1
      have h3 : 0 ≤ π.eval 1 := hπ.eval_nonneg zero_le_one
      dsimp [C_π, τ] at h1 ⊢
      nlinarith
    let d : ℕ := Nat.floor (π.eval (M : ℝ))
    have hd_le : (d : ℝ) ≤ C_π * (M : ℝ) ^ τ :=
      (Nat.floor_le (hπ.eval_nonneg hM_pos.le)).trans hπ_le
    have hk_le_four_d : (k M : ℝ) ≤ 4 * C_π * (M : ℝ) ^ τ := by
      by_cases hdk : k M ≤ d
      · have hkd : (k M : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hdk
        nlinarith [show 0 ≤ C_π * (M : ℝ) ^ τ by positivity]
      · push Not at hdk
        obtain ⟨hS_mem, hS_dim⟩ := mem_span_Icc_of_mem_superApproxScheme D hπ M
        let S : Submodule ℝ H := Submodule.span ℝ (D '' ((Finset.Icc 1 d : Finset ℕ) : Set ℕ))
        have : FiniteDimensional ℝ S :=
          FiniteDimensional.span_of_finite ℝ ((Finset.Icc 1 d).finite_toSet.image D)
        have hδk_low : c₁ * (Real.log (k M : ℝ)) ^ (-b) < δ (k M) := hδ_lower (k M) hk_ge2
        have hδk_pos : 0 < δ (k M) :=
          (by positivity : 0 < c₁ * (Real.log (k M : ℝ)) ^ (-b)).trans hδk_low
        let f : Fin (k M) → H := fun j ↦ δ (k M) • e (j.1 + 1)
        have hf_orth : ∀ i j : Fin (k M), i ≠ j → ⟪f i, f j⟫ = 0 := fun i j hij ↦ by
          dsimp [f]
          rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
          have hne_idx : i.1 + 1 ≠ j.1 + 1 := fun h ↦ hij (Fin.ext (by omega))
          rw [he.2 hne_idx, mul_zero, mul_zero]
        have hf_norm : ∀ j : Fin (k M), ‖f j‖ = δ (k M) := fun j ↦ by
          dsimp [f]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδk_pos, he.1 _, mul_one]
        have hf_mem : ∀ j : Fin (k M), f j ∈ excessiveOrthClass e s δ := fun j ↦ by
          have hj1 : 1 ≤ j.1 + 1 := by omega
          have hjk : j.1 + 1 ≤ k M := j.2
          have hδ_pos_all : ∀ m : ℕ, 1 ≤ m → 0 ≤ δ m := fun m hm ↦ by
            by_cases hmk : m ≤ k M
            · exact hδk_pos.le.trans (hδ_anti m (k M) hm hmk)
            · have hm2 : 2 ≤ m := by omega
              have hm_log : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
              exact ((by positivity : 0 < c₁ * (Real.log (m : ℝ)) ^ (-b)).trans
                (hδ_lower m hm2)).le
          exact smul_mem_excessiveOrthClass hs_lower hδ_pos_all hj1
            (by rw [abs_of_pos hδk_pos]; exact hδ_anti (j.1 + 1) (k M) hj1 hjk)
        have hinf_le : ∀ j : Fin (k M),
            Metric.infDist (f j) (S : Set H) ≤ 2 * C * (M : ℝ) ^ (-r) := fun j ↦ by
          obtain ⟨u, hu_sch, hu_norm⟩ :=
            exists_norm_sub_le_two_mul_of_schemeError_le hM1 hC_pos hM_err (hf_mem j)
          have huS : u ∈ S := hS_mem u hu_sch
          calc
            Metric.infDist (f j) (S : Set H) ≤ dist (f j) u := Metric.infDist_le_dist_of_mem huS
            _ = ‖f j - u‖ := dist_eq_norm _ _
            _ ≤ 2 * C * (M : ℝ) ^ (-r) := hu_norm
        obtain ⟨j₀, hj₀⟩ := exists_infDist_ge_of_orthogonal hdk hf_orth hf_norm S hS_dim
        have h1 : δ (k M) * (1 - Real.sqrt ((d : ℝ) / (k M : ℝ))) ≤ 2 * C * (M : ℝ) ^ (-r) :=
          hj₀.trans (hinf_le j₀)
        rcases le_or_gt 1 (Real.sqrt ((d : ℝ) / (k M : ℝ))) with hsq1 | hsq1
        · have h1le : (1 : ℝ) ≤ (d : ℝ) / (k M : ℝ) := by
            have := pow_le_pow_left₀ zero_le_one hsq1 2
            rw [one_pow, Real.sq_sqrt (by positivity)] at this
            exact this
          have hkd : (k M : ℝ) ≤ (d : ℝ) := by linarith [(le_div_iff₀ hk_pos).mp h1le]
          nlinarith [show 0 ≤ C_π * (M : ℝ) ^ τ by positivity]
        · have hsub_pos : 0 < 1 - Real.sqrt ((d : ℝ) / (k M : ℝ)) := sub_pos.mpr hsq1
          have h2 : c₁ * (Real.log (k M : ℝ)) ^ (-b) * (1 - Real.sqrt ((d : ℝ) / (k M : ℝ))) ≤
              2 * C * (M : ℝ) ^ (-r) :=
            (mul_le_mul_of_nonneg_right hδk_low.le hsub_pos.le).trans h1
          have hscale_pos : 0 < c₁⁻¹ * (Real.log (k M : ℝ)) ^ b := by positivity
          have h3 := mul_le_mul_of_nonneg_left h2 hscale_pos.le
          have hcancel_lhs :
              c₁⁻¹ * (Real.log (k M : ℝ)) ^ b *
                (c₁ * (Real.log (k M : ℝ)) ^ (-b) * (1 - Real.sqrt ((d : ℝ) / (k M : ℝ)))) =
              1 - Real.sqrt ((d : ℝ) / (k M : ℝ)) := by
            have hrpow1 : (Real.log (k M : ℝ)) ^ b * (Real.log (k M : ℝ)) ^ (-b) = 1 := by
              rw [← Real.rpow_add hlog_pos, add_neg_cancel, Real.rpow_zero]
            calc
              c₁⁻¹ * (Real.log (k M : ℝ)) ^ b *
                  (c₁ * (Real.log (k M : ℝ)) ^ (-b) * (1 - Real.sqrt ((d : ℝ) / (k M : ℝ))))
                  = (c₁⁻¹ * c₁) * ((Real.log (k M : ℝ)) ^ b * (Real.log (k M : ℝ)) ^ (-b)) *
                      (1 - Real.sqrt ((d : ℝ) / (k M : ℝ))) := by ring
              _ = 1 - Real.sqrt ((d : ℝ) / (k M : ℝ)) := by
                    rw [inv_mul_cancel₀ hc₁.ne', hrpow1, one_mul, one_mul]
          have h4 : (2 * C / c₁) * (Real.log (k M : ℝ)) ^ b * (M : ℝ) ^ (-r) ≤ 1 / 2 := by
            have hrpowM : (M : ℝ) ^ r * (M : ℝ) ^ (-r) = 1 := by
              rw [← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero]
            calc
              (2 * C / c₁) * (Real.log (k M : ℝ)) ^ b * (M : ℝ) ^ (-r)
                  ≤ (2 * C / c₁) * (A * (M : ℝ) ^ r) * (M : ℝ) ^ (-r) := by
                    refine mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hlog_pow_le (by positivity))
                      (Real.rpow_nonneg hM_pos.le _)
              _ = ((2 * C / c₁) * A) * ((M : ℝ) ^ r * (M : ℝ) ^ (-r)) := by ring
              _ = 1 / 2 := by
                    rw [hrpowM, mul_one]
                    dsimp [A]
                    field_simp [hc₁.ne', hC_pos.ne']
                    ring
          have h5 : 1 - Real.sqrt ((d : ℝ) / (k M : ℝ)) ≤ 1 / 2 := by
            rw [hcancel_lhs] at h3
            have hrhs : c₁⁻¹ * (Real.log (k M : ℝ)) ^ b * (2 * C * (M : ℝ) ^ (-r)) =
                (2 * C / c₁) * (Real.log (k M : ℝ)) ^ b * (M : ℝ) ^ (-r) := by ring
            rw [hrhs] at h3
            exact h3.trans h4
          have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt ((d : ℝ) / (k M : ℝ)) := by linarith
          have hdiv_ge : (1 / 4 : ℝ) ≤ (d : ℝ) / (k M : ℝ) := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hsq_ge 2
            rw [Real.sq_sqrt (by positivity)] at this
            linarith
          have hkd4 : (k M : ℝ) ≤ 4 * (d : ℝ) := by
            rw [le_div_iff₀ hk_pos] at hdiv_ge
            linarith
          linarith
    have hexp_lt_k : Real.exp (x M) < (k M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hexp_lt_poly : Real.exp (B * (M : ℝ) ^ (r / b)) < 4 * C_π * (M : ℝ) ^ τ + 1 := by
      rw [← hx_eq M]
      linarith
    exact not_lt.mpr hexp_lt_poly.le hpoly_lt
  exact absurd (Filter.eventually_false_iff_eq_bot.mp hcontra) Filter.atTop_neBot.ne

/-- **Superpositional approximation rate collapse**:
for an orthonormal sequence `(e_k)` in a real Hilbert space `H`, `1 ≤ s k < c_3 (log k)^a`, and
antitone `(δ_k)` with `c_1 (log k)^(-b) < δ k` (`0 < a < b`),
`superApproxRate (excessiveOrthClass e s δ) = ⊥` (`-∞`). -/
theorem superApproxRate_excessiveOrthClass_eq_bot
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ℕ → H} (he : Orthonormal ℝ e) {s δ : ℕ → ℝ}
    (hδ_anti : ∀ j k : ℕ, 1 ≤ j → j ≤ k → δ k ≤ δ j)
    {a b c₁ : ℝ} (ha : 0 < a) (hab : a < b) (hc₁ : 0 < c₁)
    (hδ_lower : ∀ k : ℕ, 2 ≤ k → c₁ * (Real.log (k : ℝ)) ^ (-b) < δ k)
    (hs_lower : ∀ k : ℕ, 1 ≤ k → 1 ≤ s k) :
    superApproxRate (excessiveOrthClass e s δ) = ⊥ := by
  rw [superApproxRate_def]
  simp only [iSup_eq_bot]
  intro D π hπ
  exact approxRate_superApproxScheme_excessiveOrthClass_eq_bot he hδ_anti ha hab hc₁ hδ_lower
    hs_lower D hπ

end SuperpositionalCollapse

/-! ### 3. Tail Truncation Estimate for `\mathcal{C}_{s,\delta}` -/

section TailTruncation

/-- Mean-value integral comparison on `[r - 1, r]`: for `z > 1` and `r ≥ 2`,
`r ^ (-z) ≤ (z - 1)⁻¹ * ((r - 1) ^ (1 - z) - r ^ (1 - z))`. -/
private lemma rpow_neg_le_diff_rpow {z : ℝ} (hz : 1 < z) {r : ℕ} (hr : 2 ≤ r) :
    (r : ℝ) ^ (-z) ≤ (z - 1)⁻¹ * (((r - 1 : ℕ) : ℝ) ^ (1 - z) - (r : ℝ) ^ (1 - z)) := by
  let u : ℝ := ((r - 1 : ℕ) : ℝ)
  let v : ℝ := (r : ℝ)
  have hu_pos : 0 < u := Nat.cast_pos.mpr (by omega)
  have hv_eq : v = u + 1 := by
    dsimp [u, v]
    have hsub : r - 1 + 1 = r := by omega
    conv_lhs => rw [← hsub]
    push_cast
    rfl
  have huv : u < v := by linarith
  let g : ℝ → ℝ := fun x ↦ -(z - 1)⁻¹ * x ^ (1 - z)
  have hz1_ne : z - 1 ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Set.Icc u v, HasDerivAt g (x ^ (-z)) x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hu_pos hx.1
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 - z)) ((1 - z) * x ^ ((1 - z) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    have hd2 := hd1.const_mul (-(z - 1)⁻¹)
    have hcoeff : -(z - 1)⁻¹ * ((1 - z) * x ^ ((1 - z) - 1)) = x ^ (-z) := by
      have h1z : 1 - z = -(z - 1) := by ring
      have hexp : (1 - z) - 1 = -z := by ring
      rw [hexp, h1z]
      field_simp [hz1_ne]
    rwa [hcoeff] at hd2
  have hcont : ContinuousOn g (Set.Icc u v) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ x ^ (-z)) huv hcont
    fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx)
  have hξ_pos : 0 < ξ := hu_pos.trans hξ_mem.1
  have hv_le_ξ : v ^ (-z) ≤ ξ ^ (-z) :=
    Real.rpow_le_rpow_of_nonpos hξ_pos hξ_mem.2.le (by linarith)
  have hsub_eq : (g v - g u) / (v - u) = (z - 1)⁻¹ * (u ^ (1 - z) - v ^ (1 - z)) := by
    have hvu : v - u = 1 := by linarith
    rw [hvu, div_one]
    dsimp [g]
    ring
  rw [hsub_eq] at hξ_eq
  exact hv_le_ξ.trans_eq hξ_eq

/-- Telescoping bound `∑_{r = K + 1}^L r ^ (-z) ≤ (z - 1)⁻¹ * K ^ (1 - z)` for `z > 1` and
`1 ≤ K`. -/
private lemma sum_Icc_rpow_neg_le {z : ℝ} (hz : 1 < z) {K : ℕ} (hK : 1 ≤ K) (L : ℕ) :
    ∑ r ∈ Finset.Icc (K + 1) L, (r : ℝ) ^ (-z) ≤ (z - 1)⁻¹ * (K : ℝ) ^ (1 - z) := by
  have hz1_pos : 0 < z - 1 := sub_pos.mpr hz
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  by_cases hKL : L < K + 1
  · have hemp : Finset.Icc (K + 1) L = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (inv_nonneg.mpr hz1_pos.le) (Real.rpow_nonneg hK_pos.le _)
  · push Not at hKL
    suffices hstrong : ∑ r ∈ Finset.Icc (K + 1) L, (r : ℝ) ^ (-z) ≤
        (z - 1)⁻¹ * ((K : ℝ) ^ (1 - z) - (L : ℝ) ^ (1 - z)) by
      have hL_nonneg : 0 ≤ (L : ℝ) ^ (1 - z) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hsub : (K : ℝ) ^ (1 - z) - (L : ℝ) ^ (1 - z) ≤ (K : ℝ) ^ (1 - z) := by linarith
      exact hstrong.trans (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hz1_pos.le))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hKL
    induction m with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
      have hstep := rpow_neg_le_diff_rpow hz (by omega : 2 ≤ K + 1)
      have hsub : K + 1 - 1 = K := by omega
      rwa [hsub] at hstep
    | succ m ih =>
      have hle : K + 1 ≤ K + 1 + m := by omega
      have hassoc : K + 1 + (m + 1) = (K + 1 + m) + 1 := by omega
      rw [hassoc, Finset.sum_Icc_succ_top (by omega : K + 1 ≤ (K + 1 + m) + 1)]
      have hstep := rpow_neg_le_diff_rpow hz (by omega : 2 ≤ (K + 1 + m) + 1)
      have hsub : (K + 1 + m) + 1 - 1 = K + 1 + m := by omega
      rw [hsub] at hstep
      calc
        ∑ r ∈ Finset.Icc (K + 1) (K + 1 + m), (r : ℝ) ^ (-z) +
            (((K + 1 + m) + 1 : ℕ) : ℝ) ^ (-z)
            ≤ (z - 1)⁻¹ * ((K : ℝ) ^ (1 - z) - ((K + 1 + m : ℕ) : ℝ) ^ (1 - z)) +
                (z - 1)⁻¹ * (((K + 1 + m : ℕ) : ℝ) ^ (1 - z) -
                  (((K + 1 + m) + 1 : ℕ) : ℝ) ^ (1 - z)) :=
              add_le_add (ih hle) hstep
        _ = (z - 1)⁻¹ * ((K : ℝ) ^ (1 - z) - (((K + 1 + m) + 1 : ℕ) : ℝ) ^ (1 - z)) := by ring

/-- Tail constant `C_{a,b}` for the truncation estimate of `\mathcal{C}_{s,\delta}`. -/
private def tailConst (a b c₂ c₃ : ℝ) : ℝ :=
  (2 * c₂ + 2 * c₂ * c₃) + c₂ * c₃ ^ (b / a) * (a / (b - a)) * c₃ ^ (1 - b / a)

private lemma tailConst_pos {a b c₂ c₃ : ℝ} (ha : 0 < a) (hab : a < b) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) : 0 < tailConst a b c₂ c₃ := by
  dsimp [tailConst]
  have hba : 0 < b - a := sub_pos.mpr hab
  positivity

/-- Tail series representation: if `HasSum (fun k ↦ α (k + 1) • e (k + 1)) f`, then the tail
`f - ∑ k ∈ Finset.Icc 1 n, α k • e k` is the `HasSum` of `fun m ↦ α (n + 1 + m) • e (n + 1 + m)`. -/
private lemma tail_hasSum_of_hasSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : ℕ → H) (α : ℕ → ℝ) (f : H)
    (hsum : HasSum (fun k : ℕ ↦ α (k + 1) • e (k + 1)) f) (n : ℕ) :
    HasSum (fun m : ℕ ↦ α (n + 1 + m) • e (n + 1 + m))
      (f - ∑ k ∈ Finset.Icc 1 n, α k • e k) := by
  have hshift := (hasSum_nat_add_iff' n).mpr hsum
  have hrange_eq :
      (∑ k ∈ Finset.range n, α (k + 1) • e (k + 1)) =
        ∑ k ∈ Finset.Icc 1 n, α k • e k := by
    have himg : Finset.Icc 1 n = (Finset.range n).image (fun k ↦ k + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hj1, hjn⟩; exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨k, hkn, rfl⟩; omega
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  rw [hrange_eq] at hshift
  exact hshift.congr_fun fun m ↦ by
    have hidx : m + n + 1 = n + 1 + m := by omega
    rw [hidx]

/-- Prefix count `#{i ∈ [1, j] | α i ≠ 0}` of nonzero coefficients. -/
private def activeCount (α : ℕ → ℝ) (j : ℕ) : ℕ :=
  by classical exact ((Finset.Icc 1 j).filter fun i ↦ α i ≠ 0).card

/-- Injectivity of `activeCount α` on `{j | α j ≠ 0}`. -/
private lemma activeCount_inj (α : ℕ → ℝ) {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    (hα₁ : α j₁ ≠ 0) (hα₂ : α j₂ ≠ 0) (hEq : activeCount α j₁ = activeCount α j₂) :
    j₁ = j₂ := by
  classical
  dsimp [activeCount] at hEq
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hss : ((Finset.Icc 1 j₁).filter fun i ↦ α i ≠ 0) ⊂
        ((Finset.Icc 1 j₂).filter fun i ↦ α i ≠ 0) := by
      refine ⟨Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hlt.le), ?_⟩
      intro hmem
      have hj₂_in : j₂ ∈ ((Finset.Icc 1 j₂).filter fun i ↦ α i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj₂, le_rfl⟩, hα₂⟩
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem hj₂_in)).1
      omega
    exact absurd hEq (Finset.card_lt_card hss).ne
  · rfl
  · have hss : ((Finset.Icc 1 j₂).filter fun i ↦ α i ≠ 0) ⊂
        ((Finset.Icc 1 j₁).filter fun i ↦ α i ≠ 0) := by
      refine ⟨Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hgt.le), ?_⟩
      intro hmem
      have hj₁_in : j₁ ∈ ((Finset.Icc 1 j₁).filter fun i ↦ α i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj₁, le_rfl⟩, hα₁⟩
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem hj₁_in)).1
      omega
    exact absurd hEq.symm (Finset.card_lt_card hss).ne

private lemma one_le_activeCount_of_ne_zero (α : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) (hα : α j ≠ 0) :
    1 ≤ activeCount α j := by
  classical
  dsimp [activeCount]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, le_rfl⟩, hα⟩⟩

/-- Tail truncation bound (`arxiv_version.tex:732–756`): for `s' k = max 1 (c_3 (log k)^a)` on
`k ≥ 2`, `f ∈ excessiveOrthClass e s' δ`, and `n ≥ 3`, the tail `f - ∑_{k=1}^n α_k e_k` has
norm at most `tailConst a b c₂ c₃ * (Real.log n) ^ (a - b)`. -/
private lemma tail_norm_le_of_mem_excessiveOrthClass
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ℕ → H} (he : Orthonormal ℝ e) {δ : ℕ → ℝ}
    (hδ_anti : ∀ j k : ℕ, 1 ≤ j → j ≤ k → δ k ≤ δ j)
    {a b c₂ c₃ : ℝ} (ha : 0 < a) (hab : a < b) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hδ_upper : ∀ k : ℕ, 2 ≤ k → δ k < c₂ * (Real.log (k : ℝ)) ^ (-b))
    {s₁ : ℝ} {α : ℕ → ℝ} {f : H}
    (hsum : HasSum (fun k : ℕ ↦ α (k + 1) • e (k + 1)) f)
    (hα_bound : ∀ k : ℕ, 1 ≤ k →
      (((Finset.Icc 1 k).filter fun i ↦ α i ≠ 0).card : ℝ) ≤
        (if k = 1 then max 1 s₁ else max 1 (c₃ * (Real.log (k : ℝ)) ^ a)) ∧
      |α k| ≤ δ k)
    {n : ℕ} (hn3 : 3 ≤ n) :
    ‖f - ∑ k ∈ Finset.Icc 1 n, α k • e k‖ ≤
      tailConst a b c₂ c₃ * (Real.log (n : ℝ)) ^ (a - b) := by
  classical
  let s' : ℕ → ℝ := fun k ↦ if k = 1 then max 1 s₁ else max 1 (c₃ * (Real.log (k : ℝ)) ^ a)
  have hcount_le : ∀ k : ℕ, 1 ≤ k → (activeCount α k : ℝ) ≤ s' k := fun k hk ↦ by
    have h1 := (hα_bound k hk).1
    dsimp [activeCount, s'] at h1 ⊢
    convert h1 using 4
  have hs'_ge1 : ∀ k : ℕ, 1 ≤ k → 1 ≤ s' k := fun k _ ↦ by
    dsimp [s']; split_ifs <;> exact le_max_left _ _
  have hs'_ge_rpow : ∀ k : ℕ, 2 ≤ k → c₃ * (Real.log (k : ℝ)) ^ a ≤ s' k := fun k hk ↦ by
    dsimp [s']; rw [ite_eq_right (by omega)]; exact le_max_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_n_gt1 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn3
    linarith
  have hlog_n_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_n_gt1
  have hsn_le_add : s' n ≤ 1 + c₃ * (Real.log (n : ℝ)) ^ a := by
    dsimp [s']; rw [ite_eq_right (by omega)]
    exact max_le (by linarith [show 0 ≤ c₃ * (Real.log (n : ℝ)) ^ a by positivity]) (by linarith)
  have htail_hasSum := tail_hasSum_of_hasSum e α f hsum n
  let B : ℝ := tailConst a b c₂ c₃ * (Real.log (n : ℝ)) ^ (a - b)
  have hfin_bound : ∀ F : Finset ℕ, ∑ m ∈ F, |α (n + 1 + m)| ≤ B := by
    intro F
    let F_act : Finset ℕ := F.filter fun m ↦ α (n + 1 + m) ≠ 0
    have hF_eq : ∑ m ∈ F, |α (n + 1 + m)| = ∑ m ∈ F_act, |α (n + 1 + m)| := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ F) fun m _ hm ↦ ?_
      simp only [F_act, Finset.mem_filter, not_and, not_not] at hm
      rw [hm (by assumption), abs_zero]
    rw [hF_eq]
    let K : ℕ := Nat.ceil (s' n)
    have hK_ge1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have : (K : ℝ) = 0 := by simp [h0]
      linarith [hs'_ge1 n (by omega), Nat.le_ceil (s' n)]
    let φ : ℕ → ℕ := fun m ↦ activeCount α (n + 1 + m)
    have hφ_inj : Set.InjOn φ (F_act : Set ℕ) := fun m₁ hm₁ m₂ hm₂ hEq ↦ by
      have hm₁' := (Finset.mem_filter.mp hm₁).2
      have hm₂' := (Finset.mem_filter.mp hm₂).2
      have hj_eq := activeCount_inj α (by omega) (by omega) hm₁' hm₂' hEq
      omega
    let F_small : Finset ℕ := F_act.filter fun m ↦ φ m ≤ K
    let F_large : Finset ℕ := F_act.filter fun m ↦ ¬ φ m ≤ K
    have hsplit : ∑ m ∈ F_act, |α (n + 1 + m)| =
        ∑ m ∈ F_small, |α (n + 1 + m)| + ∑ m ∈ F_large, |α (n + 1 + m)| :=
      (Finset.sum_filter_add_sum_filter_not F_act (fun m ↦ φ m ≤ K) _).symm
    have hsmall_card : (F_small.card : ℝ) ≤ 2 * (1 + c₃ * (Real.log (n : ℝ)) ^ a) := by
      have hinj_s : Set.InjOn φ (F_small : Set ℕ) :=
        hφ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      have himg_sub : F_small.image φ ⊆ Finset.Icc 1 K := by
        intro r hr
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
        have hm_act := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
        have hm_le := (Finset.mem_filter.mp hm).2
        exact Finset.mem_Icc.mpr ⟨one_le_activeCount_of_ne_zero α (by omega) hm_act, hm_le⟩
      have hcard_le : (F_small.card : ℝ) ≤ (K : ℝ) := by
        rw [← Finset.card_image_of_injOn hinj_s]
        exact_mod_cast (Finset.card_le_card himg_sub).trans (by simp)
      have hK_lt : (K : ℝ) < s' n + 1 := Nat.ceil_lt_add_one (by linarith [hs'_ge1 n (by omega)])
      have hnonneg : 0 ≤ c₃ * (Real.log (n : ℝ)) ^ a := by positivity
      linarith
    have hsmall_sum : ∑ m ∈ F_small, |α (n + 1 + m)| ≤
        (2 * c₂ + 2 * c₂ * c₃) * (Real.log (n : ℝ)) ^ (a - b) := by
      have hterm : ∀ m ∈ F_small, |α (n + 1 + m)| ≤ c₂ * (Real.log (n : ℝ)) ^ (-b) := fun m _ ↦ by
        have h1 := (hα_bound (n + 1 + m) (by omega)).2
        have h2 := hδ_anti n (n + 1 + m) (by omega) (by omega)
        have h3 := (hδ_upper n (by omega)).le
        linarith
      have hrpow_neg_le : (Real.log (n : ℝ)) ^ (-b) ≤ (Real.log (n : ℝ)) ^ (a - b) :=
        Real.rpow_le_rpow_of_exponent_le hlog_n_gt1.le (by linarith)
      calc
        ∑ m ∈ F_small, |α (n + 1 + m)|
            ≤ ∑ _m ∈ F_small, c₂ * (Real.log (n : ℝ)) ^ (-b) := Finset.sum_le_sum hterm
        _ = (F_small.card : ℝ) * (c₂ * (Real.log (n : ℝ)) ^ (-b)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (1 + c₃ * (Real.log (n : ℝ)) ^ a)) * (c₂ * (Real.log (n : ℝ)) ^ (-b)) :=
              mul_le_mul_of_nonneg_right hsmall_card (by positivity)
        _ = 2 * c₂ * (Real.log (n : ℝ)) ^ (-b) +
              2 * c₂ * c₃ * ((Real.log (n : ℝ)) ^ a * (Real.log (n : ℝ)) ^ (-b)) := by ring
        _ = 2 * c₂ * (Real.log (n : ℝ)) ^ (-b) + 2 * c₂ * c₃ * (Real.log (n : ℝ)) ^ (a - b) := by
              rw [← Real.rpow_add hlog_n_pos, ← sub_eq_add_neg]
        _ ≤ 2 * c₂ * (Real.log (n : ℝ)) ^ (a - b) + 2 * c₂ * c₃ * (Real.log (n : ℝ)) ^ (a - b) := by
              gcongr
        _ = (2 * c₂ + 2 * c₂ * c₃) * (Real.log (n : ℝ)) ^ (a - b) := by ring
    let z : ℝ := b / a
    have hz : 1 < z := (one_lt_div ha).mpr hab
    have hlarge_term : ∀ m ∈ F_large,
        |α (n + 1 + m)| ≤ c₂ * c₃ ^ z * (φ m : ℝ) ^ (-z) := by
      intro m hm
      have hm_gt : K + 1 ≤ φ m := by have := (Finset.mem_filter.mp hm).2; omega
      have hφ_pos : (0 : ℝ) < (φ m : ℝ) := Nat.cast_pos.mpr (by omega)
      let j : ℕ := n + 1 + m
      have hj2 : 2 ≤ j := by omega
      have hlog_j_gt1 : 1 < Real.log (j : ℝ) := by
        have hj_gt_n : (n : ℝ) < (j : ℝ) := Nat.cast_lt.mpr (by omega)
        exact hlog_n_gt1.trans (Real.log_lt_log hn_pos hj_gt_n)
      have hlog_j_pos : 0 < Real.log (j : ℝ) := zero_lt_one.trans hlog_j_gt1
      have hφ_lt_sj : (φ m : ℝ) ≤ s' j := hcount_le j (by omega)
      have hsj_lt : s' j ≤ c₃ * (Real.log (j : ℝ)) ^ a := by
        have h1 : (K : ℝ) < (φ m : ℝ) := Nat.cast_lt.mpr (by omega)
        have h2 : 1 ≤ (K : ℝ) := Nat.one_le_cast.mpr hK_ge1
        dsimp [s'] at hφ_lt_sj ⊢
        rw [ite_eq_right (by omega)] at hφ_lt_sj ⊢
        by_cases hle : 1 ≤ c₃ * (Real.log (j : ℝ)) ^ a
        · exact (max_eq_right hle).le
        · push Not at hle
          rw [max_eq_left hle.le] at hφ_lt_sj
          linarith
      have hrpow_a : ((φ m : ℝ) / c₃) ^ (1 / a) ≤ Real.log (j : ℝ) := by
        have hdiv : (φ m : ℝ) / c₃ ≤ (Real.log (j : ℝ)) ^ a := (div_le_iff₀ hc₃).mpr (by linarith)
        calc
          ((φ m : ℝ) / c₃) ^ (1 / a) ≤ ((Real.log (j : ℝ)) ^ a) ^ (1 / a) :=
                Real.rpow_le_rpow (div_nonneg hφ_pos.le hc₃.le) hdiv (one_div_nonneg.mpr ha.le)
          _ = Real.log (j : ℝ) := by
                rw [← Real.rpow_mul hlog_j_pos.le, mul_one_div_cancel ha.ne', Real.rpow_one]
      have hrpow_neg_b : (Real.log (j : ℝ)) ^ (-b) ≤ c₃ ^ z * (φ m : ℝ) ^ (-z) := by
        have h1 : (Real.log (j : ℝ)) ^ (-b) ≤ (((φ m : ℝ) / c₃) ^ (1 / a)) ^ (-b) :=
          Real.rpow_le_rpow_of_nonpos
            (Real.rpow_pos_of_pos (div_pos hφ_pos hc₃) _) hrpow_a
            (by linarith [ha.trans hab])
        have h2 : (((φ m : ℝ) / c₃) ^ (1 / a)) ^ (-b) = c₃ ^ z * (φ m : ℝ) ^ (-z) := by
          rw [← Real.rpow_mul (div_nonneg hφ_pos.le hc₃.le)]
          have hexp : 1 / a * -b = -z := by dsimp [z]; ring
          rw [hexp, Real.div_rpow hφ_pos.le hc₃.le, div_eq_mul_inv, ← Real.rpow_neg hc₃.le,
            neg_neg, mul_comm]
        exact h1.trans_eq h2
      calc
        |α (n + 1 + m)| ≤ δ j := (hα_bound j (by omega)).2
        _ ≤ c₂ * (Real.log (j : ℝ)) ^ (-b) := (hδ_upper j hj2).le
        _ ≤ c₂ * (c₃ ^ z * (φ m : ℝ) ^ (-z)) := mul_le_mul_of_nonneg_left hrpow_neg_b hc₂.le
        _ = c₂ * c₃ ^ z * (φ m : ℝ) ^ (-z) := by ring
    obtain ⟨L, hR_sub⟩ : ∃ L : ℕ, ∀ m ∈ F_large, φ m ∈ Finset.Icc (K + 1) L :=
      ⟨max (K + 1) ((F_large.image φ).sup id), fun m hm ↦ Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_filter.mp hm).2; omega,
         (Finset.le_sup (f := id) (Finset.mem_image_of_mem φ hm)).trans (le_max_right _ _)⟩⟩
    have hinj_l : Set.InjOn φ (F_large : Set ℕ) :=
      hφ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hK_ge_rpow : c₃ * (Real.log (n : ℝ)) ^ a ≤ (K : ℝ) :=
      (hs'_ge_rpow n (by omega)).trans (Nat.le_ceil _)
    have hK_rpow_le : (K : ℝ) ^ (1 - z) ≤ c₃ ^ (1 - z) * (Real.log (n : ℝ)) ^ (a - b) := by
      calc
        (K : ℝ) ^ (1 - z) ≤ (c₃ * (Real.log (n : ℝ)) ^ a) ^ (1 - z) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hK_ge_rpow (sub_neg.mpr hz).le
        _ = c₃ ^ (1 - z) * (Real.log (n : ℝ)) ^ (a - b) := by
              rw [Real.mul_rpow hc₃.le (Real.rpow_nonneg hlog_n_pos.le _),
                ← Real.rpow_mul hlog_n_pos.le,
                show a * (1 - z) = a - b by dsimp [z]; field_simp [ha.ne']]
    have hlarge_sum : ∑ m ∈ F_large, |α (n + 1 + m)| ≤
        c₂ * c₃ ^ z * (a / (b - a)) * c₃ ^ (1 - z) * (Real.log (n : ℝ)) ^ (a - b) := by
      have hz1_inv : (z - 1)⁻¹ = a / (b - a) := by
        dsimp [z]; field_simp [ha.ne', (sub_pos.mpr hab).ne']
      have himg_sub : F_large.image φ ⊆ Finset.Icc (K + 1) L := by
        intro r hr; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr; exact hR_sub m hm
      calc
        ∑ m ∈ F_large, |α (n + 1 + m)|
            ≤ ∑ m ∈ F_large, c₂ * c₃ ^ z * (φ m : ℝ) ^ (-z) := Finset.sum_le_sum hlarge_term
        _ = c₂ * c₃ ^ z * ∑ r ∈ F_large.image φ, (r : ℝ) ^ (-z) := by
              rw [← Finset.mul_sum, Finset.sum_image (f := fun r : ℕ ↦ (r : ℝ) ^ (-z)) hinj_l]
        _ ≤ c₂ * c₃ ^ z * ∑ r ∈ Finset.Icc (K + 1) L, (r : ℝ) ^ (-z) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
                fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ ≤ c₂ * c₃ ^ z * ((z - 1)⁻¹ * (K : ℝ) ^ (1 - z)) :=
              mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hz hK_ge1 L) (by positivity)
        _ ≤ c₂ * c₃ ^ z * ((a / (b - a)) * (c₃ ^ (1 - z) * (Real.log (n : ℝ)) ^ (a - b))) := by
              rw [hz1_inv]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hK_rpow_le (by positivity)) (by positivity)
        _ = c₂ * c₃ ^ z * (a / (b - a)) * c₃ ^ (1 - z) * (Real.log (n : ℝ)) ^ (a - b) := by ring
    rw [hsplit]
    have hB_expand : B = (2 * c₂ + 2 * c₂ * c₃) * (Real.log (n : ℝ)) ^ (a - b) +
        c₂ * c₃ ^ z * (a / (b - a)) * c₃ ^ (1 - z) * (Real.log (n : ℝ)) ^ (a - b) := by
      dsimp [B, tailConst, z]; ring
    linarith
  refine (isClosed_le continuous_norm continuous_const).mem_of_tendsto htail_hasSum
    (Filter.Eventually.of_forall fun F ↦ ?_)
  calc
    ‖∑ m ∈ F, α (n + 1 + m) • e (n + 1 + m)‖
        ≤ ∑ m ∈ F, ‖α (n + 1 + m) • e (n + 1 + m)‖ := norm_sum_le F _
    _ = ∑ m ∈ F, |α (n + 1 + m)| := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, he.1 _, mul_one]
    _ ≤ B := hfin_bound F

end TailTruncation

/-! ### 4. Positive Neural Network Approximation Rate -/

section NeuralNetworkLowerBound

/-- Polylogarithmic times sublinear power growth `C₁ * M^s * (1 + π(log(max 1 (C₂ * M))))` is
eventually at most `(1 / 2) * M` whenever `s < 1`, `IsNonnegPoly π`, and `C₁ > 0`. -/
private lemma eventually_poly_log_mul_rpow_lt {s C₁ : ℝ} (hs : s < 1) (hC₁ : 0 < C₁)
    (C₂ : ℝ) {π : Polynomial ℝ} (hπ : IsNonnegPoly π) :
    ∀ᶠ M : ℕ in Filter.atTop,
      C₁ * (M : ℝ) ^ s * (1 + π.eval (Real.log (max 1 (C₂ * (M : ℝ))))) ≤
        (1 / 2 : ℝ) * (M : ℝ) := by
  let δ : ℝ := (1 - s) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let K : ℝ := 1 + 2 ^ π.natDegree * π.eval 1
  have hK_pos : 0 < K := by have := hπ.eval_nonneg zero_le_one; dsimp [K]; positivity
  have hlog_nat : ∀ᶠ M : ℕ in Filter.atTop,
      ‖Real.log (M : ℝ)‖ ≤ 1 * ‖(M : ℝ) ^ (δ / (π.natDegree + 1 : ℕ))‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop
        (div_pos hδ_pos (Nat.cast_pos.mpr (Nat.succ_pos π.natDegree)))).def zero_lt_one)
  have hsδ_lt1 : s + δ < 1 := by dsimp [δ]; linarith
  have hev_M : ∀ᶠ M : ℕ in Filter.atTop, (8 * C₁ * K) ^ (1 / (1 - (s + δ))) ≤ (M : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hlog_nat, Filter.eventually_ge_atTop (3 : ℕ),
    Filter.eventually_ge_atTop (Nat.ceil C₂ + 1), hev_M] with M hlogM hM3 hMC₂ hM_big
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge3 : (3 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM3
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hC₂_le_M : C₂ ≤ (M : ℝ) := (Nat.le_ceil C₂).trans (Nat.cast_le.mpr (by omega))
  have hmax_le : max 1 (C₂ * (M : ℝ)) ≤ (M : ℝ) ^ 2 := max_le (one_le_pow₀ hM_ge1) (by nlinarith)
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hlog_max_le : Real.log (max 1 (C₂ * (M : ℝ))) ≤ 2 * Real.log (M : ℝ) :=
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le).trans_eq
      (by rw [Real.log_pow]; ring)
  have hπ_bound : 1 + π.eval (Real.log (max 1 (C₂ * (M : ℝ)))) ≤
      K * (1 + (Real.log (M : ℝ)) ^ π.natDegree) := by
    have h1 := hπ.eval_mono (Real.log_nonneg (le_max_left _ _)) hlog_max_le
    have h2 := hπ.eval_le_const_mul (by positivity : 0 ≤ 2 * Real.log (M : ℝ))
    have h3 : (2 * Real.log (M : ℝ)) ^ π.natDegree =
        2 ^ π.natDegree * (Real.log (M : ℝ)) ^ π.natDegree := mul_pow _ _ _
    have h4 : 0 ≤ π.eval 1 := hπ.eval_nonneg zero_le_one
    have h5 : (1 : ℝ) ≤ 2 ^ π.natDegree := one_le_pow₀ one_le_two
    dsimp [K]; nlinarith [pow_nonneg hlog_pos.le π.natDegree]
  have hlog_rpow_le : (Real.log (M : ℝ)) ^ π.natDegree ≤ (M : ℝ) ^ δ := by
    rw [Real.norm_of_nonneg hlog_pos.le, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hM_pos.le _)] at hlogM
    calc
      (Real.log (M : ℝ)) ^ π.natDegree
          ≤ ((M : ℝ) ^ (δ / (π.natDegree + 1 : ℕ))) ^ π.natDegree :=
            pow_le_pow_left₀ hlog_pos.le hlogM _
      _ = (M : ℝ) ^ ((δ / (π.natDegree + 1 : ℕ)) * (π.natDegree : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
      _ ≤ (M : ℝ) ^ δ := by
            refine Real.rpow_le_rpow_of_exponent_le hM_ge1 ?_
            have hdeg_pos : (0 : ℝ) < (π.natDegree + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
            rw [div_mul_eq_mul_div, div_le_iff₀ hdeg_pos]
            have hdeg_le : (π.natDegree : ℝ) ≤ (π.natDegree + 1 : ℕ) := by push_cast; linarith
            nlinarith
  have h1_le_Mδ : (1 : ℝ) ≤ (M : ℝ) ^ δ := Real.one_le_rpow hM_ge1 hδ_pos.le
  have hpoly_le : 1 + π.eval (Real.log (max 1 (C₂ * (M : ℝ)))) ≤ 2 * K * (M : ℝ) ^ δ := by
    nlinarith
  have h1sδ_pos : 0 < 1 - (s + δ) := sub_pos.mpr hsδ_lt1
  have hpow_big : 8 * C₁ * K ≤ (M : ℝ) ^ (1 - (s + δ)) := by
    have h0 : 8 * C₁ * K = ((8 * C₁ * K) ^ (1 / (1 - (s + δ)))) ^ (1 - (s + δ)) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1sδ_pos.ne', Real.rpow_one]
    rw [h0]; exact Real.rpow_le_rpow (by positivity) hM_big h1sδ_pos.le
  calc
    C₁ * (M : ℝ) ^ s * (1 + π.eval (Real.log (max 1 (C₂ * (M : ℝ)))))
        ≤ C₁ * (M : ℝ) ^ s * (2 * K * (M : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_left hpoly_le (by positivity)
    _ = (2 * C₁ * K) * ((M : ℝ) ^ s * (M : ℝ) ^ δ) := by ring
    _ ≤ ((1 / 4 : ℝ) * (M : ℝ) ^ (1 - (s + δ))) * (M : ℝ) ^ (s + δ) := by
          rw [← Real.rpow_add hM_pos]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hM_pos.le _)
    _ = (1 / 4 : ℝ) * (M : ℝ) := by
          rw [show (1 / 4 : ℝ) * (M : ℝ) ^ (1 - (s + δ)) * (M : ℝ) ^ (s + δ) =
            (1 / 4 : ℝ) * ((M : ℝ) ^ (1 - (s + δ)) * (M : ℝ) ^ (s + δ)) by ring,
            ← Real.rpow_add hM_pos, sub_add_cancel, Real.rpow_one]
    _ ≤ (1 / 2 : ℝ) * (M : ℝ) := by linarith

private lemma scaled_conn_prod_le_half {a b p q c C_s C_log C_conn1 κ C_conn2 C_s2 : ℝ}
    (ha : 0 < a) (hab : a < b) (hq : 0 < q) (hp : 0 < p) (hc : 0 < c)
    (hCs : 0 < C_s) (hClog : 0 < C_log)
    (hC_conn1 : C_conn1 = c * (2 * C_s) ^ q * C_log ^ p)
    (hκ : κ = max 1 ((4 * C_conn1 * C_s) ^ ((b - a) / (a + p + q * b))))
    (hC_conn2 : C_conn2 = C_conn1 * κ ^ (-((p + q * b) / (b - a))))
    (hC_s2 : C_s2 = C_s * κ ^ (-(a / (b - a)))) :
    2 * C_conn2 * C_s2 ≤ 1 / 2 := by
  let γ := (b - a) / (a + p + q * b)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hden_pos : 0 < a + p + q * b := by linarith [mul_pos hq (ha.trans hab)]
  have hγ_pos : 0 < γ := div_pos hba_pos hden_pos
  have hC_conn1_pos : 0 < C_conn1 := by rw [hC_conn1]; positivity
  have hκ_pos : 0 < κ := zero_lt_one.trans_le (hκ ▸ le_max_left _ _)
  have hκ_ge : (4 * C_conn1 * C_s) ^ γ ≤ κ := hκ ▸ le_max_right _ _
  have hκ_rpow : 4 * C_conn1 * C_s ≤ κ ^ (1 / γ) := by
    have h0 : 4 * C_conn1 * C_s = ((4 * C_conn1 * C_s) ^ γ) ^ (1 / γ) := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hγ_pos.ne', Real.rpow_one]
    rw [h0]; exact Real.rpow_le_rpow (by positivity) hκ_ge (by positivity)
  have hκ_inv : κ ^ (-(1 / γ)) ≤ (4 * C_conn1 * C_s)⁻¹ := by
    rw [Real.rpow_neg hκ_pos.le]; exact inv_anti₀ (by positivity) hκ_rpow
  have h1 : κ ^ (-((p + q * b) / (b - a))) * κ ^ (-(a / (b - a))) = κ ^ (-(1 / γ)) := by
    rw [← Real.rpow_add hκ_pos]
    have hexp : -((p + q * b) / (b - a)) + -(a / (b - a)) = -(1 / γ) := by
      dsimp [γ]; field_simp [hba_pos.ne', hden_pos.ne']; ring
    rw [hexp]
  calc
    2 * C_conn2 * C_s2
        = (2 * C_conn1 * C_s) * (κ ^ (-((p + q * b) / (b - a))) * κ ^ (-(a / (b - a)))) := by
          rw [hC_conn2, hC_s2]; ring
    _ = (2 * C_conn1 * C_s) * κ ^ (-(1 / γ)) := by rw [h1]
    _ ≤ (2 * C_conn1 * C_s) * (4 * C_conn1 * C_s)⁻¹ :=
          mul_le_mul_of_nonneg_left hκ_inv (by positivity)
    _ = 1 / 2 := by field_simp [hC_conn1_pos.ne', hCs.ne']; ring

private lemma weightBound_le_of_reluLinComb {m d d' : ℕ} {Ψ : NeuralNet d d'}
    {a : Fin m → ℝ} {Φ : Fin m → NeuralNet d d'} {B_a B_w M : ℝ}
    (hBa : 0 ≤ B_a) (hBw : 0 ≤ B_w) (hM : 0 ≤ M) (hmM : (m : ℝ) ≤ M)
    (ha : ∀ i : Fin m, |a i| ≤ B_a) (hw : ∀ i : Fin m, (Φ i).weightBound ≤ B_w)
    (hΨ_wt : Ψ.weightBound ≤
      max ((insert (1 : ℝ) (Finset.univ.image fun i : Fin m ↦
          max 1 |a i| * max 1 (Φ i).weightBound)).max' (Finset.insert_nonempty _ _))
        (∑ i : Fin m, |a i| * max 1 (Φ i).weightBound)) :
    Ψ.weightBound ≤ (1 + B_a) * (1 + M) * (1 + B_w) := by
  have hBin_le :
      (insert (1 : ℝ) (Finset.univ.image fun i : Fin m ↦
          max 1 |a i| * max 1 (Φ i).weightBound)).max' (Finset.insert_nonempty _ _) ≤
        (1 + B_a) * (1 + M) * (1 + B_w) := by
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy_img
    · exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy_img
      have h3 : max 1 |a i| * max 1 (Φ i).weightBound ≤ (1 + B_a) * (1 + B_w) :=
        mul_le_mul (max_le (by linarith) (by linarith [ha i]))
          (max_le (by linarith) (by linarith [hw i])) (by positivity) (by linarith)
      exact h3.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by linarith) (by linarith)) (by linarith))
  have hBout_le :
      ∑ i : Fin m, |a i| * max 1 (Φ i).weightBound ≤ (1 + B_a) * (1 + M) * (1 + B_w) := by
    calc
      ∑ i : Fin m, |a i| * max 1 (Φ i).weightBound
          ≤ ∑ _i : Fin m, ((1 + B_a) * (1 + B_w)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul (by linarith [ha i])
              (max_le (by linarith) (by linarith [hw i])) (by positivity) (by linarith)
      _ = (m : ℝ) * ((1 + B_a) * (1 + B_w)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M * ((1 + B_a) * (1 + B_w)) := mul_le_mul_of_nonneg_right hmM (by positivity)
      _ ≤ (1 + B_a) * (1 + M) * (1 + B_w) := by
            calc
              M * ((1 + B_a) * (1 + B_w)) ≤ (1 + M) * ((1 + B_a) * (1 + B_w)) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (1 + B_a) * (1 + M) * (1 + B_w) := by ring
  exact hΨ_wt.trans (max_le hBin_le hBout_le)

private lemma eventually_const_mul_rpow_le_self {C α : ℝ} (hC : 0 < C) (hα : α < 1) :
    ∀ᶠ M : ℕ in Filter.atTop, C * (M : ℝ) ^ α ≤ (M : ℝ) := by
  have h1sub_pos : 0 < 1 - α := sub_pos.mpr hα
  have hev_b : ∀ᶠ M : ℕ in Filter.atTop, C ^ (1 / (1 - α)) ≤ (M : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hev_b, Filter.eventually_ge_atTop (1 : ℕ)] with M hMb hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : C ≤ (M : ℝ) ^ (1 - α) := by
    have h1 : C = (C ^ (1 / (1 - α))) ^ (1 - α) := by
      rw [← Real.rpow_mul hC.le, one_div_mul_cancel h1sub_pos.ne', Real.rpow_one]
    rw [h1]; exact Real.rpow_le_rpow (by positivity) hMb h1sub_pos.le
  calc
    C * (M : ℝ) ^ α ≤ (M : ℝ) ^ (1 - α) * (M : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hM_pos.le _)
    _ = (M : ℝ) := by rw [← Real.rpow_add hM_pos, sub_add_cancel, Real.rpow_one]

private lemma exists_basis_nnApprox_at_tol
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ℕ → H} {d d' : ℕ} {Ω : Set (Fin d → ℝ)} {toFun : H →ₗ[ℝ] (↥Ω → Fin d' → ℝ)}
    {a b q p c C_log C_s C_conn1 κ C_conn2 ε η : ℝ} {n M : ℕ} {π : Polynomial ℝ}
    (ha : 0 < a) (hab : a < b) (hq_pos : 0 < q) (hp_pos : 0 < p) (hc : 0 < c)
    (hC_log_pos : 0 < C_log) (hC_s_pos : 0 < C_s) (hκ_pos : 0 < κ)
    (hε_pos : 0 < ε) (hM_pos : 0 < (M : ℝ)) (hη_pos : 0 < η) (hη_lt_half : η < 1 / 2)
    (hlogn_gt1 : 1 < Real.log (n : ℝ))
    (hlogn_le : Real.log (n : ℝ) ≤ C_log * ε ^ (-(1 / (b - a))))
    (hη_rpow_le : η ^ (-q) ≤ (2 * C_s) ^ q * ε ^ (-(q * b / (b - a))))
    (hε_def : ε = κ * (M : ℝ) ^ (-((b - a) / (a + p + q * b))))
    (hC_conn1 : C_conn1 = c * (2 * C_s) ^ q * C_log ^ p)
    (hC_conn2 : C_conn2 = C_conn1 * κ ^ (-((p + q * b) / (b - a))))
    (happrox1 : ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      ∃ (h₁ : H) (ψ₁ : NeuralNet d d'),
        toFun h₁ = (fun x ↦ ψ₁.realize Real.relu x.1) ∧ ‖e 1 - h₁‖ ≤ ε ∧
        (ψ₁.connectivity : ℝ) ≤ c * ε ^ (-q) ∧
        (ψ₁.depth : ℝ) ≤ π.eval (Real.log (ψ₁.connectivity : ℝ)) ∧
        ψ₁.weightBound ≤ π.eval (ψ₁.connectivity : ℝ))
    (happrox : ∀ (ε : ℝ) (k : ℕ), 0 < ε → ε < 1 / 2 → 2 ≤ k →
      ∃ (h_k : H) (ψ : NeuralNet d d'),
        toFun h_k = (fun x ↦ ψ.realize Real.relu x.1) ∧ ‖e k - h_k‖ ≤ ε ∧
        (ψ.connectivity : ℝ) ≤ c * ε ^ (-q) * (Real.log (k : ℝ)) ^ p ∧
        (ψ.depth : ℝ) ≤ π.eval (Real.log (ψ.connectivity : ℝ)) ∧
        ψ.weightBound ≤ π.eval (ψ.connectivity : ℝ))
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ (hk : H) (ψk : NeuralNet d d'),
      toFun hk = (fun x ↦ ψk.realize Real.relu x.1) ∧ ‖e k - hk‖ ≤ η ∧
      (ψk.connectivity : ℝ) ≤ C_conn2 * (M : ℝ) ^ ((p + q * b) / (a + p + q * b)) ∧
      (ψk.depth : ℝ) ≤ π.eval (Real.log (ψk.connectivity : ℝ)) ∧
      ψk.weightBound ≤ π.eval (ψk.connectivity : ℝ) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hden_pos : 0 < a + p + q * b := by linarith [mul_pos hq_pos (ha.trans hab)]
  have hlogn_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlogn_gt1
  have hconn_common : c * η ^ (-q) * (Real.log (n : ℝ)) ^ p ≤
      C_conn2 * (M : ℝ) ^ ((p + q * b) / (a + p + q * b)) := by
    have hlogp : (Real.log (n : ℝ)) ^ p ≤ C_log ^ p * ε ^ (-(p / (b - a))) :=
      (Real.rpow_le_rpow hlogn_pos.le hlogn_le hp_pos.le).trans_eq (by
        rw [Real.mul_rpow hC_log_pos.le (Real.rpow_nonneg hε_pos.le _),
          ← Real.rpow_mul hε_pos.le, show -(1 / (b - a)) * p = -(p / (b - a)) by ring])
    have hε_rpow : ε ^ (-((p + q * b) / (b - a))) =
        κ ^ (-((p + q * b) / (b - a))) * (M : ℝ) ^ ((p + q * b) / (a + p + q * b)) := by
      rw [hε_def, Real.mul_rpow hκ_pos.le (Real.rpow_nonneg hM_pos.le _), ← Real.rpow_mul hM_pos.le,
        show -((b - a) / (a + p + q * b)) * -((p + q * b) / (b - a)) =
          (p + q * b) / (a + p + q * b) by field_simp [hba_pos.ne', hden_pos.ne']]
    calc
      c * η ^ (-q) * (Real.log (n : ℝ)) ^ p
          ≤ c * ((2 * C_s) ^ q * ε ^ (-(q * b / (b - a)))) *
              (C_log ^ p * ε ^ (-(p / (b - a)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hη_rpow_le hc.le) hlogp
              (Real.rpow_nonneg hlogn_pos.le _) (by positivity)
      _ = C_conn1 * ε ^ (-((p + q * b) / (b - a))) := by
            rw [show c * ((2 * C_s) ^ q * ε ^ (-(q * b / (b - a)))) *
              (C_log ^ p * ε ^ (-(p / (b - a)))) =
              C_conn1 * (ε ^ (-(q * b / (b - a))) * ε ^ (-(p / (b - a)))) by rw [hC_conn1]; ring,
              ← Real.rpow_add hε_pos,
              show -(q * b / (b - a)) + -(p / (b - a)) = -((p + q * b) / (b - a)) by ring]
      _ = C_conn2 * (M : ℝ) ^ ((p + q * b) / (a + p + q * b)) := by rw [hε_rpow, hC_conn2]; ring
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    obtain ⟨h₁, ψ₁, hfun, herr, hconn, hdep, hwt⟩ := happrox1 η hη_pos hη_lt_half
    exact ⟨h₁, ψ₁, hfun, herr,
      hconn.trans ((le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hlogn_gt1.le hp_pos.le)).trans hconn_common), hdep, hwt⟩
  · obtain ⟨hk, ψk, hfun, herr, hconn, hdep, hwt⟩ := happrox η k hη_pos hη_lt_half (by omega)
    have hlogk_le : (Real.log (k : ℝ)) ^ p ≤ (Real.log (n : ℝ)) ^ p :=
      Real.rpow_le_rpow (Real.log_pos (by exact_mod_cast (by omega : 2 ≤ k))).le
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hkn)) hp_pos.le
    exact ⟨hk, ψk, hfun, herr,
      hconn.trans ((mul_le_mul_of_nonneg_left hlogk_le (by positivity)).trans hconn_common),
      hdep, hwt⟩

private lemma exists_nnApprox_of_mem_excessiveOrthClass
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ℕ → H} (he : Orthonormal ℝ e) {δ : ℕ → ℝ}
    (hδ_anti : ∀ j k : ℕ, 1 ≤ j → j ≤ k → δ k ≤ δ j) (hδ1_pos : 0 < δ 1)
    {a b c₂ c₃ : ℝ} (ha : 0 < a) (hab : a < b) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hδ_upper : ∀ k : ℕ, 2 ≤ k → δ k < c₂ * (Real.log (k : ℝ)) ^ (-b))
    {d d' : ℕ} {Ω : Set (Fin d → ℝ)} {toFun : H →ₗ[ℝ] (↥Ω → Fin d' → ℝ)}
    {q p c : ℝ} (hq_pos : 0 < q) (hp_pos : 0 < p) (hc : 0 < c)
    {π : Polynomial ℝ} (hπ : IsNonnegPoly π)
    (happrox1 : ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      ∃ (h₁ : H) (ψ₁ : NeuralNet d d'),
        toFun h₁ = (fun x ↦ ψ₁.realize Real.relu x.1) ∧ ‖e 1 - h₁‖ ≤ ε ∧
        (ψ₁.connectivity : ℝ) ≤ c * ε ^ (-q) ∧
        (ψ₁.depth : ℝ) ≤ π.eval (Real.log (ψ₁.connectivity : ℝ)) ∧
        ψ₁.weightBound ≤ π.eval (ψ₁.connectivity : ℝ))
    (happrox : ∀ (ε : ℝ) (k : ℕ), 0 < ε → ε < 1 / 2 → 2 ≤ k →
      ∃ (h_k : H) (ψ : NeuralNet d d'),
        toFun h_k = (fun x ↦ ψ.realize Real.relu x.1) ∧ ‖e k - h_k‖ ≤ ε ∧
        (ψ.connectivity : ℝ) ≤ c * ε ^ (-q) * (Real.log (k : ℝ)) ^ p ∧
        (ψ.depth : ℝ) ≤ π.eval (Real.log (ψ.connectivity : ℝ)) ∧
        ψ.weightBound ≤ π.eval (ψ.connectivity : ℝ))
    (s1 C_log C_s C_conn1 κ C_conn2 C_s2 : ℝ) (hs1_ge1 : 1 ≤ s1)
    (hC_log : C_log = Real.log 2 + (2 * tailConst a b c₂ c₃) ^ (1 / (b - a)))
    (hC_s : C_s = max 1 (c₃ * C_log ^ a))
    (hC_conn1 : C_conn1 = c * (2 * C_s) ^ q * C_log ^ p)
    (hκ : κ = max 1 ((4 * C_conn1 * C_s) ^ ((b - a) / (a + p + q * b))))
    (hC_conn2 : C_conn2 = C_conn1 * κ ^ (-((p + q * b) / (b - a))))
    (hC_s2 : C_s2 = C_s * κ ^ (-(a / (b - a))))
    (hπ_depth : IsNonnegPoly (Polynomial.C (1 + 2 * π.eval 1) +
      Polynomial.C (2 ^ π.natDegree * π.eval 1) * Polynomial.X ^ π.natDegree))
    (hπ_wt : IsNonnegPoly
      (Polynomial.C (1 + δ 1) * (Polynomial.C 1 + Polynomial.X) * (Polynomial.C 1 + π)))
    {M : ℕ} (hM3 : 3 ≤ M) (hMC_conn2 : Nat.ceil C_conn2 + 1 ≤ M)
    (hM_eps : (3 * κ) ^ (1 / ((b - a) / (a + p + q * b))) ≤ (M : ℝ))
    (hM_E3 : (3 : ℝ) ≤
      (2 * tailConst a b c₂ c₃ / (κ * (M : ℝ) ^ (-((b - a) / (a + p + q * b))))) ^ (1 / (b - a)))
    (hM_depth_sum : C_s2 * (8 * ((d' : ℝ) + 1)) * (M : ℝ) ^ (a / (a + p + q * b)) *
      (1 + π.eval (Real.log (max 1 (C_conn2 * (M : ℝ))))) ≤ (1 / 2 : ℝ) * (M : ℝ))
    (hM_m_le : C_s2 * (M : ℝ) ^ (a / (a + p + q * b)) ≤ (M : ℝ))
    (hM_conn_le : C_conn2 * (M : ℝ) ^ ((p + q * b) / (a + p + q * b)) ≤ (M : ℝ))
    {f : H}
    (hf : f ∈ excessiveOrthClass e
      (fun k ↦ if k = 1 then s1 else max 1 (c₃ * (Real.log (k : ℝ)) ^ a)) δ) :
    ∃ g ∈ nnApproxSchemeFun Ω toFun Real.relu
      ((Polynomial.C (1 + 2 * π.eval 1) +
        Polynomial.C (2 ^ π.natDegree * π.eval 1) * Polynomial.X ^ π.natDegree) +
       Polynomial.C (1 + δ 1) * (Polynomial.C 1 + Polynomial.X) * (Polynomial.C 1 + π)) M,
      ‖f - g‖ ≤ ((1 + δ 1) / 2) * κ * (M : ℝ) ^ (-((b - a) / (a + p + q * b))) := by
  classical
  have hb_pos : 0 < b := ha.trans hab
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hden_pos : 0 < a + p + q * b := by positivity
  let γ : ℝ := (b - a) / (a + p + q * b)
  have hγ_pos : 0 < γ := div_pos hba_pos hden_pos
  let s' : ℕ → ℝ := fun k ↦ if k = 1 then s1 else max 1 (c₃ * (Real.log (k : ℝ)) ^ a)
  let C_tail : ℝ := tailConst a b c₂ c₃
  have hC_tail_pos : 0 < C_tail := tailConst_pos ha hab hc₂ hc₃
  have hC_log_pos : 0 < C_log := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two; rw [hC_log]; positivity
  have hC_s_ge1 : 1 ≤ C_s := by rw [hC_s]; exact le_max_left _ _
  have hC_s_pos : 0 < C_s := zero_lt_one.trans_le hC_s_ge1
  have hC_conn1_pos : 0 < C_conn1 := by rw [hC_conn1]; positivity
  have hκ_pos : 0 < κ := zero_lt_one.trans_le (hκ ▸ le_max_left _ _)
  have hC_conn2_pos : 0 < C_conn2 := by rw [hC_conn2]; positivity
  have hC_s2_pos : 0 < C_s2 := by rw [hC_s2]; positivity
  let π_depth : Polynomial ℝ :=
    Polynomial.C (1 + 2 * π.eval 1) +
      Polynomial.C (2 ^ π.natDegree * π.eval 1) * Polynomial.X ^ π.natDegree
  have hπ_eval1_nonneg : 0 ≤ π.eval 1 := hπ.eval_nonneg zero_le_one
  let π_wt : Polynomial ℝ :=
    Polynomial.C (1 + δ 1) * (Polynomial.C 1 + Polynomial.X) * (Polynomial.C 1 + π)
  let C₀ : ℝ := ((1 + δ 1) / 2) * κ
  obtain ⟨α, hsum, hα_bound⟩ := hf
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (by omega)
  let ε : ℝ := κ * (M : ℝ) ^ (-γ)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_half : ε < 1 / 2 := by
    have h1 : 3 * κ ≤ (M : ℝ) ^ γ := by
      have h0 : 3 * κ = ((3 * κ) ^ (1 / γ)) ^ γ := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
      rw [h0]; exact Real.rpow_le_rpow (by positivity) hM_eps hγ_pos.le
    have h2 : ε ≤ 1 / 3 := by
      dsimp [ε]
      rw [Real.rpow_neg hM_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hM_pos _)]
      linarith
    linarith
  have hε_le1 : ε ≤ 1 := by linarith
  let E : ℝ := (2 * C_tail / ε) ^ (1 / (b - a))
  have hexpE_ge3 : (3 : ℝ) ≤ Real.exp E := by linarith [Real.add_one_le_exp E, hM_E3]
  let n : ℕ := Nat.ceil (Real.exp E)
  have hn3 : 3 ≤ n := ((Nat.le_floor_iff (by positivity)).mpr hexpE_ge3).trans (Nat.floor_le_ceil _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexpE_le_n : Real.exp E ≤ (n : ℝ) := Nat.le_ceil _
  have hn_lt_two_exp : (n : ℝ) ≤ 2 * Real.exp E := by
    linarith [Nat.ceil_lt_add_one (Real.exp_nonneg E)]
  have hE_le_logn : E ≤ Real.log (n : ℝ) := (Real.log_exp E).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) hexpE_le_n)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlogn_gt1
  have htail_le : C_tail * (Real.log (n : ℝ)) ^ (a - b) ≤ ε / 2 := by
    have hrpow_le : (Real.log (n : ℝ)) ^ (a - b) ≤ E ^ (-(b - a)) := by
      rw [show a - b = -(b - a) by ring]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hE_le_logn (by linarith)
    have hE_inv : E ^ (-(b - a)) = ε / (2 * C_tail) := by
      dsimp [E]; rw [← Real.rpow_mul (by positivity),
        show 1 / (b - a) * -(b - a) = (-1 : ℝ) by field_simp [hba_pos.ne'],
        Real.rpow_neg_one, inv_div]
    exact (mul_le_mul_of_nonneg_left (hrpow_le.trans_eq hE_inv) hC_tail_pos.le).trans_eq
      (by field_simp [hC_tail_pos.ne'])
  have hlogn_le : Real.log (n : ℝ) ≤ C_log * ε ^ (-(1 / (b - a))) := by
    have h1 : Real.log (n : ℝ) ≤ Real.log (2 * Real.exp E) := Real.log_le_log hn_pos hn_lt_two_exp
    have h2 : Real.log (2 * Real.exp E) = Real.log 2 + E := by
      rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
    have hE_eq : E = (2 * C_tail) ^ (1 / (b - a)) * ε ^ (-(1 / (b - a))) := by
      dsimp [E]
      rw [Real.div_rpow (by positivity) hε_pos.le, div_eq_mul_inv, ← Real.rpow_neg hε_pos.le]
    have h1_le_ε : (1 : ℝ) ≤ ε ^ (-(1 / (b - a))) := by
      rw [Real.rpow_neg hε_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hε_pos _)]
      exact Real.rpow_le_one hε_pos.le hε_le1 (by positivity)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [hC_log]; nlinarith
  have hsn_ge1 : 1 ≤ s' n := by dsimp [s']; rw [ite_eq_right (by omega)]; exact le_max_left _ _
  have hsn_le : s' n ≤ C_s * ε ^ (-(a / (b - a))) := by
    have h1_le_ε : (1 : ℝ) ≤ ε ^ (-(a / (b - a))) := by
      rw [Real.rpow_neg hε_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hε_pos _)]
      exact Real.rpow_le_one hε_pos.le hε_le1 (by positivity)
    have hpow_le : c₃ * (Real.log (n : ℝ)) ^ a ≤ c₃ * C_log ^ a * ε ^ (-(a / (b - a))) := by
      calc c₃ * (Real.log (n : ℝ)) ^ a ≤ c₃ * (C_log * ε ^ (-(1 / (b - a)))) ^ a :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlogn_pos.le hlogn_le ha.le) hc₃.le
        _ = c₃ * C_log ^ a * ε ^ (-(a / (b - a))) := by
            rw [Real.mul_rpow hC_log_pos.le (Real.rpow_nonneg hε_pos.le _),
              ← Real.rpow_mul hε_pos.le, show -(1 / (b - a)) * a = -(a / (b - a)) by ring]; ring
    dsimp [s']; rw [ite_eq_right (by omega), hC_s]
    exact max_le (le_trans (le_max_left _ _) (le_mul_of_one_le_right (hC_s ▸ hC_s_pos.le) h1_le_ε))
      (hpow_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hε_pos.le _)))
  let η : ℝ := ε / (2 * s' n)
  have hη_pos : 0 < η := by positivity
  have hη_le_half_eps : η ≤ ε / 2 :=
    div_le_div_of_nonneg_left hε_pos.le zero_lt_two (by linarith)
  have hη_lt_half : η < 1 / 2 := by linarith
  have hη_rpow_le : η ^ (-q) ≤ (2 * C_s) ^ q * ε ^ (-(q * b / (b - a))) := by
    have hinv_le : η⁻¹ ≤ 2 * C_s * ε ^ (-(b / (b - a))) := by
      have h1 : η⁻¹ = 2 * s' n * ε⁻¹ := by
        dsimp [η]; field_simp [hε_pos.ne', (zero_lt_one.trans_le hsn_ge1).ne']
      rw [h1, ← Real.rpow_neg_one]
      calc 2 * s' n * ε ^ (-1 : ℝ) ≤ 2 * (C_s * ε ^ (-(a / (b - a)))) * ε ^ (-1 : ℝ) := by gcongr
        _ = 2 * C_s * ε ^ (-(b / (b - a))) := by
            rw [mul_assoc 2, mul_assoc C_s, ← Real.rpow_add hε_pos,
              show -(a / (b - a)) + -1 = -(b / (b - a)) by field_simp [hba_pos.ne']; ring,
              ← mul_assoc]
    rw [Real.rpow_neg hη_pos.le, ← Real.inv_rpow hη_pos.le]
    calc (η⁻¹) ^ q ≤ (2 * C_s * ε ^ (-(b / (b - a)))) ^ q :=
          Real.rpow_le_rpow (inv_nonneg.mpr hη_pos.le) hinv_le hq_pos.le
      _ = (2 * C_s) ^ q * ε ^ (-(q * b / (b - a))) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hε_pos.le _),
            ← Real.rpow_mul hε_pos.le, show -(b / (b - a)) * q = -(q * b / (b - a)) by ring]
  choose h_vec ψ_vec h_spec using fun k : Finset.Icc 1 n ↦
    exists_basis_nnApprox_at_tol ha hab hq_pos hp_pos hc hC_log_pos hC_s_pos hκ_pos
      hε_pos hM_pos hη_pos hη_lt_half hlogn_gt1 hlogn_le hη_rpow_le rfl hC_conn1 hC_conn2
      happrox1 happrox k.1 (Finset.mem_Icc.mp k.2).1 (Finset.mem_Icc.mp k.2).2
  let I_act : Finset ℕ := (Finset.Icc 1 n).filter fun k ↦ α k ≠ 0
  have hI_sub : I_act ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
  have hm_le_sn : (I_act.card : ℝ) ≤ s' n := (hα_bound n (by omega)).1
  have hm_le_rpow : (I_act.card : ℝ) ≤ C_s2 * (M : ℝ) ^ (a / (a + p + q * b)) := by
    have hε_rpow : ε ^ (-(a / (b - a))) =
        κ ^ (-(a / (b - a))) * (M : ℝ) ^ (a / (a + p + q * b)) := by
      dsimp [ε]
      rw [Real.mul_rpow hκ_pos.le (Real.rpow_nonneg hM_pos.le _), ← Real.rpow_mul hM_pos.le,
        show -γ * -(a / (b - a)) = a / (a + p + q * b) by
          dsimp [γ]; field_simp [hba_pos.ne', hden_pos.ne']]
    exact hm_le_sn.trans (hsn_le.trans (by rw [hε_rpow, hC_s2]; ring_nf; rfl))
  have hm_le_M : (I_act.card : ℝ) ≤ (M : ℝ) := hm_le_rpow.trans hM_m_le
  have hconn_le_CM :
      ∀ k : Finset.Icc 1 n, ((ψ_vec k).connectivity : ℝ) ≤ C_conn2 * (M : ℝ) := fun k ↦
    (h_spec k).2.2.1.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hM_ge1
        ((div_le_one hden_pos).mpr (by linarith))).trans (Real.rpow_one _).le)
      hC_conn2_pos.le)
  let B_log_conn : ℝ := Real.log (max 1 (C_conn2 * (M : ℝ)))
  have hB_log_nonneg : 0 ≤ B_log_conn := Real.log_nonneg (le_max_left _ _)
  have hdep_le_π : ∀ k : Finset.Icc 1 n, ((ψ_vec k).depth : ℝ) ≤ π.eval B_log_conn := fun k ↦ by
    have hlog_le : Real.log ((ψ_vec k).connectivity : ℝ) ≤ B_log_conn := by
      rcases Nat.eq_zero_or_pos (ψ_vec k).connectivity with h0 | hpos
      · simp [h0, hB_log_nonneg]
      · exact Real.log_le_log (Nat.cast_pos.mpr hpos) ((hconn_le_CM k).trans (le_max_right _ _))
    exact (h_spec k).2.2.2.1.trans (hπ.eval_mono (by
      rcases Nat.eq_zero_or_pos (ψ_vec k).connectivity with h0 | hpos
      · simp [h0]
      · exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)) hlog_le)
  let L : ℕ := max 1 (Nat.floor (π.eval B_log_conn))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_le_real : (L : ℝ) ≤ 1 + π.eval B_log_conn := by
    dsimp [L]; push_cast
    exact max_le (by linarith [hπ.eval_nonneg hB_log_nonneg])
      (by linarith [Nat.floor_le (hπ.eval_nonneg hB_log_nonneg)])
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m = I_act.card := ⟨I_act.card, rfl⟩
  let ι : Fin m ≃ I_act := (I_act.equivFin.trans (finCongr hm_eq.symm)).symm
  let k_idx : Fin m → Finset.Icc 1 n := fun i ↦ ⟨(ι i).1, hI_sub (ι i).2⟩
  let a_vec : Fin m → ℝ := fun i ↦ α (ι i).1
  let Φ_vec : Fin m → NeuralNet d d' := fun i ↦ ψ_vec (k_idx i)
  have hΦ_dep : ∀ i : Fin m, (Φ_vec i).depth ≤ L := fun i ↦
    ((Nat.le_floor_iff (hπ.eval_nonneg hB_log_nonneg)).mpr (hdep_le_π (k_idx i))).trans
      (le_max_right _ _)
  obtain ⟨Ψ, hΨ_dep, hΨ_conn, hΨ_wt, hΨ_real⟩ := exists_reluLinComb L hL1 a_vec Φ_vec hΦ_dep
  have hΨ_conn_le_M : (Ψ.connectivity : ℝ) ≤ (M : ℝ) := by
    have hΨ_conn_real : (Ψ.connectivity : ℝ) ≤
        2 * ∑ i : Fin m, ((Φ_vec i).connectivity : ℝ) +
          ∑ _i : Fin m, (8 * (d' : ℝ) * (L : ℝ)) := by
      have hcast := Nat.cast_le (α := ℝ).mpr hΨ_conn
      push_cast at hcast; rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hcast
      have hdiff_le : ∑ i : Fin m, (8 * (d' : ℝ) * ((L - (Φ_vec i).depth : ℕ) : ℝ)) ≤
          ∑ _i : Fin m, (8 * (d' : ℝ) * (L : ℝ)) := by
        gcongr with i _; exact Nat.cast_le.mpr (Nat.sub_le L (Φ_vec i).depth)
      linarith
    have hκ_bound : 2 * C_conn2 * C_s2 ≤ 1 / 2 := scaled_conn_prod_le_half ha hab hq_pos
      hp_pos hc hC_s_pos hC_log_pos hC_conn1 hκ hC_conn2 hC_s2
    have hterm1 : 2 * ∑ i : Fin m, ((Φ_vec i).connectivity : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ) := by
      calc
        2 * ∑ i : Fin m, ((Φ_vec i).connectivity : ℝ)
            ≤ 2 * ∑ _i : Fin m, (C_conn2 * (M : ℝ) ^ ((p + q * b) / (a + p + q * b))) := by
              gcongr with i _; exact (h_spec (k_idx i)).2.2.1
        _ = 2 * (I_act.card : ℝ) * (C_conn2 * (M : ℝ) ^ ((p + q * b) / (a + p + q * b))) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc, hm_eq]
        _ ≤ 2 * (C_s2 * (M : ℝ) ^ (a / (a + p + q * b))) *
              (C_conn2 * (M : ℝ) ^ ((p + q * b) / (a + p + q * b))) := by gcongr
        _ = (2 * C_conn2 * C_s2) *
              ((M : ℝ) ^ (a / (a + p + q * b)) * (M : ℝ) ^ ((p + q * b) / (a + p + q * b))) := by
              ring
        _ = (2 * C_conn2 * C_s2) * (M : ℝ) := by
              rw [← Real.rpow_add hM_pos,
                show a / (a + p + q * b) + (p + q * b) / (a + p + q * b) = 1 by
                  field_simp [hden_pos.ne']; ring, Real.rpow_one]
        _ ≤ (1 / 2 : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right hκ_bound hM_pos.le
    have hterm2 : ∑ _i : Fin m, (8 * (d' : ℝ) * (L : ℝ)) ≤ (1 / 2 : ℝ) * (M : ℝ) := by
      have hd'_le : 8 * (d' : ℝ) ≤ 8 * ((d' : ℝ) + 1) := by linarith
      calc
        ∑ _i : Fin m, (8 * (d' : ℝ) * (L : ℝ))
            = (I_act.card : ℝ) * (8 * (d' : ℝ) * (L : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul, hm_eq]
        _ ≤ (C_s2 * (M : ℝ) ^ (a / (a + p + q * b))) *
              (8 * ((d' : ℝ) + 1) * (1 + π.eval B_log_conn)) :=
              mul_le_mul hm_le_rpow
                (mul_le_mul hd'_le hL_le_real (Nat.cast_nonneg L) (by positivity))
                (by positivity) (by positivity)
        _ = C_s2 * (8 * ((d' : ℝ) + 1)) * (M : ℝ) ^ (a / (a + p + q * b)) *
              (1 + π.eval (Real.log (max 1 (C_conn2 * (M : ℝ))))) := by dsimp [B_log_conn]; ring
        _ ≤ (1 / 2 : ℝ) * (M : ℝ) := hM_depth_sum
    linarith
  let g : H := ∑ i : Fin m, a_vec i • h_vec (k_idx i)
  refine ⟨g, ⟨Ψ, Nat.cast_le (α := ℝ).mp hΨ_conn_le_M, ?_, ?_, ?_⟩, ?_⟩
  · have hC₂_le_M : C_conn2 ≤ (M : ℝ) := (Nat.le_ceil C_conn2).trans (Nat.cast_le.mpr (by omega))
    have hmax_le : max 1 (C_conn2 * (M : ℝ)) ≤ (M : ℝ) ^ 2 :=
      max_le (one_le_pow₀ hM_ge1)
        ((mul_le_mul_of_nonneg_right hC₂_le_M hM_pos.le).trans_eq (sq (M : ℝ)).symm)
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hBlog_le : B_log_conn ≤ 2 * Real.log (M : ℝ) :=
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le).trans_eq
        (by rw [Real.log_pow]; ring)
    have hπ_mon := hπ.eval_mono hB_log_nonneg hBlog_le
    have hπ_2log := hπ.eval_le_const_mul (by positivity : 0 ≤ 2 * Real.log (M : ℝ))
    have hdep_bound : (L : ℝ) ≤ π_depth.eval (Real.log (M : ℝ)) := by
      have h2 : π.eval 1 * (1 + (2 * Real.log (M : ℝ)) ^ π.natDegree) ≤
          2 * π.eval 1 + (2 ^ π.natDegree * π.eval 1) * (Real.log (M : ℝ)) ^ π.natDegree := by
        rw [mul_pow]; linarith [hπ_eval1_nonneg]
      have h1 : (L : ℝ) ≤ 1 + 2 * π.eval 1 +
          (2 ^ π.natDegree * π.eval 1) * (Real.log (M : ℝ)) ^ π.natDegree :=
        hL_le_real.trans ((add_le_add_right ((hπ_mon.trans hπ_2log).trans h2) 1).trans_eq
          (add_assoc _ _ _).symm)
      dsimp [π_depth]
      rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact h1
    rw [hΨ_dep, Polynomial.eval_add]
    exact le_add_of_le_of_nonneg hdep_bound (hπ_wt.eval_nonneg hlogM_pos.le)
  · have ha_le : ∀ i : Fin m, |a_vec i| ≤ δ 1 := fun i ↦ by
      have hi_mem := Finset.mem_Icc.mp (hI_sub (ι i).2)
      exact (hα_bound (ι i).1 hi_mem.1).2.trans (hδ_anti 1 (ι i).1 le_rfl hi_mem.1)
    have hΦ_wt_le : ∀ i : Fin m, (Φ_vec i).weightBound ≤ π.eval (M : ℝ) := fun i ↦
      (h_spec (k_idx i)).2.2.2.2.trans
        (hπ.eval_mono (Nat.cast_nonneg _) ((h_spec (k_idx i)).2.2.1.trans hM_conn_le))
    have hwt_bound := weightBound_le_of_reluLinComb hδ1_pos.le (hπ.eval_nonneg hM_pos.le)
      hM_pos.le (hm_eq ▸ hm_le_M) ha_le hΦ_wt_le hΨ_wt
    have hπwt_eval : π_wt.eval (M : ℝ) = (1 + δ 1) * (1 + (M : ℝ)) * (1 + π.eval (M : ℝ)) := by
      dsimp [π_wt]
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X]
    rw [Polynomial.eval_add]
    exact le_add_of_nonneg_of_le (hπ_depth.eval_nonneg hM_pos.le)
      (hwt_bound.trans_eq hπwt_eval.symm)
  · ext x j; dsimp [g]
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, hΨ_real x.1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, (h_spec (k_idx i)).1]; rfl
  · have hsum_act : ∑ k ∈ Finset.Icc 1 n, α k • e k = ∑ i : Fin m, a_vec i • e (ι i).1 := by
      have h1 : ∑ k ∈ Finset.Icc 1 n, α k • e k = ∑ k ∈ I_act, α k • e k := by
        symm; refine Finset.sum_subset hI_sub fun k _ hk ↦ ?_
        simp only [I_act, Finset.mem_filter, not_and, not_not] at hk
        rw [hk (by assumption), zero_smul]
      rw [h1, ← Finset.sum_coe_sort I_act (fun k ↦ α k • e k), ← Equiv.sum_comp ι]
    have hdecomp : f - g = (f - ∑ k ∈ Finset.Icc 1 n, α k • e k) +
        ∑ i : Fin m, a_vec i • (e (ι i).1 - h_vec (k_idx i)) := by
      rw [hsum_act]; dsimp [g]; simp only [smul_sub, Finset.sum_sub_distrib]; abel
    have hα_bound' : ∀ k : ℕ, 1 ≤ k →
        (((Finset.Icc 1 k).filter fun i ↦ α i ≠ 0).card : ℝ) ≤
          (if k = 1 then max 1 s1 else max 1 (c₃ * (Real.log (k : ℝ)) ^ a)) ∧ |α k| ≤ δ k :=
      fun k hk ↦ ⟨(hα_bound k hk).1.trans_eq (by
        dsimp; split_ifs <;> simp [max_eq_right hs1_ge1]), (hα_bound k hk).2⟩
    have htail_norm := tail_norm_le_of_mem_excessiveOrthClass (s₁ := s1)
      he hδ_anti ha hab hc₂ hc₃ hδ_upper hsum hα_bound' hn3
    have hfin_err : ‖∑ i : Fin m, a_vec i • (e (ι i).1 - h_vec (k_idx i))‖ ≤ δ 1 * (ε / 2) := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          ‖a_vec i • (e (ι i).1 - h_vec (k_idx i))‖ ≤ δ 1 * η := fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        have hi_mem := Finset.mem_Icc.mp (hI_sub (ι i).2)
        exact mul_le_mul ((hα_bound (ι i).1 hi_mem.1).2.trans (hδ_anti 1 (ι i).1 le_rfl hi_mem.1))
          (h_spec (k_idx i)).2.1 (norm_nonneg _) hδ1_pos.le
      have hsum_le :
          ∑ i : Fin m, ‖a_vec i • (e (ι i).1 - h_vec (k_idx i))‖ ≤ (m : ℝ) * (δ 1 * η) := by
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _ (δ 1 * η) hterm
      calc ‖∑ i : Fin m, a_vec i • (e (ι i).1 - h_vec (k_idx i))‖
          ≤ ∑ i : Fin m, ‖a_vec i • (e (ι i).1 - h_vec (k_idx i))‖ := norm_sum_le _ _
        _ ≤ (I_act.card : ℝ) * (δ 1 * η) := by rwa [← hm_eq]
        _ ≤ s' n * (δ 1 * η) := mul_le_mul_of_nonneg_right hm_le_sn (by positivity)
        _ = δ 1 * (ε / 2) := by dsimp [η]; field_simp [(zero_lt_one.trans_le hsn_ge1).ne']
    rw [hdecomp]
    exact (norm_add_le _ _).trans ((add_le_add htail_norm hfin_err).trans
      ((add_le_add_left htail_le _).trans_eq (by dsimp [C₀, ε]; ring)))

/-- **Positive ReLU neural network approximation rate**:
under the excessive orthogonality hypotheses (`0 < a < b`,
`c_1 (log k)^(-b) < δ_k < c_2 (log k)^(-b)`, `1 ≤ s_k < c_3 (log k)^a`, antitone `δ`), if each basis
vector `e_k` (`k ≥ 1`) is approximated to accuracy `ε ∈ (0, 1/2)` in `H` by a ReLU neural network
with connectivity `O(ε^(-q) (log k)^p)`, logarithmic depth `≤ π(log M)`, and polynomial weight
bound `≤ π(M)`, then `nnApproxRateFun Ω toFun Real.relu (excessiveOrthClass e s δ) ≥
(b - a) / (a + p + q * b)`. -/
theorem nnApproxRateFun_excessiveOrthClass_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ℕ → H} (he : Orthonormal ℝ e) {s δ : ℕ → ℝ}
    (hδ_anti : ∀ j k : ℕ, 1 ≤ j → j ≤ k → δ k ≤ δ j)
    {a b c₁ c₂ c₃ : ℝ} (ha : 0 < a) (hab : a < b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hδ_lower : ∀ k : ℕ, 2 ≤ k → c₁ * (Real.log (k : ℝ)) ^ (-b) < δ k)
    (hδ_upper : ∀ k : ℕ, 2 ≤ k → δ k < c₂ * (Real.log (k : ℝ)) ^ (-b))
    (hs_lower : ∀ k : ℕ, 1 ≤ k → 1 ≤ s k)
    (hs_upper : ∀ k : ℕ, 2 ≤ k → s k < c₃ * (Real.log (k : ℝ)) ^ a)
    {d d' : ℕ} (Ω : Set (Fin d → ℝ)) (toFun : H →ₗ[ℝ] (↥Ω → Fin d' → ℝ))
    {q p c : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    {π : Polynomial ℝ} (hπ : IsNonnegPoly π)
    (happrox1 : ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      ∃ (h₁ : H) (ψ₁ : NeuralNet d d'),
        toFun h₁ = (fun x ↦ ψ₁.realize Real.relu x.1) ∧ ‖e 1 - h₁‖ ≤ ε ∧
        (ψ₁.connectivity : ℝ) ≤ c * ε ^ (-q) ∧
        (ψ₁.depth : ℝ) ≤ π.eval (Real.log (ψ₁.connectivity : ℝ)) ∧
        ψ₁.weightBound ≤ π.eval (ψ₁.connectivity : ℝ))
    (happrox : ∀ (ε : ℝ) (k : ℕ), 0 < ε → ε < 1 / 2 → 2 ≤ k →
      ∃ (h_k : H) (ψ : NeuralNet d d'),
        toFun h_k = (fun x ↦ ψ.realize Real.relu x.1) ∧ ‖e k - h_k‖ ≤ ε ∧
        (ψ.connectivity : ℝ) ≤ c * ε ^ (-q) * (Real.log (k : ℝ)) ^ p ∧
        (ψ.depth : ℝ) ≤ π.eval (Real.log (ψ.connectivity : ℝ)) ∧
        ψ.weightBound ≤ π.eval (ψ.connectivity : ℝ)) :
    (((b - a) / (a + p + q * b) : ℝ) : EReal) ≤
      nnApproxRateFun Ω toFun Real.relu (excessiveOrthClass e s δ) := by
  have hb_pos : 0 < b := ha.trans hab
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hq_pos : 0 < q := hq.1
  have hp_pos : 0 < p := hp.1
  have hden_pos : 0 < a + p + q * b := by positivity
  let γ : ℝ := (b - a) / (a + p + q * b)
  have hγ_pos : 0 < γ := div_pos hba_pos hden_pos
  let s' : ℕ → ℝ := fun k ↦ if k = 1 then s 1 else max 1 (c₃ * (Real.log (k : ℝ)) ^ a)
  have hs_le_s' : ∀ k : ℕ, 1 ≤ k → s k ≤ s' k := fun k hk ↦ by
    dsimp [s']; split_ifs with hk1; · subst hk1; exact le_rfl
    · exact le_max_of_le_right (hs_upper k (by omega)).le
  have hδ1_pos : 0 < δ 1 := by
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
    exact ((by positivity : 0 < c₁ * (Real.log (2 : ℝ)) ^ (-b)).trans
      (hδ_lower 2 le_rfl)).trans_le (hδ_anti 1 2 le_rfl (by omega))
  let C_tail : ℝ := tailConst a b c₂ c₃
  have hC_tail_pos : 0 < C_tail := tailConst_pos ha hab hc₂ hc₃
  let C_log : ℝ := Real.log 2 + (2 * C_tail) ^ (1 / (b - a))
  have hC_log_pos : 0 < C_log := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two; dsimp [C_log]; positivity
  let C_s : ℝ := max 1 (c₃ * C_log ^ a)
  have hC_s_pos : 0 < C_s := zero_lt_one.trans_le (le_max_left _ _)
  let C_conn1 : ℝ := c * (2 * C_s) ^ q * C_log ^ p
  have hC_conn1_pos : 0 < C_conn1 := by positivity
  let κ : ℝ := max 1 ((4 * C_conn1 * C_s) ^ γ)
  let C_conn2 : ℝ := C_conn1 * κ ^ (-((p + q * b) / (b - a)))
  have hC_conn2_pos : 0 < C_conn2 := by positivity
  let C_s2 : ℝ := C_s * κ ^ (-(a / (b - a)))
  have hC_s2_pos : 0 < C_s2 := by positivity
  let π_depth : Polynomial ℝ :=
    Polynomial.C (1 + 2 * π.eval 1) +
      Polynomial.C (2 ^ π.natDegree * π.eval 1) * Polynomial.X ^ π.natDegree
  have hπ_eval1_nonneg : 0 ≤ π.eval 1 := hπ.eval_nonneg zero_le_one
  have hπ_depth : IsNonnegPoly π_depth :=
    (isNonnegPoly_C (by positivity)).add
      ((isNonnegPoly_C (by positivity)).mul (isNonnegPoly_X_pow π.natDegree))
  let π_wt : Polynomial ℝ :=
    Polynomial.C (1 + δ 1) * (Polynomial.C 1 + Polynomial.X) * (Polynomial.C 1 + π)
  have hπ_wt : IsNonnegPoly π_wt := by
    have hX1 : (Polynomial.X : Polynomial ℝ) ^ 1 = Polynomial.X := pow_one _
    dsimp [π_wt]; rw [← hX1]
    exact ((isNonnegPoly_C (by linarith [hδ1_pos])).mul
      ((isNonnegPoly_C zero_le_one).add (isNonnegPoly_X_pow 1))).mul
      ((isNonnegPoly_C zero_le_one).add hπ)
  let π' : Polynomial ℝ := π_depth + π_wt
  have hπ' : IsNonnegPoly π' := hπ_depth.add hπ_wt
  let C₀ : ℝ := ((1 + δ 1) / 2) * κ
  rw [nnApproxRateFun_def]
  refine (le_approxRate_of_eventually hγ_pos (by positivity : 0 < C₀) ?_).trans
    ((approxRate_anti_set (excessiveOrthClass_mono_s e hs_le_s') _).trans
      (le_iSup_of_le π' (le_iSup_of_le hπ' le_rfl)))
  have hs_exp_lt1 : a / (a + p + q * b) < 1 := by
    rw [div_lt_one hden_pos]; linarith [show 0 < p + q * b by positivity]
  have hconn_exp_lt1 : (p + q * b) / (a + p + q * b) < 1 := by
    rw [div_lt_one hden_pos]; linarith
  have hev_depth_sum := eventually_poly_log_mul_rpow_lt hs_exp_lt1
    (by positivity : 0 < C_s2 * (8 * ((d' : ℝ) + 1))) C_conn2 hπ
  have hev_eps : ∀ᶠ M : ℕ in Filter.atTop, (3 * κ) ^ (1 / γ) ≤ (M : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  have hev_E3 : ∀ᶠ M : ℕ in Filter.atTop,
      (3 : ℝ) ≤ (2 * C_tail / (κ * (M : ℝ) ^ (-γ))) ^ (1 / (b - a)) := by
    have h1 : Filter.Tendsto (fun M : ℕ ↦ κ * (M : ℝ) ^ (-γ)) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop hγ_pos).comp tendsto_natCast_atTop_atTop).const_mul κ
    have h2 : Filter.Tendsto (fun M : ℕ ↦ 2 * C_tail / (κ * (M : ℝ) ^ (-γ)))
        Filter.atTop Filter.atTop := by
      refine Tendsto.const_mul_atTop (by positivity : 0 < 2 * C_tail)
        (tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 ?_))
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM1
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      change 0 < κ * (M : ℝ) ^ (-γ); positivity
    exact ((tendsto_rpow_atTop (by positivity : 0 < 1 / (b - a))).comp h2).eventually
      (Filter.eventually_ge_atTop 3)
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ),
    Filter.eventually_ge_atTop (Nat.ceil C_conn2 + 1),
    hev_eps, hev_E3, hev_depth_sum,
    eventually_const_mul_rpow_le_self hC_s2_pos hs_exp_lt1,
    eventually_const_mul_rpow_le_self hC_conn2_pos hconn_exp_lt1] with
    M hM3 hMC_conn2 hM_eps hM_E3 hM_depth_sum hM_m_le hM_conn_le
  exact schemeError_le_of_forall_exists fun f hf ↦
    exists_nnApprox_of_mem_excessiveOrthClass he hδ_anti hδ1_pos ha hab hc₂ hc₃ hδ_upper
      hq_pos hp_pos hc hπ happrox1 happrox (s 1) C_log C_s C_conn1 κ C_conn2 C_s2
      (hs_lower 1 le_rfl) rfl rfl rfl rfl rfl rfl hπ_depth hπ_wt hM3 hMC_conn2 hM_eps hM_E3
      hM_depth_sum hM_m_le hM_conn_le hf

end NeuralNetworkLowerBound

end Papers.arxiv_2606_08727
