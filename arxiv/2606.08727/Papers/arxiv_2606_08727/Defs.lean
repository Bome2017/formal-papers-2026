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

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Positivity

/-!
# Approximation Schemes, Rates, Riesz Dictionaries, and SPOONs

Core mathematical framework from Sections 2 and 3 of Elbrächter and Petersen (arXiv:2606.08727):
nonnegative-coefficient polynomials `\cP_+`, approximation schemes and rates in `EReal`,
superpositional approximation schemes and rates, covering-number optimal rates, `c`-Riesz
dictionaries and Riesz approximation rates, and `(μ, ν)`-SPOONs.

## Main declarations

- `Papers.arxiv_2606_08727.IsNonnegPoly`: univariate polynomials with nonnegative coefficients.
- `Papers.arxiv_2606_08727.schemeError`, `Papers.arxiv_2606_08727.approxRate`: worst-case
  approximation error and polynomial decay rate in `EReal`.
- `Papers.arxiv_2606_08727.superApproxScheme`, `Papers.arxiv_2606_08727.superApproxRate`:
  superpositional `M`-term approximation schemes under polynomial depth search constraints.
- `Papers.arxiv_2606_08727.optimalApproxRate`: covering-number optimal approximation rate.
- `Papers.arxiv_2606_08727.IsRieszDictionary`, `Papers.arxiv_2606_08727.rieszApproxRate`:
  `c`-Riesz dictionaries and Riesz approximation rate.
- `Papers.arxiv_2606_08727.IsSpoon`, `Papers.arxiv_2606_08727.spoonUnion`:
  superpolynomially growing almost orthogonal sequences (`(μ, ν)`-SPOONs).

## Source correspondence

- `arxiv_version.tex`:
  - Section 2.1 (`\cP_+`): `IsNonnegPoly`.
  - `\label{def:app_rate}`: `schemeError`, `approxRate`.
  - `\label{def:super_schemes}`, `\label{def:sup_rate}`: `superApproxScheme`, `superApproxRate`.
  - Section 2.2 (`Optimal rate`): `optimalApproxRate`.
  - `\label{def:Riesz_dict}`, Section 2.2 (`Riesz approximation rate`):
    `IsRieszDictionary`, `rieszApproxRate`.
  - `\label{def:SPOON}`: `IsSpoon`, `spoonUnion`.

## Formalization Notes

None in this module. (See `README.md#formalization-notes` for `NN_lincomb` in Section 6.)
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_08727

section NonnegPoly

/-- A univariate real polynomial belongs to `\cP_+` if all of its coefficients are nonnegative. -/
def IsNonnegPoly (π : Polynomial ℝ) : Prop :=
  ∀ n : ℕ, 0 ≤ π.coeff n

/-- Definitional characterization of `IsNonnegPoly`. -/
theorem isNonnegPoly_def (π : Polynomial ℝ) :
    IsNonnegPoly π = ∀ n : ℕ, 0 ≤ π.coeff n := rfl

/-- Characterization of `IsNonnegPoly`. -/
@[simp, grind =]
theorem isNonnegPoly_iff {π : Polynomial ℝ} :
    IsNonnegPoly π ↔ ∀ n : ℕ, 0 ≤ π.coeff n := Iff.rfl

/-- Constant polynomials with nonnegative value belong to `IsNonnegPoly`. -/
theorem isNonnegPoly_C {c : ℝ} (hc : 0 ≤ c) : IsNonnegPoly (Polynomial.C c) := by
  intro n
  rw [Polynomial.coeff_C]
  split_ifs <;> linarith

/-- The monomial `X ^ k` belongs to `IsNonnegPoly`. -/
theorem isNonnegPoly_X_pow (k : ℕ) : IsNonnegPoly (Polynomial.X ^ k) := by
  intro n
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

/-- Sums preserve `IsNonnegPoly`. -/
theorem IsNonnegPoly.add {p q : Polynomial ℝ} (hp : IsNonnegPoly p) (hq : IsNonnegPoly q) :
    IsNonnegPoly (p + q) := fun n ↦ by
  rw [Polynomial.coeff_add]
  exact add_nonneg (hp n) (hq n)

/-- Multiplication by a nonnegative scalar preserves `IsNonnegPoly`. -/
theorem IsNonnegPoly.smul {c : ℝ} (hc : 0 ≤ c) {p : Polynomial ℝ} (hp : IsNonnegPoly p) :
    IsNonnegPoly (c • p) := fun n ↦ by
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  exact mul_nonneg hc (hp n)

/-- Products preserve `IsNonnegPoly`. -/
theorem IsNonnegPoly.mul {p q : Polynomial ℝ} (hp : IsNonnegPoly p) (hq : IsNonnegPoly q) :
    IsNonnegPoly (p * q) := fun n ↦ by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hp _) (hq _)

/-- Any `π` in `IsNonnegPoly` takes nonnegative values on `[0, ∞)`. -/
theorem IsNonnegPoly.eval_nonneg {π : Polynomial ℝ} (hπ : IsNonnegPoly π) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ π.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ i) (pow_nonneg hx i)

/-- Any `π` in `IsNonnegPoly` is monotone on `[0, ∞)`. -/
theorem IsNonnegPoly.eval_mono {π : Polynomial ℝ} (hπ : IsNonnegPoly π) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : π.eval x ≤ π.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (hπ i)

/-- Any polynomial `π` is dominated on `[0, ∞)` by a nonnegative-coefficient polynomial
`c + C * X ^ k` (in particular, `π.eval x ≤ c₀ + c₀ * x ^ π.natDegree`). -/
theorem exists_isNonnegPoly_dom (π : Polynomial ℝ) :
    ∃ π' : Polynomial ℝ, IsNonnegPoly π' ∧ ∀ x : ℝ, 0 ≤ x → π.eval x ≤ π'.eval x := by
  let π' : Polynomial ℝ := ∑ i ∈ Finset.range (π.natDegree + 1),
    Polynomial.C |π.coeff i| * Polynomial.X ^ i
  refine ⟨π', ?_, ?_⟩
  · intro n
    refine Finset.sum_induction _ (fun p : Polynomial ℝ ↦ 0 ≤ p.coeff n)
      (fun p q hp hq ↦ by rw [Polynomial.coeff_add]; exact add_nonneg hp hq)
      (by simp) fun i _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> positivity
  · intro x hx
    rw [Polynomial.eval_eq_sum_range]
    have heval : π'.eval x =
        ∑ i ∈ Finset.range (π.natDegree + 1),
          (Polynomial.C |π.coeff i| * Polynomial.X ^ i).eval x :=
      map_sum (Polynomial.evalRingHom x) _ _
    rw [heval]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hx i)

/-- Bound `π.eval x ≤ π.eval 1 * (1 + x ^ π.natDegree)` for `IsNonnegPoly π` and `x ≥ 0`. -/
theorem IsNonnegPoly.eval_le_const_mul {π : Polynomial ℝ} (hπ : IsNonnegPoly π) {x : ℝ}
    (hx : 0 ≤ x) :
    π.eval x ≤ π.eval 1 * (1 + x ^ π.natDegree) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  have h1 : ∀ i ∈ Finset.range (π.natDegree + 1),
      π.coeff i * x ^ i ≤ π.coeff i * (1 + x ^ π.natDegree) := fun i hi ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hπ i)
    rcases le_or_gt x 1 with hx1 | hx1
    · exact (pow_le_one₀ hx hx1).trans (le_add_of_nonneg_right (pow_nonneg hx _))
    · have hi_le : i ≤ π.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (pow_le_pow_right₀ hx1.le hi_le).trans (le_add_of_nonneg_left zero_le_one)
  calc
    ∑ i ∈ Finset.range (π.natDegree + 1), π.coeff i * x ^ i
        ≤ ∑ i ∈ Finset.range (π.natDegree + 1), π.coeff i * (1 + x ^ π.natDegree) :=
          Finset.sum_le_sum h1
    _ = (∑ i ∈ Finset.range (π.natDegree + 1), π.coeff i * 1 ^ i) * (1 + x ^ π.natDegree) := by
          simp [Finset.sum_mul]

/-- Any polynomial growth bound `x ↦ C * x ^ s` with `C ≥ 0, s ≥ 0` on `[0, ∞)` is dominated by
`C + C * X ^ ⌈s⌉₊`. -/
theorem IsNonnegPoly.exists_ge_rpow {C s : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) :
    ∃ π : Polynomial ℝ, IsNonnegPoly π ∧
      ∀ x : ℝ, 0 ≤ x → C * x ^ s ≤ π.eval x := by
  refine ⟨Polynomial.C C + Polynomial.C C * Polynomial.X ^ Nat.ceil s, ?_, ?_⟩
  · exact (isNonnegPoly_C hC).add ((isNonnegPoly_C hC).mul (isNonnegPoly_X_pow (Nat.ceil s)))
  · intro x hx
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X]
    rcases le_or_gt x 1 with hx1 | hx1
    · have hxr : x ^ s ≤ 1 := by
        rcases eq_or_lt_of_le hx with rfl | hxpos
        · rcases eq_or_lt_of_le hs with rfl | hspos
          · simp
          · simp [Real.zero_rpow hspos.ne']
        · exact Real.rpow_le_one hx hx1 hs
      have hnonneg : 0 ≤ C * x ^ Nat.ceil s := mul_nonneg hC (pow_nonneg hx _)
      nlinarith
    · have hxr : x ^ s ≤ x ^ Nat.ceil s := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le (Nat.le_ceil s)
      nlinarith

/-- Any polynomial `π ∈ \cP_+` evaluated at `M ^ r` (`r ≥ 0`) is dominated by some `π' ∈ \cP_+`
evaluated at `M`. -/
theorem IsNonnegPoly.exists_comp_rpow {π : Polynomial ℝ} (hπ : IsNonnegPoly π) {r : ℝ}
    (hr : 0 ≤ r) :
    ∃ π' : Polynomial ℝ, IsNonnegPoly π' ∧
      ∀ M : ℝ, 0 ≤ M → π.eval (M ^ r) ≤ π'.eval M := by
  let d : ℕ := π.natDegree
  let K : ℝ := π.eval 1
  have hK : 0 ≤ K := hπ.eval_nonneg zero_le_one
  let N : ℕ := Nat.ceil (r * d)
  refine ⟨Polynomial.C (2 * K) + Polynomial.C K * Polynomial.X ^ N, ?_, ?_⟩
  · exact (isNonnegPoly_C (by linarith)).add ((isNonnegPoly_C hK).mul (isNonnegPoly_X_pow N))
  · intro M hM
    have h1 : π.eval (M ^ r) ≤ K * (1 + (M ^ r) ^ d) :=
      hπ.eval_le_const_mul (Real.rpow_nonneg hM r)
    have h2 : (M ^ r) ^ d ≤ 1 + M ^ N := by
      have hrpow : (M ^ r) ^ d = M ^ (r * d) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
      rw [hrpow]
      rcases le_or_gt M 1 with hM1 | hM1
      · have hle1 : M ^ (r * d) ≤ 1 := by
          rcases eq_or_lt_of_le hM with rfl | _
          · by_cases h0 : r * (d : ℝ) = 0
            · simp [h0]
            · simp [Real.zero_rpow h0]
          · exact Real.rpow_le_one hM hM1 (mul_nonneg hr (Nat.cast_nonneg d))
        linarith [pow_nonneg hM N]
      · have hleN : M ^ (r * d) ≤ M ^ N := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hM1.le (Nat.le_ceil _)
        linarith
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X]
    have h3 : K * (1 + (M ^ r) ^ d) ≤ K * (1 + (1 + M ^ N)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right h2 1) hK
    linarith

end NonnegPoly

section ApproximationFramework

variable {H : Type*} [NormedAddCommGroup H]

/-- An approximation scheme on `H` is a sequence `(S_M)_{M ∈ ℕ}` of subsets of `H`. -/
abbrev ApproxScheme (H : Type*) := ℕ → Set H

/-- The worst-case approximation error `sup_{f ∈ C} inf_{h ∈ S M} ‖f - h‖` in `ℝ≥0∞`.
Using `Metric.infEDist` handles `S M = ∅` cleanly (giving `⊤` whenever `C` is nonempty). -/
def schemeError (C : Set H) (S : ApproxScheme H) (M : ℕ) : ℝ≥0∞ :=
  ⨆ f ∈ C, Metric.infEDist f (S M)

/-- Definitional equation for `schemeError`. -/
theorem schemeError_def (C : Set H) (S : ApproxScheme H) (M : ℕ) :
    schemeError C S M = ⨆ f ∈ C, Metric.infEDist f (S M) := rfl

/-- `schemeError` is monotone in the target class `C`. -/
theorem schemeError_mono_set {C₁ C₂ : Set H} (hC : C₁ ⊆ C₂) (S : ApproxScheme H) (M : ℕ) :
    schemeError C₁ S M ≤ schemeError C₂ S M := by
  refine iSup₂_le fun f hf ↦ ?_
  exact le_iSup₂_of_le f (hC hf) le_rfl

/-- `schemeError` is antitone in the approximating set `S M`. -/
theorem schemeError_anti_scheme (C : Set H) {S₁ S₂ : ApproxScheme H}
    (hS : ∀ M, S₁ M ⊆ S₂ M) (M : ℕ) :
    schemeError C S₂ M ≤ schemeError C S₁ M := by
  refine iSup₂_le fun f hf ↦ ?_
  exact (Metric.infEDist_anti (hS M)).trans (le_iSup₂_of_le f hf le_rfl)

/-- If every `f ∈ C` admits `h ∈ S M` with `‖f - h‖ ≤ r`, then
`schemeError C S M ≤ ENNReal.ofReal r`. -/
theorem schemeError_le_of_forall_exists {C : Set H} {S : ApproxScheme H} {M : ℕ} {r : ℝ}
    (h : ∀ f ∈ C, ∃ h ∈ S M, ‖f - h‖ ≤ r) :
    schemeError C S M ≤ ENNReal.ofReal r := by
  refine iSup₂_le fun f hf ↦ ?_
  obtain ⟨u, huS, hfu⟩ := h f hf
  calc
    Metric.infEDist f (S M) ≤ edist f u := Metric.infEDist_le_edist_of_mem huS
    _ = ENNReal.ofReal ‖f - u‖ := by rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hfu

/-- From `schemeError C S M ≤ ENNReal.ofReal r` and `f ∈ C`, any positive tolerance `r' > r`
is realized by some `h ∈ S M`. -/
theorem exists_norm_sub_lt_of_schemeError_le {C : Set H} {S : ApproxScheme H} {M : ℕ} {r r' : ℝ}
    (h : schemeError C S M ≤ ENNReal.ofReal r) (hr'_pos : 0 < r') (hrr' : r < r')
    {f : H} (hf : f ∈ C) :
    ∃ u ∈ S M, ‖f - u‖ < r' := by
  have hlt : Metric.infEDist f (S M) < ENNReal.ofReal r' := by
    have hle : Metric.infEDist f (S M) ≤ ENNReal.ofReal r :=
      (le_iSup₂_of_le f hf le_rfl).trans h
    rcases le_or_gt r 0 with hr0 | _
    · rw [ENNReal.ofReal_of_nonpos hr0] at hle
      have heq0 : Metric.infEDist f (S M) = 0 := le_antisymm hle zero_le
      rw [heq0]
      exact ENNReal.ofReal_pos.mpr hr'_pos
    · exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr hrr')
  obtain ⟨u, huS, hfu⟩ := Metric.infEDist_lt_iff.mp hlt
  refine ⟨u, huS, ?_⟩
  rw [edist_dist, dist_eq_norm] at hfu
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [norm_nonneg (f - u)])).mp hfu

/-- From `schemeError C S M ≤ ENNReal.ofReal (C₀ * M ^ (-γ))` with `C₀ > 0` and `M ≥ 1`,
every `f ∈ C` admits `u ∈ S M` with `‖f - u‖ ≤ 2 * C₀ * M ^ (-γ)`. -/
theorem exists_norm_sub_le_two_mul_of_schemeError_le {C : Set H} {S : ApproxScheme H}
    {M : ℕ} (hM : 1 ≤ M) {C₀ γ : ℝ} (hC₀ : 0 < C₀)
    (h : schemeError C S M ≤ ENNReal.ofReal (C₀ * (M : ℝ) ^ (-γ))) {f : H} (hf : f ∈ C) :
    ∃ u ∈ S M, ‖f - u‖ ≤ 2 * C₀ * (M : ℝ) ^ (-γ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hrpow_pos : 0 < (M : ℝ) ^ (-γ) := Real.rpow_pos_of_pos hM_pos _
  have hr'_pos : 0 < 2 * C₀ * (M : ℝ) ^ (-γ) := by positivity
  have hrr' : C₀ * (M : ℝ) ^ (-γ) < 2 * C₀ * (M : ℝ) ^ (-γ) := by
    have : C₀ < 2 * C₀ := by linarith
    exact mul_lt_mul_of_pos_right this hrpow_pos
  obtain ⟨u, huS, hlt⟩ := exists_norm_sub_lt_of_schemeError_le h hr'_pos hrr' hf
  exact ⟨u, huS, hlt.le⟩

/-- The approximation rate `γ(C, S)` in `EReal` (`def:app_rate`): the supremum of `γ > 0` for which
`schemeError C S M = O_{M→∞}(M ^ (-γ))`. When the set of valid rates is empty, `iSup` in `EReal`
evaluates to `⊥` (`-∞`). -/
def approxRate (C : Set H) (S : ApproxScheme H) : EReal :=
  ⨆ (γ : ℝ) (_ : 0 < γ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ᶠ M : ℕ in Filter.atTop, schemeError C S M ≤ ENNReal.ofReal (C₀ * (M : ℝ) ^ (-γ))),
    (γ : EReal)

/-- Definitional equation for `approxRate`. -/
theorem approxRate_def (C : Set H) (S : ApproxScheme H) :
    approxRate C S =
      ⨆ (γ : ℝ) (_ : 0 < γ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ᶠ M : ℕ in Filter.atTop, schemeError C S M ≤ ENNReal.ofReal (C₀ * (M : ℝ) ^ (-γ))),
        (γ : EReal) := rfl

/-- `approxRate` is antitone in the target set `C`. -/
theorem approxRate_anti_set {C₁ C₂ : Set H} (hC : C₁ ⊆ C₂) (S : ApproxScheme H) :
    approxRate C₂ S ≤ approxRate C₁ S := by
  refine iSup₂_le fun γ hγ ↦ ?_
  refine le_iSup₂_of_le γ ⟨hγ.1, ?_⟩ le_rfl
  obtain ⟨C₀, hC₀, hev⟩ := hγ.2
  refine ⟨C₀, hC₀, hev.mono fun M hM ↦ (schemeError_mono_set hC S M).trans hM⟩

/-- `approxRate` is monotone under enlargement of the approximating sets `S M`. -/
theorem approxRate_mono_scheme (C : Set H) {S₁ S₂ : ApproxScheme H}
    (hS : ∀ M, S₁ M ⊆ S₂ M) :
    approxRate C S₁ ≤ approxRate C S₂ := by
  refine iSup₂_le fun γ hγ ↦ ?_
  refine le_iSup₂_of_le γ ⟨hγ.1, ?_⟩ le_rfl
  obtain ⟨C₀, hC₀, hev⟩ := hγ.2
  refine ⟨C₀, hC₀, hev.mono fun M hM ↦ (schemeError_anti_scheme C hS M).trans hM⟩

/-- Monotonicity of polynomial decay bounds: if `schemeError C S M ≤ ENNReal.ofReal (C₀ * M^(-γ))`
eventually and `0 < γ' ≤ γ`, the same bound holds for `γ'`. -/
private lemma schemeError_eventually_of_le {C : Set H} {S : ApproxScheme H} {γ γ' C₀ : ℝ}
    (hγ'γ : γ' ≤ γ)
    (hev : ∀ᶠ M : ℕ in Filter.atTop,
      schemeError C S M ≤ ENNReal.ofReal (C₀ * (M : ℝ) ^ (-γ))) :
    ∀ᶠ M : ℕ in Filter.atTop, schemeError C S M ≤ ENNReal.ofReal (C₀ * (M : ℝ) ^ (-γ')) := by
  filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℕ)] with M hM hM1
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  rcases le_or_gt C₀ 0 with hC0 | hC0
  · have h1 : C₀ * (M : ℝ) ^ (-γ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg (by positivity) _)
    have h2 : C₀ * (M : ℝ) ^ (-γ') ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg (by positivity) _)
    simpa [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2] using hM
  · have hrpow : (M : ℝ) ^ (-γ) ≤ (M : ℝ) ^ (-γ') :=
      Real.rpow_le_rpow_of_exponent_le hM_ge1 (neg_le_neg hγ'γ)
    exact hM.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrpow hC0.le))

/-- If `r < approxRate C S` for a real number `r`, then there exists `γ > r` with `γ > 0` and
`C₀ > 0` witnessing `schemeError C S M ≤ ENNReal.ofReal (C₀ * M ^ (-γ))` eventually. -/
theorem exists_rate_gt_of_lt_approxRate {C : Set H} {S : ApproxScheme H} {r : ℝ}
    (hr : (r : EReal) < approxRate C S) :
    ∃ γ : ℝ, r < γ ∧ 0 < γ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ᶠ M : ℕ in Filter.atTop, schemeError C S M ≤ ENNReal.ofReal (C₀ * (M : ℝ) ^ (-γ)) := by
  rw [approxRate_def] at hr
  obtain ⟨γ, hlt⟩ := lt_iSup_iff.mp hr
  obtain ⟨hγ, hlt'⟩ := lt_iSup_iff.mp hlt
  exact ⟨γ, EReal.coe_lt_coe_iff.mp hlt', hγ⟩

/-- Direct upper bound criterion: if for all `γ > r` there is no decay constant `C₀ > 0`, then
`approxRate C S ≤ (r : EReal)`. -/
theorem approxRate_le_of_not_decay {C : Set H} {S : ApproxScheme H} {r : ℝ}
    (h : ∀ γ : ℝ, 0 < γ → r < γ →
      ¬ ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ᶠ M : ℕ in Filter.atTop, schemeError C S M ≤ ENNReal.ofReal (C₀ * (M : ℝ) ^ (-γ))) :
    approxRate C S ≤ (r : EReal) := by
  refine iSup₂_le fun γ hγ ↦ ?_
  by_contra! hgt
  have hrγ : r < γ := EReal.coe_lt_coe_iff.mp hgt
  exact h γ hγ.1 hrγ hγ.2

/-- If `schemeError C S M ≤ ENNReal.ofReal (C₀ * M ^ (-γ))` eventually with `0 < γ, 0 < C₀`, then
`(γ : EReal) ≤ approxRate C S`. -/
theorem le_approxRate_of_eventually {C : Set H} {S : ApproxScheme H} {γ C₀ : ℝ}
    (hγ : 0 < γ) (hC₀ : 0 < C₀)
    (hev : ∀ᶠ M : ℕ in Filter.atTop,
      schemeError C S M ≤ ENNReal.ofReal (C₀ * (M : ℝ) ^ (-γ))) :
    (γ : EReal) ≤ approxRate C S :=
  le_iSup₂_of_le γ ⟨hγ, C₀, hC₀, hev⟩ le_rfl

/-- Covering-number optimal approximation rate `γ^*(C)` (Section 2.2): supremum of `γ > 0` such
that the external covering numbers `N_ε(C)` satisfy `log N_ε(C) = O_{ε → 0}(ε ^ (-1 / γ))`. -/
def optimalApproxRate (C : Set H) : EReal :=
  ⨆ (γ : ℝ) (_ : 0 < γ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∃ N : ℕ, Metric.externalCoveringNumber ε.toNNReal C = (N : ℕ∞) ∧
        Real.log (N : ℝ) ≤ C₀ * ε ^ (-(1 / γ))),
    (γ : EReal)

/-- Definitional equation for `optimalApproxRate`. -/
theorem optimalApproxRate_def (C : Set H) :
    optimalApproxRate C =
      ⨆ (γ : ℝ) (_ : 0 < γ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          ∃ N : ℕ, Metric.externalCoveringNumber ε.toNNReal C = (N : ℕ∞) ∧
            Real.log (N : ℝ) ≤ C₀ * ε ^ (-(1 / γ))),
        (γ : EReal) := rfl

end ApproximationFramework

section SuperpositionalFramework

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- Superpositional approximation scheme `S(D, π)` (`def:super_schemes`): `M`-term linear
combinations of dictionary elements `D i` with `1 ≤ i ≤ ⌊π(M)⌋` and `|c i| ≤ π(M)`. -/
def superApproxScheme (D : ℕ → H) (π : Polynomial ℝ) : ApproxScheme H :=
  fun M ↦ { x : H | ∃ (I : Finset ℕ) (c : ℕ → ℝ),
    (∀ i ∈ I, 1 ≤ i ∧ (i : ℝ) ≤ π.eval (M : ℝ)) ∧
    I.card ≤ M ∧
    (∀ i ∈ I, |c i| ≤ π.eval (M : ℝ)) ∧
    x = ∑ i ∈ I, c i • D i }

/-- Definitional equation for `superApproxScheme`. -/
theorem superApproxScheme_def (D : ℕ → H) (π : Polynomial ℝ) (M : ℕ) :
    superApproxScheme D π M = { x : H | ∃ (I : Finset ℕ) (c : ℕ → ℝ),
      (∀ i ∈ I, 1 ≤ i ∧ (i : ℝ) ≤ π.eval (M : ℝ)) ∧
      I.card ≤ M ∧
      (∀ i ∈ I, |c i| ≤ π.eval (M : ℝ)) ∧
      x = ∑ i ∈ I, c i • D i } := rfl

/-- Zero always belongs to `superApproxScheme D π M`. -/
theorem zero_mem_superApproxScheme (D : ℕ → H) (π : Polynomial ℝ)
    (M : ℕ) : (0 : H) ∈ superApproxScheme D π M := by
  refine ⟨∅, 0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim, Nat.zero_le M,
    fun _ hi ↦ (Finset.notMem_empty _ hi).elim, by simp⟩

/-- Superpositional approximation rate `\sgamma(C)` (`def:sup_rate`). -/
def superApproxRate (C : Set H) : EReal :=
  ⨆ (D : ℕ → H) (π : Polynomial ℝ) (_ : IsNonnegPoly π),
    approxRate C (superApproxScheme D π)

/-- Definitional equation for `superApproxRate`. -/
theorem superApproxRate_def (C : Set H) :
    superApproxRate C =
      ⨆ (D : ℕ → H) (π : Polynomial ℝ) (_ : IsNonnegPoly π),
        approxRate C (superApproxScheme D π) := rfl

/-- `superApproxRate` is antitone in `C`. -/
theorem superApproxRate_anti_set {C₁ C₂ : Set H} (hC : C₁ ⊆ C₂) :
    superApproxRate C₂ ≤ superApproxRate C₁ := by
  refine iSup_le fun D ↦ iSup₂_le fun π hπ ↦ ?_
  exact (approxRate_anti_set hC _).trans (le_iSup₂_of_le D π (le_iSup_of_le hπ le_rfl))

end SuperpositionalFramework

section RieszAndSpoon

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A `c`-Riesz dictionary (`def:Riesz_dict`) on an index set `T : Set ℕ`: unit vectors `D i`
(`i ∈ T`) satisfying the lower Riesz inequality `c ∑ |a i|^2 ≤ ‖∑ a i • D i‖^2` for all finitely
supported sequences supported in `T`. -/
def IsRieszDictionary (T : Set ℕ) (D : ℕ → H) (c : ℝ) : Prop :=
  0 < c ∧ (∀ i ∈ T, ‖D i‖ = 1) ∧
    ∀ a : ℕ →₀ ℝ, (∀ i ∈ a.support, i ∈ T) →
      c * ∑ i ∈ a.support, (a i) ^ 2 ≤ ‖∑ i ∈ a.support, a i • D i‖ ^ 2

/-- Definitional equation for `IsRieszDictionary`. -/
theorem isRieszDictionary_def (T : Set ℕ) (D : ℕ → H) (c : ℝ) :
    IsRieszDictionary T D c =
      (0 < c ∧ (∀ i ∈ T, ‖D i‖ = 1) ∧
        ∀ a : ℕ →₀ ℝ, (∀ i ∈ a.support, i ∈ T) →
          c * ∑ i ∈ a.support, (a i) ^ 2 ≤ ‖∑ i ∈ a.support, a i • D i‖ ^ 2) := rfl

/-- Characterization of `IsRieszDictionary` in terms of arbitrary `Finset ℕ` subsets of `T`. -/
theorem isRieszDictionary_iff_finset {T : Set ℕ} {D : ℕ → H} {c : ℝ} :
    IsRieszDictionary T D c ↔
      0 < c ∧ (∀ i ∈ T, ‖D i‖ = 1) ∧
        ∀ (I : Finset ℕ) (a : ℕ → ℝ), (∀ i ∈ I, i ∈ T) →
          c * ∑ i ∈ I, (a i) ^ 2 ≤ ‖∑ i ∈ I, a i • D i‖ ^ 2 := by
  constructor
  · rintro ⟨hc, hnorm, hbound⟩
    refine ⟨hc, hnorm, fun I a hIT ↦ ?_⟩
    classical
    let f : ℕ →₀ ℝ := Finsupp.onFinset I (fun i ↦ if i ∈ I then a i else 0) fun i hi ↦ by
      by_contra hni; simp [hni] at hi
    have hsupp_sub : f.support ⊆ I := Finsupp.support_onFinset_subset
    have hf_bound := hbound f fun i hi ↦ hIT i (hsupp_sub hi)
    have hsum1 : ∑ i ∈ f.support, (f i) ^ 2 = ∑ i ∈ I, (a i) ^ 2 := by
      have hsub : ∑ i ∈ f.support, (f i) ^ 2 = ∑ i ∈ I, (f i) ^ 2 :=
        Finset.sum_subset hsupp_sub fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.mp hi, sq, mul_zero]
      refine hsub.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
      simp [f, hi]
    have hsum2 : ∑ i ∈ f.support, f i • D i = ∑ i ∈ I, a i • D i := by
      have hsub : ∑ i ∈ f.support, f i • D i = ∑ i ∈ I, f i • D i :=
        Finset.sum_subset hsupp_sub fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
      refine hsub.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
      simp [f, hi]
    rwa [hsum1, hsum2] at hf_bound
  · rintro ⟨hc, hnorm, hbound⟩
    exact ⟨hc, hnorm, fun a ha ↦ hbound a.support a ha⟩

/-- Any orthonormal family on `T` is a `1`-Riesz dictionary. -/
theorem isRieszDictionary_of_orthonormal {T : Set ℕ} {D : ℕ → H}
    (hD : Orthonormal ℝ (fun i : ↥T ↦ D i.1)) :
    IsRieszDictionary T D 1 := by
  rw [isRieszDictionary_iff_finset]
  refine ⟨zero_lt_one, fun i hi ↦ hD.1 ⟨i, hi⟩, fun I a hIT ↦ ?_⟩
  rw [one_mul, ← real_inner_self_eq_norm_sq, sum_inner]
  have hdiag : ∀ i ∈ I, ⟪a i • D i, ∑ j ∈ I, a j • D j⟫ = (a i) ^ 2 := fun i hi ↦ by
    rw [inner_sum]
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hD.1 ⟨i, hIT i hi⟩, one_pow, mul_one, sq]
    · intro j hj hji
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      have hne : (⟨i, hIT i hi⟩ : ↥T) ≠ ⟨j, hIT j hj⟩ := fun h ↦
        hji (congrArg Subtype.val h).symm
      rw [hD.2 hne, mul_zero, mul_zero]
    · intro hiI
      exact absurd hi hiI
  rw [Finset.sum_congr rfl hdiag]

/-- The Riesz approximation rate `\Rgamma(C)` (Section 2.2): supremum of `γ(C, S(D, π))` over
`c > 0`, `c`-Riesz dictionaries `D` indexed by `Set.Ici 1`, and `π ∈ \cP_+`. -/
def rieszApproxRate (C : Set H) : EReal :=
  ⨆ (c : ℝ) (D : ℕ → H) (π : Polynomial ℝ)
    (_ : 0 < c ∧ IsRieszDictionary (Set.Ici (1 : ℕ)) D c ∧ IsNonnegPoly π),
    approxRate C (superApproxScheme D π)

/-- Definitional equation for `rieszApproxRate`. -/
theorem rieszApproxRate_def (C : Set H) :
    rieszApproxRate C =
      ⨆ (c : ℝ) (D : ℕ → H) (π : Polynomial ℝ)
        (_ : 0 < c ∧ IsRieszDictionary (Set.Ici (1 : ℕ)) D c ∧ IsNonnegPoly π),
        approxRate C (superApproxScheme D π) := rfl

/-- `rieszApproxRate` is bounded above by `superApproxRate`. -/
theorem rieszApproxRate_le_superApproxRate (C : Set H) :
    rieszApproxRate C ≤ superApproxRate C := by
  refine iSup_le fun c ↦ iSup_le fun D ↦ iSup₂_le fun π h ↦ ?_
  exact le_iSup₂_of_le D π (le_iSup_of_le h.2.2 le_rfl)

/-- `rieszApproxRate` is antitone in the target set `C`. -/
theorem rieszApproxRate_anti_set {C₁ C₂ : Set H} (hC : C₁ ⊆ C₂) :
    rieszApproxRate C₂ ≤ rieszApproxRate C₁ := by
  refine iSup_le fun c ↦ iSup_le fun D ↦ iSup₂_le fun π h ↦ ?_
  exact (approxRate_anti_set hC _).trans
    (le_iSup_of_le c (le_iSup_of_le D (le_iSup₂_of_le π h le_rfl)))

/-- A sequence of subsets `V : ℕ → Set H` is a `(μ, ν)`-SPOON (`def:SPOON`) if `0 < μ`, `0 < ν`,
and there exist `c, α > 0` and `m₀ ≥ 1` such that for all `m ≥ m₀`:
(i) `V m` contains a finite subset of size at least `2 ^ (m ^ α)`,
(ii) every `v ∈ V m` has `‖v‖ = m ^ (-μ)`, and
(iii) distinct `v, v' ∈ V m` satisfy `|⟪‖v‖⁻¹ • v, ‖v'‖⁻¹ • v'⟫| ≤ c * m ^ (-ν)`. -/
def IsSpoon (V : ℕ → Set H) (μ ν : ℝ) : Prop :=
  0 < μ ∧ 0 < ν ∧ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
    (∃ S : Finset H, (S : Set H) ⊆ V m ∧ (2 : ℝ) ^ ((m : ℝ) ^ α) ≤ (S.card : ℝ)) ∧
    (∀ v ∈ V m, ‖v‖ = (m : ℝ) ^ (-μ)) ∧
    (∀ v ∈ V m, ∀ v' ∈ V m, v ≠ v' →
      |⟪(‖v‖)⁻¹ • v, (‖v'‖)⁻¹ • v'⟫| ≤ c * (m : ℝ) ^ (-ν))

/-- Definitional equation for `IsSpoon`. -/
theorem isSpoon_def (V : ℕ → Set H) (μ ν : ℝ) :
    IsSpoon V μ ν =
      (0 < μ ∧ 0 < ν ∧ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
        (∃ S : Finset H, (S : Set H) ⊆ V m ∧ (2 : ℝ) ^ ((m : ℝ) ^ α) ≤ (S.card : ℝ)) ∧
        (∀ v ∈ V m, ‖v‖ = (m : ℝ) ^ (-μ)) ∧
        (∀ v ∈ V m, ∀ v' ∈ V m, v ≠ v' →
          |⟪(‖v‖)⁻¹ • v, (‖v'‖)⁻¹ • v'⟫| ≤ c * (m : ℝ) ^ (-ν))) := rfl

end RieszAndSpoon

section SpoonUnion

variable {H : Type*}

/-- The union `⋃ m, V m` of a sequence of sets `V : ℕ → Set H`. -/
def spoonUnion (V : ℕ → Set H) : Set H := ⋃ m : ℕ, V m

/-- Definitional equation for `spoonUnion`. -/
theorem spoonUnion_def (V : ℕ → Set H) : spoonUnion V = ⋃ m : ℕ, V m := rfl

@[simp, grind =]
theorem mem_spoonUnion {V : ℕ → Set H} {x : H} :
    x ∈ spoonUnion V ↔ ∃ m : ℕ, x ∈ V m := Set.mem_iUnion

end SpoonUnion

end Papers.arxiv_2606_08727
