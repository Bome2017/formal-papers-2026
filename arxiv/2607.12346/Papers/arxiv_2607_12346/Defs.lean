module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Sundar Vishwanathan,
   "Degree Lower Bounds for Torus Polynomials and $MAJORITY$ vs $ACC^0$", arXiv:2607.12346 (v1),
   https://arxiv.org/abs/2607.12346. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.ACC0TorusDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Core Definitions, Dual Programs, and Introductory Results (`arXiv:2607.12346`, §1–§2, §5)

This module formalizes the core definitions, matrix constructions, linear-programming duality
characterizations, odd-parity short-vector criteria, open conjectures, and the cited
Bhrushundi–Hosseini–Lovett–Rao `ACC⁰` upper bound from `arXiv:2607.12346`:

* Conjecture 1 (`conj:majlb`, `intro.tex:11`): `BarringtonConjecture` (`MAJORITY ∉ ACC⁰`).
* Definition 1 (`def:torus`, `intro.tex:67`): `IsTorusApprox`, `torusDegree`, `IsSymTorusApprox`,
  `symTorusDegree`.
* Theorem 1.1 (`thm:bhrushacc`, `intro.tex:83`): `acc0_torusDegree_polylog`.
* Conjecture 2 (`conj:asymlb`, `intro.tex:125`): `AsymMajorityTorusConjecture`, together with the
  reduction `barringtonConjecture_of_asymMajorityTorusConjecture` (`intro.tex:130`).
* Construction 1 (`cons:matm`, `prelims.tex:36`): `inclusionMatrix` `M(n, d)`.
* Theorem 2.1 (`thm:asymconvert`, `prelims.tex:50`): `asym_torus_lb_iff`.
* Good integer functions (`maj_plan.tex:3`): `IsGood`, and `IsGood.of_sub_eq_vecMul`
  (`maj_plan.tex:17`).
* Lemma 4.1 (`lem:shorttolb`, `lb.tex:11`): `asym_dual_of_odd_int_nullvec`.
* Construction 5 (`cons:symmatm`, `sym_lb.tex:7`): `symBinomialMatrix` `M̂(n, d)`.
* Theorem 5.1 (`thm:symconvert`, `sym_lb.tex:16`): `sym_torus_lb_iff`.
* Lemma 5.2 (`lem:symshorttolb`, `sym_lb.tex:31`): `sym_dual_of_odd_int_nullvec`.
* Boolean functions `majorityFn` (`MAJORITY_n`), `andFn` (`AND_n`), `exactWeightFn` (`Δ_w`) and
  their symmetric weight profiles.
* Conjecture 4 (`sym_lb.tex:241`): `MinL1SymNullspaceConjecture`.
-/

public section

namespace Papers.arxiv_2607_12346

open Finset Cslib Cslib.BitString PaperLib PaperLib.TorusPolynomial
open scoped Matrix

/-! ### Boolean functions, torus polynomial approximations, and matrices -/

/-- The `n`-variable Boolean `MAJORITY` function outputting `true` iff at least half of the inputs
are `true` (`intro.tex:8`), recalling `Cslib.majority`. -/
public abbrev majorityFn (n : ℕ) : BooleanFunction n := Cslib.majority n

/-- The `n`-variable Boolean `AND` function outputting `true` iff all inputs are `true`, recalling
`PaperLib.TorusPolynomial.andBool` (`Cslib.threshold n n`). -/
public abbrev andFn (n : ℕ) : BooleanFunction n := PaperLib.TorusPolynomial.andBool n

/-- Symmetric weight profile of `AND_n` on `[n]* = {0, …, n}`: `true` iff `i = n`. -/
@[expose]
def andProfile (n : ℕ) : Fin (n + 1) → Bool :=
  fun i ↦ decide ((i : ℕ) = n)

/-- Symmetric weight profile of `MAJORITY_n` on `[n]* = {0, …, n}`: `true` iff `(n + 1) / 2 ≤ i`. -/
@[expose]
def majorityProfile (n : ℕ) : Fin (n + 1) → Bool :=
  fun i ↦ decide ((n + 1) / 2 ≤ (i : ℕ))

/-- Symmetric weight profile of the exact-weight function `Δ_w` on `[n]* = {0, …, n}`
(`sym_lb.tex:180`): `true` iff `i = w`. -/
@[expose]
def exactWeightProfile (n : ℕ) (w : Fin (n + 1)) : Fin (n + 1) → Bool :=
  fun i ↦ decide (i = w)

/-- The exact-weight Boolean function `Δ_w : {0, 1}ⁿ → {0, 1}` outputting `true` iff `|x| = w`
(`sym_lb.tex:180`). -/
@[expose]
def exactWeightFn (n : ℕ) (w : Fin (n + 1)) : BooleanFunction n :=
  ofWeightProfile (exactWeightProfile n w)

/-- `andFn n x` evaluates to `true` iff `weight x = n`. -/
theorem andFn_eq_true_iff_weight {n : ℕ} {x : BitString n} :
    andFn n x = true ↔ weight x = n := by
  have h : andFn n x = threshold n n x := rfl
  rw [h, threshold_eq_true_iff]
  have := weight_le_length x
  omega

/-- `andProfile n` evaluates to `true` at `Fin.last n`. -/
@[simp]
theorem andProfile_last (n : ℕ) : andProfile n (Fin.last n) = true := by
  simp [andProfile]

/-- `andProfile n` evaluates to `false` away from `Fin.last n`. -/
theorem andProfile_of_ne_last {n : ℕ} {i : Fin (n + 1)} (h : i ≠ Fin.last n) :
    andProfile n i = false := by
  have hne : (i : ℕ) ≠ n := fun hi ↦ h (Fin.ext hi)
  simp [andProfile, hne]

/-- `exactWeightProfile n w` evaluates to `true` at `w`. -/
@[simp]
theorem exactWeightProfile_self (n : ℕ) (w : Fin (n + 1)) :
    exactWeightProfile n w w = true := by
  simp [exactWeightProfile]

/-- `exactWeightProfile n w` evaluates to `false` away from `w`. -/
theorem exactWeightProfile_of_ne {n : ℕ} {w i : Fin (n + 1)} (h : i ≠ w) :
    exactWeightProfile n w i = false := by
  simp [exactWeightProfile, h]

/-- `exactWeightFn n w x` evaluates to `true` iff `weight x = w`. -/
theorem exactWeightFn_eq_true_iff {n : ℕ} {w : Fin (n + 1)} {x : BitString n} :
    exactWeightFn n w x = true ↔ weight x = (w : ℕ) := by
  rw [exactWeightFn,
    ofWeightProfile_of_weight_eq (exactWeightProfile n w)
      ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ rfl]
  simp [exactWeightProfile, Fin.ext_iff]

/-- `ofWeightProfile (andProfile n)` coincides with `andFn n`. -/
@[simp]
theorem ofWeightProfile_andProfile (n : ℕ) :
    ofWeightProfile (andProfile n) = andFn n := by
  funext a
  rw [Bool.eq_iff_iff,
    ofWeightProfile_of_weight_eq (andProfile n)
      ⟨weight a, Nat.lt_succ_of_le (weight_le_length a)⟩ rfl,
    andFn_eq_true_iff_weight]
  simp [andProfile]

/-- `ofWeightProfile (majorityProfile n)` coincides with `majorityFn n`. -/
@[simp]
theorem ofWeightProfile_majorityProfile (n : ℕ) :
    ofWeightProfile (majorityProfile n) = majorityFn n := by
  funext a
  rw [Bool.eq_iff_iff,
    ofWeightProfile_of_weight_eq (majorityProfile n)
      ⟨weight a, Nat.lt_succ_of_le (weight_le_length a)⟩ rfl,
    majority_eq_true_iff]
  simp [majorityProfile]

/-- `exactWeightFn n (Fin.last n)` coincides with `andFn n`. -/
theorem exactWeightFn_last (n : ℕ) :
    exactWeightFn n (Fin.last n) = andFn n := by
  rw [← ofWeightProfile_andProfile, exactWeightFn]
  exact congrArg ofWeightProfile (funext fun i ↦ by simp [exactWeightProfile, andProfile,
    Fin.ext_iff])

/-- **Definition 1** (`def:torus`, `intro.tex:67`): `P ∈ ℝ[X₁, …, Xₙ]` is a torus polynomial that
`ε`-approximates `f : {0, 1}ⁿ → {0, 1}` iff there exists `Z : {0, 1}ⁿ → ℤ` with
`|P(a) - f(a) / 2 - Z(a)| ≤ ε` for all `a ∈ {0, 1}ⁿ`. -/
public abbrev IsTorusPolynomialApprox {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (ε : ℝ)
    (f : BooleanFunction n) : Prop :=
  PaperLib.TorusPolynomial.IsTorusApprox P ε f

/-- Symmetric torus polynomial `ε`-approximation (`intro.tex:114`, `sym_lb.tex:3`). -/
public abbrev IsSymTorusPolynomialApprox {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (ε : ℝ)
    (f : BooleanFunction n) : Prop :=
  PaperLib.TorusPolynomial.IsSymTorusApprox P ε f

/-- **Definition 1** (`def:torus`, `intro.tex:75`): minimum degree `tdeg_ε(f)` of a torus
polynomial that `ε`-approximates `f`. -/
public noncomputable abbrev tdeg {n : ℕ} (ε : ℝ) (f : BooleanFunction n) : ℕ :=
  PaperLib.TorusPolynomial.torusDegree ε f

/-- Minimum degree of a symmetric torus polynomial that `ε`-approximates `f` (`sec:symlb`). -/
public noncomputable abbrev symTdeg {n : ℕ} (ε : ℝ) (f : BooleanFunction n) : ℕ :=
  PaperLib.TorusPolynomial.symTorusDegree ε f

/-- **Construction 1** (`cons:matm`, `prelims.tex:36`): the `C(n, ≤ d) × 2ⁿ` subset-inclusion
matrix `M(n, d)` with entries `M(n, d)_{S, T} = 1_{S ⊆ T}`. -/
public abbrev matM (n d : ℕ) :
    Matrix {S : Finset (Fin n) // #S ≤ d} (Finset (Fin n)) ℝ :=
  PaperLib.TorusPolynomial.inclusionMatrix n d

/-- **Construction 5** (`cons:symmatm`, `sym_lb.tex:7`): the `(d + 1) × (n + 1)` binomial matrix
`M̂(n, d)` with entries `M̂(n, d)_{j, i} = C(i, j)`. -/
public abbrev symMatM (n d : ℕ) : Matrix (Fin (d + 1)) (Fin (n + 1)) ℝ :=
  PaperLib.TorusPolynomial.binomialMatrix n d

/-- The dual target vector `Z + f / 2` indexed by subsets `T ⊆ [n]` (`prelims.tex:57`). -/
@[expose]
noncomputable def dualTarget {n : ℕ} (f : BooleanFunction n) (Z : Finset (Fin n) → ℤ) :
    Finset (Fin n) → ℝ :=
  fun T ↦ (Z T : ℝ) + bitVal ℝ (f (setToBitString T)) / 2

/-- The symmetric dual target vector `Z + f / 2` indexed by Hamming weights `i ∈ [n]*`
(`sym_lb.tex:23`). -/
@[expose]
noncomputable def symDualTarget {n : ℕ} (g : Fin (n + 1) → Bool) (Z : Fin (n + 1) → ℤ) :
    Fin (n + 1) → ℝ :=
  fun i ↦ (Z i : ℝ) + bitVal ℝ (g i) / 2

/-- `dualTarget f Z T` vanishes when `f (setToBitString T) = false` and `Z T = 0`. -/
theorem dualTarget_eq_zero {n : ℕ} {f : BooleanFunction n} {Z : Finset (Fin n) → ℤ}
    {T : Finset (Fin n)} (hf : f (setToBitString T) = false) (hZ : Z T = 0) :
    dualTarget f Z T = 0 := by
  simp [dualTarget, hf, hZ, bitVal]

/-- Value of `dualTarget f Z T` when `f (setToBitString T) = true`. -/
theorem dualTarget_of_true {n : ℕ} {f : BooleanFunction n} (Z : Finset (Fin n) → ℤ)
    {T : Finset (Fin n)} (hf : f (setToBitString T) = true) :
    dualTarget f Z T = (Z T : ℝ) + 1 / 2 := by
  simp [dualTarget, hf, bitVal]

/-- `dualTarget f Z T` depends on `Z` only through `Z T`. -/
theorem dualTarget_congr {n : ℕ} (f : BooleanFunction n) {Z₁ Z₂ : Finset (Fin n) → ℤ}
    {T : Finset (Fin n)} (h : Z₁ T = Z₂ T) :
    dualTarget f Z₁ T = dualTarget f Z₂ T := by
  simp [dualTarget, h]

/-- Subtracting `dualTarget f Z₂ T` from `dualTarget f Z₁ T` cancels `f(T) / 2`. -/
@[simp]
theorem dualTarget_sub_dualTarget {n : ℕ} (f : BooleanFunction n)
    (Z₁ Z₂ : Finset (Fin n) → ℤ) (T : Finset (Fin n)) :
    dualTarget f Z₁ T - dualTarget f Z₂ T = (Z₁ T : ℝ) - (Z₂ T : ℝ) := by
  simp only [dualTarget]; ring

/-- Evaluating `dualTarget f (fun S ↦ Z (setToBitString S))` at `bitStringToSet a` yields
`Z a + f(a) / 2`. -/
theorem dualTarget_bitStringToSet {n : ℕ} (f : BooleanFunction n) (Z : BitString n → ℤ)
    (a : BitString n) :
    dualTarget f (fun S ↦ Z (setToBitString S)) (bitStringToSet a) =
      (Z a : ℝ) + bitVal ℝ (f a) / 2 := by
  simp [dualTarget]

/-- Subtracting `dualTarget f Z T` from `x` equals `x - f(T) / 2 - Z(T)`. -/
theorem sub_dualTarget {n : ℕ} (x : ℝ) (f : BooleanFunction n) (Z : Finset (Fin n) → ℤ)
    (T : Finset (Fin n)) :
    x - dualTarget f Z T = x - bitVal ℝ (f (setToBitString T)) / 2 - (Z T : ℝ) := by
  simp only [dualTarget]; ring

/-- Dot product of `dualTarget f Z` with `γ` splits into the integer and Boolean parts. -/
theorem dualTarget_dotProduct {n : ℕ} (f : BooleanFunction n) (Z : Finset (Fin n) → ℤ)
    (γ : Finset (Fin n) → ℝ) :
    dualTarget f Z ⬝ᵥ γ =
      (∑ S : Finset (Fin n), (Z S : ℝ) * γ S) +
        (1 / 2) * ∑ S : Finset (Fin n), bitVal ℝ (f (setToBitString S)) * γ S := by
  simp only [dualTarget, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun S _ ↦ by ring

/-- Dot product of `symDualTarget g Z` with `ψ` splits into the integer and Boolean parts. -/
theorem symDualTarget_dotProduct {n : ℕ} (g : Fin (n + 1) → Bool) (Z : Fin (n + 1) → ℤ)
    (ψ : Fin (n + 1) → ℝ) :
    symDualTarget g Z ⬝ᵥ ψ =
      (∑ i : Fin (n + 1), (Z i : ℝ) * ψ i) +
        (1 / 2) * ∑ i : Fin (n + 1), bitVal ℝ (g i) * ψ i := by
  simp only [symDualTarget, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A function `Z : 2^{[n]} → ℤ` is *good* (with respect to `n, d, ε, f`, `maj_plan.tex:3`) if the
dual linear program corresponding to `Z` is strictly feasible, i.e., there exists `γ` in the
nullspace of `M(n, d)` with `|⟨Z + f / 2, γ⟩| > ε ‖γ‖₁`. -/
@[expose]
def IsGood (n d : ℕ) (ε : ℝ) (f : BooleanFunction n) (Z : Finset (Fin n) → ℤ) : Prop :=
  ∃ γ : Finset (Fin n) → ℝ, matM n d *ᵥ γ = 0 ∧ ε * l1Norm γ < |dualTarget f Z ⬝ᵥ γ|

/-- Row-span invariance of `IsGood` (`maj_plan.tex:17–21`): if `Z` is good and `(Z - Z')` belongs
to the row span of `M(n, d)`, then `Z'` is also good. -/
theorem IsGood.of_sub_eq_vecMul {n d : ℕ} {ε : ℝ} {f : BooleanFunction n}
    {Z Z' : Finset (Fin n) → ℤ} (hZ : IsGood n d ε f Z)
    {α : {S : Finset (Fin n) // #S ≤ d} → ℝ}
    (hdiff : (fun T ↦ (Z T : ℝ) - (Z' T : ℝ)) = α ᵥ* matM n d) :
    IsGood n d ε f Z' := by
  obtain ⟨γ, hker, hgt⟩ := hZ
  refine ⟨γ, hker, ?_⟩
  have heq : dualTarget f Z' ⬝ᵥ γ = dualTarget f Z ⬝ᵥ γ := by
    have hsub : (dualTarget f Z - dualTarget f Z') ⬝ᵥ γ = 0 := by
      have h1 : dualTarget f Z - dualTarget f Z' = α ᵥ* matM n d := by
        rw [← hdiff]; ext T; simp [dualTarget]
      rw [h1, ← Matrix.dotProduct_mulVec, hker, dotProduct_zero]
    rw [sub_dotProduct, sub_eq_zero] at hsub
    exact hsub.symm
  rwa [heq]

/-! ### Conjectures and `ACC⁰` upper bound (Section 1) -/

/-- **Conjecture 1** (`conj:majlb`, `intro.tex:11`, Barrington 1989): `MAJORITY ∉ ACC⁰`. -/
public abbrev BarringtonConjecture : Prop :=
  PaperLib.TorusPolynomial.BarringtonConjecture

/-- **Theorem 1.1** (`thm:bhrushacc`, `intro.tex:83`, Bhrushundi–Hosseini–Lovett–Rao 2019,
Corollary 20): for every language `L ∈ ACC⁰` and every inverse-polynomial error exponent `k : ℕ`,
there exists `c : ℕ` such that `tdeg_ε(L_n) ≤ (c (⌊log₂ n⌋ + 1))^c` for all `n ≥ 1` and all
`ε ≥ 1 / n^k`. -/
public theorem acc0_torusDegree_polylog {L : Language Bool}
    (hL : L ∈ Cslib.Circuits.Boolean.ACC0) (k : ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, ((n : ℝ) ^ k)⁻¹ ≤ ε →
      tdeg ε (L.slice n) ≤ (c * (Nat.log 2 n + 1)) ^ c :=
  exists_polylog_torusDegree_of_mem_ACC0 hL k

/-- **Conjecture 2** (`conj:asymlb`, `intro.tex:125`, Bhrushundi–Hosseini–Lovett–Rao 2019,
Conjecture 5): any torus polynomial that `(1 / (20 n))`-approximates `MAJORITY_n` has degree
`Ω(√(n / log n))`. -/
@[expose]
def AsymMajorityTorusConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
    c * √((n : ℝ) / Real.log (n : ℝ)) ≤ (tdeg (1 / (20 * (n : ℝ))) (majorityFn n) : ℝ)

/-- Conjecture 2 (`conj:asymlb`) implies Barrington's Conjecture 1 (`conj:majlb`)
(`intro.tex:130`). -/
theorem barringtonConjecture_of_asymMajorityTorusConjecture
    (hconj : AsymMajorityTorusConjecture) : BarringtonConjecture := by
  intro hmem
  obtain ⟨c, hc_pos, N₀, hN₀⟩ := hconj
  obtain ⟨K, hK⟩ := acc0_torusDegree_polylog hmem 2
  -- `(log x) ^ (2 * K + 1) / x → 0` as `x → ∞`, contradicting `c * √(n / log n) ≤ (K * (log₂ n +
  -- 1)) ^ K`.
  have htend := Filter.Tendsto.comp
    (isLittleO_log_rpow_rpow_atTop ((2 * K + 1 : ℕ) : ℝ) one_pos).tendsto_div_nhds_zero
    tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop] at htend
  have hbound_pos : 0 < c ^ 2 / ((2 * ((K : ℝ) + 1) / Real.log 2) ^ (2 * K) + 1) := by positivity
  obtain ⟨N₁, hN₁⟩ := htend _ hbound_pos
  let n : ℕ := max (max N₀ N₁) 20
  have hn_ge20 : 20 ≤ n := le_max_right _ _
  have hn_geN0 : N₀ ≤ n := (le_max_left N₀ N₁).trans (le_max_left _ _)
  have hn_geN1 : N₁ ≤ n := (le_max_right N₀ N₁).trans (le_max_left _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have he : Real.exp 1 < (n : ℝ) := by
      have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
        linarith [Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)]
      have hexp_half : Real.exp (1 / 2) < 2 := by
        have hmul := mul_lt_mul_of_pos_left hhalf (Real.exp_pos (1 / 2))
        rw [← Real.exp_add, show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num, Real.exp_zero] at hmul
        linarith
      have hexp1 : Real.exp 1 < 4 := by
        have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      have h2 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge20
      linarith
    have hlt := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at hlt
  have hε : ((n : ℝ) ^ 2)⁻¹ ≤ 1 / (20 * (n : ℝ)) := by
    rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge20
    nlinarith
  have hub := hK n (by omega) (1 / (20 * (n : ℝ))) hε
  rw [Language.slice_ofSlices] at hub
  have hlb := hN₀ n hn_geN0
  have hchain : c * √((n : ℝ) / Real.log (n : ℝ)) ≤ (((K * (Nat.log 2 n + 1)) ^ K : ℕ) : ℝ) :=
    hlb.trans (Nat.cast_le.mpr hub)
  have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg
    rwa [le_div_iff₀ hlog2_pos]
  have hbase_le : ((K : ℝ) * ((Nat.log 2 n : ℝ) + 1)) ≤
      (2 * ((K : ℝ) + 1) / Real.log 2) * Real.log (n : ℝ) := by
    have h1 : (Nat.log 2 n : ℝ) + 1 ≤ 2 * Real.log (n : ℝ) / Real.log 2 := by
      have hlog2_lt1 : Real.log 2 < 1 := by
        have : (2 : ℝ) < Real.exp 1 := by
          linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
        simpa using Real.log_lt_log (by norm_num) this
      have h1le : 1 ≤ Real.log (n : ℝ) / Real.log 2 := by
        rw [one_le_div hlog2_pos]; linarith
      calc (Nat.log 2 n : ℝ) + 1
          ≤ Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) / Real.log 2 :=
            add_le_add hnatlog h1le
        _ = 2 * Real.log (n : ℝ) / Real.log 2 := by ring
    have hK_le : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
    calc (K : ℝ) * ((Nat.log 2 n : ℝ) + 1)
        ≤ ((K : ℝ) + 1) * (2 * Real.log (n : ℝ) / Real.log 2) := by gcongr
      _ = (2 * ((K : ℝ) + 1) / Real.log 2) * Real.log (n : ℝ) := by ring
  have hsq : c ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) ≤
      (2 * ((K : ℝ) + 1) / Real.log 2) ^ (2 * K) * (Real.log (n : ℝ)) ^ (2 * K) := by
    have h1 : (c * √((n : ℝ) / Real.log (n : ℝ))) ^ 2 ≤
        (((K : ℝ) * ((Nat.log 2 n : ℝ) + 1)) ^ K) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      simpa using hchain
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul] at h1
    refine h1.trans ?_
    rw [mul_comm K 2, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase_le (2 * K)
  have hge : c ^ 2 ≤ (2 * ((K : ℝ) + 1) / Real.log 2) ^ (2 * K) *
      (Real.log (n : ℝ) ^ (2 * K + 1) / (n : ℝ)) := by
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have h1 : c ^ 2 * (n : ℝ) ≤
        (2 * ((K : ℝ) + 1) / Real.log 2) ^ (2 * K) * Real.log (n : ℝ) ^ (2 * K) *
          Real.log (n : ℝ) :=
      (div_le_iff₀ hlog_pos).mp (by rwa [← mul_div_assoc] at hsq)
    rw [← mul_div_assoc, le_div_iff₀ hn_pos]
    calc c ^ 2 * (n : ℝ)
        ≤ (2 * ((K : ℝ) + 1) / Real.log 2) ^ (2 * K) * Real.log (n : ℝ) ^ (2 * K) *
            Real.log (n : ℝ) := h1
      _ = (2 * ((K : ℝ) + 1) / Real.log 2) ^ (2 * K) * Real.log (n : ℝ) ^ (2 * K + 1) := by
          rw [pow_succ]; ring
  have hsmall := hN₁ n hn_geN1
  simp only [Function.comp_apply, Real.dist_eq, sub_zero, Real.rpow_natCast,
    Real.rpow_one] at hsmall
  have hpos_ratio : 0 ≤ Real.log (n : ℝ) ^ (2 * K + 1) / (n : ℝ) := by positivity
  rw [abs_of_nonneg hpos_ratio] at hsmall
  set M_const : ℝ := (2 * ((K : ℝ) + 1) / Real.log 2) ^ (2 * K)
  have hM_nn : 0 ≤ M_const := by positivity
  have hlt_c2 : M_const * (Real.log (n : ℝ) ^ (2 * K + 1) / (n : ℝ)) < c ^ 2 := by
    calc M_const * (Real.log (n : ℝ) ^ (2 * K + 1) / (n : ℝ))
        ≤ M_const * (c ^ 2 / (M_const + 1)) := mul_le_mul_of_nonneg_left hsmall.le hM_nn
      _ < c ^ 2 := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith [sq_pos_of_pos hc_pos]
  linarith

/-! ### Linear-programming duality theorems and odd-parity lemmas (§2, §4, §5) -/

/-- **Theorem 2.1** (`thm:asymconvert`, `prelims.tex:50`): for any `n, d` with `d < n`,
`0 ≤ ε < 1 / 4`, and `f : {0, 1}ⁿ → {0, 1}`, every torus polynomial `ε`-approximating `f` has total
degree strictly greater than `d` if and only if every `Z : 2^{[n]} → ℤ` admits `γ ∈ ker M(n, d)`
with `|⟨Z + f / 2, γ⟩| > ε ‖γ‖₁` (i.e., every `Z` is good). -/
public theorem asym_torus_lb_iff {n d : ℕ} (_hd : d < n) {ε : ℝ} (hε0 : 0 ≤ ε) (_hε : ε < 1 / 4)
    (f : BooleanFunction n) :
    (∀ P : MvPolynomial (Fin n) ℝ, IsTorusPolynomialApprox P ε f → d < P.totalDegree) ↔
      ∀ Z : Finset (Fin n) → ℤ, IsGood n d ε f Z :=
  not_exists_isTorusApprox_iff n d hε0 f

/-- **Theorem 2.1** (`thm:asymconvert`, `prelims.tex:50`), degree form: `d < tdeg_ε(f)` iff every
`Z : 2^{[n]} → ℤ` is good. -/
public theorem lt_tdeg_iff_forall_isGood (n d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (f : BooleanFunction n) :
    d < tdeg ε f ↔ ∀ Z : Finset (Fin n) → ℤ, IsGood n d ε f Z :=
  lt_torusDegree_iff n d hε0 f

/-- **Lemma 4.1** (`lem:shorttolb`, `lb.tex:11`): if `γ ∈ ker M(n, d) ∩ ℤ^{2ⁿ}` has odd inner
product `⟨f, γ⟩`, then for every `Z : 2^{[n]} → ℤ` and every `ε < 1 / (2 ‖γ‖₁)`, we have
`|⟨Z + f / 2, γ⟩| > ε ‖γ‖₁`. -/
public theorem asym_dual_of_odd_int_nullvec {n d : ℕ} (f : BooleanFunction n)
    {γ : Finset (Fin n) → ℤ}
    (_hker : matM n d *ᵥ (fun T ↦ (γ T : ℝ)) = 0)
    (hodd : Odd (∑ T : Finset (Fin n), ((f (setToBitString T)).toNat : ℤ) * γ T))
    (Z : Finset (Fin n) → ℤ) {ε : ℝ}
    (hε : ε < 1 / (2 * l1Norm (fun T ↦ (γ T : ℝ)))) :
    ε * l1Norm (fun T ↦ (γ T : ℝ)) <
      |dualTarget f Z ⬝ᵥ (fun T ↦ (γ T : ℝ))| :=
  dual_witness_of_odd_int (fun T ↦ f (setToBitString T)) γ hodd Z hε

/-- **Theorem 5.1** (`thm:symconvert`, `sym_lb.tex:16`): for any `n, d : ℕ`, `0 ≤ ε < 1 / 4` (in
particular `ε < 1 / 10`), and symmetric weight profile `g : [n]* → {0, 1}`, every symmetric torus
polynomial `ε`-approximating `ofWeightProfile g` has total degree strictly greater than `d` if and
only if for every `Z : [n]* →
  ℤ` there exists `ψ ∈ ker M̂(n, d)` with `|⟨Z + g / 2, ψ⟩| > ε ‖ψ‖₁`. -/
public theorem sym_torus_lb_iff (n d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (g : Fin (n + 1) → Bool) :
    (∀ P : MvPolynomial (Fin n) ℝ, IsSymTorusPolynomialApprox P ε (ofWeightProfile g) →
        d < P.totalDegree) ↔
      ∀ Z : Fin (n + 1) → ℤ, ∃ ψ : Fin (n + 1) → ℝ,
        symMatM n d *ᵥ ψ = 0 ∧ ε * l1Norm ψ < |symDualTarget g Z ⬝ᵥ ψ| :=
  not_exists_isSymTorusApprox_iff n d hε0 g

/-- **Lemma 5.2** (`lem:symshorttolb`, `sym_lb.tex:31`): if `ψ ∈ ker M̂(n, d) ∩ ℤ^{n+1}` has odd
inner product `⟨g, ψ⟩`, then for every `Z : [n]* → ℤ` and every `ε < 1 / (2 ‖ψ‖₁)`,
`|⟨Z + g / 2, ψ⟩| > ε ‖ψ‖₁`. -/
public theorem sym_dual_of_odd_int_nullvec {n d : ℕ} (g : Fin (n + 1) → Bool)
    {ψ : Fin (n + 1) → ℤ}
    (_hker : symMatM n d *ᵥ (fun i ↦ (ψ i : ℝ)) = 0)
    (hodd : Odd (∑ i : Fin (n + 1), ((g i).toNat : ℤ) * ψ i))
    (Z : Fin (n + 1) → ℤ) {ε : ℝ}
    (hε : ε < 1 / (2 * l1Norm (fun i ↦ (ψ i : ℝ)))) :
    ε * l1Norm (fun i ↦ (ψ i : ℝ)) <
      |symDualTarget g Z ⬝ᵥ (fun i ↦ (ψ i : ℝ))| :=
  dual_witness_of_odd_int g ψ hodd Z hε

/-- **Conjecture 4** (unlabeled, `sym_lb.tex:241`): for every `n ≥ 1` and `0 ≤ d < n`, there exists
a nonzero integer vector `ψ ∈ ker M̂(n, d) ∩ ℤ^{n+1}` achieving the minimum `ℓ¹` norm among all
nonzero integer vectors in `ker M̂(n, d)` and satisfying `ψ_n = 1`. -/
@[expose]
def MinL1SymNullspaceConjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (d : ℕ), d < n →
    ∃ ψ : Fin (n + 1) → ℤ,
      symMatM n d *ᵥ (fun i ↦ (ψ i : ℝ)) = 0 ∧
      ψ ≠ 0 ∧
      ψ (Fin.last n) = 1 ∧
      ∀ φ : Fin (n + 1) → ℤ,
        symMatM n d *ᵥ (fun i ↦ (φ i : ℝ)) = 0 → φ ≠ 0 →
          l1Norm (fun i ↦ (ψ i : ℝ)) ≤ l1Norm (fun i ↦ (φ i : ℝ))

end Papers.arxiv_2607_12346
