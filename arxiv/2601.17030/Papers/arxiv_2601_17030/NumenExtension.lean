module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell C. Siegel, "The Hydra Map and Numen
   Formalisms for Collatz-Type Problems", arXiv:2601.17030 (v4),
   https://arxiv.org/abs/2601.17030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2601_17030.HydraDefs
public import Papers.arxiv_2601_17030.PAdicRing

import all Papers.arxiv_2601_17030.HydraDefs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Section 6: `p`-Adic Extension, Measurability, Continuity, and Uniqueness of the Numen

Formalizes Lemma `lem:extension and measurability of X_H` and Remark L1265–1273 from Section 6 of
Maxwell C. Siegel, *The Hydra Map and Numen Formalisms for Collatz-Type Problems*
(`arXiv:2601.17030v4`), together with repaired statements and concrete counterexamples for two
statement discrepancies in Section 6.

## Main declarations

- `numenNatFrom`, `numenApproxFrom`, `numenApprox`, `NumenConverges`, `numenExt`: initial-value
  numens on $\mathbb{N}$ (Remark L1265–1273), truncations $X_H([\mathfrak{z}]_{p^n}) \in L$, and
  limiting extension $X_H : \mathbb{Z}_p \to L$ (eq. 1220).
- `digitWord`, `numenApprox_eq_sum`, `digit_eq_digit_zero_shift_iterate`: base-$p$ digit-series
  expansion and shift-iterate form (eqs. 1282, 1356).
- `contractionProd`, `scalarRExt`, `scalarNormR`, `repairedDensity`, `paperDensity`: contraction
  parameter $\rho_{H,\ell}$, scalar specializations, and repaired vs. unrepaired digit densities.
- `numenConverges_of_repairedDensity_neg`, `ae_numenConverges_of_contractionProd_lt_one`,
  `stronglyMeasurable_numenExt`, `measurable_numenExt`, `aemeasurable_numenExt`: Part I.
- `numenConverges_of_max_lt_one`, `tendstoUniformly_numenApprox_of_max_lt_one`,
  `continuous_numenExt_of_max_lt_one`: Part II uniform convergence and continuity.
- `numenExt_functionalEq`, `dense_natCast_pAdicBase`, `numenExt_unique_continuous`,
  `numenExt_unique_ae`: functional equation (eq. 1250) and continuous / a.e. uniqueness.
- `maxShiftNorm`, `norm_numenApprox_le_of_isCentered_ultra`, `norm_numenExt_le_of_isCentered_ultra`,
  `norm_numenApprox_le_of_ultra`, `ae_norm_numenExt_le_of_contractionProd_lt_one_ultra`:
  non-archimedean bounds (eq. 1259).
- `lem_extension_density_swap_counterexample`, `lem_extension_na_bound_uncentered_counterexample`:
  concrete counterexamples for eqs. (1235)–(1238) and uncentered eq. (1259).

## Source correspondence

- Lemma `lem:extension and measurability of X_H` (L1208–1264, `Hydra_Map_Formalism.tex`):
  Part I (`numenConverges_of_repairedDensity_neg`, `ae_numenConverges_of_contractionProd_lt_one`,
  `stronglyMeasurable_numenExt`), Part II (`tendstoUniformly_numenApprox_of_max_lt_one`,
  `continuous_numenExt_of_max_lt_one`), eq. (1250) and uniqueness (`numenExt_functionalEq`,
  `numenExt_unique_continuous`, `numenExt_unique_ae`), and non-archimedean bounds (eq. 1259).
- Remark L1265–1273 (`numenNatFrom`, `numenApproxFrom`): initial-value numens from $H_0$ fixed
  points.

## Formalization notes

- **Item 5a (eqs. 1235–1238, density $\limsup$/$\liminf$ swap):** Using $\limsup$ for
  $\|r_j\|_\ell \le 1$ and $\liminf$ for $\|r_j\|_\ell > 1$ (`paperDensity`) reverses the root
  test; `lem_extension_density_swap_counterexample` refutes eq. (1231) on $T_3$, and
  `numenConverges_of_repairedDensity_neg` proves the repaired version (`repairedDensity`).
- **Item 5b (eq. 1259, uncentered non-archimedean bound):** For uncentered maps, $\|X_H(0)\|_\ell$
  can exceed $\max_j \|c_j\|_\ell$, witnessed at $\ell = 3$ by
  `lem_extension_na_bound_uncentered_counterexample` (`uncenteredNAHydra`). Repaired bounds hold
  for centered maps (`norm_numenExt_le_of_isCentered_ultra`), generally with
  $\max(\|X_H(0)\|_\ell, \max_j \|c_j\|_\ell)$ (`norm_numenApprox_le_of_ultra`), and a.e. when
  $\rho_{H,\ell} < 1$ (`ae_norm_numenExt_le_of_contractionProd_lt_one_ultra`).
-/

public section

namespace Papers.arxiv_2601_17030

open Filter MeasureTheory
open PAdicBase (apprPow digit shift digitCount pAdicHaar ofDigits digitsHomeomorph toZModPow)

/-! ### Initial-Value Numens, Truncations, and Limiting Extension -/

section CoreDefs

variable {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
variable {Λ : Ideal R} {p : ℕ}

private lemma branchFin_eq (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (j : Fin p) :
    H.branchFin β j = H.branch (β.equiv.symm j) := rfl

/-- Numen `X_H : ℕ → K` determined by an initial fixed point `x₀ ∈ H.InitialValueSet`
(Remark L1265–1273), constructed via `HydraMap.numenFunctionalEqEquiv`. -/
def numenNatFrom (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (x₀ : K) (hx₀ : x₀ ∈ H.InitialValueSet) : ℕ → K :=
  ((H.numenFunctionalEqEquiv β).symm ⟨x₀, hx₀⟩).1

@[simp]
lemma numenNatFrom_zero (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (x₀ : K) (hx₀ : x₀ ∈ H.InitialValueSet) : numenNatFrom H β x₀ hx₀ 0 = x₀ :=
  H.mkFunctionalEqSol_zero β x₀

lemma numenNatFrom_mem (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (x₀ : K) (hx₀ : x₀ ∈ H.InitialValueSet) :
    numenNatFrom H β x₀ hx₀ ∈ H.FunctionalEqSolutions β :=
  ((H.numenFunctionalEqEquiv β).symm ⟨x₀, hx₀⟩).2

lemma properNumenNat_zero_mem_initialValueSet {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) : H.properNumenNat β hP 0 ∈ H.InitialValueSet :=
  (H.numenFunctionalEqEquiv β ⟨H.properNumenNat β hP, H.properNumenNat_mem β hP⟩).2

lemma properNumenNat_zero_eq_symm {H : HydraMap F R K Λ} (β : CosetEnum R Λ p) (hP : H.IsProper) :
    H.properNumenNat β hP 0 =
      (LinearEquiv.ofBijective H.oneSubZeroLinear (H.isProper_def ▸ hP)).symm (H.branch 0).shift :=
  (LinearEquiv.ofBijective H.oneSubZeroLinear (H.isProper_def ▸ hP)).injective <| by
    rw [LinearEquiv.apply_symm_apply]; exact properNumenNat_zero_mem_initialValueSet β hP

lemma properNumenNat_eq_numenNatFrom {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) (x₀ : K) (hx₀ : x₀ ∈ H.InitialValueSet) :
    H.properNumenNat β hP = numenNatFrom H β x₀ hx₀ :=
  (H.properNumenNat_unique β hP (numenNatFrom_mem H β x₀ hx₀)).symm

lemma properNumenNat_zero_of_isCentered {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) (hC : H.IsCentered) : H.properNumenNat β hP 0 = 0 := by
  rw [H.properNumenNat_eq_numenNat β hP hC, H.numenNat_zero]

variable {L : Type*} [NormedField L]

/-- The `n`-th truncation `X_H([z]_{p^n}) ∈ L` for an initial-value numen `numenNatFrom`. -/
noncomputable def numenApproxFrom (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (x₀ : K) (hx₀ : x₀ ∈ H.InitialValueSet) (ι : K →+* L) (n : ℕ) (z : PAdicBase p) : L :=
  ι (numenNatFrom H β x₀ hx₀ (apprPow n z))

/-- The `n`-th truncation `X_H([z]_{p^n}) ∈ L` for a proper Hydra map `H`. -/
noncomputable def numenApprox (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hP : H.IsProper) (ι : K →+* L) (n : ℕ) (z : PAdicBase p) : L :=
  ι (H.properNumenNat β hP (apprPow n z))

/-- Convergence predicate asserting that `lim_{n → ∞} X_H([z]_{p^n})` exists in `L`. -/
def NumenConverges (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hP : H.IsProper) (ι : K →+* L) (z : PAdicBase p) : Prop :=
  ∃ y : L, Tendsto (fun n ↦ numenApprox H β hP ι n z) atTop (nhds y)

/-- The `p`-adic extension `X_H : ℤ_p → L` defined by `lim_{n → ∞} X_H([z]_{p^n})` (eq. 1220). -/
noncomputable def numenExt (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hP : H.IsProper) (ι : K →+* L) (z : PAdicBase p) : L :=
  limUnder atTop (fun n ↦ numenApprox H β hP ι n z)

lemma tendsto_numenApprox_numenExt {H : HydraMap F R K Λ} {β : CosetEnum R Λ p}
    {hP : H.IsProper} {ι : K →+* L} {z : PAdicBase p} (hconv : NumenConverges H β hP ι z) :
    Tendsto (fun n ↦ numenApprox H β hP ι n z) atTop (nhds (numenExt H β hP ι z)) :=
  tendsto_nhds_limUnder hconv

lemma numenExt_eq_of_tendsto {H : HydraMap F R K Λ} {β : CosetEnum R Λ p}
    {hP : H.IsProper} {ι : K →+* L} {z : PAdicBase p} {y : L}
    (hy : Tendsto (fun n ↦ numenApprox H β hP ι n z) atTop (nhds y)) : numenExt H β hP ι z = y :=
  hy.limUnder_eq

private lemma continuous_comp_apprPow {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (g : ℕ → L) :
    Continuous (fun z : PAdicBase q ↦ g (apprPow n z)) := by
  let _ : TopologicalSpace (ZMod (q ^ n)) := ⊥
  have : DiscreteTopology (ZMod (q ^ n)) := ⟨rfl⟩
  have hcomp : (fun z : PAdicBase q ↦ g (apprPow n z)) =
      (fun a : ZMod (q ^ n) ↦ g a.val) ∘ toZModPow q n := by
    funext z; have : NeZero (q ^ n) := ⟨Nat.ne_of_gt (pow_pos (by omega) n)⟩
    simp only [Function.comp_apply, ← PAdicBase.toZModPow_apprPow hq n z, ZMod.val_natCast,
      Nat.mod_eq_of_lt (PAdicBase.apprPow_lt hq n z)]
  rw [hcomp]; exact continuous_of_discreteTopology.comp (PAdicBase.continuous_toZModPow q n)

lemma continuous_numenApproxFrom (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (x₀ : K) (hx₀ : x₀ ∈ H.InitialValueSet) (ι : K →+* L) (n : ℕ) :
    Continuous (numenApproxFrom H β x₀ hx₀ ι n) :=
  continuous_comp_apprPow β.two_le n fun k ↦ ι (numenNatFrom H β x₀ hx₀ k)

lemma continuous_numenApprox (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hP : H.IsProper) (ι : K →+* L) (n : ℕ) : Continuous (numenApprox H β hP ι n) :=
  continuous_comp_apprPow β.two_le n fun k ↦ ι (H.properNumenNat β hP k)

lemma numenApprox_natCast_of_lt (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hP : H.IsProper) (ι : K →+* L) {m n : ℕ} (hmn : n < p ^ m) :
    numenApprox H β hP ι m (n : PAdicBase p) = ι (H.properNumenNat β hP n) := by
  simp only [numenApprox, PAdicBase.apprPow_natCast β.two_le, Nat.mod_eq_of_lt hmn]

lemma numenConverges_natCast (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hP : H.IsProper) (ι : K →+* L) (n : ℕ) : NumenConverges H β hP ι (n : PAdicBase p) :=
  ⟨ι (H.properNumenNat β hP n), tendsto_atTop_of_eventually_const (i₀ := n) fun _ hm ↦
    numenApprox_natCast_of_lt H β hP ι <| lt_of_lt_of_le Nat.lt_two_pow_self
      ((Nat.pow_le_pow_left β.two_le n).trans (Nat.pow_le_pow_right β.zero_pos hm))⟩

lemma numenExt_natCast (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hP : H.IsProper) (ι : K →+* L) (n : ℕ) :
    numenExt H β hP ι (n : PAdicBase p) = ι (H.properNumenNat β hP n) :=
  Tendsto.limUnder_eq <| tendsto_atTop_of_eventually_const (i₀ := n) fun _ hm ↦
    numenApprox_natCast_of_lt H β hP ι <| lt_of_lt_of_le Nat.lt_two_pow_self
      ((Nat.pow_le_pow_left β.two_le n).trans (Nat.pow_le_pow_right β.zero_pos hm))

end CoreDefs

/-! ### Density of `ℕ` in `PAdicBase p` and Digit-Series Expansion -/

section DigitSeries

/-- The truncations `[z]_{p^n} : ℕ` converge to `z` in `PAdicBase p`. -/
lemma tendsto_apprPow_natCast {p : ℕ} (hp : 2 ≤ p) (z : PAdicBase p) :
    Tendsto (fun n : ℕ ↦ (apprPow n z : PAdicBase p)) atTop (nhds z) := by
  have hpi : Tendsto (fun n : ℕ ↦ digitsHomeomorph hp (apprPow n z : PAdicBase p))
      atTop (nhds (digitsHomeomorph hp z)) := by
    rw [tendsto_pi_nhds]; intro k
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn ↦ ?_
    simp only [PAdicBase.digitsHomeomorph_apply]
    apply Fin.ext
    have h1 : apprPow (k + 1) (apprPow n z : PAdicBase p) = apprPow (k + 1) z := by
      rw [PAdicBase.apprPow_natCast hp, PAdicBase.apprPow_mod_eq hp hn]
    have h0 : apprPow k (apprPow n z : PAdicBase p) = apprPow k z := by
      rw [PAdicBase.apprPow_natCast hp, PAdicBase.apprPow_mod_eq hp (Nat.le_of_succ_le hn)]
    have h2 := PAdicBase.apprPow_succ hp k (apprPow n z : PAdicBase p)
    have h3 := PAdicBase.apprPow_succ hp k z
    have hp0 : 0 < p := by omega
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp0 k) (by linarith)
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
    ((digitsHomeomorph hp).symm.continuous.tendsto _).comp hpi

/-- `ℕ` embeds densely into `PAdicBase p` for every integer base `p ≥ 2`. -/
theorem dense_natCast_pAdicBase {p : ℕ} (hp : 2 ≤ p) :
    DenseRange (Nat.cast : ℕ → PAdicBase p) := fun z ↦
  mem_closure_of_tendsto (tendsto_apprPow_natCast hp z)
    (Eventually.of_forall fun n ↦ Set.mem_range_self (apprPow n z))

/-- The length-`n` prefix `(d_0(z), …, d_{n-1}(z))` of base-`p` Hensel digits of `z ∈ ℤ_p`. -/
noncomputable def digitWord {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (z : PAdicBase p) : List (Fin p) :=
  (List.range n).map (fun k ↦ digit hp k z)

lemma digitWord_succ_cons {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (z : PAdicBase p) :
    digitWord hp (n + 1) z = digit hp 0 z :: digitWord hp n (shift hp z) := by
  simp only [digitWord, List.range_succ_eq_map, List.map_cons, List.map_map]
  exact congr_arg _ (List.map_congr_left fun _ _ ↦ by simp [Function.comp_apply])

lemma digitWord_succ_concat {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (z : PAdicBase p) :
    digitWord hp (n + 1) z = digitWord hp n z ++ [digit hp n z] := by
  simp [digitWord, List.range_succ]

/-- Shift-iterate formula for Hensel digits (eq. 1356): `d_k(z) = d_0(θ_p^[k](z))`. -/
lemma digit_eq_digit_zero_shift_iterate {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (z : PAdicBase p) :
    digit hp k z = digit hp 0 ((shift hp)^[k] z) := by
  induction k generalizing z with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ← ih (shift hp z), PAdicBase.digit_shift]

variable {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
variable {Λ : Ideal R} {p : ℕ}

private lemma multSeq_cons_apply (H : HydraMap F R K Λ) (a : R ⧸ Λ) (js : List (R ⧸ Λ)) (x : K) :
    H.multSeq (a :: js) x = (H.branch a).linear (H.multSeq js x) := by
  have h1 := H.compSeq_apply (a :: js) x
  rw [H.compSeq_cons, AffMap.mul_apply, H.compSeq_apply, AffMap.eval_def, map_add,
    H.numenList_cons, AffMap.eval_def] at h1
  exact add_right_cancel (by linear_combination h1.symm)

/-- Explicit digit-series expansion (eq. 1282) for any `X ∈ H.FunctionalEqSolutions β`. -/
theorem functionalEqSol_apprPow_eq_sum {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    {X : ℕ → K} (hX : X ∈ H.FunctionalEqSolutions β) (n : ℕ) (z : PAdicBase p) :
    X (apprPow n z) =
      H.multSeq ((digitWord β.two_le n z).map β.equiv.symm) (X 0) +
        ∑ m ∈ Finset.range n,
          H.multSeq ((digitWord β.two_le m z).map β.equiv.symm)
            (H.branchFin β (digit β.two_le m z)).shift := by
  induction n generalizing z with
  | zero => simp [digitWord, PAdicBase.apprPow_zero β.two_le]
  | succ k ih =>
    have hstep : apprPow (k + 1) z =
        p * apprPow k (shift β.two_le z) + (digit β.two_le 0 z).val := by
      have h := PAdicBase.apprPow_mul_p_add β.two_le (shift β.two_le z) (digit β.two_le 0 z) k
      rwa [PAdicBase.mul_p_add_digit_zero β.two_le z] at h
    rw [hstep, hX _ (digit β.two_le 0 z), ih (shift β.two_le z), AffMap.eval_def, map_add, map_sum,
      Finset.sum_range_succ', digitWord_succ_cons, List.map_cons, multSeq_cons_apply,
      show digitWord β.two_le 0 z = [] from rfl, List.map_nil, HydraMap.multSeq_nil,
      LinearEquiv.refl_apply]
    have hsum : ∑ m ∈ Finset.range k,
        (H.branchFin β (digit β.two_le 0 z)).linear
          (H.multSeq ((digitWord β.two_le m (shift β.two_le z)).map β.equiv.symm)
            (H.branchFin β (digit β.two_le m (shift β.two_le z))).shift) =
        ∑ m ∈ Finset.range k,
          H.multSeq ((digitWord β.two_le (m + 1) z).map β.equiv.symm)
            (H.branchFin β (digit β.two_le (m + 1) z)).shift :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [digitWord_succ_cons, List.map_cons, multSeq_cons_apply, PAdicBase.digit_shift,
          branchFin_eq]
    rw [hsum, branchFin_eq]; ring

/-- Explicit digit-series expansion (eq. 1282) for a proper Hydra map `H`. -/
theorem numenApprox_eq_sum {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) (n : ℕ) (z : PAdicBase p) :
    H.properNumenNat β hP (apprPow n z) =
      H.multSeq ((digitWord β.two_le n z).map β.equiv.symm) (H.properNumenNat β hP 0) +
        ∑ m ∈ Finset.range n,
          H.multSeq ((digitWord β.two_le m z).map β.equiv.symm)
            (H.branchFin β (digit β.two_le m z)).shift :=
  functionalEqSol_apprPow_eq_sum β (H.properNumenNat_mem β hP) n z

/-- Centered simplification of `numenApprox_eq_sum`: the initial-value term vanishes. -/
lemma numenApprox_eq_sum_of_isCentered {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) (hC : H.IsCentered) (n : ℕ) (z : PAdicBase p) :
    H.properNumenNat β hP (apprPow n z) =
      ∑ m ∈ Finset.range n,
        H.multSeq ((digitWord β.two_le m z).map β.equiv.symm)
          (H.branchFin β (digit β.two_le m z)).shift := by
  rw [numenApprox_eq_sum β hP, properNumenNat_zero_of_isCentered β hP hC, map_zero, zero_add]

/-- Telescoping increment of `X([z]_{p^n})` for any `X ∈ H.FunctionalEqSolutions β`. -/
lemma functionalEqSol_apprPow_succ_sub {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    {X : ℕ → K} (hX : X ∈ H.FunctionalEqSolutions β) (n : ℕ) (z : PAdicBase p) :
    X (apprPow (n + 1) z) - X (apprPow n z) =
      H.multSeq ((digitWord β.two_le n z).map β.equiv.symm)
        (H.branchFin β (digit β.two_le n z) (X 0) - X 0) := by
  rw [functionalEqSol_apprPow_eq_sum β hX (n + 1) z, functionalEqSol_apprPow_eq_sum β hX n z,
    Finset.sum_range_succ, digitWord_succ_concat, List.map_append, List.map_singleton,
    HydraMap.multSeq_append, LinearEquiv.trans_apply, multSeq_cons_apply, HydraMap.multSeq_nil,
    LinearEquiv.refl_apply, map_sub, AffMap.eval_def, map_add, branchFin_eq]
  ring

end DigitSeries

/-! ### Contraction Parameter, Scalar Norm Bounds, and Digit Densities -/

section ContractionAndDensity

/-- Contraction parameter `ρ_{H,ℓ} = ∏_{j=0}^{p-1} ‖r_j‖_ℓ` (eq. 1213). -/
def contractionProd {p : ℕ} (normR : Fin p → ℝ) : ℝ :=
  ∏ j : Fin p, normR j

private lemma prod_range_le_pow {f : ℕ → ℝ} {c : ℝ} {n : ℕ}
    (hf0 : ∀ k, 0 ≤ f k) (hfc : ∀ k, f k ≤ c) : ∏ k ∈ Finset.range n, f k ≤ c ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (hfc m) (hf0 m) (pow_nonneg ((hf0 0).trans (hfc 0)) m)

section ScalarBounds

variable {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
variable {Λ : Ideal R} {p : ℕ} {L : Type*} [NormedField L]

/-- Chosen scalar unit `a_j ∈ Kˣ` for the `j`-th branch of a scalar Hydra map. -/
noncomputable def scalarCoeff (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hSc : H.IsScalarHydra) (j : Fin p) : Kˣ :=
  (hSc (β.equiv.symm j)).choose

lemma scalarCoeff_spec (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hSc : H.IsScalarHydra) (j : Fin p) (x : K) :
    (H.branchFin β j).linear x = (scalarCoeff H β hSc j : K) * x :=
  (hSc (β.equiv.symm j)).choose_spec x

/-- Canonical additive extension `y ↦ ι(a_j) * y` on `L` for a scalar Hydra map. -/
noncomputable def scalarRExt (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hSc : H.IsScalarHydra) (ι : K →+* L) (j : Fin p) : L →+ L :=
  AddMonoidHom.mulLeft (ι (scalarCoeff H β hSc j : K))

/-- Canonical norm bound `‖ι(a_j)‖` in `L` for a scalar Hydra map. -/
noncomputable def scalarNormR (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hSc : H.IsScalarHydra) (ι : K →+* L) (j : Fin p) : ℝ :=
  ‖ι (scalarCoeff H β hSc j : K)‖

lemma scalarNormR_pos (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hSc : H.IsScalarHydra) (ι : K →+* L) (j : Fin p) : 0 < scalarNormR H β hSc ι j :=
  norm_pos_iff.mpr fun h0 ↦ Units.ne_zero _ (ι.injective (by rw [h0, map_zero]))

lemma scalarRExt_compat (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hSc : H.IsScalarHydra) (ι : K →+* L) (j : Fin p) (x : K) :
    scalarRExt H β hSc ι j (ι x) = ι ((H.branchFin β j).linear x) := by
  rw [scalarCoeff_spec, map_mul]; rfl

lemma scalarRExt_bound (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hSc : H.IsScalarHydra) (ι : K →+* L) (j : Fin p) (y : L) :
    ‖scalarRExt H β hSc ι j y‖ ≤ scalarNormR H β hSc ι j * ‖y‖ := by
  simp [scalarRExt, scalarNormR]

lemma normR_nonneg_of_bound {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hbound : ∀ j y, ‖rExt j y‖ ≤ normR j * ‖y‖) (j : Fin p) : 0 ≤ normR j :=
  (norm_nonneg _).trans (by simpa using hbound j 1)

lemma continuous_rExt {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hbound : ∀ j y, ‖rExt j y‖ ≤ normR j * ‖y‖) (j : Fin p) : Continuous (rExt j) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨normR j, normR_nonneg_of_bound hbound j⟩) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact hbound j (x - y)).continuous

/-- Composition of `rExt` maps along a list of digits `js : List (Fin p)`. -/
def rExtSeq (rExt : Fin p → (L →+ L)) : List (Fin p) → (L →+ L)
  | [] => AddMonoidHom.id L
  | j :: js => (rExt j).comp (rExtSeq rExt js)

private lemma rExtSeq_compat {H : HydraMap F R K Λ} (β : CosetEnum R Λ p) {ι : K →+* L}
    {rExt : Fin p → (L →+ L)}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (js : List (Fin p)) (x : K) :
    rExtSeq rExt js (ι x) = ι (H.multSeq (js.map β.equiv.symm) x) := by
  induction js with
  | nil => simp [rExtSeq]
  | cons d ds ih =>
    simp only [rExtSeq, AddMonoidHom.comp_apply, List.map_cons, multSeq_cons_apply]
    rw [ih, hcompat d, branchFin_eq]

private lemma norm_rExtSeq_le {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hbound : ∀ j y, ‖rExt j y‖ ≤ normR j * ‖y‖) (js : List (Fin p)) (y : L) :
    ‖rExtSeq rExt js y‖ ≤ (js.map normR).prod * ‖y‖ := by
  induction js with
  | nil => simp [rExtSeq]
  | cons d ds ih =>
    simp only [rExtSeq, AddMonoidHom.comp_apply, List.map_cons, List.prod_cons, mul_assoc]
    exact (hbound d _).trans (mul_le_mul_of_nonneg_left ih (normR_nonneg_of_bound hbound d))

private lemma list_prod_digitWord {q : ℕ} (hq : 2 ≤ q) (normR : Fin q → ℝ)
    (n : ℕ) (z : PAdicBase q) :
    ((digitWord hq n z).map normR).prod = ∏ k ∈ Finset.range n, normR (digit hq k z) := by
  induction n with
  | zero => simp [digitWord]
  | succ k ih =>
    rw [digitWord_succ_concat, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, Finset.prod_range_succ]

end ScalarBounds

private lemma digitCount_succ {p : ℕ} (hp : 2 ≤ p) (j : Fin p) (z : PAdicBase p) (m : ℕ) :
    digitCount hp j z (m + 1) = digitCount hp j z m + if digit hp m z = j then 1 else 0 := by
  have h1 := PAdicBase.digitCount_eq_sum hp j z (m + 1)
  rw [Finset.sum_range_succ, ← PAdicBase.digitCount_eq_sum hp j z m] at h1
  exact Nat.cast_injective (by rw [h1]; split_ifs <;> simp)

private lemma digitCount_zero {p : ℕ} (hp : 2 ≤ p) (j : Fin p) (z : PAdicBase p) :
    digitCount hp j z 0 = 0 := by
  have h := PAdicBase.digitCount_eq_sum hp j z 0
  simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_eq_zero] at h
  exact h

lemma digitCount_le {p : ℕ} (hp : 2 ≤ p) (j : Fin p) (z : PAdicBase p) (m : ℕ) :
    digitCount hp j z m ≤ m := by
  induction m with
  | zero => simp [digitCount_zero]
  | succ k ih => rw [digitCount_succ]; split_ifs <;> omega

lemma prod_normR_eq_prod_pow_digitCount {p : ℕ} (hp : 2 ≤ p) (normR : Fin p → ℝ)
    (m : ℕ) (z : PAdicBase p) :
    ∏ k ∈ Finset.range m, normR (digit hp k z) = ∏ j : Fin p, normR j ^ digitCount hp j z m := by
  induction m with
  | zero => simp [digitCount_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hsplit : ∏ j : Fin p, normR j ^ digitCount hp j z (k + 1) =
        (∏ j : Fin p, normR j ^ digitCount hp j z k) *
          ∏ j : Fin p, normR j ^ (if digit hp k z = j then 1 else 0) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [digitCount_succ, pow_add]
    rw [hsplit]; congr 1
    rw [Finset.prod_eq_single (digit hp k z)]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Repaired `(H, ℓ)`-normalized density of digit `j` in `z`: uses `liminf` when `normR j ≤ 1`
(since `log (normR j) ≤ 0`) and `limsup` when `1 < normR j` (since `log (normR j) > 0`),
correcting the swapped definition in eqs. (1235)–(1238) of the paper. -/
noncomputable def repairedDensity {p : ℕ} (hp : 2 ≤ p) (normR : Fin p → ℝ)
    (j : Fin p) (z : PAdicBase p) : ℝ :=
  if normR j ≤ 1 then liminf (fun m : ℕ ↦ (digitCount hp j z m : ℝ) / (m : ℝ)) atTop
  else limsup (fun m : ℕ ↦ (digitCount hp j z m : ℝ) / (m : ℝ)) atTop

/-- Unrepaired `(H, ℓ)`-normalized upper density from eqs. (1235)–(1238) of the paper, which swaps
`limsup` and `liminf` relative to the sign of `log (normR j)`. -/
noncomputable def paperDensity {p : ℕ} (hp : 2 ≤ p) (normR : Fin p → ℝ)
    (j : Fin p) (z : PAdicBase p) : ℝ :=
  if normR j ≤ 1 then limsup (fun m : ℕ ↦ (digitCount hp j z m : ℝ) / (m : ℝ)) atTop
  else liminf (fun m : ℕ ↦ (digitCount hp j z m : ℝ) / (m : ℝ)) atTop

private lemma isBoundedUnder_le_digitFreq {p : ℕ} (hp : 2 ≤ p) (j : Fin p) (z : PAdicBase p) :
    IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ ↦ (digitCount hp j z m : ℝ) / (m : ℝ)) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [div_le_one (Nat.cast_pos.mpr hm)]; exact_mod_cast digitCount_le hp j z m)⟩

private lemma isBoundedUnder_ge_digitFreq {p : ℕ} (hp : 2 ≤ p) (j : Fin p) (z : PAdicBase p) :
    IsBoundedUnder (· ≥ ·) atTop (fun m : ℕ ↦ (digitCount hp j z m : ℝ) / (m : ℝ)) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ by positivity)⟩

end ContractionAndDensity

/-! ### Part I (Convergence & Measurability) and Part II (Uniform Convergence & Continuity) -/

section ConvergenceAndMeasurability

/-- Root-test estimate: if `∑ j, repairedDensity j z * log (normR j) < 0`, then
`∏_{k < m} normR (d_k(z))` decays exponentially, tends to `0`, and is summable. -/
theorem tendsto_and_summable_prod_normR_of_repairedDensity_neg {p : ℕ} (hp : 2 ≤ p)
    {normR : Fin p → ℝ} (hpos : ∀ j, 0 < normR j) {z : PAdicBase p}
    (hneg : ∑ j : Fin p, repairedDensity hp normR j z * Real.log (normR j) < 0) :
    Tendsto (fun m ↦ ∏ k ∈ Finset.range m, normR (digit hp k z)) atTop (nhds 0) ∧
      Summable (fun m ↦ ∏ k ∈ Finset.range m, normR (digit hp k z)) := by
  set S : ℝ := ∑ j : Fin p, repairedDensity hp normR j z * Real.log (normR j)
  have hS_pos : 0 < -S := neg_pos.mpr hneg
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  set δ : ℝ := (-S) / (2 * (p : ℝ))
  have hδ : 0 < δ := by positivity
  have hev : ∀ j : Fin p, ∀ᶠ m : ℕ in atTop,
      (digitCount hp j z m : ℝ) / (m : ℝ) * Real.log (normR j) <
        repairedDensity hp normR j z * Real.log (normR j) + δ := fun j ↦ by
    by_cases hle : normR j ≤ 1
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exact Eventually.of_forall fun _ ↦ by simp [heq, hδ]
      · have hlog : Real.log (normR j) < 0 := Real.log_neg (hpos j) hlt
        have hδ' : 0 < δ / (-Real.log (normR j)) := div_pos hδ (neg_pos.mpr hlog)
        have hli : repairedDensity hp normR j z - δ / (-Real.log (normR j)) <
            liminf (fun m : ℕ ↦ (digitCount hp j z m : ℝ) / (m : ℝ)) atTop := by
          simp only [repairedDensity, hle, ↓reduceIte]; linarith
        filter_upwards [eventually_lt_of_lt_liminf hli (isBoundedUnder_ge_digitFreq hp j z)]
          with m hm
        have hmul := mul_lt_mul_of_neg_right hm hlog
        have hne : Real.log (normR j) ≠ 0 := ne_of_lt hlog
        have hc : (repairedDensity hp normR j z - δ / (-Real.log (normR j))) *
            Real.log (normR j) = repairedDensity hp normR j z * Real.log (normR j) + δ := by
          field_simp; ring
        linarith
    · have hlog : 0 < Real.log (normR j) := Real.log_pos (not_le.mp hle)
      have hδ' : 0 < δ / Real.log (normR j) := div_pos hδ hlog
      have hls : limsup (fun m : ℕ ↦ (digitCount hp j z m : ℝ) / (m : ℝ)) atTop <
          repairedDensity hp normR j z + δ / Real.log (normR j) := by
        simp only [repairedDensity, hle, ↓reduceIte]; linarith
      filter_upwards [eventually_lt_of_limsup_lt hls (isBoundedUnder_le_digitFreq hp j z)]
        with m hm
      have hmul := mul_lt_mul_of_pos_right hm hlog
      have hne : Real.log (normR j) ≠ 0 := ne_of_gt hlog
      have hc : (repairedDensity hp normR j z + δ / Real.log (normR j)) *
          Real.log (normR j) = repairedDensity hp normR j z * Real.log (normR j) + δ := by
        field_simp
      linarith
  set q : ℝ := Real.exp (S / 2)
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdom : ∀ᶠ m : ℕ in atTop, ∏ k ∈ Finset.range m, normR (digit hp k z) ≤ q ^ m := by
    filter_upwards [(eventually_ge_atTop 1).and (eventually_all.mpr hev)] with m ⟨hm1, hmj⟩
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hsum_lt : ∑ j : Fin p,
        (digitCount hp j z m : ℝ) / (m : ℝ) * Real.log (normR j) < S / 2 := by
      calc _ < ∑ j : Fin p, (repairedDensity hp normR j z * Real.log (normR j) + δ) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j _ ↦ hmj j
        _ = S + (p : ℝ) * δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ = S / 2 := by dsimp only [δ]; have : (p : ℝ) ≠ 0 := ne_of_gt hp_pos; field_simp; ring
    have hexp : ∏ k ∈ Finset.range m, normR (digit hp k z) =
        Real.exp (∑ j : Fin p, (digitCount hp j z m : ℝ) * Real.log (normR j)) := by
      rw [prod_normR_eq_prod_pow_digitCount hp, Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Real.exp_nat_mul, Real.exp_log (hpos j)]
    have hmul_lt : ∑ j : Fin p, (digitCount hp j z m : ℝ) * Real.log (normR j) <
        (m : ℝ) * (S / 2) := by
      have h1 := mul_lt_mul_of_pos_left hsum_lt hmpos
      rw [Finset.mul_sum] at h1
      refine lt_of_eq_of_lt (Finset.sum_congr rfl fun j _ ↦ ?_) h1
      have : (m : ℝ) ≠ 0 := ne_of_gt hmpos; field_simp
    rw [hexp, show q ^ m = Real.exp ((m : ℝ) * (S / 2)) by rw [← Real.exp_nat_mul]]
    exact le_of_lt (Real.exp_lt_exp.mpr hmul_lt)
  refine ⟨squeeze_zero' (Eventually.of_forall fun _ ↦
        Finset.prod_nonneg fun _ _ ↦ le_of_lt (hpos _)) hdom
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1),
    Summable.of_norm_bounded_eventually_nat (g := fun m ↦ q ^ m)
      (summable_geometric_of_lt_one hq0 hq1) ?_⟩
  filter_upwards [hdom] with m hm
  rwa [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ le_of_lt (hpos _))]

section CompleteField

variable {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
variable {Λ : Ideal R} {p : ℕ} {L : Type*} [NormedField L] [CompleteSpace L]

omit [CompleteSpace L] in
private lemma norm_numenApprox_succ_sub_le {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖) (m : ℕ) (z : PAdicBase p) :
    ‖numenApprox H β hP ι (m + 1) z - numenApprox H β hP ι m z‖ ≤
      (∏ k ∈ Finset.range m, normR (digit β.two_le k z)) *
        Finset.univ.sup' ⟨β.zeroFin, Finset.mem_univ _⟩
          fun j : Fin p ↦ ‖ι (H.branchFin β j (H.properNumenNat β hP 0) -
            H.properNumenNat β hP 0)‖ := by
  have hsub : numenApprox H β hP ι (m + 1) z - numenApprox H β hP ι m z =
      rExtSeq rExt (digitWord β.two_le m z) (ι (H.branchFin β (digit β.two_le m z)
        (H.properNumenNat β hP 0) - H.properNumenNat β hP 0)) := by
    simp only [numenApprox]
    rw [← map_sub, functionalEqSol_apprPow_succ_sub β (H.properNumenNat_mem β hP),
      rExtSeq_compat β hcompat]
  rw [hsub]
  refine (norm_rExtSeq_le hbound _ _).trans ?_
  rw [list_prod_digitWord β.two_le]
  exact mul_le_mul_of_nonneg_left (Finset.le_sup'
    (f := fun j : Fin p ↦ ‖ι (H.branchFin β j (H.properNumenNat β hP 0) -
      H.properNumenNat β hP 0)‖) (Finset.mem_univ _))
    (Finset.prod_nonneg fun _ _ ↦ normR_nonneg_of_bound hbound _)

private lemma numenConverges_of_summable_prod {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖) {z : PAdicBase p}
    (hsumm : Summable (fun m ↦ ∏ k ∈ Finset.range m, normR (digit β.two_le k z))) :
    NumenConverges H β hP ι z := by
  let diff : ℕ → L := fun m ↦ numenApprox H β hP ι (m + 1) z - numenApprox H β hP ι m z
  have hsum : Summable diff := Summable.of_norm_bounded (hsumm.mul_right _)
    fun m ↦ norm_numenApprox_succ_sub_le β hP hcompat hbound m z
  refine ⟨numenApprox H β hP ι 0 z + ∑' m, diff m,
    (tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat).congr fun n ↦ ?_⟩
  rw [Finset.sum_range_sub (fun m ↦ numenApprox H β hP ι m z) n]; ring

/-- Pointwise convergence (Part I, eq. 1231) under the repaired digit-density criterion. -/
theorem numenConverges_of_repairedDensity_neg {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hpos : ∀ j, 0 < normR j)
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖) {z : PAdicBase p}
    (hneg : ∑ j : Fin p, repairedDensity β.two_le normR j z * Real.log (normR j) < 0) :
    NumenConverges H β hP ι z :=
  numenConverges_of_summable_prod β hP hcompat hbound
    (tendsto_and_summable_prod_normR_of_repairedDensity_neg β.two_le hpos hneg).2

/-- When `contractionProd normR < 1`, the repaired density sum is strictly negative a.e. -/
lemma ae_repairedDensity_sum_neg_of_contractionProd_lt_one {q : ℕ} (hq : 2 ≤ q)
    {normR : Fin q → ℝ} (hpos : ∀ j, 0 < normR j) (hrho : contractionProd normR < 1) :
    ∀ᵐ z ∂(pAdicHaar hq), ∑ j : Fin q, repairedDensity hq normR j z * Real.log (normR j) < 0 := by
  filter_upwards [ae_all_iff.mpr fun j ↦ PAdicBase.ae_tendsto_digitCount_div hq j] with z hz
  have hd : ∀ j : Fin q, repairedDensity hq normR j z = (q : ℝ)⁻¹ := fun j ↦ by
    unfold repairedDensity; split_ifs
    · exact (hz j).liminf_eq
    · exact (hz j).limsup_eq
  simp_rw [hd, ← Finset.mul_sum]
  rw [← Real.log_prod fun j _ ↦ ne_of_gt (hpos j)]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
    (Real.log_neg (Finset.prod_pos fun j _ ↦ hpos j) hrho)

/-- When `contractionProd normR < 1`, `∏_{k < m} normR (d_k(z)) → 0` almost everywhere. -/
lemma ae_tendsto_prod_normR_zero_of_contractionProd_lt_one {q : ℕ} (hq : 2 ≤ q)
    {normR : Fin q → ℝ} (hpos : ∀ j, 0 < normR j) (hrho : contractionProd normR < 1) :
    ∀ᵐ z ∂(pAdicHaar hq), Tendsto (fun m ↦ ∏ k ∈ Finset.range m, normR (digit hq k z))
      atTop (nhds 0) := by
  filter_upwards [ae_repairedDensity_sum_neg_of_contractionProd_lt_one hq hpos hrho] with z hz
  exact (tendsto_and_summable_prod_normR_of_repairedDensity_neg hq hpos hz).1

/-- Part I of `lem:extension and measurability of X_H`: if `ρ_{H,ℓ} < 1`, then `X_H([z]_{p^n})`
converges for `pAdicHaar`-almost every `z ∈ ℤ_p`. -/
theorem ae_numenConverges_of_contractionProd_lt_one {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hpos : ∀ j, 0 < normR j)
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hrho : contractionProd normR < 1) :
    ∀ᵐ z ∂(pAdicHaar β.two_le), NumenConverges H β hP ι z := by
  filter_upwards [ae_repairedDensity_sum_neg_of_contractionProd_lt_one β.two_le hpos hrho]
    with z hz
  exact numenConverges_of_repairedDensity_neg β hP hpos hcompat hbound hz

/-- Strong measurability of `numenExt : ℤ_p → L` (Part I, no separability on `L` needed). -/
theorem stronglyMeasurable_numenExt (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hP : H.IsProper) (ι : K →+* L) : StronglyMeasurable (numenExt H β hP ι) := by
  have : SecondCountableTopology (PAdicBase p) :=
    PAdicBase.secondCountableTopology_of_two_le β.two_le
  exact StronglyMeasurable.limUnder (l := atTop) fun n ↦
    (continuous_numenApprox H β hP ι n).stronglyMeasurable

/-- Borel measurability of `numenExt : ℤ_p → L` (Part I). -/
theorem measurable_numenExt [MeasurableSpace L] [BorelSpace L]
    (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (hP : H.IsProper) (ι : K →+* L) :
    Measurable (numenExt H β hP ι) :=
  (stronglyMeasurable_numenExt H β hP ι).measurable

/-- Almost-everywhere measurability of `numenExt` with respect to `pAdicHaar` (Part I). -/
theorem aemeasurable_numenExt [MeasurableSpace L] [BorelSpace L]
    (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (hP : H.IsProper) (ι : K →+* L) :
    AEMeasurable (numenExt H β hP ι) (pAdicHaar β.two_le) :=
  (measurable_numenExt H β hP ι).aemeasurable

/-- Part II (pointwise convergence): if `∀ j, normR j < 1`, then `X_H([z]_{p^n})` converges at
every `z ∈ ℤ_p`. -/
theorem numenConverges_of_max_lt_one {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hmax : ∀ j : Fin p, normR j < 1) (z : PAdicBase p) : NumenConverges H β hP ι z := by
  let ρ : ℝ := Finset.univ.sup' ⟨β.zeroFin, Finset.mem_univ _⟩ normR
  have hρ0 : 0 ≤ ρ := (normR_nonneg_of_bound hbound β.zeroFin).trans
    (Finset.le_sup' normR (Finset.mem_univ β.zeroFin))
  have hρ1 : ρ < 1 := (Finset.sup'_lt_iff _).mpr fun j _ ↦ hmax j
  exact numenConverges_of_summable_prod β hP hcompat hbound <|
    Summable.of_nonneg_of_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ normR_nonneg_of_bound hbound _)
      (fun _ ↦ prod_range_le_pow (fun _ ↦ normR_nonneg_of_bound hbound _)
        fun _ ↦ Finset.le_sup' normR (Finset.mem_univ _))
      (summable_geometric_of_lt_one hρ0 hρ1)

/-- Part II of `lem:extension and measurability of X_H`: if `∀ j, normR j < 1`, then
`X_H([z]_{p^n}) → X_H(z)` uniformly on `ℤ_p`. -/
theorem tendstoUniformly_numenApprox_of_max_lt_one {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hmax : ∀ j : Fin p, normR j < 1) :
    TendstoUniformly (fun n z ↦ numenApprox H β hP ι n z) (numenExt H β hP ι) atTop := by
  let ρ : ℝ := Finset.univ.sup' ⟨β.zeroFin, Finset.mem_univ _⟩ normR
  have hρ0 : 0 ≤ ρ := (normR_nonneg_of_bound hbound β.zeroFin).trans
    (Finset.le_sup' normR (Finset.mem_univ β.zeroFin))
  have hρ1 : ρ < 1 := (Finset.sup'_lt_iff _).mpr fun j _ ↦ hmax j
  let C : ℝ := Finset.univ.sup' ⟨β.zeroFin, Finset.mem_univ _⟩ fun j : Fin p ↦
    ‖ι (H.branchFin β j (H.properNumenNat β hP 0) - H.properNumenNat β hP 0)‖
  have hC0 : 0 ≤ C := (norm_nonneg _).trans
    (Finset.le_sup' (f := fun j : Fin p ↦ ‖ι (H.branchFin β j (H.properNumenNat β hP 0) -
      H.properNumenNat β hP 0)‖) (Finset.mem_univ β.zeroFin))
  have htail : ∀ (n : ℕ) (z : PAdicBase p),
      ‖numenExt H β hP ι z - numenApprox H β hP ι n z‖ ≤ C * ρ ^ n / (1 - ρ) := fun n z ↦ by
    refine le_of_tendsto ((tendsto_numenApprox_numenExt
      (numenConverges_of_max_lt_one β hP hcompat hbound hmax z)).sub tendsto_const_nhds).norm ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    have htel : numenApprox H β hP ι (n + k) z - numenApprox H β hP ι n z =
        ∑ m ∈ Finset.range k,
          (numenApprox H β hP ι (n + m + 1) z - numenApprox H β hP ι (n + m) z) := by
      simpa [add_assoc] using (Finset.sum_range_sub (fun m ↦ numenApprox H β hP ι (n + m) z) k).symm
    rw [htel]
    calc _ ≤ ∑ m ∈ Finset.range k,
            ‖numenApprox H β hP ι (n + m + 1) z - numenApprox H β hP ι (n + m) z‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range k, ρ ^ (n + m) * C := Finset.sum_le_sum fun m _ ↦
          (norm_numenApprox_succ_sub_le β hP hcompat hbound (n + m) z).trans
            (mul_le_mul_of_nonneg_right (prod_range_le_pow (fun _ ↦ normR_nonneg_of_bound hbound _)
              fun _ ↦ Finset.le_sup' normR (Finset.mem_univ _)) hC0)
      _ = C * ρ ^ n * ∑ m ∈ Finset.range k, ρ ^ m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_add]; ring
      _ ≤ C * ρ ^ n * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left (by
          have h := (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum (Finset.range k)
            fun m _ ↦ pow_nonneg hρ0 m
          rwa [tsum_geometric_of_lt_one hρ0 hρ1] at h) (mul_nonneg hC0 (pow_nonneg hρ0 n))
      _ = C * ρ ^ n / (1 - ρ) := by rw [div_eq_mul_inv]
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have hlim : Tendsto (fun n ↦ C * ρ ^ n / (1 - ρ)) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C).div_const (1 - ρ)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn z
  rw [dist_eq_norm]; exact (htail n z).trans_lt hn

/-- Part II (continuity): if `∀ j, normR j < 1`, then `numenExt : ℤ_p → L` is continuous. -/
theorem continuous_numenExt_of_max_lt_one {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hmax : ∀ j : Fin p, normR j < 1) : Continuous (numenExt H β hP ι) :=
  (tendstoUniformly_numenApprox_of_max_lt_one β hP hcompat hbound hmax).continuous
    (Eventually.of_forall (continuous_numenApprox H β hP ι)).frequently

end CompleteField

end ConvergenceAndMeasurability

/-! ### Functional Equation and Uniqueness (Continuous and Almost-Everywhere) -/

section FunctionalEqAndUniqueness

variable {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
variable {Λ : Ideal R} {p : ℕ} {L : Type*} [NormedField L]

/-- Functional equation (eq. 1250) and convergence propagation for a proper Hydra map `H`. -/
theorem numenExt_functionalEq {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    {z : PAdicBase p} (hconv : NumenConverges H β hP ι z) (j : Fin p) :
    NumenConverges H β hP ι ((p : PAdicBase p) * z + (j.val : PAdicBase p)) ∧
      numenExt H β hP ι ((p : PAdicBase p) * z + (j.val : PAdicBase p)) =
        rExt j (numenExt H β hP ι z) + ι (H.branchFin β j).shift := by
  have hstep : ∀ n, numenApprox H β hP ι (n + 1) ((p : PAdicBase p) * z + (j.val : PAdicBase p)) =
      rExt j (numenApprox H β hP ι n z) + ι (H.branchFin β j).shift := fun n ↦ by
    simp only [numenApprox, PAdicBase.apprPow_mul_p_add β.two_le, H.properNumenNat_mul_add β hP,
      AffMap.eval_def, map_add, hcompat]
  have ht1 : Tendsto (fun n ↦ rExt j (numenApprox H β hP ι n z) + ι (H.branchFin β j).shift)
      atTop (nhds (rExt j (numenExt H β hP ι z) + ι (H.branchFin β j).shift)) :=
    ((continuous_rExt hbound j).continuousAt.tendsto.comp
      (tendsto_numenApprox_numenExt hconv)).add tendsto_const_nhds
  have ht2 := (tendsto_add_atTop_iff_nat 1 (f := fun n ↦
      numenApprox H β hP ι n ((p : PAdicBase p) * z + (j.val : PAdicBase p)))).mp
    (ht1.congr fun n ↦ (hstep n).symm)
  exact ⟨⟨_, ht2⟩, ht2.limUnder_eq⟩

/-- Uniqueness on `ℕ` in `L` for solutions of `f(p n + j) = rExt j (f n) + ι c_j` at `0`. -/
lemma numenNat_unique_in_L {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x)) {f : ℕ → L}
    (hfeq : ∀ (n : ℕ) (j : Fin p), f (p * n + j.val) = rExt j (f n) + ι (H.branchFin β j).shift)
    (h0 : f 0 = ι (H.properNumenNat β hP 0)) : ∀ n : ℕ, f n = ι (H.properNumenNat β hP n) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h0
    · let j : Fin p := ⟨n % p, Nat.mod_lt _ β.zero_pos⟩
      rw [← Nat.div_add_mod n p]; change f (p * (n / p) + j.val) = _
      rw [hfeq (n / p) j, ih (n / p) (Nat.div_lt_self hn (by have := β.two_le; omega)),
        hcompat, H.properNumenNat_mul_add β hP (n / p) j, AffMap.eval_def, map_add]

/-- Part II uniqueness: under `∀ j, normR j < 1`, `numenExt` is the unique continuous function
`f : ℤ_p → L` satisfying `f(p z + j) = rExt j (f z) + ι c_j` everywhere. -/
theorem numenExt_unique_continuous [CompleteSpace L] {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hmax : ∀ j : Fin p, normR j < 1) {f : PAdicBase p → L} (hf_cont : Continuous f)
    (hfeq : ∀ (z : PAdicBase p) (j : Fin p),
      f ((p : PAdicBase p) * z + (j.val : PAdicBase p)) =
        rExt j (f z) + ι (H.branchFin β j).shift) : f = numenExt H β hP ι := by
  have hf0 : f 0 = ι (H.properNumenNat β hP 0) := by
    have h1 : f 0 = rExt β.zeroFin (f 0) + ι (H.branchFin β β.zeroFin).shift := by
      simpa [CosetEnum.zeroFin_val] using hfeq 0 β.zeroFin
    have h2 : ι (H.properNumenNat β hP 0) =
        rExt β.zeroFin (ι (H.properNumenNat β hP 0)) + ι (H.branchFin β β.zeroFin).shift := by
      have hm := H.properNumenNat_mul_add β hP 0 β.zeroFin
      simp only [CosetEnum.zeroFin_val, mul_zero, add_zero, AffMap.eval_def] at hm
      rw [hcompat, ← map_add, ← hm]
    have hd : f 0 - ι (H.properNumenNat β hP 0) =
        rExt β.zeroFin (f 0 - ι (H.properNumenNat β hP 0)) := by
      rw [map_sub]; linear_combination h1 - h2
    have hle : ‖f 0 - ι (H.properNumenNat β hP 0)‖ ≤
        normR β.zeroFin * ‖f 0 - ι (H.properNumenNat β hP 0)‖ := by
      conv_lhs => rw [hd]
      exact hbound β.zeroFin _
    have hlt := hmax β.zeroFin
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (by nlinarith [norm_nonneg (f 0 - ι (H.properNumenNat β hP 0))]))
  have hnat := numenNat_unique_in_L β hP hcompat (f := fun n : ℕ ↦ f (n : PAdicBase p))
    (fun n j ↦ by simpa [Nat.cast_add, Nat.cast_mul] using hfeq (n : PAdicBase p) j)
    (by simpa using hf0)
  exact hf_cont.ext_on (dense_natCast_pAdicBase β.two_le)
    (continuous_numenExt_of_max_lt_one β hP hcompat hbound hmax)
    (by rintro _ ⟨n, rfl⟩; rw [hnat n, numenExt_natCast])

/-- Contraction uniqueness a.e.: under `contractionProd normR < 1`, any two `AEStronglyMeasurable`
functions satisfying the same affine functional equation a.e. agree `pAdicHaar`-a.e. -/
theorem ae_eq_of_functionalEq_ae {q : ℕ} (hq : 2 ≤ q)
    {rExt : Fin q → (L →+ L)} {normR : Fin q → ℝ} {c : Fin q → L}
    (hpos : ∀ j, 0 < normR j) (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hrho : contractionProd normR < 1) {f g : PAdicBase q → L}
    (hf : AEStronglyMeasurable f (pAdicHaar hq)) (hg : AEStronglyMeasurable g (pAdicHaar hq))
    (hfeq : ∀ j : Fin q, ∀ᵐ z ∂(pAdicHaar hq),
      f ((q : PAdicBase q) * z + (j.val : PAdicBase q)) = rExt j (f z) + c j)
    (hgeq : ∀ j : Fin q, ∀ᵐ z ∂(pAdicHaar hq),
      g ((q : PAdicBase q) * z + (j.val : PAdicBase q)) = rExt j (g z) + c j) :
    f =ᵐ[pAdicHaar hq] g := by
  let μ := pAdicHaar hq
  have hmp := PAdicBase.measurePreserving_shift hq
  let h : PAdicBase q → L := fun z ↦ f z - g z
  let Pprod : ℕ → PAdicBase q → ℝ := fun n z ↦ ∏ k ∈ Finset.range n, normR (digit hq k z)
  have hstep : ∀ᵐ z ∂μ, h z = rExt (digit hq 0 z) (h (shift hq z)) := by
    have hall : ∀ᵐ z ∂μ, ∀ j : Fin q,
        h ((q : PAdicBase q) * z + (j.val : PAdicBase q)) = rExt j (h z) :=
      ae_all_iff.mpr fun j ↦ by
        filter_upwards [hfeq j, hgeq j] with z hfz hgz; simp only [h, hfz, hgz, map_sub]; ring
    filter_upwards [hmp.quasiMeasurePreserving.ae hall] with z hz
    have h1 := hz (digit hq 0 z); rwa [PAdicBase.mul_p_add_digit_zero hq z] at h1
  have hiter : ∀ᵐ z ∂μ, ∀ n : ℕ, ‖h z‖ ≤ Pprod n z * ‖h ((shift hq)^[n] z)‖ := by
    have hsk : ∀ᵐ z ∂μ, ∀ k : ℕ,
        h ((shift hq)^[k] z) = rExt (digit hq k z) (h ((shift hq)^[k + 1] z)) :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [(hmp.iterate k).quasiMeasurePreserving.ae hstep] with z hz
        rw [← digit_eq_digit_zero_shift_iterate hq k z,
          ← Function.iterate_succ_apply' (shift hq) k z] at hz
        exact hz
    filter_upwards [hsk] with z hz n
    induction n with
    | zero => simp [Pprod]
    | succ m ih =>
      simp only [Pprod, Finset.prod_range_succ, mul_assoc] at ih ⊢
      exact ih.trans (mul_le_mul_of_nonneg_left (by rw [hz m]; exact hbound _ _)
        (Finset.prod_nonneg fun _ _ ↦ le_of_lt (hpos _)))
  have hu_sm := (hf.sub hg).norm
  let u : PAdicBase q → ℝ := hu_sm.mk (fun z ↦ ‖h z‖)
  have hu_meas : Measurable u := hu_sm.stronglyMeasurable_mk.measurable
  have hu_ae : (fun z ↦ ‖h z‖) =ᵐ[μ] u := hu_sm.ae_eq_mk
  have hu_iter : ∀ᵐ z ∂μ, ∀ n : ℕ, u z ≤ Pprod n z * u ((shift hq)^[n] z) := by
    have hus := ae_all_iff.mpr fun n ↦ (hmp.iterate n).quasiMeasurePreserving.ae hu_ae
    filter_upwards [hiter, hu_ae, hus] with z hni hu0 huN n
    rw [← hu0, ← huN n]; exact hni n
  have hprod_zero := ae_tendsto_prod_normR_zero_of_contractionProd_lt_one hq hpos hrho
  have hmeas_prod : ∀ n, Measurable (Pprod n) := fun n ↦ Finset.measurable_prod _ fun k _ ↦
    (measurable_of_countable _).comp (PAdicBase.continuous_digit hq k).measurable
  have hpos_null : ∀ ε : ℝ, 0 < ε → μ {z | ε < u z} = 0 := fun ε hε ↦ by
    have hle_M : ∀ M : ℝ, 0 < M → μ {z | ε < u z} ≤ μ {z | M < u z} := fun M hM ↦ by
      let Q : ℕ → Set (PAdicBase q) := fun N ↦ ⋃ n ≥ N, {z | ε / M < Pprod n z}
      have hQ_inter : μ (⋂ N, Q N) = 0 := by
        refine measure_mono_null (t := {z | ¬ Tendsto (fun n ↦ Pprod n z) atTop (nhds 0)})
          (fun z hz ht ↦ ?_) hprod_zero
        obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (div_pos hε hM)))
        have hzN := Set.mem_iInter.mp hz N
        simp only [Q, Set.mem_iUnion, Set.mem_ofPred_eq] at hzN
        obtain ⟨n, hn, hlt⟩ := hzN
        exact not_lt_of_ge (le_of_lt (hN n hn)) hlt
      have hQ_lim : Tendsto (fun N ↦ μ (Q N)) atTop (nhds 0) := by
        rw [← hQ_inter]
        exact tendsto_measure_iInter_atTop
          (fun N ↦ (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
            measurableSet_lt measurable_const (hmeas_prod n)).nullMeasurableSet)
          (fun a b hab z hz ↦ by
            simp only [Q, Set.mem_iUnion] at hz ⊢
            obtain ⟨n, hn, hp⟩ := hz; exact ⟨n, le_trans hab hn, hp⟩)
          ⟨0, measure_ne_top μ _⟩
      have hstep_N : ∀ N : ℕ, μ {z | ε < u z} ≤ μ (Q N) + μ {z | M < u z} := fun N ↦ by
        let Bad := {z | ¬ (u z ≤ Pprod N z * u ((shift hq)^[N] z))}
        have hsub : {z | ε < u z} ⊆ Bad ∪ Q N ∪ ((shift hq)^[N]) ⁻¹' {z | M < u z} := by
          intro z hzu
          by_cases hbad : u z ≤ Pprod N z * u ((shift hq)^[N] z)
          · by_cases hP : ε / M < Pprod N z
            · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨N, le_rfl, hP⟩))
            · right; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; rw [not_lt] at hP
              by_contra hleM; rw [not_lt] at hleM
              have hnn : 0 ≤ Pprod N z := Finset.prod_nonneg fun _ _ ↦ le_of_lt (hpos _)
              have h1 : Pprod N z * u ((shift hq)^[N] z) ≤ ε := by
                rcases le_or_gt 0 (u ((shift hq)^[N] z)) with hunn | huneg
                · exact (mul_le_mul hP hleM hunn (le_of_lt (div_pos hε hM))).trans_eq
                    (div_mul_cancel₀ ε (ne_of_gt hM))
                · exact (mul_nonpos_of_nonneg_of_nonpos hnn (le_of_lt huneg)).trans (le_of_lt hε)
              exact not_lt_of_ge (hbad.trans h1) hzu
          · exact Or.inl (Or.inl hbad)
        have hbad0 : μ Bad = 0 := hu_iter.mono fun _ h ↦ h N
        have hpre : μ (((shift hq)^[N]) ⁻¹' {z | M < u z}) = μ {z | M < u z} :=
          (hmp.iterate N).measure_preimage
            (measurableSet_lt measurable_const hu_meas).nullMeasurableSet
        calc μ {z | ε < u z}
            ≤ μ (Bad ∪ Q N) + μ (((shift hq)^[N]) ⁻¹' {z | M < u z}) :=
              (measure_mono hsub).trans (measure_union_le _ _)
          _ ≤ μ Bad + μ (Q N) + μ {z | M < u z} := by
              rw [hpre]; exact add_le_add (measure_union_le _ _) le_rfl
          _ = μ (Q N) + μ {z | M < u z} := by rw [hbad0, zero_add]
      have hlim_rhs := hQ_lim.add (tendsto_const_nhds (x := μ {z | M < u z}))
      rw [zero_add] at hlim_rhs
      exact ge_of_tendsto hlim_rhs (Eventually.of_forall hstep_N)
    let B : ℕ → Set (PAdicBase q) := fun m ↦ {z | (m : ℝ) + 1 < u z}
    have hB_inter : ⋂ m : ℕ, B m = ∅ := by
      ext z; simp only [B, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_lt]
      obtain ⟨m, hm⟩ := exists_nat_gt (u z); exact ⟨m, by linarith⟩
    have hB_lim : Tendsto (fun m ↦ μ (B m)) atTop (nhds 0) := by
      have ht := tendsto_measure_iInter_atTop (s := B)
        (fun _ ↦ (measurableSet_lt measurable_const hu_meas).nullMeasurableSet)
        (fun a b hab z hz ↦ by
          simp only [B, Set.mem_ofPred_eq] at hz ⊢
          have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; linarith)
        ⟨0, measure_ne_top μ _⟩
      rwa [hB_inter, measure_empty] at ht
    exact le_antisymm (ge_of_tendsto hB_lim (Eventually.of_forall fun m ↦
      hle_M ((m : ℝ) + 1) (by positivity))) bot_le
  have hnull : μ {z | 0 < u z} = 0 :=
    measure_mono_null (t := ⋃ k : ℕ, {z | ((k : ℝ) + 1)⁻¹ < u z}) (fun z hz ↦ by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (Set.mem_ofPred_eq.mp hz)
      exact Set.mem_iUnion.mpr ⟨k, by simpa [one_div] using hk⟩)
      (measure_iUnion_null fun k ↦ hpos_null _ (by positivity))
  have hu0 : ∀ᵐ z ∂μ, u z ≤ 0 := by
    change μ {z | ¬ u z ≤ 0} = 0; simpa only [not_le] using hnull
  filter_upwards [hu_ae, hu0] with z huz hle0
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (huz ▸ hle0) (norm_nonneg _)))

/-- Part I uniqueness: under `contractionProd normR < 1`, `numenExt` is the unique
`AEStronglyMeasurable` solution (up to `pAdicHaar`-a.e. equality) to the functional equation. -/
theorem numenExt_unique_ae [CompleteSpace L] {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hpos : ∀ j, 0 < normR j)
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hrho : contractionProd normR < 1) {f : PAdicBase p → L}
    (hf : AEStronglyMeasurable f (pAdicHaar β.two_le))
    (hfeq : ∀ j : Fin p, ∀ᵐ z ∂(pAdicHaar β.two_le),
      f ((p : PAdicBase p) * z + (j.val : PAdicBase p)) =
        rExt j (f z) + ι (H.branchFin β j).shift) :
    f =ᵐ[pAdicHaar β.two_le] numenExt H β hP ι :=
  ae_eq_of_functionalEq_ae β.two_le hpos hbound hrho hf
    (stronglyMeasurable_numenExt H β hP ι).aestronglyMeasurable hfeq fun j ↦ by
      filter_upwards [ae_numenConverges_of_contractionProd_lt_one β hP hpos hcompat hbound hrho]
        with z hz
      exact (numenExt_functionalEq β hP hcompat hbound hz j).2

end FunctionalEqAndUniqueness

/-! ### Non-Archimedean Ultrametric Bounds (eq. 1259) -/

section NonArchimedeanBounds

variable {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
variable {Λ : Ideal R} {p : ℕ} {L : Type*} [NormedField L]

/-- Maximum `L`-norm of the branch shifts `max_{0 ≤ j < p} ‖ι(c_j)‖`. -/
noncomputable def maxShiftNorm (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (ι : K →+* L) : ℝ :=
  Finset.univ.sup' ⟨β.zeroFin, Finset.mem_univ _⟩ fun j : Fin p ↦ ‖ι (H.branchFin β j).shift‖

private lemma norm_add_le_max_ultra [IsUltrametricDist L] (x y : L) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [dist_eq_norm] using IsUltrametricDist.dist_triangle_max x 0 (-y)

private lemma norm_shiftSeries_le_maxShiftNorm [IsUltrametricDist L] {H : HydraMap F R K Λ}
    (β : CosetEnum R Λ p) {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hle : ∀ j : Fin p, normR j ≤ 1) (n : ℕ) (z : PAdicBase p) :
    ‖∑ m ∈ Finset.range n, ι (H.multSeq ((digitWord β.two_le m z).map β.equiv.symm)
      (H.branchFin β (digit β.two_le m z)).shift)‖ ≤ maxShiftNorm H β ι := by
  have hB0 : 0 ≤ maxShiftNorm H β ι := (norm_nonneg _).trans
    (Finset.le_sup' (f := fun j : Fin p ↦ ‖ι (H.branchFin β j).shift‖) (Finset.mem_univ β.zeroFin))
  induction n with
  | zero => simpa using hB0
  | succ k ih =>
    rw [Finset.sum_range_succ]
    refine (norm_add_le_max_ultra _ _).trans (max_le ih ?_)
    rw [← rExtSeq_compat β hcompat]
    refine (norm_rExtSeq_le hbound _ _).trans ?_
    rw [list_prod_digitWord β.two_le]
    have hprod : ∏ i ∈ Finset.range k, normR (digit β.two_le i z) ≤ 1 := by
      simpa using prod_range_le_pow (n := k) (c := 1)
        (fun _ ↦ normR_nonneg_of_bound hbound _) (fun _ ↦ hle _)
    have hsh_le : ‖ι (H.branchFin β (digit β.two_le k z)).shift‖ ≤ maxShiftNorm H β ι :=
      Finset.le_sup' (f := fun j : Fin p ↦ ‖ι (H.branchFin β j).shift‖) (Finset.mem_univ _)
    exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans (by linarith)

/-- Repaired non-archimedean bound (centered case): `‖X_H([z]_{p^n})‖ ≤ max_j ‖ι(c_j)‖`. -/
theorem norm_numenApprox_le_of_isCentered_ultra [IsUltrametricDist L] {H : HydraMap F R K Λ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (hC : H.IsCentered) {ι : K →+* L}
    {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hle : ∀ j : Fin p, normR j ≤ 1) (n : ℕ) (z : PAdicBase p) :
    ‖numenApprox H β hP ι n z‖ ≤ maxShiftNorm H β ι := by
  rw [numenApprox, numenApprox_eq_sum_of_isCentered β hP hC, map_sum]
  exact norm_shiftSeries_le_maxShiftNorm β hcompat hbound hle n z

/-- Repaired non-archimedean limit bound (centered case): `‖X_H(z)‖ ≤ max_j ‖ι(c_j)‖`. -/
theorem norm_numenExt_le_of_isCentered_ultra [IsUltrametricDist L] {H : HydraMap F R K Λ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) (hC : H.IsCentered) {ι : K →+* L}
    {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hle : ∀ j : Fin p, normR j ≤ 1) {z : PAdicBase p} (hconv : NumenConverges H β hP ι z) :
    ‖numenExt H β hP ι z‖ ≤ maxShiftNorm H β ι :=
  le_of_tendsto (tendsto_numenApprox_numenExt hconv).norm (Eventually.of_forall fun n ↦
    norm_numenApprox_le_of_isCentered_ultra β hP hC hcompat hbound hle n z)

/-- General proper non-archimedean bound (without centeredness):
`‖X_H([z]_{p^n})‖ ≤ max ‖ι(X_H(0))‖ (max_j ‖ι(c_j)‖)` for all `n, z`. -/
theorem norm_numenApprox_le_of_ultra [IsUltrametricDist L] {H : HydraMap F R K Λ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) {ι : K →+* L}
    {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hle : ∀ j : Fin p, normR j ≤ 1) (n : ℕ) (z : PAdicBase p) :
    ‖numenApprox H β hP ι n z‖ ≤ max ‖ι (H.properNumenNat β hP 0)‖ (maxShiftNorm H β ι) := by
  rw [numenApprox, numenApprox_eq_sum β hP, map_add, map_sum]
  refine (norm_add_le_max_ultra _ _).trans (max_le_max ?_
    (norm_shiftSeries_le_maxShiftNorm β hcompat hbound hle n z))
  rw [← rExtSeq_compat β hcompat]
  refine (norm_rExtSeq_le hbound _ _).trans ?_
  rw [list_prod_digitWord β.two_le]
  have hprod : ∏ i ∈ Finset.range n, normR (digit β.two_le i z) ≤ 1 := by
    simpa using prod_range_le_pow (n := n) (c := 1)
      (fun _ ↦ normR_nonneg_of_bound hbound _) (fun _ ↦ hle _)
  simpa using mul_le_mul_of_nonneg_right hprod (norm_nonneg _)

/-- General proper non-archimedean limit bound when `∏_{k < n} normR (d_k(z)) → 0`. -/
theorem norm_numenExt_le_of_tendsto_prod_zero_ultra [IsUltrametricDist L] {H : HydraMap F R K Λ}
    (β : CosetEnum R Λ p) (hP : H.IsProper) {ι : K →+* L}
    {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hle : ∀ j : Fin p, normR j ≤ 1) {z : PAdicBase p} (hconv : NumenConverges H β hP ι z)
    (hprod : Tendsto (fun n ↦ ∏ k ∈ Finset.range n, normR (digit β.two_le k z)) atTop (nhds 0)) :
    ‖numenExt H β hP ι z‖ ≤ maxShiftNorm H β ι := by
  let init : ℕ → L := fun n ↦
    ι (H.multSeq ((digitWord β.two_le n z).map β.equiv.symm) (H.properNumenNat β hP 0))
  have hinit0 : Tendsto init atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hprod.mul_const ‖ι (H.properNumenNat β hP 0)‖)
    dsimp only [init]; rw [← rExtSeq_compat β hcompat]
    exact (norm_rExtSeq_le hbound _ _).trans (by rw [list_prod_digitWord β.two_le])
  refine le_of_tendsto (by simpa using ((tendsto_numenApprox_numenExt hconv).sub hinit0).norm)
    (Eventually.of_forall fun n ↦ ?_)
  have heq : numenApprox H β hP ι n z - init n =
      ∑ m ∈ Finset.range n, ι (H.multSeq ((digitWord β.two_le m z).map β.equiv.symm)
        (H.branchFin β (digit β.two_le m z)).shift) := by
    simp only [numenApprox, init, numenApprox_eq_sum β hP, map_add, map_sum, add_sub_cancel_left]
  rw [heq]; exact norm_shiftSeries_le_maxShiftNorm β hcompat hbound hle n z

/-- Almost-everywhere non-archimedean bound for any proper Hydra map (even uncentered) when
`∀ j, normR j ≤ 1` and `contractionProd normR < 1`. -/
theorem ae_norm_numenExt_le_of_contractionProd_lt_one_ultra [CompleteSpace L]
    [IsUltrametricDist L] {H : HydraMap F R K Λ} (β : CosetEnum R Λ p) (hP : H.IsProper)
    {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ} (hpos : ∀ j, 0 < normR j)
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hle : ∀ j : Fin p, normR j ≤ 1) (hrho : contractionProd normR < 1) :
    ∀ᵐ z ∂(pAdicHaar β.two_le), ‖numenExt H β hP ι z‖ ≤ maxShiftNorm H β ι := by
  filter_upwards [ae_numenConverges_of_contractionProd_lt_one β hP hpos hcompat hbound hrho,
    ae_tendsto_prod_normR_zero_of_contractionProd_lt_one β.two_le hpos hrho] with z hc hp
  exact norm_numenExt_le_of_tendsto_prod_zero_ultra β hP hcompat hbound hle hc hp

end NonArchimedeanBounds

/-! ### Statement Discrepancy Counterexamples (#5a and #5b) -/

section DiscrepancyCounterexamples

private lemma twoIdeal_eq : HydraMap.twoIdeal = Ideal.span {(2 : ℤ)} := rfl

private noncomputable def swapDigitSeq (k : ℕ) : Fin 2 := by
  classical
  exact if ∃ n : ℕ, (2 * n + 1).factorial ≤ k ∧ k < (2 * n + 2).factorial then 1 else 0

private lemma swapDigitSeq_eq_one {n k : ℕ}
    (hlo : (2 * n + 1).factorial ≤ k) (hhi : k < (2 * n + 2).factorial) : swapDigitSeq k = 1 := by
  classical
  simp [swapDigitSeq, show ∃ m : ℕ, (2 * m + 1).factorial ≤ k ∧ k < (2 * m + 2).factorial from
    ⟨n, hlo, hhi⟩]

private lemma swapDigitSeq_eq_zero {n k : ℕ}
    (hlo : (2 * n).factorial ≤ k) (hhi : k < (2 * n + 1).factorial) : swapDigitSeq k = 0 := by
  classical
  have hnot : ¬ ∃ m : ℕ, (2 * m + 1).factorial ≤ k ∧ k < (2 * m + 2).factorial := by
    rintro ⟨m, hm1, hm2⟩
    rcases lt_or_ge m n with _ | _
    · have := Nat.factorial_le (show 2 * m + 2 ≤ 2 * n by omega); omega
    · have := Nat.factorial_le (show 2 * n + 1 ≤ 2 * m + 1 by omega); omega
  simp [swapDigitSeq, hnot]

private lemma digitCount_swap_add (z : PAdicBase 2) (m : ℕ) :
    digitCount le_rfl 0 z m + digitCount le_rfl 1 z m = m := by
  have hsum : (digitCount le_rfl 0 z m : ℝ) + (digitCount le_rfl 1 z m : ℝ) = (m : ℝ) := by
    rw [PAdicBase.digitCount_eq_sum le_rfl 0 z m, PAdicBase.digitCount_eq_sum le_rfl 1 z m,
      ← Finset.sum_add_distrib]
    have hpt : ∀ k ∈ Finset.range m, (if digit le_rfl k z = 0 then (1 : ℝ) else 0) +
        (if digit le_rfl k z = 1 then (1 : ℝ) else 0) = 1 := fun k _ ↦ by
      generalize digit le_rfl k z = d; fin_cases d <;> simp
    rw [Finset.sum_congr rfl hpt]; simp
  exact_mod_cast hsum

private lemma digitCount_ge_Ico {p : ℕ} (hp : 2 ≤ p) (j : Fin p) (z : PAdicBase p) {a b : ℕ}
    (h : ∀ k, a ≤ k → k < b → digit hp k z = j) : b - a ≤ digitCount hp j z b := by
  have hreal : ((b - a : ℕ) : ℝ) ≤ (digitCount hp j z b : ℝ) := by
    rw [PAdicBase.digitCount_eq_sum hp]
    calc ((b - a : ℕ) : ℝ) = ∑ _k ∈ Finset.Ico a b, (1 : ℝ) := by simp
      _ = ∑ k ∈ Finset.Ico a b, if digit hp k z = j then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_Ico] at hk; simp [h k hk.1 hk.2]
      _ ≤ ∑ k ∈ Finset.range b, if digit hp k z = j then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            fun _ _ _ ↦ by split_ifs <;> norm_num
  exact_mod_cast hreal

private lemma scalarCoeff_shortenedCollatz (j : Fin 2) :
    (scalarCoeff HydraMap.shortenedCollatz HydraMap.twoCosetEnum
      HydraMap.shortenedCollatz_isScalar j : ℚ) = if j = 0 then 1 / 2 else 3 / 2 := by
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with rfl | rfl
  · have hs := scalarCoeff_spec HydraMap.shortenedCollatz HydraMap.twoCosetEnum
      HydraMap.shortenedCollatz_isScalar 0 1
    have h0 := HydraMap.shortenedCollatz_branch_zero 1
    have h00 := HydraMap.shortenedCollatz_branch_zero 0
    rw [branchFin_eq, HydraMap.twoCosetEnum_symm_zero] at hs
    rw [AffMap.eval_def] at h0; rw [AffMap.eval_zero] at h00
    simp only [↓reduceIte]; linarith
  · have hs := scalarCoeff_spec HydraMap.shortenedCollatz HydraMap.twoCosetEnum
      HydraMap.shortenedCollatz_isScalar 1 1
    have h1 := HydraMap.shortenedCollatz_branch_one 1
    have h10 := HydraMap.shortenedCollatz_branch_one 0
    rw [branchFin_eq, HydraMap.twoCosetEnum_symm_one] at hs
    rw [AffMap.eval_def] at h1; rw [AffMap.eval_zero] at h10
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]; linarith

/-- Discrepancy Counterexample #5a: for the shortened Collatz map `T_3` (`ρ_{T_3,∞} = 3/4 < 1`)
on `ℝ`, there exists `z ∈ ℤ_2` satisfying the paper's unrepaired density inequality (eqs. 1231,
1235–1238) for which `X_{T_3}([z]_{2^n})` nevertheless diverges in `ℝ`. -/
theorem lem_extension_density_swap_counterexample :
    let normR := scalarNormR HydraMap.shortenedCollatz HydraMap.twoCosetEnum
      HydraMap.shortenedCollatz_isScalar (Rat.castHom ℝ)
    contractionProd normR < 1 ∧
      ∃ z : PAdicBase 2,
        (∑ j : Fin 2, paperDensity le_rfl normR j z * Real.log (normR j) < 0) ∧
        ¬ NumenConverges HydraMap.shortenedCollatz HydraMap.twoCosetEnum
            HydraMap.shortenedCollatz_isProper (Rat.castHom ℝ) z := by
  intro normR
  have h0 : normR 0 = 1 / 2 := by
    simp only [normR, scalarNormR, scalarCoeff_shortenedCollatz 0, ↓reduceIte]; norm_num
  have h1 : normR 1 = 3 / 2 := by
    simp only [normR, scalarNormR, scalarCoeff_shortenedCollatz 1]; norm_num
  set z : PAdicBase 2 := ofDigits swapDigitSeq
  refine ⟨by rw [contractionProd, Fin.prod_univ_two, h0, h1]; norm_num, z, ?_, ?_⟩
  · let a : ℕ → ℕ := fun n ↦ (2 * n + 1).factorial
    have ha_top : Tendsto a atTop atTop := tendsto_atTop_mono
      (fun n : ℕ ↦ le_trans (show id n ≤ 2 * n + 1 by dsimp; omega)
        (Nat.self_le_factorial (2 * n + 1))) tendsto_id
    have hcnt0 : ∀ n, a n - (2 * n).factorial ≤ digitCount le_rfl 0 z (a n) := fun n ↦
      digitCount_ge_Ico le_rfl 0 z fun k hlo hhi ↦ by
        rw [PAdicBase.digit_ofDigits]; exact swapDigitSeq_eq_zero hlo hhi
    have ht1 : Tendsto (fun n ↦ (digitCount le_rfl 1 z (a n) : ℝ) / (a n : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (tendsto_atTop_mono (f := id) (g := fun n ↦ 2 * n) (fun n ↦ by dsimp; omega) tendsto_id))
      have hcnt1 : digitCount le_rfl 1 z (a n) ≤ (2 * n).factorial := by
        have := digitCount_swap_add z (a n); have := hcnt0 n
        have := Nat.factorial_le (show 2 * n ≤ 2 * n + 1 by omega); omega
      have hpos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hm : (a n : ℝ) = ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (2 * n)
      have hf : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc (digitCount le_rfl 1 z (a n) : ℝ) / (a n : ℝ)
          ≤ ((2 * n).factorial : ℝ) / (a n : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcnt1) (le_of_lt hpos)
        _ = 1 / ((2 * n + 1 : ℕ) : ℝ) := by rw [hm]; field_simp
        _ = 1 / ((2 * n : ℕ) + 1 : ℝ) := by push_cast; rfl
    have ht0 : Tendsto (fun n ↦ (digitCount le_rfl 0 z (a n) : ℝ) / (a n : ℝ)) atTop (nhds 1) := by
      have ht0' : Tendsto (fun n ↦ (1 : ℝ) - (digitCount le_rfl 1 z (a n) : ℝ) / (a n : ℝ))
          atTop (nhds 1) := by simpa using tendsto_const_nhds.sub ht1
      refine ht0'.congr fun n ↦ ?_
      have htot : (digitCount le_rfl 0 z (a n) : ℝ) + (digitCount le_rfl 1 z (a n) : ℝ) =
          (a n : ℝ) := by exact_mod_cast digitCount_swap_add z (a n)
      have hne : (a n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp; linarith
    have hls0 : limsup (fun m : ℕ ↦ (digitCount le_rfl 0 z m : ℝ) / (m : ℝ)) atTop = 1 :=
      le_antisymm (limsup_le_of_le (isBoundedUnder_ge_digitFreq le_rfl 0 z).isCoboundedUnder_le
          (Eventually.of_forall fun m ↦ by
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp
            · rw [div_le_one (Nat.cast_pos.mpr hm)]; exact_mod_cast digitCount_le le_rfl 0 z m))
        (le_limsup_of_le (isBoundedUnder_le_digitFreq le_rfl 0 z) fun _ hb ↦
          le_of_tendsto ht0 (ha_top.eventually hb))
    have hli1 : liminf (fun m : ℕ ↦ (digitCount le_rfl 1 z m : ℝ) / (m : ℝ)) atTop = 0 :=
      le_antisymm (liminf_le_of_le (isBoundedUnder_ge_digitFreq le_rfl 1 z) fun _ hb ↦
          ge_of_tendsto ht1 (ha_top.eventually hb))
        (le_liminf_of_le (isBoundedUnder_le_digitFreq le_rfl 1 z).isCoboundedUnder_ge
          (Eventually.of_forall fun _ ↦ by positivity))
    rw [Fin.sum_univ_two, paperDensity, paperDensity, h0, h1]
    simp only [show (1 / 2 : ℝ) ≤ 1 by norm_num, show ¬ (3 / 2 : ℝ) ≤ 1 by norm_num,
      ↓reduceIte, hls0, hli1, one_mul, zero_mul, add_zero]
    exact Real.log_neg (by norm_num) (by norm_num)
  · rintro ⟨y, hy⟩
    have hdiff0 : Tendsto (fun N ↦
        numenApprox HydraMap.shortenedCollatz HydraMap.twoCosetEnum
          HydraMap.shortenedCollatz_isProper (Rat.castHom ℝ) (N + 1) z -
        numenApprox HydraMap.shortenedCollatz HydraMap.twoCosetEnum
          HydraMap.shortenedCollatz_isProper (Rat.castHom ℝ) N z) atTop (nhds 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).mpr hy).sub hy
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hdiff0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
    let n := max N₀ 2; let M := (2 * n + 1).factorial; let N := (2 * n + 2).factorial - 1
    have hMpos : 1 ≤ M := Nat.factorial_pos _
    have h6M : 6 * M ≤ (2 * n + 2).factorial := by
      rw [Nat.factorial_succ (2 * n + 1)]
      exact Nat.mul_le_mul_right M (by have := le_max_right N₀ 2; omega)
    have hN_ge : N₀ ≤ N := by
      have := le_max_left N₀ 2; have := Nat.self_le_factorial (2 * n + 1); omega
    have hdN : digit le_rfl N z = 1 := by
      rw [PAdicBase.digit_ofDigits]; exact swapDigitSeq_eq_one (n := n) (by omega) (by omega)
    have hcnt1_big : (2 * n + 2).factorial - M ≤ digitCount le_rfl 1 z (2 * n + 2).factorial :=
      digitCount_ge_Ico le_rfl 1 z fun k hlo hhi ↦ by
        rw [PAdicBase.digit_ofDigits]; exact swapDigitSeq_eq_one hlo hhi
    have hcnt0_N : digitCount le_rfl 0 z N ≤ M := by
      have hs := digitCount_succ le_rfl 0 z N
      rw [show N + 1 = (2 * n + 2).factorial by omega] at hs
      have := digitCount_swap_add z (2 * n + 2).factorial; omega
    have hcnt1_N : 4 * M ≤ digitCount le_rfl 1 z N := by have := digitCount_swap_add z N; omega
    let rExt := scalarRExt HydraMap.shortenedCollatz HydraMap.twoCosetEnum
      HydraMap.shortenedCollatz_isScalar (Rat.castHom ℝ)
    have hsub : numenApprox HydraMap.shortenedCollatz HydraMap.twoCosetEnum
            HydraMap.shortenedCollatz_isProper (Rat.castHom ℝ) (N + 1) z -
          numenApprox HydraMap.shortenedCollatz HydraMap.twoCosetEnum
            HydraMap.shortenedCollatz_isProper (Rat.castHom ℝ) N z =
        rExtSeq rExt (digitWord le_rfl N z)
          ((Rat.castHom ℝ) (HydraMap.shortenedCollatz.branchFin HydraMap.twoCosetEnum 1 0)) := by
      simp only [numenApprox]
      rw [← map_sub, functionalEqSol_apprPow_succ_sub HydraMap.twoCosetEnum
          (HydraMap.shortenedCollatz.properNumenNat_mem _ HydraMap.shortenedCollatz_isProper),
        properNumenNat_zero_of_isCentered _ _ HydraMap.shortenedCollatz_isCentered, sub_zero,
        hdN, rExtSeq_compat HydraMap.twoCosetEnum
          (scalarRExt_compat _ _ HydraMap.shortenedCollatz_isScalar _)]
    have hrExt_eval : ∀ (js : List (Fin 2)) (x : ℝ), rExtSeq rExt js x = (js.map normR).prod * x :=
      fun js x ↦ by
        induction js with
        | nil => simp [rExtSeq]
        | cons d ds ih =>
          simp only [rExtSeq, AddMonoidHom.comp_apply, ih, List.map_cons, List.prod_cons]
          have hm : rExt d ((List.map normR ds).prod * x) =
              normR d * ((List.map normR ds).prod * x) := by
            change ((Rat.castHom ℝ) (scalarCoeff HydraMap.shortenedCollatz HydraMap.twoCosetEnum
              HydraMap.shortenedCollatz_isScalar d : ℚ)) * _ = _
            have hd : d = 0 ∨ d = 1 := by fin_cases d <;> simp
            rcases hd with rfl | rfl
            · rw [scalarCoeff_shortenedCollatz 0, h0]; norm_num
            · rw [scalarCoeff_shortenedCollatz 1, h1]; norm_num
          rw [hm, mul_assoc]
    have hsh : (Rat.castHom ℝ)
        (HydraMap.shortenedCollatz.branchFin HydraMap.twoCosetEnum 1 0) = 1 / 2 := by
      rw [branchFin_eq, HydraMap.twoCosetEnum_symm_one, HydraMap.shortenedCollatz_branch_one]
      norm_num
    have hdiff_ge : (1 / 2 : ℝ) ≤
        numenApprox HydraMap.shortenedCollatz HydraMap.twoCosetEnum
            HydraMap.shortenedCollatz_isProper (Rat.castHom ℝ) (N + 1) z -
          numenApprox HydraMap.shortenedCollatz HydraMap.twoCosetEnum
            HydraMap.shortenedCollatz_isProper (Rat.castHom ℝ) N z := by
      rw [hsub, hrExt_eval, hsh, list_prod_digitWord le_rfl,
        prod_normR_eq_prod_pow_digitCount le_rfl, Fin.prod_univ_two, h0, h1]
      have hprod_ge : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ digitCount le_rfl 0 z N *
          (3 / 2 : ℝ) ^ digitCount le_rfl 1 z N := by
        calc (1 : ℝ) = (1 : ℝ) ^ M := (one_pow M).symm
          _ ≤ (81 / 32 : ℝ) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) M
          _ = (1 / 2 : ℝ) ^ M * ((3 / 2 : ℝ) ^ 4) ^ M := by rw [← mul_pow]; norm_num
          _ = (1 / 2 : ℝ) ^ M * (3 / 2 : ℝ) ^ (4 * M) := by rw [← pow_mul]
          _ ≤ _ := mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hcnt0_N)
              (pow_le_pow_right₀ (by norm_num) hcnt1_N) (by positivity) (by positivity)
      linarith
    linarith [hN₀ N hN_ge]

/-- Concrete proper, integral, uncentered `2ℤ`-Hydra map on `ℚ` with branches
`H_0(z) = (5/2)z + 1` and `H_1(z) = (3/2)z + 1/2`, used for Discrepancy Counterexample #5b. -/
noncomputable def uncenteredNAHydra : HydraMap ℚ ℤ ℚ HydraMap.twoIdeal where
  ideal_ne_bot := HydraMap.twoIdeal_ne_bot
  ideal_ne_top := HydraMap.twoIdeal_ne_top
  branch j := by
    classical
    exact if j = 0 then AffMap.ofScalar (Units.mk0 (5 / 2 : ℚ) (by norm_num)) 1
      else AffMap.ofScalar (Units.mk0 (3 / 2 : ℚ) (by norm_num)) (1 / 2)
  maps_coset j z hz := by
    classical
    rcases HydraMap.quotTwo_eq_zero_or_one j with rfl | rfl
    · have hmem : z ∈ HydraMap.twoIdeal := (Ideal.Quotient.eq_zero_iff_mem).mp hz
      rw [twoIdeal_eq, Ideal.mem_span_singleton] at hmem; rcases hmem with ⟨k, rfl⟩
      refine ⟨5 * k + 1, ?_⟩
      simp only [↓reduceIte, AffMap.ofScalar_apply, Units.val_mk0, eq_intCast]; push_cast; ring
    · have hsub : z - 1 ∈ HydraMap.twoIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hz, map_one, sub_self]
      rw [twoIdeal_eq, Ideal.mem_span_singleton] at hsub; rcases hsub with ⟨k, hk⟩
      refine ⟨3 * k + 2, ?_⟩
      simp only [HydraMap.quotTwo_one_ne_zero, ↓reduceIte, AffMap.ofScalar_apply, Units.val_mk0,
        eq_intCast]
      rw [show z = 2 * k + 1 by omega]; push_cast; ring

lemma uncenteredNAHydra_isProper : uncenteredNAHydra.IsProper := by
  rw [HydraMap.isProper_def]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨-(2 / 3 : ℚ) * y, ?_⟩⟩
  · simp only [HydraMap.oneSubZeroLinear_apply, uncenteredNAHydra, ↓reduceIte,
      AffMap.ofScalar_linear_apply, Units.val_mk0] at hxy; linarith
  · simp only [HydraMap.oneSubZeroLinear_apply, uncenteredNAHydra, ↓reduceIte,
      AffMap.ofScalar_linear_apply, Units.val_mk0]; ring

lemma uncenteredNAHydra_isIntegral : uncenteredNAHydra.IsIntegral := by
  rw [HydraMap.isIntegral_def]; intro z j
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, uncenteredNAHydra.maps_coset j z⟩
  rcases HydraMap.quotTwo_eq_zero_or_one j with rfl | rfl
  · have hw' : (w : ℚ) = (5 / 2 : ℚ) * (z : ℚ) + 1 := by simpa [uncenteredNAHydra] using hw
    have h2 : (2 : ℤ) * w = 5 * z + 2 := by
      exact_mod_cast (show ((2 * w : ℤ) : ℚ) = ((5 * z + 2 : ℤ) : ℚ) by push_cast; linarith)
    rw [Ideal.Quotient.eq_zero_iff_mem, twoIdeal_eq, Ideal.mem_span_singleton]
    exact ⟨w - 2 * z - 1, by omega⟩
  · have hw' : (w : ℚ) = (3 / 2 : ℚ) * (z : ℚ) + 1 / 2 := by
      simpa [uncenteredNAHydra, HydraMap.quotTwo_one_ne_zero] using hw
    have h2 : (2 : ℤ) * w = 3 * z + 1 := by
      exact_mod_cast (show ((2 * w : ℤ) : ℚ) = ((3 * z + 1 : ℤ) : ℚ) by push_cast; linarith)
    have hsub : z - 1 ∈ HydraMap.twoIdeal := by
      rw [twoIdeal_eq, Ideal.mem_span_singleton]; exact ⟨w - z - 1, by omega⟩
    simpa [sub_eq_zero] using (Ideal.Quotient.eq_zero_iff_mem).mpr hsub

lemma uncenteredNAHydra_isScalar : uncenteredNAHydra.IsScalarHydra := fun j ↦ by
  rcases HydraMap.quotTwo_eq_zero_or_one j with rfl | rfl
  · exact ⟨Units.mk0 (5 / 2 : ℚ) (by norm_num), fun _ ↦ by simp [uncenteredNAHydra]⟩
  · exact ⟨Units.mk0 (3 / 2 : ℚ) (by norm_num), fun _ ↦ by
      simp [uncenteredNAHydra, HydraMap.quotTwo_one_ne_zero]⟩

/-- Discrepancy Counterexample #5b: for the proper, integral, uncentered `2ℤ`-Hydra map
`uncenteredNAHydra` at the non-archimedean place `ℚ_[3]`, we have `max_j ‖r_j‖_3 = 1 ≤ 1` and
`ρ_{H,3} = 1/3 < 1`, yet at `z = 0 ∈ ℤ_2` every truncation and the limit `X_H(0) = -2/3` have
`3`-adic norm `3 > 1 = max_j ‖c_j‖_3`, refuting the uncentered eq. (1259). -/
theorem lem_extension_na_bound_uncentered_counterexample :
    let ι := Rat.castHom ℚ_[3]
    let normR := scalarNormR uncenteredNAHydra HydraMap.twoCosetEnum uncenteredNAHydra_isScalar ι
    uncenteredNAHydra.IsProper ∧ uncenteredNAHydra.IsIntegral ∧
      (∀ j : Fin 2, normR j ≤ 1) ∧ contractionProd normR < 1 ∧
      NumenConverges uncenteredNAHydra HydraMap.twoCosetEnum uncenteredNAHydra_isProper ι 0 ∧
      (∀ N : ℕ, maxShiftNorm uncenteredNAHydra HydraMap.twoCosetEnum ι <
        ‖numenApprox uncenteredNAHydra HydraMap.twoCosetEnum uncenteredNAHydra_isProper ι N 0‖) ∧
      maxShiftNorm uncenteredNAHydra HydraMap.twoCosetEnum ι <
        ‖numenExt uncenteredNAHydra HydraMap.twoCosetEnum uncenteredNAHydra_isProper ι 0‖ := by
  intro ι normR
  have hni : ∀ k : ℤ, ¬ ((3 : ℤ) ∣ k) → ‖(k : ℚ_[3])‖ = 1 := fun k hk ↦
    le_antisymm (Padic.norm_int_le_one k)
      (not_lt.mp fun hlt ↦ hk (by simpa using (Padic.norm_intCast_lt_one_iff (p := 3)).mp hlt))
  have hn2 : ‖(2 : ℚ_[3])‖ = 1 := by simpa using hni 2 (by omega)
  have hn5 : ‖(5 : ℚ_[3])‖ = 1 := by simpa using hni 5 (by omega)
  have hn3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 3)
  have hr0 : normR 0 = 1 := by
    have hs := scalarCoeff_spec uncenteredNAHydra HydraMap.twoCosetEnum
      uncenteredNAHydra_isScalar 0 1
    have hlin : (uncenteredNAHydra.branchFin HydraMap.twoCosetEnum 0).linear 1 = 5 / 2 := by
      rw [branchFin_eq, HydraMap.twoCosetEnum_symm_zero]; simp [uncenteredNAHydra]
    have hq : (scalarCoeff uncenteredNAHydra HydraMap.twoCosetEnum
        uncenteredNAHydra_isScalar 0 : ℚ) = 5 / 2 := by linarith
    simp only [normR, scalarNormR, hq, ι, map_div₀, map_ofNat, norm_div, hn5, hn2, div_one]
  have hr1 : normR 1 = (3 : ℝ)⁻¹ := by
    have hs := scalarCoeff_spec uncenteredNAHydra HydraMap.twoCosetEnum
      uncenteredNAHydra_isScalar 1 1
    have hlin : (uncenteredNAHydra.branchFin HydraMap.twoCosetEnum 1).linear 1 = 3 / 2 := by
      rw [branchFin_eq, HydraMap.twoCosetEnum_symm_one]
      simp [uncenteredNAHydra, HydraMap.quotTwo_one_ne_zero]
    have hq : (scalarCoeff uncenteredNAHydra HydraMap.twoCosetEnum
        uncenteredNAHydra_isScalar 1 : ℚ) = 3 / 2 := by linarith
    simp only [normR, scalarNormR, hq, ι, map_div₀, map_ofNat, norm_div, hn3, hn2, div_one]
  have hmax_c : maxShiftNorm uncenteredNAHydra HydraMap.twoCosetEnum ι = 1 := by
    have hc0 : ‖ι (uncenteredNAHydra.branchFin HydraMap.twoCosetEnum 0).shift‖ = 1 := by
      rw [branchFin_eq, HydraMap.twoCosetEnum_symm_zero]; simp [uncenteredNAHydra, ι]
    have hc1 : ‖ι (uncenteredNAHydra.branchFin HydraMap.twoCosetEnum 1).shift‖ = 1 := by
      rw [branchFin_eq, HydraMap.twoCosetEnum_symm_one]
      simp [uncenteredNAHydra, HydraMap.quotTwo_one_ne_zero, ι, hn2]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
      (hc0 ▸ Finset.le_sup' (f := fun j : Fin 2 ↦
        ‖ι (uncenteredNAHydra.branchFin HydraMap.twoCosetEnum j).shift‖) (Finset.mem_univ 0))
    fin_cases j
    · exact le_of_eq hc0
    · exact le_of_eq hc1
  have hbr0 : ∀ x : ℚ, uncenteredNAHydra.branch 0 x = (5 / 2 : ℚ) * x + 1 := fun _ ↦ by
    simp [uncenteredNAHydra]
  have hx0 : uncenteredNAHydra.properNumenNat HydraMap.twoCosetEnum uncenteredNAHydra_isProper 0 =
      -(2 / 3 : ℚ) := by
    have hm := properNumenNat_zero_mem_initialValueSet HydraMap.twoCosetEnum
      uncenteredNAHydra_isProper
    rw [HydraMap.mem_initialValueSet_iff, hbr0] at hm; linarith
  have hnx0 : ‖ι (uncenteredNAHydra.properNumenNat HydraMap.twoCosetEnum
      uncenteredNAHydra_isProper 0)‖ = 3 := by
    rw [hx0]; simp only [ι, map_neg, map_div₀, map_ofNat, norm_neg, norm_div, hn2, hn3,
      one_div, inv_inv]
  have hconv0 : NumenConverges uncenteredNAHydra HydraMap.twoCosetEnum
      uncenteredNAHydra_isProper ι 0 := by
    simpa using numenConverges_natCast uncenteredNAHydra HydraMap.twoCosetEnum
      uncenteredNAHydra_isProper ι 0
  refine ⟨uncenteredNAHydra_isProper, uncenteredNAHydra_isIntegral,
    fun j ↦ by
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hj with rfl | rfl
      · rw [hr0]
      · rw [hr1]; norm_num,
    by rw [contractionProd, Fin.prod_univ_two, hr0, hr1]; norm_num,
    hconv0,
    fun N ↦ by
      have hap : numenApprox uncenteredNAHydra HydraMap.twoCosetEnum uncenteredNAHydra_isProper
          ι N 0 = ι (uncenteredNAHydra.properNumenNat HydraMap.twoCosetEnum
          uncenteredNAHydra_isProper 0) := by
        simpa using numenApprox_natCast_of_lt uncenteredNAHydra HydraMap.twoCosetEnum
          uncenteredNAHydra_isProper ι (pow_pos (by omega) N)
      rw [hmax_c, hap, hnx0]; norm_num,
    by
      have hext : numenExt uncenteredNAHydra HydraMap.twoCosetEnum uncenteredNAHydra_isProper ι 0 =
          ι (uncenteredNAHydra.properNumenNat HydraMap.twoCosetEnum
          uncenteredNAHydra_isProper 0) := by
        simpa using numenExt_natCast uncenteredNAHydra HydraMap.twoCosetEnum
          uncenteredNAHydra_isProper ι 0
      rw [hmax_c, hext, hnx0]; norm_num⟩

end DiscrepancyCounterexamples

end Papers.arxiv_2601_17030
