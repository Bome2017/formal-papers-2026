module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05680.BlochOperator
public import Papers.arxiv_2602_05680.FloquetJordan
public import Papers.arxiv_2602_05680.PeriodicOrbits
public import Papers.arxiv_2602_05680.PrimaryODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bloch Spectrum, Dispersion Identity, and Eigenfunction Scaling Discrepancy

Formalizes Appendix D, Equation `(4.2)`, the Section 4 Bloch
hyperbolicity sign criterion, and the Appendix D Case-1 denominator-scaling discrepancy for
`arXiv:2602.05680`, building on `BlochOperator`:

1. Order-by-order `ν`-differentiation of `L(ν) W(ν) = μ(ν) W(ν)` at `ν = 0`:
   - Order 1 (`(D-3)`): `M_0^ℂ(W_ν(0)) = -i M_1(û_z)`, solved by `W_ν(0) = i û_k`;
   - Order 2 (`(D-4)`): `μ''(0) * ⟪û_z, û_z⟫ = -2 A_k` and `μ''(0) = -2 A_k / ⟪û_z, û_z⟫`;
   - Order 2 and 3 when `A_k = 0` (`(D-5)`, `(D-6)`): `W_{νν}(0) = -2 ξ_3` and
     `W_{ννν}(0) = -6 i ξ_4`;
   - Order 4 (`(D-8)` / `(4.2)`): `μ''''(0) * ⟪û_z, û_z⟫ = 24 𝒦`,
     `μ''''(0) = 24 𝒦 / ⟪û_z, û_z⟫`, plus a gauge-invariant `ker L(0) = ℝ ∙ ξ_1` derivation;
   - Section 4 sign equivalence: `Re(μ''''(0)) * A_{kkk} < 0 ↔ 𝒦 * A_{kkk} < 0` for
     `0 < ⟪û_z, û_z⟫`.
2. Appendix D Case-1 discrepancy (`L2279–2280, L2314–2315`): scaling invariance of Bloch
   eigenvalues shows that redefining `W(z, 0) = û_z / ⟪û_z, û_z⟫` leaves `μ(ν)` unchanged and
   does not remove `⟪û_z, û_z⟫` unless `⟪û_z, û_z⟫ = 1`, demonstrated on `û(z) = 2 sin z`
   (`⟪û_z, û_z⟫ = 2 ≠ 1`).

All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 0. Complex Mixed-Partial Helpers -/

section ComplexCalculusHelpers

private lemma iteratedDeriv_ofReal_pow_zero (j m : ℕ) :
    iteratedDeriv j (fun ν : ℝ ↦ (ν : ℂ) ^ m) 0 =
      if j = m then (m.factorial : ℂ) else 0 := by
  have h1 : (fun ν : ℝ ↦ (ν : ℂ) ^ m) = fun ν : ℝ ↦ ((ν ^ m : ℝ) : ℂ) :=
    funext fun ν ↦ (Complex.ofReal_pow ν m).symm
  rw [h1, iteratedDeriv_ofReal_at (f := fun ν : ℝ ↦ ν ^ m) (contDiff_id.pow m).contDiffAt,
    iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

private lemma contDiffOn_partialFst_iterate_gen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n m : ℕ} :
    ∀ k : ℕ, ∀ {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → E},
      IsOpen Ω → ContDiffOn ℝ m F Ω → n + k ≤ m → ContDiffOn ℝ n (partialFst^[k] F) Ω
  | 0, _, _, _, hF, hnm => hF.of_le (by exact_mod_cast hnm)
  | k + 1, Ω, F, hΩ, hF, _ => by
    rw [Function.iterate_succ_apply']
    exact contDiffOn_partialFst (contDiffOn_partialFst_iterate_gen (n := n + 1) k hΩ hF (by omega))
      hΩ

private lemma contDiffOn_partialSnd_iterate_gen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n m : ℕ} :
    ∀ k : ℕ, ∀ {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → E},
      IsOpen Ω → ContDiffOn ℝ m F Ω → n + k ≤ m → ContDiffOn ℝ n (partialSnd^[k] F) Ω
  | 0, _, _, _, hF, hnm => hF.of_le (by exact_mod_cast hnm)
  | k + 1, Ω, F, hΩ, hF, _ => by
    rw [Function.iterate_succ_apply']
    exact contDiffOn_partialSnd (contDiffOn_partialSnd_iterate_gen (n := n + 1) k hΩ hF (by omega))
      hΩ

private lemma partialFst_iterate_uncurry_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → ℝ → E) : ∀ k : ℕ, ∀ x s : ℝ,
      partialFst^[k] (Function.uncurry u) (x, s) = iteratedDeriv k (fun x' ↦ u x' s) x
  | 0, _, _ => rfl
  | k + 1, x, s => by
    rw [Function.iterate_succ_apply', partialFst_def, iteratedDeriv_succ]
    exact congrArg (deriv · x) (funext fun x' ↦ partialFst_iterate_uncurry_gen u k x' s)

private lemma partialSnd_iterate_uncurry_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → ℝ → E) : ∀ k : ℕ, ∀ x s : ℝ,
      partialSnd^[k] (Function.uncurry u) (x, s) = iteratedDeriv k (u x) s
  | 0, _, _ => rfl
  | k + 1, x, s => by
    rw [Function.iterate_succ_apply', partialSnd_def, iteratedDeriv_succ]
    exact congrArg (deriv · s) (funext fun s' ↦ partialSnd_iterate_uncurry_gen u k x s')

private lemma partialFst_partialSnd_iterate_comm_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    ∀ (m : ℕ) {F : ℝ × ℝ → E}, ContDiffOn ℝ (m + 1 : ℕ) F Ω →
      ∀ {p : ℝ × ℝ}, p ∈ Ω → partialFst (partialSnd^[m] F) p = partialSnd^[m] (partialFst F) p
  | 0, _, _, _, _ => rfl
  | m + 1, F, hF, p, hp => by
    have hSnd := contDiffOn_partialSnd_iterate_gen (n := 2) (m := m + 2) m hΩ hF (by omega)
    have hEq : EqOn (partialFst (partialSnd^[m] F)) (partialSnd^[m] (partialFst F)) Ω :=
      fun q hq ↦ partialFst_partialSnd_iterate_comm_one hΩ m
        (hF.of_le (by exact_mod_cast Nat.le_succ (m + 1))) hq
    rw [Function.iterate_succ_apply' (f := partialSnd) m F,
      partialFst_partialSnd_eq_partialSnd_partialFst hΩ hSnd hp, partialSnd_congrOn hΩ hp hEq]
    exact (congrFun (Function.iterate_succ_apply' partialSnd m (partialFst F)) p).symm

private lemma partialFst_partialSnd_iterate_comm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    ∀ (j m : ℕ) {F : ℝ × ℝ → E}, ContDiffOn ℝ (j + m : ℕ) F Ω → ∀ {p : ℝ × ℝ}, p ∈ Ω →
      partialFst^[j] (partialSnd^[m] F) p = partialSnd^[m] (partialFst^[j] F) p
  | 0, _, _, _, _, _ => rfl
  | j + 1, m, F, hF, p, hp => by
    have hEq : EqOn (partialFst^[j] (partialSnd^[m] F)) (partialSnd^[m] (partialFst^[j] F)) Ω :=
      fun q hq ↦ partialFst_partialSnd_iterate_comm hΩ j m
        (hF.of_le (by exact_mod_cast (by omega : j + m ≤ j + 1 + m))) hq
    have hFst := contDiffOn_partialFst_iterate_gen
      (n := m + 1) (m := j + 1 + m) j hΩ hF (by omega)
    rw [Function.iterate_succ_apply', partialFst_congrOn hΩ hp hEq,
      partialFst_partialSnd_iterate_comm_one hΩ m hFst hp,
      ← Function.iterate_succ_apply' partialFst j F]

private lemma iteratedDeriv_comm_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Iν : Set ℝ} (hIν : IsOpen Iν) {W : ℝ → ℝ → E} {j m : ℕ}
    (hW : ContDiffOn ℝ (j + m : ℕ) (Function.uncurry W) (Iν ×ˢ Set.univ))
    {ν₀ : ℝ} (hν₀ : ν₀ ∈ Iν) (z : ℝ) :
    iteratedDeriv j (fun ν ↦ iteratedDeriv m (W ν) z) ν₀ =
      iteratedDeriv m (fun w ↦ iteratedDeriv j (fun ν ↦ W ν w) ν₀) z := by
  let F := Function.uncurry W
  rw [show (fun ν ↦ iteratedDeriv m (W ν) z) = fun ν ↦ partialSnd^[m] F (ν, z) from
      funext fun ν ↦ (partialSnd_iterate_uncurry_gen W m ν z).symm,
    show (fun w ↦ iteratedDeriv j (fun ν ↦ W ν w) ν₀) = fun w ↦ partialFst^[j] F (ν₀, w) from
      funext fun w ↦ (partialFst_iterate_uncurry_gen W j ν₀ w).symm,
    ← partialFst_iterate_uncurry_gen (fun ν w ↦ partialSnd^[m] F (ν, w)) j ν₀ z,
    ← partialSnd_iterate_uncurry_gen (fun ν w ↦ partialFst^[j] F (ν, w)) m ν₀ z]
  exact partialFst_partialSnd_iterate_comm (hIν.prod isOpen_univ) j m hW ⟨hν₀, Set.mem_univ z⟩

private lemma partialFst_iterate_periodic_complex {Iν : Set ℝ} (hIν : IsOpen Iν) {T : ℝ}
    {W : ℝ → ℝ → ℂ} (hper : ∀ ν ∈ Iν, Function.Periodic (W ν) T) :
    ∀ j : ℕ, ∀ {ν : ℝ}, ν ∈ Iν →
      Function.Periodic (fun z ↦ iteratedDeriv j (fun ν' ↦ W ν' z) ν) T
  | 0, ν, hν => hper ν hν
  | j + 1, ν, hν => fun z ↦ by
    have hev : (fun ν' ↦ iteratedDeriv j (fun t ↦ W t (z + T)) ν') =ᶠ[𝓝 ν]
        fun ν' ↦ iteratedDeriv j (fun t ↦ W t z) ν' :=
      Filter.eventually_of_mem (hIν.mem_nhds hν) fun ν' hν' ↦
        partialFst_iterate_periodic_complex hIν hper j hν' z
    change iteratedDeriv (j + 1) (fun t ↦ W t (z + T)) ν =
      iteratedDeriv (j + 1) (fun t ↦ W t z) ν
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]

private lemma iteratedDeriv_I_mul_pow_mul_zero {n r : ℕ} {f : ℝ → ℂ} (hf : ContDiffAt ℝ n f 0) :
    iteratedDeriv n (fun ν : ℝ ↦ (Complex.I * (ν : ℂ)) ^ r * f ν) 0 =
      if r ≤ n then (n.descFactorial r : ℂ) * Complex.I ^ r * iteratedDeriv (n - r) f 0
      else 0 := by
  have hpow : ContDiffAt ℝ n (fun ν : ℝ ↦ (Complex.I * (ν : ℂ)) ^ r) 0 :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow r).contDiffAt
  change iteratedDeriv n ((fun ν : ℝ ↦ (Complex.I * (ν : ℂ)) ^ r) * f) 0 = _
  rw [iteratedDeriv_mul hpow hf]
  have hterm : ∀ i : ℕ, (n.choose i : ℂ) *
      iteratedDeriv i (fun ν : ℝ ↦ (Complex.I * (ν : ℂ)) ^ r) 0 * iteratedDeriv (n - i) f 0 =
      if i = r then (n.descFactorial r : ℂ) * Complex.I ^ r * iteratedDeriv (n - r) f 0
      else 0 := fun i ↦ by
    rw [show (fun ν : ℝ ↦ (Complex.I * (ν : ℂ)) ^ r) = fun ν : ℝ ↦ Complex.I ^ r * (ν : ℂ) ^ r
        from funext fun ν ↦ mul_pow _ _ r,
      iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_pow_zero i r]
    split_ifs with hir
    · subst hir; rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
    · simp
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

end ComplexCalculusHelpers

/-! ### 1. Parameter Derivatives at `ν = 0`, Formula `(4.2)`, and Section 4 Sign Criterion -/

section BlochExpansion

private lemma bloch_slice_contDiff {Iν : Set ℝ} {ν : ℝ} (hν : ν ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ)) : ContDiff ℝ 4 (W ν) :=
  contDiffOn_univ.1 ((hW.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun z _ ↦ ⟨hν, Set.mem_univ z⟩)

private lemma bloch_paramDeriv_contDiff {Iν : Set ℝ} (hIν : IsOpen Iν) {ν : ℝ} (hν : ν ∈ Iν)
    {W : ℝ → ℝ → ℂ} (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    {j : ℕ} (hj : j ≤ 4) :
    ContDiff ℝ 4 (fun z ↦ iteratedDeriv j (fun ν' ↦ W ν' z) ν) := by
  have hFst : ContDiffOn ℝ 4 (partialFst^[j] (Function.uncurry W)) (Iν ×ˢ Set.univ) :=
    contDiffOn_partialFst_iterate_gen (n := 4) (m := 8) j (hIν.prod isOpen_univ) hW (by omega)
  have hEq : (fun z ↦ iteratedDeriv j (fun ν' ↦ W ν' z) ν) =
      fun z ↦ partialFst^[j] (Function.uncurry W) (ν, z) :=
    funext fun z ↦ (partialFst_iterate_uncurry_gen W j ν z).symm
  rw [hEq]
  exact contDiffOn_univ.1 (hFst.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun z _ ↦ ⟨hν, Set.mem_univ z⟩)

private lemma bloch_zDeriv_contDiffAt_param {Iν : Set ℝ} (hIν : IsOpen Iν) {ν₀ : ℝ}
    (hν₀ : ν₀ ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    {m : ℕ} (hm : m ≤ 4) (z : ℝ) :
    ContDiffAt ℝ 4 (fun ν ↦ iteratedDeriv m (W ν) z) ν₀ := by
  have hSnd : ContDiffOn ℝ 4 (partialSnd^[m] (Function.uncurry W)) (Iν ×ˢ Set.univ) :=
    contDiffOn_partialSnd_iterate_gen (n := 4) (m := 8) m (hIν.prod isOpen_univ) hW (by omega)
  have hOn : ContDiffOn ℝ 4 (fun ν ↦ partialSnd^[m] (Function.uncurry W) (ν, z)) Iν :=
    hSnd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun ν hν ↦ ⟨hν, Set.mem_univ z⟩
  rw [show (fun ν ↦ iteratedDeriv m (W ν) z) =
      fun ν ↦ partialSnd^[m] (Function.uncurry W) (ν, z) from
    funext fun ν ↦ (partialSnd_iterate_uncurry_gen W m ν z).symm]
  exact hOn.contDiffAt (hIν.mem_nhds hν₀)

private lemma blochPencilCoeff_contDiffAt_param (σ k : ℝ) (Vpp : ℝ → ℝ) {Iν : Set ℝ}
    (hIν : IsOpen Iν) {ν₀ : ℝ} (hν₀ : ν₀ ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ)) (r : ℕ) (z : ℝ) :
    ContDiffAt ℝ 4 (fun ν ↦ blochPencilCoeff σ k Vpp r (W ν) z) ν₀ := by
  have hc : ∀ m ≤ 4, ContDiffAt ℝ 4 (fun ν ↦ iteratedDeriv m (W ν) z) ν₀ := fun m hm ↦
    bloch_zDeriv_contDiffAt_param hIν hν₀ hW hm z
  have h0 := hc 0 (by omega); have h1 := hc 1 (by omega)
  simp only [iteratedDeriv_zero] at h0; simp only [iteratedDeriv_one] at h1
  match r with
  | 0 =>
    simp_rw [blochPencilCoeff_zero_apply]
    exact ((contDiffAt_const.mul (hc 4 (by omega))).add
      (contDiffAt_const.mul (hc 2 (by omega)))).add (contDiffAt_const.mul h0)
  | 1 =>
    simp_rw [blochPencilCoeff_one_apply]
    exact (contDiffAt_const.mul (hc 3 (by omega))).add (contDiffAt_const.mul h1)
  | 2 =>
    simp_rw [blochPencilCoeff_two_apply]
    exact (contDiffAt_const.mul (hc 2 (by omega))).add (contDiffAt_const.mul h0)
  | 3 =>
    simp_rw [blochPencilCoeff_three_apply]
    exact contDiffAt_const.mul h1
  | 4 =>
    simp_rw [blochPencilCoeff_four_apply]
    exact h0
  | _ + 5 =>
    simp_rw [blochPencilCoeff_add_five_apply]
    exact contDiffAt_const

private lemma blochPencilCoeff_iteratedDeriv_param (σ k : ℝ) (Vpp : ℝ → ℝ) {Iν : Set ℝ}
    (hIν : IsOpen Iν) (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    {j r : ℕ} (hj : j ≤ 4) (z : ℝ) :
    iteratedDeriv j (fun ν ↦ blochPencilCoeff σ k Vpp r (W ν) z) 0 =
      blochPencilCoeff σ k Vpp r (fun w ↦ iteratedDeriv j (fun ν ↦ W ν w) 0) z := by
  have hm_eq : ∀ m ≤ 4, iteratedDeriv j (fun ν ↦ iteratedDeriv m (W ν) z) 0 =
      iteratedDeriv m (fun w ↦ iteratedDeriv j (fun ν ↦ W ν w) 0) z := fun m hm ↦
    iteratedDeriv_comm_uncurry hIν (hW.of_le (by exact_mod_cast (by omega : j + m ≤ 8))) h0ν z
  have hcd : ∀ m ≤ 4, ContDiffAt ℝ j (fun ν ↦ iteratedDeriv m (W ν) z) 0 := fun m hm ↦
    (bloch_zDeriv_contDiffAt_param hIν h0ν hW hm z).of_le (by exact_mod_cast hj)
  have h0c := hcd 0 (by omega); have h1c := hcd 1 (by omega); have hm1 := hm_eq 1 (by omega)
  simp only [iteratedDeriv_zero] at h0c
  simp only [iteratedDeriv_one] at h1c hm1
  match r with
  | 0 =>
    simp only [blochPencilCoeff_zero_apply]
    rw [iteratedDeriv_fun_add
        ((contDiffAt_const.mul (hcd 4 (by omega))).add (contDiffAt_const.mul (hcd 2 (by omega))))
        (contDiffAt_const.mul h0c),
      iteratedDeriv_fun_add (contDiffAt_const.mul (hcd 4 (by omega)))
        (contDiffAt_const.mul (hcd 2 (by omega))),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, hm_eq 4 (by omega), hm_eq 2 (by omega)]
  | 1 =>
    simp only [blochPencilCoeff_one_apply]
    rw [iteratedDeriv_fun_add (contDiffAt_const.mul (hcd 3 (by omega)))
        (contDiffAt_const.mul h1c),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hm_eq 3 (by omega), hm1]
  | 2 =>
    simp only [blochPencilCoeff_two_apply]
    rw [iteratedDeriv_fun_add (contDiffAt_const.mul (hcd 2 (by omega)))
        (contDiffAt_const.mul h0c),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hm_eq 2 (by omega)]
  | 3 => simp only [blochPencilCoeff_three_apply]; rw [iteratedDeriv_const_mul_field, hm1]
  | 4 => simp only [blochPencilCoeff_four_apply]
  | _ + 5 => simp only [blochPencilCoeff_add_five_apply]; simp

private lemma bloch_eig_iteratedDeriv_eq {σ k : ℝ} {Vpp : ℝ → ℝ} {Iν : Set ℝ} (hIν : IsOpen Iν)
    (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    {μ : ℝ → ℂ} (hμ : ContDiffAt ℝ 4 μ 0)
    (heig : ∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp ν (W ν) z = μ ν * W ν z)
    {n : ℕ} (hn : n ≤ 4) (z : ℝ) :
    let Wj : ℕ → ℝ → ℂ := fun j w ↦ iteratedDeriv j (fun ν ↦ W ν w) 0
    (if 0 ≤ n then (n.descFactorial 0 : ℂ) * Complex.I ^ 0 *
        blochPencilCoeff σ k Vpp 0 (Wj (n - 0)) z else 0) +
      (if 1 ≤ n then (n.descFactorial 1 : ℂ) * Complex.I ^ 1 *
        blochPencilCoeff σ k Vpp 1 (Wj (n - 1)) z else 0) +
      (if 2 ≤ n then (n.descFactorial 2 : ℂ) * Complex.I ^ 2 *
        blochPencilCoeff σ k Vpp 2 (Wj (n - 2)) z else 0) +
      (if 3 ≤ n then (n.descFactorial 3 : ℂ) * Complex.I ^ 3 *
        blochPencilCoeff σ k Vpp 3 (Wj (n - 3)) z else 0) +
      (if 4 ≤ n then (n.descFactorial 4 : ℂ) * Complex.I ^ 4 *
        blochPencilCoeff σ k Vpp 4 (Wj (n - 4)) z else 0) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i μ 0 *
        iteratedDeriv (n - i) (fun ν ↦ W ν z) 0 := by
  intro Wj
  have hev : (fun ν ↦ blochOperator σ k Vpp ν (W ν) z) =ᶠ[𝓝 0] fun ν ↦
      blochPencilCoeff σ k Vpp 0 (W ν) z +
      (Complex.I * (ν : ℂ)) ^ 1 * blochPencilCoeff σ k Vpp 1 (W ν) z +
      (Complex.I * (ν : ℂ)) ^ 2 * blochPencilCoeff σ k Vpp 2 (W ν) z +
      (Complex.I * (ν : ℂ)) ^ 3 * blochPencilCoeff σ k Vpp 3 (W ν) z +
      (Complex.I * (ν : ℂ)) ^ 4 * blochPencilCoeff σ k Vpp 4 (W ν) z :=
    Filter.eventually_of_mem (hIν.mem_nhds h0ν) fun ν hν ↦ by
      simpa [pow_one] using
        blochOperator_eq_poly σ k Vpp ν (bloch_slice_contDiff hν hW).contDiffAt
  have hM : ∀ r : ℕ, ContDiffAt ℝ n (fun ν ↦ blochPencilCoeff σ k Vpp r (W ν) z) 0 := fun r ↦
    (blochPencilCoeff_contDiffAt_param σ k Vpp hIν h0ν hW r z).of_le (by exact_mod_cast hn)
  have hT : ∀ r : ℕ, ContDiffAt ℝ n
      (fun ν : ℝ ↦ (Complex.I * (ν : ℂ)) ^ r * blochPencilCoeff σ k Vpp r (W ν) z) 0 := fun r ↦
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow r).contDiffAt.mul (hM r)
  have hT0 := hT 0; simp only [pow_zero, one_mul] at hT0
  have hcalc : ∀ r : ℕ, iteratedDeriv n
      (fun ν : ℝ ↦ (Complex.I * (ν : ℂ)) ^ r * blochPencilCoeff σ k Vpp r (W ν) z) 0 =
      if r ≤ n then (n.descFactorial r : ℂ) * Complex.I ^ r *
        blochPencilCoeff σ k Vpp r (Wj (n - r)) z else 0 := fun r ↦ by
    rw [iteratedDeriv_I_mul_pow_mul_zero (hM r)]
    split_ifs with hrn
    · rw [blochPencilCoeff_iteratedDeriv_param σ k Vpp hIν h0ν hW (by omega) z]
    · rfl
  have hc0 := hcalc 0; simp only [pow_zero, one_mul] at hc0
  have hev_eig : (fun ν ↦ blochOperator σ k Vpp ν (W ν) z) =ᶠ[𝓝 0] fun ν ↦ μ ν * W ν z :=
    Filter.eventually_of_mem (hIν.mem_nhds h0ν) fun ν hν ↦ heig ν hν z
  have hn' := hev_eig.iteratedDeriv_eq n
  have hW0c : ContDiffAt ℝ n (fun ν ↦ W ν z) 0 := by
    simpa only [iteratedDeriv_zero] using
      (bloch_zDeriv_contDiffAt_param hIν h0ν hW (m := 0) (by omega) z).of_le (by exact_mod_cast hn)
  rw [hev.iteratedDeriv_eq n,
    iteratedDeriv_fun_add (((hT0.add (hT 1)).add (hT 2)).add (hT 3)) (hT 4),
    iteratedDeriv_fun_add ((hT0.add (hT 1)).add (hT 2)) (hT 3),
    iteratedDeriv_fun_add (hT0.add (hT 1)) (hT 2), iteratedDeriv_fun_add hT0 (hT 1),
    hc0, hcalc 1, hcalc 2, hcalc 3, hcalc 4,
    iteratedDeriv_fun_mul (hμ.of_le (by exact_mod_cast hn)) hW0c] at hn'
  simpa only [pow_zero] using hn'

/-- **Order-1 Bloch equation** at `ν = 0`: `M_0^ℂ(W_ν(0)) = -i M_1(û_z)`. -/
theorem bloch_order1_eq {σ k : ℝ} {Vpp : ℝ → ℝ} {Iν : Set ℝ} (hIν : IsOpen Iν)
    (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    {μ : ℝ → ℂ} (hμ : ContDiffAt ℝ 4 μ 0)
    (heig : ∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp ν (W ν) z = μ ν * W ν z)
    {û_z : ℝ → ℝ} (hW0 : ∀ z, W 0 z = (û_z z : ℂ))
    (hμ0 : μ 0 = 0) (hμ1 : deriv μ 0 = 0) (z : ℝ) :
    blochPencilCoeff σ k Vpp 0 (fun w ↦ deriv (fun ν ↦ W ν w) 0) z =
      -Complex.I * blochPencilCoeff σ k Vpp 1 (fun w ↦ (û_z w : ℂ)) z := by
  have h1 := bloch_eig_iteratedDeriv_eq hIν h0ν hW hμ heig (n := 1) (by omega) z
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_le,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self,
    iteratedDeriv_zero, iteratedDeriv_one, hμ0, hμ1, mul_zero, zero_mul, add_zero,
    Nat.descFactorial_zero, Nat.descFactorial_self, Nat.factorial_one, pow_zero, pow_one,
    le_refl, ↓reduceIte, show ¬(2 ≤ 1) by omega, show ¬(3 ≤ 1) by omega,
    show ¬(4 ≤ 1) by omega] at h1
  rw [show (fun w ↦ W 0 w) = fun w ↦ (û_z w : ℂ) from funext hW0] at h1
  linear_combination h1

/-- **`(D-3)` witness**: `W_ν(0) = i û_k` solves the Order-1 Bloch equation. -/
theorem bloch_order1_solves_paramDeriv {σ : ℝ} {V' V'' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV' : ∀ y, HasDerivAt V' (V'' y) y)
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k z)) (z : ℝ) :
    let us := smoothPeriodicSlice hk hu hper
    let uk := smoothPeriodicParamDeriv hI hk hu hper
    blochPencilCoeff σ k Vpp.1 0 (fun w ↦ Complex.I * (uk.1 w : ℂ)) z =
      -Complex.I * blochPencilCoeff σ k Vpp.1 1 (fun w ↦ ((periodicDerivOp us).1 w : ℂ)) z := by
  intro us uk
  have hsol := congrFun (congrArg Subtype.val
    (floquet_paramDeriv_solves_xi2 hI hk hu hV' hper hres hVpp)) z
  rw [Submodule.coe_neg, Pi.neg_apply] at hsol
  rw [blochPencilCoeff_const_mul, blochPencilCoeff_ofReal _ _ _ _ (by omega),
    blochPencilCoeff_ofReal _ _ _ _ (by omega), hsol]
  push_cast; ring

/-- **Order-2 Bloch equation** at `ν = 0`. -/
theorem bloch_order2_eq {σ k : ℝ} {Vpp : ℝ → ℝ} {Iν : Set ℝ} (hIν : IsOpen Iν)
    (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    {μ : ℝ → ℂ} (hμ : ContDiffAt ℝ 4 μ 0)
    (heig : ∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp ν (W ν) z = μ ν * W ν z)
    {û_z : ℝ → ℝ} (hW0 : ∀ z, W 0 z = (û_z z : ℂ))
    (hμ0 : μ 0 = 0) (hμ1 : deriv μ 0 = 0) (z : ℝ) :
    blochPencilCoeff σ k Vpp 0 (fun w ↦ iteratedDeriv 2 (fun ν ↦ W ν w) 0) z =
      iteratedDeriv 2 μ 0 * (û_z z : ℂ) -
      2 * Complex.I * blochPencilCoeff σ k Vpp 1 (fun w ↦ deriv (fun ν ↦ W ν w) 0) z +
      2 * blochPencilCoeff σ k Vpp 2 (fun w ↦ (û_z w : ℂ)) z := by
  have h2 := bloch_eig_iteratedDeriv_eq hIν h0ν hW hμ heig (n := 2) (by omega) z
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.zero_le,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self,
    iteratedDeriv_zero, iteratedDeriv_one, hμ0, hμ1, mul_zero, zero_mul, add_zero,
    Nat.descFactorial_zero, Nat.descFactorial_succ, pow_zero, pow_one, Complex.I_sq, le_refl,
    ↓reduceIte, show (1 : ℕ) ≤ 2 by omega, show ¬(3 ≤ 2) by omega, show ¬(4 ≤ 2) by omega] at h2
  rw [show (fun w ↦ W 0 w) = fun w ↦ (û_z w : ℂ) from funext hW0, hW0 z] at h2
  norm_num at h2
  rw [blochPencilCoeff_zero_apply, blochPencilCoeff_one_apply, blochPencilCoeff_two_apply]
  linear_combination h2

/-- **Order-2 dispersion pairing `(D-4)`**: `μ''(0) * ⟪û_z, û_z⟫ = -2 * A_k`. -/
theorem bloch_secondDeriv_mul_innerProd {σ : ℝ} {V' V'' : ℝ → ℝ} {I Iν : Set ℝ}
    (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV' : ∀ y, HasDerivAt V' (V'' y) y)
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k z))
    (hIν : IsOpen Iν) (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    (hWper : ∀ ν ∈ Iν, Function.Periodic (W ν) (2 * Real.pi))
    {μ : ℝ → ℂ} (hμ : ContDiffAt ℝ 4 μ 0)
    (heig : ∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp.1 ν (W ν) z = μ ν * W ν z)
    (hW0 : ∀ z, W 0 z = ((periodicDerivOp (smoothPeriodicSlice hk hu hper)).1 z : ℂ))
    (hW1 : ∀ z, deriv (fun ν ↦ W ν z) 0 =
      Complex.I * ((smoothPeriodicParamDeriv hI hk hu hper).1 z : ℂ))
    (hμ0 : μ 0 = 0) (hμ1 : deriv μ 0 = 0) :
    let us := smoothPeriodicSlice hk hu hper
    iteratedDeriv 2 μ 0 *
        (periodicInnerProd (periodicDerivOp us).1 (periodicDerivOp us).1 : ℂ) =
      ((-2 * deriv (fun k' ↦ periodicAction σ k' (û k')) k : ℝ) : ℂ) := by
  intro us
  let uk := smoothPeriodicParamDeriv hI hk hu hper
  let ξ₁ := periodicDerivOp us
  let W₂ : ℝ → ℂ := fun z ↦ iteratedDeriv 2 (fun ν ↦ W ν z) 0
  have hM0_ξ₁ : floquetPencilCoeff σ k Vpp 0 ξ₁ = 0 :=
    floquetPencilCoeff_zero_deriv_eq_zero hV'
      (fun z ↦ (hVpp z).trans (congrArg V'' (smoothPeriodicSlice_apply hk hu hper z).symm))
      (fun z ↦ by
        rw [show us.1 = û k from funext (smoothPeriodicSlice_apply hk hu hper)]
        exact hres k hk z)
  have hlhs0 : blochInnerProdReal ξ₁.1 (blochPencilCoeff σ k Vpp.1 0 W₂) = 0 :=
    blochInnerProdReal_floquetZero_eq_zero hM0_ξ₁
      (bloch_paramDeriv_contDiff hIν h0ν hW (j := 2) (by omega))
      (partialFst_iterate_periodic_complex hIν hWper 2 h0ν)
  have heq_fn : blochPencilCoeff σ k Vpp.1 0 W₂ = fun z ↦
      iteratedDeriv 2 μ 0 * (ξ₁.1 z : ℂ) + (2 : ℂ) *
        ((floquetPencilCoeff σ k Vpp 1 uk + floquetPencilCoeff σ k Vpp 2 ξ₁).1 z : ℂ) :=
    funext fun z ↦ by
      have h2 := bloch_order2_eq hIν h0ν hW hμ heig hW0 hμ0 hμ1 z
      change blochPencilCoeff σ k Vpp.1 0 W₂ z = _ at h2
      rw [h2, show (fun w ↦ deriv (fun ν ↦ W ν w) 0) = fun w ↦ Complex.I * (uk.1 w : ℂ) from
          funext hW1,
        blochPencilCoeff_const_mul, blochPencilCoeff_ofReal _ _ _ _ (by omega),
        blochPencilCoeff_ofReal _ _ _ _ (by omega)]
      dsimp only [ξ₁]; simp only [Submodule.coe_add, Pi.add_apply]; push_cast
      apply Complex.ext <;> simp <;> ring
  have hξc := Complex.continuous_ofReal.comp (smoothPeriodic_contDiff_nat ξ₁ 0).continuous
  have hi : ∀ {f : ℝ → ℂ}, Continuous f →
      IntervalIntegrable (fun z ↦ (ξ₁.1 z : ℂ) * f z) volume 0 (2 * Real.pi) := fun hf ↦
    (hξc.mul hf).intervalIntegrable _ _
  rw [heq_fn, blochInnerProdReal_add_right
      (hi (f := fun z ↦ iteratedDeriv 2 μ 0 * (ξ₁.1 z : ℂ)) (continuous_const.mul hξc))
      (hi (f := fun z ↦ (2 : ℂ) *
          ((floquetPencilCoeff σ k Vpp 1 uk + floquetPencilCoeff σ k Vpp 2 ξ₁).1 z : ℂ))
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (smoothPeriodic_contDiff_nat (floquetPencilCoeff σ k Vpp 1 uk +
            floquetPencilCoeff σ k Vpp 2 ξ₁) 0).continuous))),
    blochInnerProdReal_const_mul_right, blochInnerProdReal_const_mul_right,
    blochInnerProdReal_ofReal, blochInnerProdReal_ofReal] at hlhs0
  have hobs := floquet_obstruction_two_pairing_eq_neg_deriv_action (σ := σ) hI hk hu hper Vpp
  have hobs' : periodicInnerProd ξ₁.1
      (floquetPencilCoeff σ k Vpp 1 uk + floquetPencilCoeff σ k Vpp 2 ξ₁).1 =
      deriv (fun k' ↦ periodicAction σ k' (û k')) k := by
    change periodicBilinForm ξ₁
      (-floquetPencilCoeff σ k Vpp 1 uk - floquetPencilCoeff σ k Vpp 2 ξ₁) = _ at hobs
    rw [show -floquetPencilCoeff σ k Vpp 1 uk - floquetPencilCoeff σ k Vpp 2 ξ₁ =
        -(floquetPencilCoeff σ k Vpp 1 uk + floquetPencilCoeff σ k Vpp 2 ξ₁) by abel,
      map_neg, periodicBilinForm_apply, neg_inj] at hobs
    exact hobs
  rw [hobs'] at hlhs0; dsimp only [ξ₁] at hlhs0; push_cast at hlhs0 ⊢; linear_combination hlhs0

/-- **Order-2 dispersion formula `(D-4)`**: when `û_z ≠ 0`, `μ''(0) = -2 A_k / ⟪û_z, û_z⟫`. -/
theorem bloch_secondDeriv_eq {σ : ℝ} {V' V'' : ℝ → ℝ} {I Iν : Set ℝ}
    (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV' : ∀ y, HasDerivAt V' (V'' y) y)
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k z))
    (hξ₁ : periodicDerivOp (smoothPeriodicSlice hk hu hper) ≠ 0)
    (hIν : IsOpen Iν) (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    (hWper : ∀ ν ∈ Iν, Function.Periodic (W ν) (2 * Real.pi))
    {μ : ℝ → ℂ} (hμ : ContDiffAt ℝ 4 μ 0)
    (heig : ∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp.1 ν (W ν) z = μ ν * W ν z)
    (hW0 : ∀ z, W 0 z = ((periodicDerivOp (smoothPeriodicSlice hk hu hper)).1 z : ℂ))
    (hW1 : ∀ z, deriv (fun ν ↦ W ν z) 0 =
      Complex.I * ((smoothPeriodicParamDeriv hI hk hu hper).1 z : ℂ))
    (hμ0 : μ 0 = 0) (hμ1 : deriv μ 0 = 0) :
    let us := smoothPeriodicSlice hk hu hper
    iteratedDeriv 2 μ 0 =
      ((-2 * deriv (fun k' ↦ periodicAction σ k' (û k')) k /
        periodicInnerProd (periodicDerivOp us).1 (periodicDerivOp us).1 : ℝ) : ℂ) := by
  intro us
  have hpos := periodicBilinForm_self_pos hξ₁; rw [periodicBilinForm_apply] at hpos
  have hne : (periodicInnerProd (periodicDerivOp us).1 (periodicDerivOp us).1 : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have hmul := bloch_secondDeriv_mul_innerProd hI hk hu hV' hper hres hVpp hIν h0ν hW hWper
    hμ heig hW0 hW1 hμ0 hμ1
  push_cast at hmul ⊢; exact eq_div_of_mul_eq hne hmul

/-- **`(D-5)` witness**: when `A_k = 0`, `W_{νν}(0) = -2 ξ_3` solves the Order-2 equation. -/
theorem bloch_order2_solves_xi3 {σ k : ℝ} {Vpp ξ₁ ξ₂ ξ₃ : SmoothPeriodic}
    (h3 : floquetPencilCoeff σ k Vpp 0 ξ₃ =
      -floquetPencilCoeff σ k Vpp 1 ξ₂ - floquetPencilCoeff σ k Vpp 2 ξ₁) (z : ℝ) :
    blochPencilCoeff σ k Vpp.1 0 (fun w ↦ (-2 : ℂ) * (ξ₃.1 w : ℂ)) z =
      -2 * Complex.I * blochPencilCoeff σ k Vpp.1 1 (fun w ↦ Complex.I * (ξ₂.1 w : ℂ)) z +
      2 * blochPencilCoeff σ k Vpp.1 2 (fun w ↦ (ξ₁.1 w : ℂ)) z := by
  have hz := congrFun (congrArg Subtype.val h3) z
  simp only [Submodule.coe_sub, Submodule.coe_neg, Pi.sub_apply, Pi.neg_apply] at hz
  rw [blochPencilCoeff_const_mul, blochPencilCoeff_const_mul,
    blochPencilCoeff_ofReal _ _ _ _ (by omega), blochPencilCoeff_ofReal _ _ _ _ (by omega),
    blochPencilCoeff_ofReal _ _ _ _ (by omega), hz]
  push_cast; apply Complex.ext <;> simp <;> ring

/-- **Order-3 Bloch equation** at `ν = 0` when `μ(0) = μ'(0) = μ''(0) = μ'''(0) = 0`. -/
theorem bloch_order3_eq {σ k : ℝ} {Vpp : ℝ → ℝ} {Iν : Set ℝ} (hIν : IsOpen Iν)
    (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    {μ : ℝ → ℂ} (hμ : ContDiffAt ℝ 4 μ 0)
    (heig : ∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp ν (W ν) z = μ ν * W ν z)
    {û_z : ℝ → ℝ} (hW0 : ∀ z, W 0 z = (û_z z : ℂ))
    (hμ0 : μ 0 = 0) (hμ1 : deriv μ 0 = 0) (hμ2 : iteratedDeriv 2 μ 0 = 0)
    (hμ3 : iteratedDeriv 3 μ 0 = 0) (z : ℝ) :
    blochPencilCoeff σ k Vpp 0 (fun w ↦ iteratedDeriv 3 (fun ν ↦ W ν w) 0) z =
      -3 * Complex.I * blochPencilCoeff σ k Vpp 1
        (fun w ↦ iteratedDeriv 2 (fun ν ↦ W ν w) 0) z +
      6 * blochPencilCoeff σ k Vpp 2 (fun w ↦ deriv (fun ν ↦ W ν w) 0) z +
      6 * Complex.I * blochPencilCoeff σ k Vpp 3 (fun w ↦ (û_z w : ℂ)) z := by
  have h3 := bloch_eig_iteratedDeriv_eq hIν h0ν hW hμ heig (n := 3) (by omega) z
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_le,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self,
    iteratedDeriv_zero, iteratedDeriv_one, hμ0, hμ1, hμ2, hμ3, mul_zero, zero_mul, add_zero,
    Nat.descFactorial_zero, Nat.descFactorial_succ, pow_zero, pow_one, le_refl, ↓reduceIte,
    show (1 : ℕ) ≤ 3 by omega, show (2 : ℕ) ≤ 3 by omega, show ¬(4 ≤ 3) by omega] at h3
  rw [show (fun w ↦ W 0 w) = fun w ↦ (û_z w : ℂ) from funext hW0] at h3
  norm_num at h3
  rw [blochPencilCoeff_zero_apply, blochPencilCoeff_one_apply, blochPencilCoeff_two_apply,
    blochPencilCoeff_three_apply]
  linear_combination h3

/-- **`(D-6)` witness**: `W_{ννν}(0) = -6 i ξ_4` solves the Order-3 equation. -/
theorem bloch_order3_solves_xi4 {σ k : ℝ} {Vpp ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic}
    (h4 : floquetPencilCoeff σ k Vpp 0 ξ₄ =
      -floquetPencilCoeff σ k Vpp 1 ξ₃ - floquetPencilCoeff σ k Vpp 2 ξ₂ -
        floquetPencilCoeff σ k Vpp 3 ξ₁) (z : ℝ) :
    blochPencilCoeff σ k Vpp.1 0 (fun w ↦ -6 * Complex.I * (ξ₄.1 w : ℂ)) z =
      -3 * Complex.I * blochPencilCoeff σ k Vpp.1 1 (fun w ↦ (-2 : ℂ) * (ξ₃.1 w : ℂ)) z +
      6 * blochPencilCoeff σ k Vpp.1 2 (fun w ↦ Complex.I * (ξ₂.1 w : ℂ)) z +
      6 * Complex.I * blochPencilCoeff σ k Vpp.1 3 (fun w ↦ (ξ₁.1 w : ℂ)) z := by
  have hz := congrFun (congrArg Subtype.val h4) z
  simp only [Submodule.coe_sub, Submodule.coe_neg, Pi.sub_apply, Pi.neg_apply] at hz
  rw [blochPencilCoeff_const_mul, blochPencilCoeff_const_mul, blochPencilCoeff_const_mul,
    blochPencilCoeff_ofReal _ _ _ _ (by omega), blochPencilCoeff_ofReal _ _ _ _ (by omega),
    blochPencilCoeff_ofReal _ _ _ _ (by omega), blochPencilCoeff_ofReal _ _ _ _ (by omega), hz]
  push_cast; ring

/-- **Order-4 Bloch equation** at `ν = 0` when `μ(0) = μ'(0) = μ''(0) = μ'''(0) = 0`. -/
theorem bloch_order4_eq {σ k : ℝ} {Vpp : ℝ → ℝ} {Iν : Set ℝ} (hIν : IsOpen Iν)
    (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    {μ : ℝ → ℂ} (hμ : ContDiffAt ℝ 4 μ 0)
    (heig : ∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp ν (W ν) z = μ ν * W ν z)
    {û_z : ℝ → ℝ} (hW0 : ∀ z, W 0 z = (û_z z : ℂ))
    (hμ0 : μ 0 = 0) (hμ1 : deriv μ 0 = 0) (hμ2 : iteratedDeriv 2 μ 0 = 0)
    (hμ3 : iteratedDeriv 3 μ 0 = 0) (z : ℝ) :
    blochPencilCoeff σ k Vpp 0 (fun w ↦ iteratedDeriv 4 (fun ν ↦ W ν w) 0) z =
      iteratedDeriv 4 μ 0 * (û_z z : ℂ) -
      4 * Complex.I * blochPencilCoeff σ k Vpp 1
        (fun w ↦ iteratedDeriv 3 (fun ν ↦ W ν w) 0) z +
      12 * blochPencilCoeff σ k Vpp 2 (fun w ↦ iteratedDeriv 2 (fun ν ↦ W ν w) 0) z +
      24 * Complex.I * blochPencilCoeff σ k Vpp 3 (fun w ↦ deriv (fun ν ↦ W ν w) 0) z -
      24 * blochPencilCoeff σ k Vpp 4 (fun w ↦ (û_z w : ℂ)) z := by
  have h4 := bloch_eig_iteratedDeriv_eq hIν h0ν hW hμ heig (n := 4) (by omega) z
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.zero_le,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self,
    iteratedDeriv_zero, iteratedDeriv_one, hμ0, hμ1, hμ2, hμ3, mul_zero, zero_mul, add_zero,
    Nat.descFactorial_zero, Nat.descFactorial_succ, pow_zero, pow_one, le_refl, ↓reduceIte,
    show (1 : ℕ) ≤ 4 by omega, show (2 : ℕ) ≤ 4 by omega, show (3 : ℕ) ≤ 4 by omega] at h4
  rw [show (fun w ↦ W 0 w) = fun w ↦ (û_z w : ℂ) from funext hW0, hW0 z] at h4
  norm_num at h4
  rw [blochPencilCoeff_zero_apply, blochPencilCoeff_one_apply, blochPencilCoeff_two_apply,
    blochPencilCoeff_three_apply, blochPencilCoeff_four_apply]
  linear_combination h4

private lemma floquetPencilCoeff_indep_Vpp (σ k : ℝ) (Vpp v : SmoothPeriodic) {j : ℕ}
    (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    floquetPencilCoeff σ k Vpp j v = floquetPencilCoeff σ k 0 j v := by
  match j with
  | 1 => rw [floquetPencilCoeff_one, floquetPencilCoeff_one]
  | 2 => rw [floquetPencilCoeff_two, floquetPencilCoeff_two]
  | 3 => rw [floquetPencilCoeff_three, floquetPencilCoeff_three]
  | 4 => rw [floquetPencilCoeff_four, floquetPencilCoeff_four]
  | 0 | _ + 5 => omega

/-- **Order-4 dispersion pairing `(D-8)`**: `μ''''(0) * ⟪ξ₁, ξ₁⟫ = 24 * 𝒦`. -/
theorem bloch_fourthDeriv_mul_innerProd {σ k : ℝ} {Vpp ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic}
    (hM0_ξ₁ : floquetPencilCoeff σ k Vpp 0 ξ₁ = 0)
    {Iν : Set ℝ} (hIν : IsOpen Iν) (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    (hWper : ∀ ν ∈ Iν, Function.Periodic (W ν) (2 * Real.pi))
    {μ : ℝ → ℂ} (hμ : ContDiffAt ℝ 4 μ 0)
    (heig : ∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp.1 ν (W ν) z = μ ν * W ν z)
    (hW0 : ∀ z, W 0 z = (ξ₁.1 z : ℂ))
    (hW1 : ∀ z, deriv (fun ν ↦ W ν z) 0 = Complex.I * (ξ₂.1 z : ℂ))
    (hW2 : ∀ z, iteratedDeriv 2 (fun ν ↦ W ν z) 0 = (-2 : ℂ) * (ξ₃.1 z : ℂ))
    (hW3 : ∀ z, iteratedDeriv 3 (fun ν ↦ W ν z) 0 = -6 * Complex.I * (ξ₄.1 z : ℂ))
    (hμ0 : μ 0 = 0) (hμ1 : deriv μ 0 = 0) (hμ2 : iteratedDeriv 2 μ 0 = 0)
    (hμ3 : iteratedDeriv 3 μ 0 = 0) :
    iteratedDeriv 4 μ 0 * (periodicInnerProd ξ₁.1 ξ₁.1 : ℂ) =
      ((24 * floquetTerminationCoeff σ k ξ₁ ξ₂ ξ₃ ξ₄ : ℝ) : ℂ) := by
  let W₄ : ℝ → ℂ := fun z ↦ iteratedDeriv 4 (fun ν ↦ W ν z) 0
  have hlhs0 : blochInnerProdReal ξ₁.1 (blochPencilCoeff σ k Vpp.1 0 W₄) = 0 :=
    blochInnerProdReal_floquetZero_eq_zero hM0_ξ₁
      (bloch_paramDeriv_contDiff hIν h0ν hW (j := 4) (by omega))
      (partialFst_iterate_periodic_complex hIν hWper 4 h0ν)
  let rhsSP : SmoothPeriodic := floquetPencilCoeff σ k 0 1 ξ₄ +
    floquetPencilCoeff σ k 0 2 ξ₃ + floquetPencilCoeff σ k 0 3 ξ₂ + floquetPencilCoeff σ k 0 4 ξ₁
  have heq_fn : blochPencilCoeff σ k Vpp.1 0 W₄ = fun z ↦
      iteratedDeriv 4 μ 0 * (ξ₁.1 z : ℂ) - (24 : ℂ) * (rhsSP.1 z : ℂ) := funext fun z ↦ by
    have h4 := bloch_order4_eq hIν h0ν hW hμ heig hW0 hμ0 hμ1 hμ2 hμ3 z
    change blochPencilCoeff σ k Vpp.1 0 W₄ z = _ at h4
    rw [h4, show (fun w ↦ iteratedDeriv 3 (fun ν ↦ W ν w) 0) =
          fun w ↦ -6 * Complex.I * (ξ₄.1 w : ℂ) from funext hW3,
      show (fun w ↦ iteratedDeriv 2 (fun ν ↦ W ν w) 0) = fun w ↦ (-2 : ℂ) * (ξ₃.1 w : ℂ)
        from funext hW2,
      show (fun w ↦ deriv (fun ν ↦ W ν w) 0) = fun w ↦ Complex.I * (ξ₂.1 w : ℂ) from funext hW1]
    simp_rw [blochPencilCoeff_const_mul]
    rw [blochPencilCoeff_ofReal σ k Vpp ξ₄ (by omega) z,
      blochPencilCoeff_ofReal σ k Vpp ξ₃ (by omega) z,
      blochPencilCoeff_ofReal σ k Vpp ξ₂ (by omega) z,
      blochPencilCoeff_ofReal σ k Vpp ξ₁ (by omega) z,
      floquetPencilCoeff_indep_Vpp σ k Vpp ξ₄ (by omega) (by omega),
      floquetPencilCoeff_indep_Vpp σ k Vpp ξ₃ (by omega) (by omega),
      floquetPencilCoeff_indep_Vpp σ k Vpp ξ₂ (by omega) (by omega),
      floquetPencilCoeff_indep_Vpp σ k Vpp ξ₁ (by omega) (by omega)]
    simp only [rhsSP, Submodule.coe_add, Pi.add_apply]; push_cast
    apply Complex.ext <;> simp <;> ring
  have hξc := Complex.continuous_ofReal.comp (smoothPeriodic_contDiff_nat ξ₁ 0).continuous
  have hi : ∀ {f : ℝ → ℂ}, Continuous f →
      IntervalIntegrable (fun z ↦ (ξ₁.1 z : ℂ) * f z) volume 0 (2 * Real.pi) := fun hf ↦
    (hξc.mul hf).intervalIntegrable _ _
  rw [heq_fn, blochInnerProdReal_sub_right
      (hi (f := fun z ↦ iteratedDeriv 4 μ 0 * (ξ₁.1 z : ℂ)) (continuous_const.mul hξc))
      (hi (f := fun z ↦ (24 : ℂ) * (rhsSP.1 z : ℂ)) (continuous_const.mul
        (Complex.continuous_ofReal.comp (smoothPeriodic_contDiff_nat rhsSP 0).continuous))),
    blochInnerProdReal_const_mul_right, blochInnerProdReal_const_mul_right,
    blochInnerProdReal_ofReal, blochInnerProdReal_ofReal] at hlhs0
  have hK : periodicInnerProd ξ₁.1 rhsSP.1 = floquetTerminationCoeff σ k ξ₁ ξ₂ ξ₃ ξ₄ := by
    rw [floquetTerminationCoeff_apply, periodicBilinForm_apply]
  rw [hK] at hlhs0; push_cast at hlhs0 ⊢; linear_combination hlhs0

/-- **Order-4 dispersion formula `(D-8)`**: when `ξ₁ ≠ 0`, `μ''''(0) = 24 𝒦 / ⟪ξ₁, ξ₁⟫`. -/
theorem bloch_fourthDeriv_eq {σ k : ℝ} {Vpp ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic} (hξ₁ : ξ₁ ≠ 0)
    (hM0_ξ₁ : floquetPencilCoeff σ k Vpp 0 ξ₁ = 0)
    {Iν : Set ℝ} (hIν : IsOpen Iν) (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    (hWper : ∀ ν ∈ Iν, Function.Periodic (W ν) (2 * Real.pi))
    {μ : ℝ → ℂ} (hμ : ContDiffAt ℝ 4 μ 0)
    (heig : ∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp.1 ν (W ν) z = μ ν * W ν z)
    (hW0 : ∀ z, W 0 z = (ξ₁.1 z : ℂ))
    (hW1 : ∀ z, deriv (fun ν ↦ W ν z) 0 = Complex.I * (ξ₂.1 z : ℂ))
    (hW2 : ∀ z, iteratedDeriv 2 (fun ν ↦ W ν z) 0 = (-2 : ℂ) * (ξ₃.1 z : ℂ))
    (hW3 : ∀ z, iteratedDeriv 3 (fun ν ↦ W ν z) 0 = -6 * Complex.I * (ξ₄.1 z : ℂ))
    (hμ0 : μ 0 = 0) (hμ1 : deriv μ 0 = 0) (hμ2 : iteratedDeriv 2 μ 0 = 0)
    (hμ3 : iteratedDeriv 3 μ 0 = 0) :
    iteratedDeriv 4 μ 0 =
      ((24 * floquetTerminationCoeff σ k ξ₁ ξ₂ ξ₃ ξ₄ /
        periodicInnerProd ξ₁.1 ξ₁.1 : ℝ) : ℂ) := by
  have hpos := periodicBilinForm_self_pos hξ₁; rw [periodicBilinForm_apply] at hpos
  have hne : (periodicInnerProd ξ₁.1 ξ₁.1 : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hmul := bloch_fourthDeriv_mul_innerProd hM0_ξ₁ hIν h0ν hW hWper hμ heig hW0 hW1 hW2 hW3
    hμ0 hμ1 hμ2 hμ3
  push_cast at hmul ⊢; exact eq_div_of_mul_eq hne hmul

/-- **Equation `(4.2)`**: `𝒦 = (1 / 24) * Re(μ''''(0)) * ⟪ξ₁, ξ₁⟫` (and `(1 / 24) * Re(μ''''(0))`
when `⟪ξ₁, ξ₁⟫ = 1`). -/
theorem floquetTerminationCoeff_eq_bloch_fourthDeriv {σ k : ℝ} {Vpp ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic}
    (hM0_ξ₁ : floquetPencilCoeff σ k Vpp 0 ξ₁ = 0)
    {Iν : Set ℝ} (hIν : IsOpen Iν) (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    (hWper : ∀ ν ∈ Iν, Function.Periodic (W ν) (2 * Real.pi))
    {μ : ℝ → ℂ} (hμ : ContDiffAt ℝ 4 μ 0)
    (heig : ∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp.1 ν (W ν) z = μ ν * W ν z)
    (hW0 : ∀ z, W 0 z = (ξ₁.1 z : ℂ))
    (hW1 : ∀ z, deriv (fun ν ↦ W ν z) 0 = Complex.I * (ξ₂.1 z : ℂ))
    (hW2 : ∀ z, iteratedDeriv 2 (fun ν ↦ W ν z) 0 = (-2 : ℂ) * (ξ₃.1 z : ℂ))
    (hW3 : ∀ z, iteratedDeriv 3 (fun ν ↦ W ν z) 0 = -6 * Complex.I * (ξ₄.1 z : ℂ))
    (hμ0 : μ 0 = 0) (hμ1 : deriv μ 0 = 0) (hμ2 : iteratedDeriv 2 μ 0 = 0)
    (hμ3 : iteratedDeriv 3 μ 0 = 0) :
    floquetTerminationCoeff σ k ξ₁ ξ₂ ξ₃ ξ₄ =
      (1 / 24 : ℝ) * (iteratedDeriv 4 μ 0).re * periodicInnerProd ξ₁.1 ξ₁.1 := by
  have hmul := congrArg Complex.re (bloch_fourthDeriv_mul_innerProd hM0_ξ₁ hIν h0ν hW hWper hμ
    heig hW0 hW1 hW2 hW3 hμ0 hμ1 hμ2 hμ3)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hmul
  linarith

private noncomputable def blochModePart (L : ℂ →L[ℝ] ℝ) {Iν : Set ℝ} (hIν : IsOpen Iν)
    (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ ∞ (Function.uncurry W) (Iν ×ˢ Set.univ))
    (hWper : ∀ ν ∈ Iν, Function.Periodic (W ν) (2 * Real.pi)) (j : ℕ) (c : ℝ) :
    SmoothPeriodic :=
  ⟨fun z ↦ c * L (iteratedDeriv j (fun ν ↦ W ν z) 0), mem_smoothPeriodic.mpr
    ⟨contDiff_infty.2 fun n ↦ by
        have hFst := contDiffOn_partialFst_iterate_gen (n := n) (m := n + j) j
          (hIν.prod isOpen_univ) (hW.of_le (by simp)) le_rfl
        rw [show (fun z ↦ c * L (iteratedDeriv j (fun ν ↦ W ν z) 0)) =
            fun z ↦ c * L (partialFst^[j] (Function.uncurry W) (0, z)) from
          funext fun z ↦ congrArg (fun x ↦ c * L x) (partialFst_iterate_uncurry_gen W j 0 z).symm]
        exact contDiff_const.mul (L.contDiff.comp (contDiffOn_univ.1
          (hFst.comp (contDiff_const.prodMk contDiff_id).contDiffOn
            fun z _ ↦ ⟨h0ν, Set.mem_univ z⟩))),
      fun z ↦ by
        dsimp only
        have hp := partialFst_iterate_periodic_complex hIν hWper j h0ν z
        dsimp only at hp
        rw [hp]⟩⟩

private lemma blochPencilCoeff_re_add_im (σ k : ℝ) (Vpp u v : SmoothPeriodic) {j : ℕ}
    (hj : j ≤ 4) (z : ℝ) :
    blochPencilCoeff σ k Vpp.1 j (fun w ↦ (u.1 w : ℂ) + Complex.I * (v.1 w : ℂ)) z =
      ((floquetPencilCoeff σ k Vpp j u).1 z : ℂ) +
      Complex.I * ((floquetPencilCoeff σ k Vpp j v).1 z : ℂ) := by
  have hu4 : ContDiffAt ℝ (4 : ℕ) u.1 z := (smoothPeriodic_contDiff_nat u 4).contDiffAt
  have hv4 : ContDiffAt ℝ (4 : ℕ) v.1 z := (smoothPeriodic_contDiff_nat v 4).contDiffAt
  have hdm : ∀ m ≤ 4, iteratedDeriv m (fun w ↦ (u.1 w : ℂ) + Complex.I * (v.1 w : ℂ)) z =
      ((iteratedDeriv m u.1 z : ℝ) : ℂ) + Complex.I * ((iteratedDeriv m v.1 z : ℝ) : ℂ) :=
    fun m hm ↦ by
      have hu : ContDiffAt ℝ m (fun w ↦ (u.1 w : ℂ)) z :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp z (hu4.of_le (by exact_mod_cast hm))
      have hv : ContDiffAt ℝ m (fun w ↦ Complex.I * (v.1 w : ℂ)) z := contDiffAt_const.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hv4.of_le (by exact_mod_cast hm)))
      rw [iteratedDeriv_fun_add hu hv, iteratedDeriv_const_mul_field,
        iteratedDeriv_ofReal_at (hu4.of_le (by exact_mod_cast hm)),
        iteratedDeriv_ofReal_at (hv4.of_le (by exact_mod_cast hm))]
  have hd1 := hdm 1 (by omega); simp only [iteratedDeriv_one] at hd1
  match j with
  | 0 => rw [blochPencilCoeff_zero_apply, hdm 4 (by omega), hdm 2 (by omega),
      floquetPencilCoeff_zero_apply, floquetPencilCoeff_zero_apply]; push_cast; ring
  | 1 => rw [blochPencilCoeff_one_apply, hdm 3 (by omega), hd1,
      floquetPencilCoeff_one_apply, floquetPencilCoeff_one_apply]; push_cast; ring
  | 2 => rw [blochPencilCoeff_two_apply, hdm 2 (by omega),
      floquetPencilCoeff_two_apply, floquetPencilCoeff_two_apply]; push_cast; ring
  | 3 => rw [blochPencilCoeff_three_apply, hd1,
      floquetPencilCoeff_three_apply, floquetPencilCoeff_three_apply]; push_cast; ring
  | 4 => rw [blochPencilCoeff_four_apply, floquetPencilCoeff_four_apply,
      floquetPencilCoeff_four_apply]
  | _ + 5 => omega

/-- **Gauge-invariant Order-4 dispersion formula**: for `ker L(0) = ℝ ∙ ξ₁` (`ξ₁ ≠ 0`) and any
smooth `2π`-periodic Bloch eigenbranch `W` starting at `ξ₁`, `μ''''(0) = 24 𝒦 / ⟪ξ₁, ξ₁⟫`
without fixing a gauge on `W_ν(0), W_{νν}(0), W_{ννν}(0)`. -/
theorem bloch_fourthDeriv_eq_of_ker {σ k : ℝ} {Vpp ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic} (hξ₁ : ξ₁ ≠ 0)
    (hker : LinearMap.ker (floquetPencilCoeff σ k Vpp 0) = Submodule.span ℝ {ξ₁})
    (h2 : floquetPencilCoeff σ k Vpp 0 ξ₂ = -floquetPencilCoeff σ k Vpp 1 ξ₁)
    (h3 : floquetPencilCoeff σ k Vpp 0 ξ₃ =
      -floquetPencilCoeff σ k Vpp 1 ξ₂ - floquetPencilCoeff σ k Vpp 2 ξ₁)
    (h4 : floquetPencilCoeff σ k Vpp 0 ξ₄ =
      -floquetPencilCoeff σ k Vpp 1 ξ₃ - floquetPencilCoeff σ k Vpp 2 ξ₂ -
        floquetPencilCoeff σ k Vpp 3 ξ₁)
    {Iν : Set ℝ} (hIν : IsOpen Iν) (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ ∞ (Function.uncurry W) (Iν ×ˢ Set.univ))
    (hWper : ∀ ν ∈ Iν, Function.Periodic (W ν) (2 * Real.pi))
    {μ : ℝ → ℂ} (hμ : ContDiffAt ℝ 4 μ 0)
    (heig : ∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp.1 ν (W ν) z = μ ν * W ν z)
    (hW0 : ∀ z, W 0 z = (ξ₁.1 z : ℂ))
    (hμ0 : μ 0 = 0) (hμ1 : deriv μ 0 = 0) (hμ2 : iteratedDeriv 2 μ 0 = 0)
    (hμ3 : iteratedDeriv 3 μ 0 = 0) :
    iteratedDeriv 4 μ 0 =
      ((24 * floquetTerminationCoeff σ k ξ₁ ξ₂ ξ₃ ξ₄ /
        periodicInnerProd ξ₁.1 ξ₁.1 : ℝ) : ℂ) := by
  have hW8 : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ) := hW.of_le (by simp)
  let η₁re := blochModePart Complex.imCLM hIν h0ν hW hWper 1 1
  let η₁im := blochModePart Complex.reCLM hIν h0ν hW hWper 1 (-1)
  let η₂re := blochModePart Complex.reCLM hIν h0ν hW hWper 2 (-1 / 2)
  let η₂im := blochModePart Complex.imCLM hIν h0ν hW hWper 2 (-1 / 2)
  let η₃re := blochModePart Complex.imCLM hIν h0ν hW hWper 3 (-1 / 6)
  let η₃im := blochModePart Complex.reCLM hIν h0ν hW hWper 3 (1 / 6)
  have hD1 : (fun w ↦ deriv (fun ν ↦ W ν w) 0) =
      fun w ↦ Complex.I * ((η₁re.1 w : ℂ) + Complex.I * (η₁im.1 w : ℂ)) := funext fun w ↦ by
    dsimp [η₁re, η₁im, blochModePart]; rw [← iteratedDeriv_one (f := fun ν ↦ W ν w)]
    apply Complex.ext <;> simp
  have hD2 : (fun w ↦ iteratedDeriv 2 (fun ν ↦ W ν w) 0) =
      fun w ↦ (-2 : ℂ) * ((η₂re.1 w : ℂ) + Complex.I * (η₂im.1 w : ℂ)) := funext fun w ↦ by
    dsimp [η₂re, η₂im, blochModePart]; apply Complex.ext <;> simp <;> ring
  have hD3 : (fun w ↦ iteratedDeriv 3 (fun ν ↦ W ν w) 0) =
      fun w ↦ (-6 : ℂ) * Complex.I * ((η₃re.1 w : ℂ) + Complex.I * (η₃im.1 w : ℂ)) :=
    funext fun w ↦ by dsimp [η₃re, η₃im, blochModePart]; apply Complex.ext <;> simp; ring
  have hsplit_sp : ∀ (lR lI rR rI : SmoothPeriodic),
      (∀ z, (lR.1 z : ℂ) + Complex.I * (lI.1 z : ℂ) = (rR.1 z : ℂ) + Complex.I * (rI.1 z : ℂ)) →
      lR = rR ∧ lI = rI := fun lR lI rR rI hz ↦
    ⟨Subtype.ext (funext fun z ↦ by simpa using congrArg Complex.re (hz z)),
     Subtype.ext (funext fun z ↦ by simpa using congrArg Complex.im (hz z))⟩
  have hc1 : floquetPencilCoeff σ k Vpp 0 η₁re = -floquetPencilCoeff σ k Vpp 1 ξ₁ ∧
      floquetPencilCoeff σ k Vpp 0 η₁im = 0 :=
    hsplit_sp _ _ (-floquetPencilCoeff σ k Vpp 1 ξ₁) 0 fun z ↦ by
      have ho := bloch_order1_eq hIν h0ν hW8 hμ heig hW0 hμ0 hμ1 z
      rw [hD1, blochPencilCoeff_const_mul, blochPencilCoeff_re_add_im _ _ _ _ _ (by omega),
        blochPencilCoeff_ofReal _ _ _ _ (by omega)] at ho
      have hm := congrArg (-Complex.I * ·) ho
      rw [← mul_assoc, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at hm
      rw [hm]; apply Complex.ext <;> simp
  have hc2 : floquetPencilCoeff σ k Vpp 0 η₂re =
      -floquetPencilCoeff σ k Vpp 1 η₁re - floquetPencilCoeff σ k Vpp 2 ξ₁ ∧
      floquetPencilCoeff σ k Vpp 0 η₂im = -floquetPencilCoeff σ k Vpp 1 η₁im :=
    hsplit_sp _ _ (-floquetPencilCoeff σ k Vpp 1 η₁re - floquetPencilCoeff σ k Vpp 2 ξ₁)
      (-floquetPencilCoeff σ k Vpp 1 η₁im) fun z ↦ by
        have ho := bloch_order2_eq hIν h0ν hW8 hμ heig hW0 hμ0 hμ1 z
        rw [hμ2, zero_mul, zero_sub, hD2, hD1, blochPencilCoeff_const_mul,
          blochPencilCoeff_const_mul, blochPencilCoeff_re_add_im _ _ _ _ _ (by omega),
          blochPencilCoeff_re_add_im _ _ _ _ _ (by omega),
          blochPencilCoeff_ofReal _ _ _ _ (by omega)] at ho
        refine mul_left_cancel₀ (a := (-2 : ℂ)) (by norm_num) ?_
        rw [ho]; simp only [Submodule.coe_sub, Submodule.coe_neg, Pi.sub_apply, Pi.neg_apply]
        push_cast; apply Complex.ext <;> simp <;> ring
  have hc3 : floquetPencilCoeff σ k Vpp 0 η₃re =
      -floquetPencilCoeff σ k Vpp 1 η₂re - floquetPencilCoeff σ k Vpp 2 η₁re -
        floquetPencilCoeff σ k Vpp 3 ξ₁ ∧
      floquetPencilCoeff σ k Vpp 0 η₃im =
      -floquetPencilCoeff σ k Vpp 1 η₂im - floquetPencilCoeff σ k Vpp 2 η₁im :=
    hsplit_sp _ _ (-floquetPencilCoeff σ k Vpp 1 η₂re - floquetPencilCoeff σ k Vpp 2 η₁re -
        floquetPencilCoeff σ k Vpp 3 ξ₁)
      (-floquetPencilCoeff σ k Vpp 1 η₂im - floquetPencilCoeff σ k Vpp 2 η₁im) fun z ↦ by
        have ho := bloch_order3_eq hIν h0ν hW8 hμ heig hW0 hμ0 hμ1 hμ2 hμ3 z
        rw [hD3, hD2, hD1] at ho; simp_rw [blochPencilCoeff_const_mul] at ho
        rw [blochPencilCoeff_re_add_im _ _ _ _ _ (by omega),
          blochPencilCoeff_re_add_im _ _ _ _ _ (by omega),
          blochPencilCoeff_re_add_im _ _ _ _ _ (by omega),
          blochPencilCoeff_ofReal _ _ _ _ (by omega)] at ho
        refine mul_left_cancel₀ (a := (-6 : ℂ) * Complex.I)
          (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_
        rw [ho]; simp only [Submodule.coe_sub, Submodule.coe_neg, Pi.sub_apply, Pi.neg_apply]
        push_cast; apply Complex.ext <;> simp <;> ring
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.1 (hker ▸ LinearMap.mem_ker.2 hc1.2)
  have hker2 : η₂im - c₁ • η₁re ∈ LinearMap.ker (floquetPencilCoeff σ k Vpp 0) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hc2.2, hc1.1, ← hc₁, map_smul]
    simp only [smul_neg, sub_self]
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.1 (hker ▸ hker2)
  have hη₂im : η₂im = c₁ • η₁re + c₂ • ξ₁ := by rw [hc₂, add_comm, sub_add_cancel]
  have hker3 : η₃im - c₁ • η₂re - c₂ • η₁re ∈ LinearMap.ker (floquetPencilCoeff σ k Vpp 0) := by
    rw [LinearMap.mem_ker, map_sub, map_sub, map_smul, map_smul, hc3.2, hc2.1, hc1.1, hη₂im,
      ← hc₁]
    simp only [map_add, map_smul, smul_sub, smul_neg]; abel
  obtain ⟨c₃, hc₃⟩ := Submodule.mem_span_singleton.1 (hker ▸ hker3)
  have hη₃im : η₃im = c₁ • η₂re + c₂ • η₁re + c₃ • ξ₁ := by rw [hc₃]; abel
  have hM0_ξ₁ : floquetPencilCoeff σ k Vpp 0 ξ₁ = 0 :=
    LinearMap.mem_ker.1 (hker ▸ Submodule.mem_span_singleton_self ξ₁)
  let W₄ : ℝ → ℂ := fun z ↦ iteratedDeriv 4 (fun ν ↦ W ν z) 0
  have hlhs0 : blochInnerProdReal ξ₁.1 (blochPencilCoeff σ k Vpp.1 0 W₄) = 0 :=
    blochInnerProdReal_floquetZero_eq_zero hM0_ξ₁
      (bloch_paramDeriv_contDiff hIν h0ν hW8 (j := 4) (by omega))
      (partialFst_iterate_periodic_complex hIν hWper 4 h0ν)
  let rhsR : SmoothPeriodic := floquetPencilCoeff σ k 0 1 η₃re +
    floquetPencilCoeff σ k 0 2 η₂re + floquetPencilCoeff σ k 0 3 η₁re +
    floquetPencilCoeff σ k 0 4 ξ₁
  let rhsI : SmoothPeriodic := floquetPencilCoeff σ k 0 1 η₃im +
    floquetPencilCoeff σ k 0 2 η₂im + floquetPencilCoeff σ k 0 3 η₁im
  have heq_fn : blochPencilCoeff σ k Vpp.1 0 W₄ = fun z ↦
      iteratedDeriv 4 μ 0 * (ξ₁.1 z : ℂ) -
      (24 : ℂ) * ((rhsR.1 z : ℂ) + Complex.I * (rhsI.1 z : ℂ)) := funext fun z ↦ by
    have h4o := bloch_order4_eq hIν h0ν hW8 hμ heig hW0 hμ0 hμ1 hμ2 hμ3 z
    change blochPencilCoeff σ k Vpp.1 0 W₄ z = _ at h4o
    rw [h4o, hD3, hD2, hD1]; simp_rw [blochPencilCoeff_const_mul]
    rw [blochPencilCoeff_re_add_im _ _ _ _ _ (by omega),
      blochPencilCoeff_re_add_im _ _ _ _ _ (by omega),
      blochPencilCoeff_re_add_im _ _ _ _ _ (by omega),
      blochPencilCoeff_ofReal _ _ _ _ (by omega),
      floquetPencilCoeff_indep_Vpp σ k Vpp η₃re (by omega) (by omega),
      floquetPencilCoeff_indep_Vpp σ k Vpp η₃im (by omega) (by omega),
      floquetPencilCoeff_indep_Vpp σ k Vpp η₂re (by omega) (by omega),
      floquetPencilCoeff_indep_Vpp σ k Vpp η₂im (by omega) (by omega),
      floquetPencilCoeff_indep_Vpp σ k Vpp η₁re (by omega) (by omega),
      floquetPencilCoeff_indep_Vpp σ k Vpp η₁im (by omega) (by omega),
      floquetPencilCoeff_indep_Vpp σ k Vpp ξ₁ (by omega) (by omega)]
    simp only [rhsR, rhsI, Submodule.coe_add, Pi.add_apply]; push_cast
    apply Complex.ext <;> simp <;> ring
  have hξc := Complex.continuous_ofReal.comp (smoothPeriodic_contDiff_nat ξ₁ 0).continuous
  have hRc := Complex.continuous_ofReal.comp (smoothPeriodic_contDiff_nat rhsR 0).continuous
  have hIc := Complex.continuous_ofReal.comp (smoothPeriodic_contDiff_nat rhsI 0).continuous
  have hi : ∀ {f : ℝ → ℂ}, Continuous f →
      IntervalIntegrable (fun z ↦ (ξ₁.1 z : ℂ) * f z) volume 0 (2 * Real.pi) := fun hf ↦
    (hξc.mul hf).intervalIntegrable _ _
  rw [heq_fn, blochInnerProdReal_sub_right
      (hi (f := fun z ↦ iteratedDeriv 4 μ 0 * (ξ₁.1 z : ℂ)) (continuous_const.mul hξc))
      (hi (f := fun z ↦ (24 : ℂ) * ((rhsR.1 z : ℂ) + Complex.I * (rhsI.1 z : ℂ)))
        (continuous_const.mul (hRc.add (continuous_const.mul hIc)))),
    blochInnerProdReal_const_mul_right, blochInnerProdReal_const_mul_right,
    blochInnerProdReal_add_right (hi (f := fun z ↦ (rhsR.1 z : ℂ)) hRc)
      (hi (f := fun z ↦ Complex.I * (rhsI.1 z : ℂ)) (continuous_const.mul hIc)),
    blochInnerProdReal_const_mul_right, blochInnerProdReal_ofReal, blochInnerProdReal_ofReal,
    blochInnerProdReal_ofReal] at hlhs0
  have hK_re : periodicInnerProd ξ₁.1 rhsR.1 = floquetTerminationCoeff σ k ξ₁ ξ₂ ξ₃ ξ₄ := by
    rw [show periodicInnerProd ξ₁.1 rhsR.1 = floquetTerminationCoeff σ k ξ₁ η₁re η₂re η₃re from
      (by rw [floquetTerminationCoeff_apply, periodicBilinForm_apply])]
    exact floquetTerminationCoeff_gauge_invariant hker h2 h3 h4 hc1.1 hc2.1 hc3.1
  have hK_im : periodicInnerProd ξ₁.1 rhsI.1 = 0 := by
    have hobs3 := floquet_obstruction_three_pairing_zero hc1.1 hc2.1
    have hobs1 := floquet_obstruction_one_pairing_zero σ k Vpp ξ₁
    have hobs2 : periodicBilinForm ξ₁ (floquetPencilCoeff σ k Vpp 1 η₁re) +
        periodicBilinForm ξ₁ (floquetPencilCoeff σ k Vpp 2 ξ₁) = 0 := by
      rw [← map_add, show floquetPencilCoeff σ k Vpp 1 η₁re + floquetPencilCoeff σ k Vpp 2 ξ₁ =
          -floquetPencilCoeff σ k Vpp 0 η₂re by rw [hc2.1]; abel, map_neg,
        ← floquetPencilCoeff_zero_symm, hM0_ξ₁, map_zero, LinearMap.zero_apply, neg_zero]
    rw [← periodicBilinForm_apply]; dsimp [rhsI]
    rw [← floquetPencilCoeff_indep_Vpp σ k Vpp η₃im (by omega) (by omega),
      ← floquetPencilCoeff_indep_Vpp σ k Vpp η₂im (by omega) (by omega),
      ← floquetPencilCoeff_indep_Vpp σ k Vpp η₁im (by omega) (by omega), hη₃im, hη₂im, ← hc₁]
    simp only [map_add, map_smul, smul_eq_mul]
    simp only [map_sub, map_neg] at hobs3 hobs1
    linear_combination -c₁ * hobs3 + c₂ * hobs2 - c₃ * hobs1
  rw [hK_re, hK_im, Complex.ofReal_zero, mul_zero, add_zero] at hlhs0
  have hpos := periodicBilinForm_self_pos hξ₁; rw [periodicBilinForm_apply] at hpos
  have hne : (periodicInnerProd ξ₁.1 ξ₁.1 : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast at hlhs0 ⊢; exact eq_div_of_mul_eq hne (by linear_combination hlhs0)

/-- **Pure algebraic sign equivalence**: for `0 < d` and `μ₄_re = 24 𝒦 / d`,
`μ₄_re * A_{kkk} < 0 ↔ 𝒦 * A_{kkk} < 0`. -/
theorem bloch_fourthDeriv_sign_iff {d μ₄_re 𝒦 Akkk : ℝ} (hd : 0 < d)
    (hμ₄ : μ₄_re = 24 * 𝒦 / d) :
    μ₄_re * Akkk < 0 ↔ 𝒦 * Akkk < 0 := by
  have hpos : (0 : ℝ) < 24 / d := div_pos (by norm_num) hd
  rw [hμ₄, show (24 * 𝒦 / d) * Akkk = (24 / d) * (𝒦 * Akkk) by ring]
  constructor <;> intro h <;> nlinarith

/-- **Section 4 Bloch hyperbolicity sign criterion (`L1511`)**: whenever `0 < ⟪ξ₁, ξ₁⟫`,
`Re(μ''''(0)) * A_{kkk} < 0 ↔ 𝒦 * A_{kkk} < 0`. -/
theorem bloch_sign_criterion_iff {σ k Akkk : ℝ} {Vpp ξ₁ ξ₂ ξ₃ ξ₄ : SmoothPeriodic}
    (hξ₁ : ξ₁ ≠ 0) (hM0_ξ₁ : floquetPencilCoeff σ k Vpp 0 ξ₁ = 0)
    {Iν : Set ℝ} (hIν : IsOpen Iν) (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    (hWper : ∀ ν ∈ Iν, Function.Periodic (W ν) (2 * Real.pi))
    {μ : ℝ → ℂ} (hμ : ContDiffAt ℝ 4 μ 0)
    (heig : ∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp.1 ν (W ν) z = μ ν * W ν z)
    (hW0 : ∀ z, W 0 z = (ξ₁.1 z : ℂ))
    (hW1 : ∀ z, deriv (fun ν ↦ W ν z) 0 = Complex.I * (ξ₂.1 z : ℂ))
    (hW2 : ∀ z, iteratedDeriv 2 (fun ν ↦ W ν z) 0 = (-2 : ℂ) * (ξ₃.1 z : ℂ))
    (hW3 : ∀ z, iteratedDeriv 3 (fun ν ↦ W ν z) 0 = -6 * Complex.I * (ξ₄.1 z : ℂ))
    (hμ0 : μ 0 = 0) (hμ1 : deriv μ 0 = 0) (hμ2 : iteratedDeriv 2 μ 0 = 0)
    (hμ3 : iteratedDeriv 3 μ 0 = 0) :
    (iteratedDeriv 4 μ 0).re * Akkk < 0 ↔
      floquetTerminationCoeff σ k ξ₁ ξ₂ ξ₃ ξ₄ * Akkk < 0 := by
  have h4 := congrArg Complex.re (bloch_fourthDeriv_eq hξ₁ hM0_ξ₁ hIν h0ν hW hWper hμ heig
    hW0 hW1 hW2 hW3 hμ0 hμ1 hμ2 hμ3)
  simp only [Complex.ofReal_re] at h4
  have hpos := periodicBilinForm_self_pos hξ₁; rw [periodicBilinForm_apply] at hpos
  exact bloch_fourthDeriv_sign_iff hpos h4

end BlochExpansion

/-! ### 4. Appendix D Case-1 Denominator-Scaling Discrepancy -/

section BlochScalingDiscrepancy

private lemma floquetTerminationCoeff_zero_rest (σ k : ℝ) (ξ₁ : SmoothPeriodic) :
    floquetTerminationCoeff σ k ξ₁ 0 0 0 = periodicInnerProd ξ₁.1 ξ₁.1 := by
  rw [floquetTerminationCoeff_apply, map_zero, map_zero, map_zero, zero_add, zero_add,
    zero_add, floquetPencilCoeff_four, LinearMap.id_apply, periodicBilinForm_apply]

/-- **Bloch eigenvalue scaling invariance**: multiplying any Bloch eigenfunction `W` by a
constant `c : ℂ` leaves the Bloch eigenvalue `μ` unchanged. -/
theorem blochEigenvalue_scale_invariant (σ k : ℝ) (Vpp : ℝ → ℝ) (ν : ℝ) (c μ : ℂ)
    (W : ℝ → ℂ) (heig : ∀ z, blochOperator σ k Vpp ν W z = μ * W z) (z : ℝ) :
    blochOperator σ k Vpp ν (fun w ↦ c * W w) z = μ * (c * W z) := by
  rw [blochOperator_const_mul, heig z]; ring

/-- Removing the denominator `d = ⟪û_z, û_z⟫` from `-2 A_k / d` or `24 𝒦 / d` occurs iff
`d = 1` (when `A_k ≠ 0` or `𝒦 ≠ 0` respectively). -/
theorem bloch_denominator_removal_iff {d : ℝ} (hd : 0 < d) :
    (∀ Ak : ℝ, Ak ≠ 0 → (-2 * Ak / d = -2 * Ak ↔ d = 1)) ∧
    (∀ 𝒦 : ℝ, 𝒦 ≠ 0 → (24 * 𝒦 / d = 24 * 𝒦 ↔ d = 1)) := by
  have hdiv : ∀ {a : ℝ}, a ≠ 0 → (a / d = a ↔ d = 1) := fun ha ↦ by
    rw [div_eq_iff hd.ne']
    exact ⟨fun h ↦ mul_left_cancel₀ ha (by linarith), fun h ↦ by rw [h, mul_one]⟩
  exact ⟨fun Ak hAk ↦ hdiv (mul_ne_zero (by norm_num) hAk),
    fun 𝒦 h𝒦 ↦ hdiv (mul_ne_zero (by norm_num) h𝒦)⟩

/-- For `û(z) = 2 sin z`, `⟪û_z, û_z⟫ = 2 ≠ 1`. -/
theorem two_mul_sin_innerProd_eq_two :
    let u : ℝ → ℝ := fun z ↦ 2 * Real.sin z
    periodicInnerProd (deriv u) (deriv u) = 2 ∧
      periodicInnerProd (deriv u) (deriv u) ≠ 1 := by
  intro u
  have hd : deriv u = fun z ↦ 2 * Real.cos z := funext fun z ↦ by
    dsimp [u]; rw [deriv_const_mul_field, Real.deriv_sin]
  have hip : periodicInnerProd (deriv u) (deriv u) = 2 := by
    rw [periodicInnerProd_apply, hd]
    simp_rw [show ∀ z, 2 * Real.cos z * (2 * Real.cos z) = 4 * Real.cos z ^ 2 from
        fun z ↦ by ring,
      intervalIntegral.integral_const_mul, integral_cos_sq, Real.sin_zero, Real.sin_two_pi,
      mul_zero, sub_zero, zero_add]
    field_simp [Real.pi_ne_zero]; ring
  exact ⟨hip, by rw [hip]; norm_num⟩

/-- Concrete `SmoothPeriodic` witness `û(z) = 2 sin z` at `σ = 1, k = 1, V'' = 0` satisfying
`(3.2)`, `M_0(û_z) = 0`, `⟪û_z, û_z⟫ = 2 ≠ 1`, and `𝒦 = 2 ≠ 0`
(so `24 𝒦 / ⟪û_z, û_z⟫ = 24 ≠ 48`). -/
theorem two_mul_sin_smoothPeriodic_witness :
    let uP : SmoothPeriodic :=
      ⟨fun z ↦ 2 * Real.sin z, mem_smoothPeriodic.mpr
        ⟨contDiff_const.mul Real.contDiff_sin, fun z ↦ by dsimp only; rw [Real.sin_periodic z]⟩⟩
    (∀ z, rescaledFourthOrderResidual 1 (fun _ ↦ 0) 1 uP.1 z = 0) ∧
    floquetPencilCoeff 1 1 0 0 (periodicDerivOp uP) = 0 ∧
    periodicDerivOp uP ≠ 0 ∧
    periodicInnerProd (periodicDerivOp uP).1 (periodicDerivOp uP).1 = 2 ∧
    floquetTerminationCoeff 1 1 (periodicDerivOp uP) 0 0 0 = 2 ∧
    24 * floquetTerminationCoeff 1 1 (periodicDerivOp uP) 0 0 0 /
      periodicInnerProd (periodicDerivOp uP).1 (periodicDerivOp uP).1 ≠
      24 * floquetTerminationCoeff 1 1 (periodicDerivOp uP) 0 0 0 := by
  intro uP
  have hd1 : deriv uP.1 = fun z ↦ 2 * Real.cos z := funext fun z ↦ by
    dsimp [uP]; rw [deriv_const_mul_field, Real.deriv_sin]
  have hd2 : iteratedDeriv 2 uP.1 = fun z ↦ -(2 * Real.sin z) := funext fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const_mul_field, Real.deriv_cos]; ring
  have hd4 : iteratedDeriv 4 uP.1 = fun z ↦ 2 * Real.sin z := funext fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hd2,
      show deriv (fun w ↦ -(2 * Real.sin w)) = fun w ↦ -(2 * Real.cos w) from funext fun w ↦
        ((Real.hasDerivAt_sin w).const_mul 2).neg.deriv]
    simp
  have hres : ∀ z, rescaledFourthOrderResidual 1 (fun _ ↦ 0) 1 uP.1 z = 0 := fun z ↦ by
    simp only [rescaledFourthOrderResidual_apply, hd4, hd2]; ring
  have hker : floquetPencilCoeff 1 1 0 0 (periodicDerivOp uP) = 0 :=
    floquetPencilCoeff_zero_deriv_eq_zero (V' := fun _ ↦ 0) (V'' := fun _ ↦ 0)
      (fun y ↦ hasDerivAt_const y 0) (fun _ ↦ rfl) hres
  have hne : periodicDerivOp uP ≠ 0 := fun h ↦ by
    have hval := congrFun (congrArg Subtype.val h) 0; simp [uP, Real.cos_zero] at hval
  have hip : periodicInnerProd (periodicDerivOp uP).1 (periodicDerivOp uP).1 = 2 := by
    simpa [periodicDerivOp_apply, uP] using two_mul_sin_innerProd_eq_two.1
  have hK : floquetTerminationCoeff 1 1 (periodicDerivOp uP) 0 0 0 = 2 :=
    (floquetTerminationCoeff_zero_rest 1 1 _).trans hip
  exact ⟨hres, hker, hne, hip, hK, by rw [hK, hip]; norm_num⟩

/-- **General Case-1 rescaling discrepancy (`L2279–2280, L2314–2315`)**: rescaling `W` by
`1 / ⟪û_z, û_z⟫` leaves `blochOperator` eigenvalues `μ(ν)` invariant, so the denominator
`⟪û_z, û_z⟫` remains in `μ''(0) = -2 A_k / ⟪û_z, û_z⟫` and `μ''''(0) = 24 𝒦 / ⟪û_z, û_z⟫`,
and disappears iff `⟪û_z, û_z⟫ = 1`. -/
theorem bloch_rescaled_eigenbranch_discrepancy {σ : ℝ} {V' V'' : ℝ → ℝ} {I Iν : Set ℝ}
    (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV' : ∀ y, HasDerivAt V' (V'' y) y)
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k z))
    (hξ₁ : periodicDerivOp (smoothPeriodicSlice hk hu hper) ≠ 0)
    (hIν : IsOpen Iν) (h0ν : (0 : ℝ) ∈ Iν) {W : ℝ → ℝ → ℂ}
    (hW : ContDiffOn ℝ 8 (Function.uncurry W) (Iν ×ˢ Set.univ))
    (hWper : ∀ ν ∈ Iν, Function.Periodic (W ν) (2 * Real.pi))
    {μ : ℝ → ℂ} (hμ : ContDiffAt ℝ 4 μ 0)
    (heig : ∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp.1 ν (W ν) z = μ ν * W ν z)
    (hW0 : ∀ z, W 0 z = ((periodicDerivOp (smoothPeriodicSlice hk hu hper)).1 z : ℂ))
    (hW1 : ∀ z, deriv (fun ν ↦ W ν z) 0 =
      Complex.I * ((smoothPeriodicParamDeriv hI hk hu hper).1 z : ℂ))
    (hμ0 : μ 0 = 0) (hμ1 : deriv μ 0 = 0) :
    let us := smoothPeriodicSlice hk hu hper
    let uk := smoothPeriodicParamDeriv hI hk hu hper
    let ξ₁ := periodicDerivOp us
    let Ak := deriv (fun k' ↦ periodicAction σ k' (û k')) k
    let W_scaled : ℝ → ℝ → ℂ := fun ν z ↦
      ((periodicInnerProd ξ₁.1 ξ₁.1 : ℝ) : ℂ)⁻¹ * W ν z
    (∀ z, W_scaled 0 z = (ξ₁.1 z : ℂ) / (periodicInnerProd ξ₁.1 ξ₁.1 : ℂ)) ∧
    (∀ ν ∈ Iν, ∀ z, blochOperator σ k Vpp.1 ν (W_scaled ν) z = μ ν * W_scaled ν z) ∧
    (Ak ≠ 0 → (iteratedDeriv 2 μ 0 = ((-2 * Ak : ℝ) : ℂ) ↔
      periodicInnerProd ξ₁.1 ξ₁.1 = 1)) ∧
    (∀ ξ₃ ξ₄ : SmoothPeriodic,
      (∀ z, iteratedDeriv 2 (fun ν ↦ W ν z) 0 = (-2 : ℂ) * (ξ₃.1 z : ℂ)) →
      (∀ z, iteratedDeriv 3 (fun ν ↦ W ν z) 0 = -6 * Complex.I * (ξ₄.1 z : ℂ)) →
      iteratedDeriv 2 μ 0 = 0 → iteratedDeriv 3 μ 0 = 0 →
      floquetTerminationCoeff σ k ξ₁ uk ξ₃ ξ₄ ≠ 0 →
      (iteratedDeriv 4 μ 0 = ((24 * floquetTerminationCoeff σ k ξ₁ uk ξ₃ ξ₄ : ℝ) : ℂ) ↔
        periodicInnerProd ξ₁.1 ξ₁.1 = 1)) := by
  intro us uk ξ₁ Ak W_scaled
  have hpos := periodicBilinForm_self_pos hξ₁; rw [periodicBilinForm_apply] at hpos
  have h2_eq := bloch_secondDeriv_eq hI hk hu hV' hper hres hVpp hξ₁ hIν h0ν hW hWper
    hμ heig hW0 hW1 hμ0 hμ1
  refine ⟨fun z ↦ ?_, fun ν hν z ↦ ?_, fun hAk ↦ ?_, fun ξ₃ ξ₄ hW2 hW3 hμ2 hμ3 hK ↦ ?_⟩
  · dsimp [W_scaled]; rw [hW0 z, div_eq_inv_mul]
  · exact blochEigenvalue_scale_invariant σ k Vpp.1 ν
      ((periodicInnerProd ξ₁.1 ξ₁.1 : ℝ) : ℂ)⁻¹ (μ ν) (W ν) (heig ν hν) z
  · rw [h2_eq, Complex.ofReal_inj]; exact (bloch_denominator_removal_iff hpos).1 Ak hAk
  · have hM0_ξ₁ : floquetPencilCoeff σ k Vpp 0 ξ₁ = 0 :=
      floquetPencilCoeff_zero_deriv_eq_zero hV'
        (fun z ↦ (hVpp z).trans (congrArg V'' (smoothPeriodicSlice_apply hk hu hper z).symm))
        (fun z ↦ by
          rw [show us.1 = û k from funext (smoothPeriodicSlice_apply hk hu hper)]
          exact hres k hk z)
    rw [bloch_fourthDeriv_eq hξ₁ hM0_ξ₁ hIν h0ν hW hWper hμ heig hW0 hW1 hW2 hW3
        hμ0 hμ1 hμ2 hμ3, Complex.ofReal_inj]
    exact (bloch_denominator_removal_iff hpos).2 _ hK

/-- **Concrete unconditional Case-1 counterexample on `û(z) = 2 sin z`**: exhibits explicit
`σ = 0, k = 0, Vpp = 0, W ν z = 2 cos z, μ ν = ν⁴` satisfying `bloch_fourthDeriv_eq` with
`⟪û_z, û_z⟫ = 2 ≠ 1` and `𝒦 = 2 ≠ 0`, where rescaling `W` by `1 / ⟪û_z, û_z⟫ = 1 / 2` preserves
`μ''''(0) = 24 = 12 𝒦 ≠ 48 = 24 𝒦`. -/
theorem bloch_rescaled_two_sin_concrete :
    let uP : SmoothPeriodic :=
      ⟨fun z ↦ 2 * Real.sin z, mem_smoothPeriodic.mpr
        ⟨contDiff_const.mul Real.contDiff_sin, fun z ↦ by dsimp only; rw [Real.sin_periodic z]⟩⟩
    let ξ₁ := periodicDerivOp uP
    let W : ℝ → ℝ → ℂ := fun _ z ↦ (ξ₁.1 z : ℂ)
    let W_scaled : ℝ → ℝ → ℂ := fun ν z ↦
      ((periodicInnerProd ξ₁.1 ξ₁.1 : ℝ) : ℂ)⁻¹ * W ν z
    let μ : ℝ → ℂ := fun ν ↦ (ν : ℂ) ^ 4
    ξ₁ ≠ 0 ∧
    periodicInnerProd ξ₁.1 ξ₁.1 = 2 ∧
    floquetTerminationCoeff 0 0 ξ₁ 0 0 0 = 2 ∧
    (∀ z, W_scaled 0 z = (ξ₁.1 z : ℂ) / (periodicInnerProd ξ₁.1 ξ₁.1 : ℂ)) ∧
    (∀ ν z, blochOperator 0 0 0 ν (W_scaled ν) z = μ ν * W_scaled ν z) ∧
    iteratedDeriv 4 μ 0 = ((12 * floquetTerminationCoeff 0 0 ξ₁ 0 0 0 : ℝ) : ℂ) ∧
    iteratedDeriv 4 μ 0 ≠ ((24 * floquetTerminationCoeff 0 0 ξ₁ 0 0 0 : ℝ) : ℂ) := by
  intro uP ξ₁ W W_scaled μ
  have hne : ξ₁ ≠ 0 := two_mul_sin_smoothPeriodic_witness.2.2.1
  have hip : periodicInnerProd ξ₁.1 ξ₁.1 = 2 := two_mul_sin_smoothPeriodic_witness.2.2.2.1
  have hK : floquetTerminationCoeff 0 0 ξ₁ 0 0 0 = 2 :=
    (floquetTerminationCoeff_zero_rest 0 0 ξ₁).trans hip
  have heig : ∀ ν z, blochOperator 0 0 0 ν (W ν) z = μ ν * W ν z := fun ν z ↦ by
    have hs1 : ∀ (f : ℝ → ℂ) w, blochShiftOp 0 ν f w = Complex.I * (ν : ℂ) * f w := fun f w ↦ by
      rw [blochShiftOp_apply, Complex.ofReal_zero, zero_mul, add_zero]
    have hs2 : ∀ (f : ℝ → ℂ) w, (blochShiftOp 0 ν)^[2] f w = (Complex.I * (ν : ℂ)) ^ 2 * f w :=
      fun f w ↦ by rw [Function.iterate_succ_apply', Function.iterate_one, hs1, hs1]; ring
    have hs4 : (blochShiftOp 0 ν)^[4] (W ν) z = (Complex.I * (ν : ℂ)) ^ 4 * W ν z := by
      change (blochShiftOp 0 ν)^[2] ((blochShiftOp 0 ν)^[2] (W ν)) z = _; rw [hs2, hs2]; ring
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    rw [blochOperator_apply, hs4, hs2, Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero,
      zero_mul, add_zero, mul_pow, hI4, one_mul]
  have hμ4 : iteratedDeriv 4 μ 0 = 24 := by
    rw [show μ = fun ν : ℝ ↦ (ν : ℂ) ^ 4 from rfl, iteratedDeriv_ofReal_pow_zero 4 4]; norm_num
  refine ⟨hne, hip, hK, fun z ↦ ?_, fun ν z ↦ ?_, ?_, ?_⟩
  · dsimp [W_scaled, W]; rw [div_eq_inv_mul]
  · exact blochEigenvalue_scale_invariant 0 0 0 ν
      ((periodicInnerProd ξ₁.1 ξ₁.1 : ℝ) : ℂ)⁻¹ (μ ν) (W ν) (heig ν) z
  · rw [hμ4, hK]; norm_num
  · rw [hμ4, hK]; norm_num

end BlochScalingDiscrepancy

end Papers.arxiv_2602_05680

