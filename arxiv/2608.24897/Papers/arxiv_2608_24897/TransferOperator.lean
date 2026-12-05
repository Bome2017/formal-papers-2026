module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristiano G. Sabiu, "Exact topology of
   conservative multiplicative cascades: An ultrametric transfer-operator genus",
   arXiv:2608.24897 (v1), https://arxiv.org/abs/2608.24897. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Data.Sym.Card

/-!
# Transfer Operator, Multinomial Atom Complexity, and Topological Functionals

Formalizes the log-density transfer operator `\mathcal{T}` and finite topological functionals of
Section III.B and Result 1 of `arXiv:2608.24897v1`:

1. **Log-density transfer operator** (`transferOp`):
   `(\mathcal{T} P)(x) = n⁻¹ ∑_{i} P(x - c_i)` on `PMF ℝ`, iterating from `δ_0 = PMF.pure 0` to
   `logLaw c j = \mathcal{T}^j δ_0`.
2. **Exact multinomial atom bound (`O(j^{n-1})`)**: every atom of `logLaw c j` lies in the image
   of `Sym β j`, yielding `(logLaw c j).support.Finite` and
   `(logLaw c j).support.ncard ≤ (j + n - 1).choose (n - 1)`, together with exact identification
   of `logLaw c j` as the distribution of i.i.d. sums `∑ r : Fin j, c (u r)`.
3. **Adjoint smoothing & conservative split functionals**: `psi1`, `psi2` (without-replacement
   sibling pair functional), `phiAll` (all-children product `\Phi_4`),
   `tailSmooth` (`S_m = \Psi_1^m`), general-base ancestral-depth pair functional
   `pairFunctional b c j` (`G_j`), and finite-level dyadic plaquette recursion
   `plaquetteFunctional c j` (`F_j`).
4. **Density-space bridge**: multiplicative transfer operator `densityTransferOp` valid for
   arbitrary nonnegative weights (including zero weights such as Sierpinski monofractals),
   matching `logLaw` via `Real.exp` whenever all weights are strictly positive.

## Main declarations

- `Papers.arxiv_2608_24897.uniformBranchPMF`,
  `Papers.arxiv_2608_24897.transferOp`,
  `Papers.arxiv_2608_24897.logLaw`: uniform branching `PMF`, transfer operator `\mathcal{T}`,
  and level-`j` log-density law `P_j = \mathcal{T}^j δ_0`.
- `Papers.arxiv_2608_24897.transferOp_apply`,
  `Papers.arxiv_2608_24897.logLaw_eq_map_sum`,
  `Papers.arxiv_2608_24897.ncard_support_logLaw_le`: exact pointwise shift formula, i.i.d.
  sum law, and `O(j^{n-1})` multinomial atom bound.
- `Papers.arxiv_2608_24897.pairAvg`, `Papers.arxiv_2608_24897.tailSmooth`,
  `Papers.arxiv_2608_24897.psi1`, `Papers.arxiv_2608_24897.psi2`,
  `Papers.arxiv_2608_24897.phiAll`, `Papers.arxiv_2608_24897.pairFunctional`,
  `Papers.arxiv_2608_24897.plaquetteFunctional`,
  `Papers.arxiv_2608_24897.thresholdTest`: topological exceedance functionals.
- `Papers.arxiv_2608_24897.densityTransferOp`, `Papers.arxiv_2608_24897.densityLaw`,
  `Papers.arxiv_2608_24897.densityLaw_eq_map_exp_logLaw`: multiplicative density-space bridge.

## Source correspondence

- `paper1_letter.tex`:
  - Eq. `\eqref{eq:transfer}`: `transferOp`, `transferOp_apply`, `transferOp_apply_toReal`,
    `logLaw`.
  - Eq. `\eqref{eq:pair}` and `\eqref{eq:psi2}`: `tailSmooth`, `psi2`, `pairFunctional`,
    `pairFunctional_two`.
  - Eq. `\eqref{eq:plaq}`: `phiAll`, `psi1`, `plaquetteFunctional`.
  - Result 1 complexity & general-base weights: `ncard_support_logLaw_le`,
    `sum_ancestralWeight_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_24897

noncomputable section

open MeasureTheory Real
open scoped BigOperators ENNReal

private lemma ennreal_tsum_finset_sum {α ι : Type*} (s : Finset ι) (f : α → ι → ℝ≥0∞) :
    ∑' x : α, ∑ i ∈ s, f x i = ∑ i ∈ s, ∑' x : α, f x i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [tsum_add, ih]

/-- Map from unordered `j`-tuples `Sym β j` to multinomial log-density atoms `∑_{i} k_i c_i`. -/
def symAtom {β : Type*} (c : β → ℝ) {j : ℕ} (s : Sym β j) : ℝ :=
  (s.val.map c).sum

lemma symAtom_def {β : Type*} (c : β → ℝ) {j : ℕ} (s : Sym β j) :
    symAtom c s = (s.val.map c).sum := rfl

@[simp]
lemma symAtom_nil {β : Type*} (c : β → ℝ) : symAtom c (Sym.nil : Sym β 0) = 0 := by
  simp [symAtom_def]

@[simp]
lemma symAtom_cons {β : Type*} (c : β → ℝ) {j : ℕ} (i : β) (s : Sym β j) :
    symAtom c (Sym.cons i s) = c i + symAtom c s := by
  rw [symAtom_def, symAtom_def]
  change ((i ::ₘ s.val).map c).sum = c i + (s.val.map c).sum
  rw [Multiset.map_cons, Multiset.sum_cons]

section TransferOperator

/-- Uniform probability mass function on a finite nonempty branching alphabet `β`. -/
def uniformBranchPMF (β : Type*) [Fintype β] [Nonempty β] : PMF β :=
  PMF.ofFintype (fun _ ↦ (Fintype.card β : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

lemma uniformBranchPMF_def (β : Type*) [Fintype β] [Nonempty β] :
    uniformBranchPMF β = PMF.ofFintype (fun _ ↦ (Fintype.card β : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)]) := rfl

@[simp]
lemma uniformBranchPMF_apply {β : Type*} [Fintype β] [Nonempty β] (b : β) :
    uniformBranchPMF β b = (Fintype.card β : ℝ≥0∞)⁻¹ := rfl

@[simp]
lemma support_uniformBranchPMF (β : Type*) [Fintype β] [Nonempty β] :
    (uniformBranchPMF β).support = Set.univ := by
  ext b
  simp [PMF.mem_support_iff, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]

variable {β : Type*} [Fintype β] [Nonempty β]

/-- Log-density transfer operator `(\mathcal{T} P)(x) = n⁻¹ ∑_{i} P(x - c_i)`. -/
def transferOp (c : β → ℝ) (P : PMF ℝ) : PMF ℝ :=
  P.bind fun y ↦ (uniformBranchPMF β).map fun i ↦ y + c i

lemma transferOp_def (c : β → ℝ) (P : PMF ℝ) :
    transferOp c P = P.bind fun y ↦ (uniformBranchPMF β).map fun i ↦ y + c i := rfl

/-- Exact pointwise formula for `transferOp`. -/
theorem transferOp_apply (c : β → ℝ) (P : PMF ℝ) (x : ℝ) :
    transferOp c P x = (Fintype.card β : ℝ≥0∞)⁻¹ * ∑ i : β, P (x - c i) := by
  classical
  rw [transferOp_def, PMF.bind_apply]
  have hterm : ∀ y : ℝ, P y * ((uniformBranchPMF β).map fun i ↦ y + c i) x =
      ∑ i : β, if y = x - c i then P y * (Fintype.card β : ℝ≥0∞)⁻¹ else 0 := by
    intro y
    rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) (fun i hi ↦ absurd (Finset.mem_univ i) hi),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (x = y + c i) ↔ (y = x - c i) := by
      constructor <;> intro h <;> linarith
    by_cases h : y = x - c i
    · have hx : (x = y + c i) = True := eq_true (heq.mpr h)
      have hy : (y = x - c i) = True := eq_true h
      simp only [hx, hy, ite_true, uniformBranchPMF_apply]
    · have hx : (x = y + c i) = False := eq_false fun hx' ↦ h (heq.mp hx')
      have hy : (y = x - c i) = False := eq_false h
      simp only [hx, hy, ite_false, mul_zero]
  simp_rw [hterm]
  rw [ennreal_tsum_finset_sum Finset.univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tsum_eq_single (x - c i)]
  · simp [mul_comm]
  · intro y hy
    simp [hy]

/-- Real-valued pointwise formula for `transferOp`. -/
theorem transferOp_apply_toReal (c : β → ℝ) (P : PMF ℝ) (x : ℝ) :
    (transferOp c P x).toReal = (Fintype.card β : ℝ)⁻¹ * ∑ i : β, (P (x - c i)).toReal := by
  rw [transferOp_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun i _ ↦ P.apply_ne_top (x - c i))]

/-- Level-`j` log-density distribution `P_j = \mathcal{T}^j δ_0`. -/
def logLaw (c : β → ℝ) (j : ℕ) : PMF ℝ :=
  (transferOp c)^[j] (PMF.pure 0)

lemma logLaw_def (c : β → ℝ) (j : ℕ) :
    logLaw c j = (transferOp c)^[j] (PMF.pure 0) := rfl

@[simp]
lemma logLaw_zero (c : β → ℝ) : logLaw c 0 = PMF.pure 0 := rfl

@[simp]
lemma logLaw_succ (c : β → ℝ) (j : ℕ) :
    logLaw c (j + 1) = transferOp c (logLaw c j) :=
  Function.iterate_succ_apply' (transferOp c) j (PMF.pure 0)

private lemma support_transferOp (c : β → ℝ) (P : PMF ℝ) :
    (transferOp c P).support = {x | ∃ y ∈ P.support, ∃ i : β, y + c i = x} := by
  ext x
  simp [transferOp_def]

/-- Every atom of `logLaw c j` is a multinomial combination `symAtom c s` for some `s : Sym β j`. -/
theorem support_logLaw_subset_range_symAtom (c : β → ℝ) (j : ℕ) :
    (logLaw c j).support ⊆ Set.range (symAtom c (j := j)) := by
  induction j with
  | zero =>
    intro x hx
    simp only [logLaw_zero, PMF.support_pure, Set.mem_singleton_iff] at hx
    refine ⟨Sym.nil, ?_⟩
    simp [hx]
  | succ j ih =>
    intro x hx
    rw [logLaw_succ, support_transferOp] at hx
    rcases hx with ⟨y, hy, i, rfl⟩
    obtain ⟨s, rfl⟩ := ih hy
    refine ⟨Sym.cons i s, ?_⟩
    rw [symAtom_cons, add_comm]

/-- `logLaw c j` has finite support for every `j`. -/
theorem finite_support_logLaw (c : β → ℝ) (j : ℕ) :
    (logLaw c j).support.Finite :=
  (Set.finite_range (symAtom c (j := j))).subset (support_logLaw_subset_range_symAtom c j)

/-- Polynomial atom count bound `O(j^{n-1})`: the support of `logLaw c j` has cardinality at most
`Nat.choose (j + n - 1) (n - 1)`. -/
theorem ncard_support_logLaw_le (c : β → ℝ) (j : ℕ) :
    (logLaw c j).support.ncard ≤ Nat.choose (j + Fintype.card β - 1) (Fintype.card β - 1) := by
  classical
  have h1 : (logLaw c j).support.ncard ≤ (Set.range (symAtom c (j := j))).ncard :=
    Set.ncard_le_ncard (support_logLaw_subset_range_symAtom c j) (Set.finite_range _)
  have h2 : (Set.range (symAtom c (j := j))).ncard ≤ Fintype.card (Sym β j) := by
    have hrange : Set.range (symAtom c (j := j)) =
        ↑(Finset.image (symAtom c (j := j)) Finset.univ) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [hrange, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans_eq Finset.card_univ
  have hcard : Fintype.card (Sym β j) =
      Nat.choose (j + Fintype.card β - 1) (Fintype.card β - 1) := by
    rw [Sym.card_sym_eq_choose]
    have hle : j ≤ Fintype.card β + j - 1 := by
      have : 1 ≤ Fintype.card β := Fintype.card_pos
      omega
    rw [← Nat.choose_symm hle]
    congr 1
    · omega
    · have : 1 ≤ Fintype.card β := Fintype.card_pos
      omega
  exact (h1.trans h2).trans_eq hcard

private lemma uniformBranchPMF_fin_tail_head (j : ℕ) :
    (uniformBranchPMF (Fin (j + 1) → β)).map (fun u ↦ (fun r : Fin j ↦ u r.succ, u 0)) =
      (uniformBranchPMF (Fin j → β)).bind (fun v ↦ (uniformBranchPMF β).map fun b ↦ (v, b)) := by
  ext ⟨v, b⟩
  rw [PMF.map_apply, PMF.bind_apply]
  let u₀ : Fin (j + 1) → β := Fin.cons b v
  have huniq : ∀ u : Fin (j + 1) → β, (v, b) = (fun r : Fin j ↦ u r.succ, u 0) ↔ u = u₀ := by
    intro u
    constructor
    · intro h
      obtain ⟨htail, h0⟩ := Prod.mk.inj h
      ext r
      refine Fin.cases ?_ (fun r' ↦ ?_) r
      · exact h0.symm
      · exact (congrFun htail r').symm
    · rintro rfl
      ext <;> simp [u₀]
  trans (Fintype.card β : ℝ≥0∞)⁻¹ ^ (j + 1)
  · rw [tsum_eq_single u₀]
    · have h0 : (v, b) = (fun r : Fin j ↦ u₀ r.succ, u₀ 0) := (huniq u₀).mpr rfl
      simp only [h0, ite_true, uniformBranchPMF_apply, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow, ENNReal.inv_pow]
    · intro u hu
      have hne : ¬ (v, b) = (fun r : Fin j ↦ u r.succ, u 0) := fun h ↦ hu ((huniq u).mp h)
      simp only [hne, ite_false]
  · symm
    rw [pow_succ, tsum_eq_single v]
    · rw [uniformBranchPMF_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
        ENNReal.inv_pow, PMF.map_apply, tsum_eq_single b]
      · simp
      · intro b' hb'
        simp [hb'.symm]
    · intro v' hv'
      have h0 : ((uniformBranchPMF β).map fun b' ↦ (v', b')) (v, b) = 0 := by
        rw [PMF.map_apply]
        simp [hv'.symm]
      rw [h0, mul_zero]

/-- `logLaw c j` is the exact pushforward of the uniform distribution on `Fin j → β` under the
sum map `u ↦ ∑ r : Fin j, c (u r)`. -/
theorem logLaw_eq_map_sum (c : β → ℝ) (j : ℕ) :
    logLaw c j = (uniformBranchPMF (Fin j → β)).map (fun u ↦ ∑ r : Fin j, c (u r)) := by
  induction j with
  | zero =>
    ext x
    rw [logLaw_zero, PMF.pure_apply, PMF.map_apply,
      tsum_eq_single (fun i : Fin 0 ↦ Fin.elim0 i)]
    · simp
    · intro u hu
      exact absurd (Subsingleton.elim _ _) hu
  | succ j ih =>
    rw [logLaw_succ, ih, transferOp_def, PMF.bind_map]
    have hsplit : (fun u : Fin (j + 1) → β ↦ ∑ r : Fin (j + 1), c (u r)) =
        (fun p : (Fin j → β) × β ↦ (∑ r : Fin j, c (p.1 r)) + c p.2) ∘
          (fun u ↦ (fun r : Fin j ↦ u r.succ, u 0)) := by
      ext u
      simp [Fin.sum_univ_succ, add_comm]
    rw [hsplit, ← PMF.map_comp, uniformBranchPMF_fin_tail_head (β := β) j, PMF.map_bind]
    refine congrArg ((uniformBranchPMF (Fin j → β)).bind) (funext fun v ↦ ?_)
    rw [PMF.map_comp]
    rfl

end TransferOperator

section Functionals

/-- Threshold test indicator `ψ(x) = 1[x > ln ν]`. -/
def thresholdTest (ν x : ℝ) : ℝ :=
  if Real.log ν < x then 1 else 0

lemma thresholdTest_def (ν x : ℝ) :
    thresholdTest ν x = if Real.log ν < x then 1 else 0 := rfl

@[simp]
lemma thresholdTest_of_lt {ν x : ℝ} (h : Real.log ν < x) : thresholdTest ν x = 1 := by
  simp [thresholdTest_def, h]

@[simp]
lemma thresholdTest_of_le {ν x : ℝ} (h : x ≤ Real.log ν) : thresholdTest ν x = 0 := by
  simp [thresholdTest_def, h]

/-- Density-space threshold test indicator `1[ρ > ν]`. -/
def densityThresholdTest (ν ρ : ℝ) : ℝ :=
  if ν < ρ then 1 else 0

lemma densityThresholdTest_def (ν ρ : ℝ) :
    densityThresholdTest ν ρ = if ν < ρ then 1 else 0 := rfl

@[simp]
lemma densityThresholdTest_exp {ν x : ℝ} (hν : 0 < ν) :
    densityThresholdTest ν (Real.exp x) = thresholdTest ν x := by
  have heq : (ν < Real.exp x) ↔ (Real.log ν < x) := by
    conv_lhs => rw [← Real.exp_log hν]
    exact Real.exp_lt_exp
  simp only [densityThresholdTest_def, thresholdTest_def, heq]

/-- Expectation pairing `⟨P, ϕ⟩ = ∑' x, (P x).toReal * ϕ x`. -/
def pairAvg (P : PMF ℝ) (ϕ : ℝ → ℝ) : ℝ :=
  ∑' x : ℝ, (P x).toReal * ϕ x

lemma pairAvg_def (P : PMF ℝ) (ϕ : ℝ → ℝ) :
    pairAvg P ϕ = ∑' x : ℝ, (P x).toReal * ϕ x := rfl

@[simp]
lemma pairAvg_pure (a : ℝ) (ϕ : ℝ → ℝ) :
    pairAvg (PMF.pure a) ϕ = ϕ a := by
  rw [pairAvg_def, tsum_eq_single a]
  · simp
  · intro x hx
    simp [PMF.pure_apply_of_ne _ _ hx]

/-- When `P` has finite support `hP`, `pairAvg P ϕ` reduces to a finite sum over `hP.toFinset`. -/
theorem pairAvg_eq_sum {P : PMF ℝ} (hP : P.support.Finite) (ϕ : ℝ → ℝ) :
    pairAvg P ϕ = ∑ x ∈ hP.toFinset, (P x).toReal * ϕ x := by
  rw [pairAvg_def]
  refine tsum_eq_sum fun x hx ↦ ?_
  have h0 : P x = 0 := (P.apply_eq_zero_iff x).mpr fun hmem ↦ hx (hP.mem_toFinset.mpr hmem)
  simp [h0]

private lemma finset_sum_measure_apply {ι : Type*} (t : Finset ι) (μ : ι → Measure ℝ)
    (s : Set ℝ) : (∑ i ∈ t, μ i) s = ∑ i ∈ t, μ i s := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

/-- When `P` has finite support, `P.toMeasure` is a finite linear combination of Dirac measures. -/
theorem toMeasure_eq_sum_dirac {P : PMF ℝ} (hP : P.support.Finite) :
    P.toMeasure = ∑ x ∈ hP.toFinset, P x • Measure.dirac x := by
  ext s hs
  rw [P.toMeasure_apply hs, finset_sum_measure_apply]
  have hfin : (∑' x : ℝ, s.indicator P x) = ∑ x ∈ hP.toFinset, s.indicator P x := by
    refine tsum_eq_sum fun x hx ↦ ?_
    have h0 : P x = 0 := (P.apply_eq_zero_iff x).mpr fun hmem ↦ hx (hP.mem_toFinset.mpr hmem)
    simp [h0]
  rw [hfin]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hx : x ∈ s <;> simp [hx]

/-- For finite-support `P : PMF ℝ`, `pairAvg P ϕ` equals `∫ x, ϕ x ∂P.toMeasure`. -/
theorem pairAvg_eq_integral {P : PMF ℝ} (hP : P.support.Finite) (ϕ : ℝ → ℝ) :
    pairAvg P ϕ = ∫ x, ϕ x ∂P.toMeasure := by
  have hint : Integrable ϕ P.toMeasure := by
    rw [← P.restrict_toMeasure_support]
    exact IntegrableOn.of_finite hP
  rw [P.integral_eq_tsum ϕ hint, pairAvg_def]
  simp_rw [smul_eq_mul]

/-- Tail exceedance integral `∫_{ln ν}^∞ P = ⟨P, ψ⟩` for finite-support `PMF ℝ`. -/
theorem toMeasure_Ioi_eq_pairAvg {P : PMF ℝ} (hP : P.support.Finite) (ν : ℝ) :
    (P.toMeasure (Set.Ioi (Real.log ν))).toReal = pairAvg P (thresholdTest ν) := by
  classical
  rw [P.toMeasure_apply measurableSet_Ioi, pairAvg_eq_sum hP]
  have hfin : (∑' x : ℝ, (Set.Ioi (Real.log ν)).indicator P x) =
      ∑ x ∈ hP.toFinset, (Set.Ioi (Real.log ν)).indicator P x := by
    refine tsum_eq_sum fun x hx ↦ ?_
    have h0 : P x = 0 := (P.apply_eq_zero_iff x).mpr fun hmem ↦ hx (hP.mem_toFinset.mpr hmem)
    simp [Set.indicator_apply, h0]
  rw [hfin, ENNReal.toReal_sum (fun x _ ↦ by
    by_cases hx : x ∈ Set.Ioi (Real.log ν)
    · simp [hx, P.apply_ne_top]
    · simp [hx])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : Real.log ν < x
  · simp [hx]
  · have hx' : x ∉ Set.Ioi (Real.log ν) := by simpa using hx
    simp [Set.indicator_of_notMem hx', thresholdTest_of_le (not_lt.mp hx)]

/-- Single-child averaging functional `Ψ₁[ϕ](x) = n⁻¹ ∑_i ϕ(x + c_i)`. -/
def psi1 {β : Type*} [Fintype β] (c : β → ℝ) (ϕ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Fintype.card β : ℝ)⁻¹ * ∑ i : β, ϕ (x + c i)

lemma psi1_def {β : Type*} [Fintype β] (c : β → ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    psi1 c ϕ x = (Fintype.card β : ℝ)⁻¹ * ∑ i : β, ϕ (x + c i) := rfl

/-- Without-replacement sibling-pair functional
`Ψ₂[ϕ](x) = (n(n - 1))⁻¹ ∑_{i ≠ i'} ϕ(x + c_i) ϕ(x + c_{i'})`. -/
def psi2 {β : Type*} [Fintype β] (c : β → ℝ) (ϕ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1))⁻¹ *
    ((∑ i : β, ∑ i' : β, ϕ (x + c i) * ϕ (x + c i')) - ∑ i : β, ϕ (x + c i) * ϕ (x + c i))

lemma psi2_def {β : Type*} [Fintype β] (c : β → ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    psi2 c ϕ x =
      ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1))⁻¹ *
        ((∑ i : β, ∑ i' : β, ϕ (x + c i) * ϕ (x + c i')) -
          ∑ i : β, ϕ (x + c i) * ϕ (x + c i)) := rfl

/-- Off-diagonal filtered sum formula for `psi2`. -/
theorem psi2_eq_sum_filter {β : Type*} [Fintype β] [DecidableEq β]
    (c : β → ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    psi2 c ϕ x =
      ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1))⁻¹ *
        ∑ i : β, ∑ i' ∈ Finset.univ.filter (fun i' ↦ i ≠ i'),
          ϕ (x + c i) * ϕ (x + c i') := by
  rw [psi2_def]
  congr 1
  have hsplit : ∀ i : β,
      (∑ i' : β, ϕ (x + c i) * ϕ (x + c i')) =
        ϕ (x + c i) * ϕ (x + c i) +
          ∑ i' ∈ Finset.univ.filter (fun i' ↦ i ≠ i'), ϕ (x + c i) * ϕ (x + c i') := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ (fun i' ↦ ϕ (x + c i) * ϕ (x + c i'))
      (Finset.mem_univ i)]
    congr 1
    refine Finset.sum_congr (by ext i'; simp [ne_comm]) fun _ _ ↦ rfl
  simp_rw [hsplit, Finset.sum_add_distrib]
  ring

/-- All-children product functional `Φ_n[ϕ](x) = ∏_i ϕ(x + c_i)`. -/
def phiAll {β : Type*} [Fintype β] (c : β → ℝ) (ϕ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∏ i : β, ϕ (x + c i)

lemma phiAll_def {β : Type*} [Fintype β] (c : β → ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    phiAll c ϕ x = ∏ i : β, ϕ (x + c i) := rfl

variable {β : Type*} [Fintype β] [Nonempty β]

/-- Exact combinatorial expansion of `pairAvg (logLaw c j) ϕ` over all `n ^ j` tree words. -/
theorem pairAvg_logLaw_eq_avg (c : β → ℝ) (j : ℕ) (ϕ : ℝ → ℝ) :
    pairAvg (logLaw c j) ϕ =
      ((Fintype.card β : ℝ) ^ j)⁻¹ * ∑ u : Fin j → β, ϕ (∑ r : Fin j, c (u r)) := by
  classical
  have hlog : ∀ x : ℝ, (logLaw c j x).toReal * ϕ x =
      ((Fintype.card β : ℝ) ^ j)⁻¹ *
        ∑ u : Fin j → β, if x = ∑ r : Fin j, c (u r) then ϕ x else 0 := by
    intro x
    have hmap : logLaw c j x =
        ((Fintype.card β : ℝ≥0∞) ^ j)⁻¹ *
          ∑ u : Fin j → β, if x = ∑ r : Fin j, c (u r) then (1 : ℝ≥0∞) else 0 := by
      rw [logLaw_eq_map_sum, PMF.map_apply,
        tsum_eq_sum (s := Finset.univ) (fun u hu ↦ absurd (Finset.mem_univ u) hu), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hx : x = ∑ r : Fin j, c (u r)
      · simp only [hx, ite_true, uniformBranchPMF_apply, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_pow, mul_one]
      · simp only [hx, ite_false, mul_zero]
    rw [hmap, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun u _ ↦ by by_cases h : x = ∑ r : Fin j, c (u r) <;> simp [h]),
      mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : x = ∑ r : Fin j, c (u r) <;> simp [h]
  let S : Finset ℝ := Finset.univ.image (fun u : Fin j → β ↦ ∑ r : Fin j, c (u r))
  have hsum_t : pairAvg (logLaw c j) ϕ = ∑ x ∈ S, (logLaw c j x).toReal * ϕ x := by
    rw [pairAvg_def]
    refine tsum_eq_sum fun x hx ↦ ?_
    have h0 : logLaw c j x = 0 := by
      rw [logLaw_eq_map_sum, PMF.map_apply,
        tsum_eq_sum (s := Finset.univ) (fun u hu ↦ absurd (Finset.mem_univ u) hu)]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : x ≠ ∑ r : Fin j, c (u r) := fun heq ↦
        hx (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq.symm⟩)
      simp [hne]
    simp [h0]
  rw [hsum_t]
  simp_rw [hlog, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single (∑ r : Fin j, c (u r))]
  · simp
  · intro x _ hx
    simp [hx]
  · intro hx
    exact absurd (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩) hx

/-- Independent-tail smoothing operator `(S_m ϕ)(x) = ∑_a P_m(a) ϕ(x + a)`. -/
def tailSmooth (c : β → ℝ) (m : ℕ) (ϕ : ℝ → ℝ) (x : ℝ) : ℝ :=
  pairAvg (logLaw c m) (fun a ↦ ϕ (x + a))

lemma tailSmooth_def (c : β → ℝ) (m : ℕ) (ϕ : ℝ → ℝ) (x : ℝ) :
    tailSmooth c m ϕ x = pairAvg (logLaw c m) (fun a ↦ ϕ (x + a)) := rfl

@[simp]
lemma tailSmooth_zero (c : β → ℝ) (ϕ : ℝ → ℝ) :
    tailSmooth c 0 ϕ = ϕ := by
  ext x
  simp [tailSmooth_def]

/-- `tailSmooth c m` equals the `m`-fold iterate `(psi1 c)^[m]`. -/
theorem tailSmooth_eq_iterate_psi1 (c : β → ℝ) (m : ℕ) (ϕ : ℝ → ℝ) :
    tailSmooth c m ϕ = (psi1 c)^[m] ϕ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    ext x
    rw [tailSmooth_def, pairAvg_logLaw_eq_avg]
    let e : β × (Fin m → β) ≃ (Fin (m + 1) → β) := Fin.consEquiv (fun _ ↦ β)
    have hsum : (∑ u : Fin (m + 1) → β, ϕ (x + ∑ r : Fin (m + 1), c (u r))) =
        ∑ b : β, ∑ v : Fin m → β, ϕ ((x + c b) + ∑ r : Fin m, c (v r)) := by
      rw [← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      have hs : ∑ r : Fin (m + 1), c (e (b, v) r) = c b + ∑ r : Fin m, c (v r) := by
        rw [Fin.sum_univ_succ]
        simp [e]
      rw [hs, add_assoc]
    have hpow : ((Fintype.card β : ℝ) ^ (m + 1))⁻¹ =
        (Fintype.card β : ℝ)⁻¹ * ((Fintype.card β : ℝ) ^ m)⁻¹ := by
      rw [pow_succ', mul_inv]
    rw [hsum, hpow, mul_assoc, Finset.mul_sum]
    have hinner : ∀ b : β, ((Fintype.card β : ℝ) ^ m)⁻¹ *
        ∑ v : Fin m → β, ϕ ((x + c b) + ∑ r : Fin m, c (v r)) =
        tailSmooth c m ϕ (x + c b) := fun b ↦ by
      rw [tailSmooth_def, pairAvg_logLaw_eq_avg]
    simp_rw [hinner, ih, ← psi1_def]

/-- General-base ancestral-depth probability weight `b^k (b - 1) / (b^j - 1)`. -/
def ancestralWeight (b j k : ℕ) : ℝ :=
  ((b : ℝ) ^ k * ((b : ℝ) - 1)) / ((b : ℝ) ^ j - 1)

lemma ancestralWeight_def (b j k : ℕ) :
    ancestralWeight b j k = ((b : ℝ) ^ k * ((b : ℝ) - 1)) / ((b : ℝ) ^ j - 1) := rfl

@[simp]
lemma ancestralWeight_two (j k : ℕ) :
    ancestralWeight 2 j k = (2 : ℝ) ^ k / ((2 : ℝ) ^ j - 1) := by
  simp [ancestralWeight_def]
  ring

/-- The ancestral-depth weights `b^k (b - 1) / (b^j - 1)` for `0 ≤ k < j` sum to `1` when
`2 ≤ b` and `1 ≤ j`. -/
theorem sum_ancestralWeight_eq_one {b j : ℕ} (hb : 2 ≤ b) (hj : 1 ≤ j) :
    ∑ k ∈ Finset.range j, ancestralWeight b j k = 1 := by
  have hb_gt : (1 : ℝ) < b := by exact_mod_cast hb
  have hb_pow_gt : (1 : ℝ) < (b : ℝ) ^ j := one_lt_pow₀ hb_gt (by omega)
  have hden : (b : ℝ) ^ j - 1 ≠ 0 := by linarith
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (b : ℝ) ^ k * ((b : ℝ) - 1) = (b : ℝ) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  simp_rw [ancestralWeight_def, ← Finset.sum_div, hgeom j, div_self hden]

/-- Adjacent-pair exceedance functional `G_j[ϕ]` for general base `b`. -/
def pairFunctional (b : ℕ) (c : β → ℝ) (j : ℕ) (ϕ : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range j,
    ancestralWeight b j k * pairAvg (logLaw c k) (psi2 c (tailSmooth c (j - 1 - k) ϕ))

lemma pairFunctional_def (b : ℕ) (c : β → ℝ) (j : ℕ) (ϕ : ℝ → ℝ) :
    pairFunctional b c j ϕ = ∑ k ∈ Finset.range j,
      ancestralWeight b j k * pairAvg (logLaw c k) (psi2 c (tailSmooth c (j - 1 - k) ϕ)) := rfl

/-- Binary (`b = 2`) specialization of `pairFunctional`. -/
theorem pairFunctional_two (c : β → ℝ) (j : ℕ) (ϕ : ℝ → ℝ) :
    pairFunctional 2 c j ϕ = ∑ k ∈ Finset.range j,
      ((2 : ℝ) ^ k / ((2 : ℝ) ^ j - 1)) *
        pairAvg (logLaw c k) (psi2 c (tailSmooth c (j - 1 - k) ϕ)) := by
  simp [pairFunctional_def]

/-- Dyadic grid even-corner probability `p_e(j) = 2^(j-1) / (2^j - 1)` for `j ≥ 1`. -/
def evenCornerProb (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (j - 1) / ((2 : ℝ) ^ j - 1)

lemma evenCornerProb_def (j : ℕ) :
    evenCornerProb j = (2 : ℝ) ^ (j - 1) / ((2 : ℝ) ^ j - 1) := rfl

/-- Dyadic grid odd-corner probability `p_o(j) = (2^(j-1) - 1) / (2^j - 1)` for `j ≥ 1`. -/
def oddCornerProb (j : ℕ) : ℝ :=
  ((2 : ℝ) ^ (j - 1) - 1) / ((2 : ℝ) ^ j - 1)

lemma oddCornerProb_def (j : ℕ) :
    oddCornerProb j = ((2 : ℝ) ^ (j - 1) - 1) / ((2 : ℝ) ^ j - 1) := rfl

@[simp]
lemma evenCornerProb_one : evenCornerProb 1 = 1 := by
  norm_num [evenCornerProb_def]

@[simp]
lemma oddCornerProb_one : oddCornerProb 1 = 0 := by
  norm_num [oddCornerProb_def]

lemma evenCornerProb_add_oddCornerProb {j : ℕ} (hj : 1 ≤ j) :
    evenCornerProb j + oddCornerProb j = 1 := by
  have hden : (2 : ℝ) ^ j - 1 ≠ 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ j := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hpow : (2 : ℝ) ^ (j - 1) + (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ j := by
    have h1 : j = (j - 1) + 1 := by omega
    conv_rhs => rw [h1, pow_succ]
    ring
  rw [evenCornerProb_def, oddCornerProb_def, ← add_div]
  have hnum : (2 : ℝ) ^ (j - 1) + ((2 : ℝ) ^ (j - 1) - 1) = (2 : ℝ) ^ j - 1 := by linarith
  rw [hnum, div_self hden]

lemma alignmentWeights_sum_eq_one {j : ℕ} (hj : 1 ≤ j) :
    evenCornerProb j ^ 2 + 2 * evenCornerProb j * oddCornerProb j + oddCornerProb j ^ 2 = 1 := by
  have h := evenCornerProb_add_oddCornerProb hj
  nlinarith

/-- Finite-level `2 × 2` plaquette exceedance functional `F_j[ϕ]`. -/
def plaquetteFunctional (c : β → ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, _ => 0
  | 1, ϕ => pairAvg (logLaw c 0) (phiAll c ϕ)
  | m + 2, ϕ =>
    let pe := evenCornerProb (m + 2)
    let po := oddCornerProb (m + 2)
    pe ^ 2 * pairAvg (logLaw c (m + 1)) (phiAll c ϕ) +
      2 * pe * po * pairFunctional 2 c (m + 1) (psi2 c ϕ) +
      po ^ 2 * plaquetteFunctional c (m + 1) (psi1 c ϕ)

@[simp]
lemma plaquetteFunctional_one (c : β → ℝ) (ϕ : ℝ → ℝ) :
    plaquetteFunctional c 1 ϕ = pairAvg (logLaw c 0) (phiAll c ϕ) := rfl

lemma plaquetteFunctional_succ_succ (c : β → ℝ) (m : ℕ) (ϕ : ℝ → ℝ) :
    plaquetteFunctional c (m + 2) ϕ =
      evenCornerProb (m + 2) ^ 2 * pairAvg (logLaw c (m + 1)) (phiAll c ϕ) +
        2 * evenCornerProb (m + 2) * oddCornerProb (m + 2) *
          pairFunctional 2 c (m + 1) (psi2 c ϕ) +
        oddCornerProb (m + 2) ^ 2 * plaquetteFunctional c (m + 1) (psi1 c ϕ) := rfl

/-- Three-class dyadic alignment recursion for `plaquetteFunctional` for all levels `j ≥ 1`. -/
theorem plaquetteFunctional_eq (c : β → ℝ) {j : ℕ} (hj : 1 ≤ j) (ϕ : ℝ → ℝ) :
    plaquetteFunctional c j ϕ =
      evenCornerProb j ^ 2 * pairAvg (logLaw c (j - 1)) (phiAll c ϕ) +
        2 * evenCornerProb j * oddCornerProb j * pairFunctional 2 c (j - 1) (psi2 c ϕ) +
        oddCornerProb j ^ 2 * plaquetteFunctional c (j - 1) (psi1 c ϕ) := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hj2
  · simp [plaquetteFunctional_one]
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    exact plaquetteFunctional_succ_succ c m ϕ

end Functionals

section DensityBridge

/-- Multiplicative single-child averaging functional. -/
def densityPsi1 {β : Type*} [Fintype β] (m : β → ℝ) (ϕ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (Fintype.card β : ℝ)⁻¹ * ∑ i : β, ϕ (ρ * m i)

/-- Multiplicative without-replacement sibling-pair functional. -/
def densityPsi2 {β : Type*} [Fintype β] (m : β → ℝ) (ϕ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1))⁻¹ *
    ((∑ i : β, ∑ i' : β, ϕ (ρ * m i) * ϕ (ρ * m i')) - ∑ i : β, ϕ (ρ * m i) * ϕ (ρ * m i))

/-- Multiplicative all-children product functional. -/
def densityPhiAll {β : Type*} [Fintype β] (m : β → ℝ) (ϕ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∏ i : β, ϕ (ρ * m i)

@[simp]
lemma densityPsi1_comp_exp {β : Type*} [Fintype β] (c : β → ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    densityPsi1 (fun i ↦ Real.exp (c i)) ϕ (Real.exp x) =
      psi1 c (fun y ↦ ϕ (Real.exp y)) x := by
  simp [densityPsi1, psi1_def, Real.exp_add]

@[simp]
lemma densityPsi2_comp_exp {β : Type*} [Fintype β] (c : β → ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    densityPsi2 (fun i ↦ Real.exp (c i)) ϕ (Real.exp x) =
      psi2 c (fun y ↦ ϕ (Real.exp y)) x := by
  simp [densityPsi2, psi2_def, Real.exp_add]

@[simp]
lemma densityPhiAll_comp_exp {β : Type*} [Fintype β] (c : β → ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    densityPhiAll (fun i ↦ Real.exp (c i)) ϕ (Real.exp x) =
      phiAll c (fun y ↦ ϕ (Real.exp y)) x := by
  simp [densityPhiAll, phiAll_def, Real.exp_add]

variable {β : Type*} [Fintype β] [Nonempty β]

/-- Multiplicative density-space transfer operator pushing `ρ ↦ ρ * m_i` (`m_i = n p_i`), valid
for arbitrary nonnegative weights including zero weights (e.g. Sierpinski monofractals). -/
def densityTransferOp (m : β → ℝ) (P : PMF ℝ) : PMF ℝ :=
  P.bind fun ρ ↦ (uniformBranchPMF β).map fun i ↦ ρ * m i

lemma densityTransferOp_def (m : β → ℝ) (P : PMF ℝ) :
    densityTransferOp m P = P.bind fun ρ ↦ (uniformBranchPMF β).map fun i ↦ ρ * m i := rfl

/-- Level-`j` density distribution `Q_j` starting from unit density `δ_1 = PMF.pure 1`. -/
def densityLaw (m : β → ℝ) (j : ℕ) : PMF ℝ :=
  (densityTransferOp m)^[j] (PMF.pure 1)

lemma densityLaw_def (m : β → ℝ) (j : ℕ) :
    densityLaw m j = (densityTransferOp m)^[j] (PMF.pure 1) := rfl

@[simp]
lemma densityLaw_zero (m : β → ℝ) : densityLaw m 0 = PMF.pure 1 := rfl

@[simp]
lemma densityLaw_succ (m : β → ℝ) (j : ℕ) :
    densityLaw m (j + 1) = densityTransferOp m (densityLaw m j) :=
  Function.iterate_succ_apply' (densityTransferOp m) j (PMF.pure 1)

/-- For strictly positive multipliers `m_i = exp (c_i)`, `densityLaw m j` is the exact exponential
pushforward of `logLaw c j`. -/
theorem densityLaw_eq_map_exp_logLaw {c : β → ℝ} (j : ℕ) :
    densityLaw (fun i ↦ Real.exp (c i)) j = (logLaw c j).map Real.exp := by
  induction j with
  | zero =>
    simp [PMF.pure_map]
  | succ j ih =>
    rw [densityLaw_succ, logLaw_succ, ih, densityTransferOp_def, transferOp_def,
      PMF.bind_map, PMF.map_bind]
    refine congrArg ((logLaw c j).bind) (funext fun x ↦ ?_)
    rw [PMF.map_comp]
    exact congrArg ((uniformBranchPMF β).map) (funext fun i ↦ by simp [Real.exp_add])

/-- Density-space pushforward formula: `densityLaw m j` is the pushforward of the uniform
distribution on `Fin j → β` under `u ↦ ∏ r, m (u r)`. -/
theorem densityLaw_eq_map_prod (m : β → ℝ) (j : ℕ) :
    densityLaw m j = (uniformBranchPMF (Fin j → β)).map (fun u ↦ ∏ r : Fin j, m (u r)) := by
  induction j with
  | zero =>
    ext ρ
    rw [densityLaw_zero, PMF.pure_apply, PMF.map_apply,
      tsum_eq_single (fun i : Fin 0 ↦ Fin.elim0 i)]
    · simp
    · intro u hu
      exact absurd (Subsingleton.elim _ _) hu
  | succ j ih =>
    rw [densityLaw_succ, ih, densityTransferOp_def, PMF.bind_map]
    have hsplit : (fun u : Fin (j + 1) → β ↦ ∏ r : Fin (j + 1), m (u r)) =
        (fun p : (Fin j → β) × β ↦ (∏ r : Fin j, m (p.1 r)) * m p.2) ∘
          (fun u ↦ (fun r : Fin j ↦ u r.succ, u 0)) := by
      ext u
      simp [Fin.prod_univ_succ, mul_comm]
    rw [hsplit, ← PMF.map_comp, uniformBranchPMF_fin_tail_head (β := β) j, PMF.map_bind]
    refine congrArg ((uniformBranchPMF (Fin j → β)).bind) (funext fun v ↦ ?_)
    rw [PMF.map_comp]
    rfl

/-- Exact combinatorial expansion of `pairAvg (densityLaw m j) ϕ`. -/
theorem pairAvg_densityLaw_eq_avg (m : β → ℝ) (j : ℕ) (ϕ : ℝ → ℝ) :
    pairAvg (densityLaw m j) ϕ =
      ((Fintype.card β : ℝ) ^ j)⁻¹ * ∑ u : Fin j → β, ϕ (∏ r : Fin j, m (u r)) := by
  classical
  have hdens : ∀ x : ℝ, (densityLaw m j x).toReal * ϕ x =
      ((Fintype.card β : ℝ) ^ j)⁻¹ *
        ∑ u : Fin j → β, if x = ∏ r : Fin j, m (u r) then ϕ x else 0 := by
    intro x
    have hmap : densityLaw m j x =
        ((Fintype.card β : ℝ≥0∞) ^ j)⁻¹ *
          ∑ u : Fin j → β, if x = ∏ r : Fin j, m (u r) then (1 : ℝ≥0∞) else 0 := by
      rw [densityLaw_eq_map_prod, PMF.map_apply,
        tsum_eq_sum (s := Finset.univ) (fun u hu ↦ absurd (Finset.mem_univ u) hu), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hx : x = ∏ r : Fin j, m (u r)
      · simp only [hx, ite_true, uniformBranchPMF_apply, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_pow, mul_one]
      · simp only [hx, ite_false, mul_zero]
    rw [hmap, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun u _ ↦ by by_cases h : x = ∏ r : Fin j, m (u r) <;> simp [h]),
      mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : x = ∏ r : Fin j, m (u r) <;> simp [h]
  let S : Finset ℝ := Finset.univ.image (fun u : Fin j → β ↦ ∏ r : Fin j, m (u r))
  have hsum_t : pairAvg (densityLaw m j) ϕ = ∑ x ∈ S, (densityLaw m j x).toReal * ϕ x := by
    rw [pairAvg_def]
    refine tsum_eq_sum fun x hx ↦ ?_
    have h0 : densityLaw m j x = 0 := by
      rw [densityLaw_eq_map_prod, PMF.map_apply,
        tsum_eq_sum (s := Finset.univ) (fun u hu ↦ absurd (Finset.mem_univ u) hu)]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : x ≠ ∏ r : Fin j, m (u r) := fun heq ↦
        hx (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq.symm⟩)
      simp [hne]
    simp [h0]
  rw [hsum_t]
  simp_rw [hdens, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single (∏ r : Fin j, m (u r))]
  · simp
  · intro x _ hx
    simp [hx]
  · intro hx
    exact absurd (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩) hx

/-- Multiplicative independent-tail smoothing operator. -/
def densityTailSmooth (m : β → ℝ) (k : ℕ) (ϕ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  pairAvg (densityLaw m k) (fun a ↦ ϕ (ρ * a))

/-- Multiplicative adjacent-pair functional. -/
def densityPairFunctional (b : ℕ) (m : β → ℝ) (j : ℕ) (ϕ : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range j,
    ancestralWeight b j k *
      pairAvg (densityLaw m k) (densityPsi2 m (densityTailSmooth m (j - 1 - k) ϕ))

/-- Multiplicative finite-level `2 × 2` plaquette functional. -/
def densityPlaquetteFunctional (m : β → ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, _ => 0
  | 1, ϕ => pairAvg (densityLaw m 0) (densityPhiAll m ϕ)
  | k + 2, ϕ =>
    let pe := evenCornerProb (k + 2)
    let po := oddCornerProb (k + 2)
    pe ^ 2 * pairAvg (densityLaw m (k + 1)) (densityPhiAll m ϕ) +
      2 * pe * po * densityPairFunctional 2 m (k + 1) (densityPsi2 m ϕ) +
      po ^ 2 * densityPlaquetteFunctional m (k + 1) (densityPsi1 m ϕ)

/-- Equivalence between `pairAvg (densityLaw (exp ∘ c) j)` and `pairAvg (logLaw c j)` composed
with `exp`. -/
theorem pairAvg_densityLaw_exp_eq (c : β → ℝ) (j : ℕ) (ϕ : ℝ → ℝ) :
    pairAvg (densityLaw (fun i ↦ Real.exp (c i)) j) ϕ =
      pairAvg (logLaw c j) (fun x ↦ ϕ (Real.exp x)) := by
  rw [pairAvg_densityLaw_eq_avg, pairAvg_logLaw_eq_avg]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Real.exp_sum]

@[simp]
lemma densityTailSmooth_comp_exp (c : β → ℝ) (k : ℕ) (ϕ : ℝ → ℝ) (x : ℝ) :
    densityTailSmooth (fun i ↦ Real.exp (c i)) k ϕ (Real.exp x) =
      tailSmooth c k (fun y ↦ ϕ (Real.exp y)) x := by
  rw [densityTailSmooth, tailSmooth_def, pairAvg_densityLaw_exp_eq]
  simp_rw [Real.exp_add]

/-- When `m_i = exp (c_i)`, `densityPairFunctional` equals `pairFunctional` on `ϕ ∘ exp`. -/
theorem densityPairFunctional_exp_eq (b : ℕ) (c : β → ℝ) (j : ℕ) (ϕ : ℝ → ℝ) :
    densityPairFunctional b (fun i ↦ Real.exp (c i)) j ϕ =
      pairFunctional b c j (fun y ↦ ϕ (Real.exp y)) := by
  rw [densityPairFunctional, pairFunctional_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [pairAvg_densityLaw_exp_eq]
  congr 1
  ext x
  have h1 : (fun y ↦ densityTailSmooth (fun i ↦ Real.exp (c i)) (j - 1 - k) ϕ (Real.exp y)) =
      tailSmooth c (j - 1 - k) (fun y ↦ ϕ (Real.exp y)) := by
    ext y; exact densityTailSmooth_comp_exp c (j - 1 - k) ϕ y
  rw [densityPsi2_comp_exp, h1]

/-- When `m_i = exp (c_i)`, `densityPlaquetteFunctional` equals `plaquetteFunctional` on
`ϕ ∘ exp`. -/
theorem densityPlaquetteFunctional_exp_eq (c : β → ℝ) (j : ℕ) (ϕ : ℝ → ℝ) :
    densityPlaquetteFunctional (fun i ↦ Real.exp (c i)) j ϕ =
      plaquetteFunctional c j (fun y ↦ ϕ (Real.exp y)) := by
  induction j generalizing ϕ with
  | zero => rfl
  | succ j ih =>
    rcases j with _ | m
    · simp only [densityPlaquetteFunctional, plaquetteFunctional, pairAvg_densityLaw_exp_eq]
      congr 1; ext x; exact densityPhiAll_comp_exp c ϕ x
    · simp only [densityPlaquetteFunctional, plaquetteFunctional]
      have h1 : pairAvg (densityLaw (fun i ↦ Real.exp (c i)) (m + 1))
          (densityPhiAll (fun i ↦ Real.exp (c i)) ϕ) =
          pairAvg (logLaw c (m + 1)) (phiAll c (fun y ↦ ϕ (Real.exp y))) := by
        rw [pairAvg_densityLaw_exp_eq]
        congr 1; ext x; exact densityPhiAll_comp_exp c ϕ x
      have h2 : densityPairFunctional 2 (fun i ↦ Real.exp (c i)) (m + 1)
          (densityPsi2 (fun i ↦ Real.exp (c i)) ϕ) =
          pairFunctional 2 c (m + 1) (psi2 c (fun y ↦ ϕ (Real.exp y))) := by
        rw [densityPairFunctional_exp_eq]
        congr 1; ext x; exact densityPsi2_comp_exp c ϕ x
      have h3 : densityPlaquetteFunctional (fun i ↦ Real.exp (c i)) (m + 1)
          (densityPsi1 (fun i ↦ Real.exp (c i)) ϕ) =
          plaquetteFunctional c (m + 1) (psi1 c (fun y ↦ ϕ (Real.exp y))) := by
        rw [ih]
        congr 1; ext x; exact densityPsi1_comp_exp c ϕ x
      rw [h1, h2, h3]

end DensityBridge

end

end Papers.arxiv_2608_24897

end
