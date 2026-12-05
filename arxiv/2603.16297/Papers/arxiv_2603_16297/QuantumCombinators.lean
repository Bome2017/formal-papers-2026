module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Equi, Md Rabiul Islam Khan, Veli
   Mäkinen, "Quantum Pattern Matching in Generalised Degenerate Strings", arXiv:2603.16297,
   https://arxiv.org/abs/2603.16297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Foundations.Quantum.Measurement
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compositional Unitary Word-QRAM (`ValueQuery`) Combinators

Provides a compositional algebra of unitary quantum query programs (`QueryProg`) directly over
`Cslib.Quantum.ValueState` and `Cslib.Quantum.runValue Cslib.Quantum.addStep`
(`CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery`), matching the Word-QRAM access
unitary `|i⟩|x⟩ ↦ |i⟩|x + A[i]⟩` of Section 2.2 of `arXiv:2603.16297`.

## Main definitions

* `linearIsometryToEquiv`, `prepKetUnitary`: finite-dimensional unitary extension and Householder
  state preparation.
* `extendZero`: extends an input memory `x : ι → V` by mapping the parked address `none` to `0`.
* `QueryProg`: an input-independent unitary quantum query program whose evaluation coincides with
  `Cslib.Quantum.runValue Cslib.Quantum.addStep` (`QueryProg.eval_eq_runValue`).
* `QueryProg.ofUnitary`, `QueryProg.ofPerm`, `QueryProg.singleQuery`, `QueryProg.comp`,
  `QueryProg.symm`, `QueryProg.relabel`, `QueryProg.mux`, `QueryProg.frame`: exact unitary program
  combinators.
* `charMismatchPhaseProg`, `charMismatchOracle`: exact 4-query QRAM character-mismatch phase
  oracles.
* `ComputesAmp`, `ctrlCleanPhaseProg`, `cleanBitProg`: amplitude-error specification and cleanly
  uncomputed phase and bit oracles (`B⁻¹ Z B` and `B⁻¹ CNOT B`).

## Main results

* `abs_measureProb_sub_le`: `|measureProb ψ S - measureProb φ S| ≤ 2 * ‖ψ - φ‖`.
* `QueryProg.eval_eq_runValue`: exact equivalence with `Cslib.Quantum.runValue`.
* `QueryProg.eval_symm`: exact inversion using `negVal ∘ valueOracle ∘ negVal`.
* `charMismatchPhaseProg_ket`, `charMismatchOracle_ket`: exact 4-query QRAM character comparison.
* `norm_ctrlCleanPhaseProg_sub_le`, `norm_cleanBitProg_sub_le`: `2ε` clean-uncomputation bounds.
* `norm_eval_comp_ket_sub_ket_le`, `computesAmp_of_norm_sub_ket`: sequential ket-error accumulation.
-/

public section

namespace Papers.arxiv_2603_16297

open Finset Real Cslib.Quantum

/-! ### General Hilbert-space helpers -/

section HilbertHelpers

/-- Every `LinearIsometry` endomorphism of a finite-dimensional space is a `LinearIsometryEquiv`. -/
noncomputable def linearIsometryToEquiv {α : Type*} [Fintype α]
    (f : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  { LinearEquiv.ofBijective f.toLinearMap
      ⟨f.injective, LinearMap.surjective_of_injective f.injective⟩ with
    norm_map' := f.norm_map }

theorem linearIsometryToEquiv_apply {α : Type*} [Fintype α]
    (f : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ α) :
    linearIsometryToEquiv f ψ = f ψ := by rfl

/-- `measureProb` perturbation bound for arbitrary unit vectors `ψ, φ`:
`|measureProb ψ S - measureProb φ S| ≤ 2 * ‖ψ - φ‖`. -/
theorem abs_measureProb_sub_le {α : Type*} [Fintype α] {ψ φ : EuclideanSpace ℂ α}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (S : Finset α) :
    |measureProb ψ S - measureProb φ S| ≤ 2 * ‖ψ - φ‖ := by
  classical
  let pS : EuclideanSpace ℂ α → EuclideanSpace ℂ α :=
    fun v => WithLp.toLp 2 fun x => if x ∈ S then v.ofLp x else 0
  have hp_sq : ∀ v, ‖pS v‖ ^ 2 = measureProb v S := by
    intro v
    rw [EuclideanSpace.norm_sq_eq, measureProb]
    have hsub : ∑ x : α, ‖(pS v).ofLp x‖ ^ 2 = ∑ x ∈ S, ‖(pS v).ofLp x‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
      simp [pS, hx]
    rw [hsub]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [pS, hx]
  have hp_sub : pS ψ - pS φ = pS (ψ - φ) := by
    ext x
    by_cases hx : x ∈ S <;> simp [pS, hx]
  have hp_le : ∀ v, ‖pS v‖ ≤ ‖v‖ := by
    intro v
    have hsq : ‖pS v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hp_sq, ← measureProb_univ]
      exact measureProb_le_measureProb_univ v S
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have h1 : ‖pS ψ‖ ≤ 1 := (hp_le ψ).trans_eq hψ
  have h2 : ‖pS φ‖ ≤ 1 := (hp_le φ).trans_eq hφ
  have hdiff : |‖pS ψ‖ - ‖pS φ‖| ≤ ‖ψ - φ‖ := by
    calc
      |‖pS ψ‖ - ‖pS φ‖| ≤ ‖pS ψ - pS φ‖ := abs_norm_sub_norm_le _ _
      _ = ‖pS (ψ - φ)‖ := by rw [hp_sub]
      _ ≤ ‖ψ - φ‖ := hp_le (ψ - φ)
  rw [← hp_sq ψ, ← hp_sq φ,
    show ‖pS ψ‖ ^ 2 - ‖pS φ‖ ^ 2 = (‖pS ψ‖ - ‖pS φ‖) * (‖pS ψ‖ + ‖pS φ‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    |‖pS ψ‖ - ‖pS φ‖| * (‖pS ψ‖ + ‖pS φ‖)
      ≤ ‖ψ - φ‖ * 2 := mul_le_mul hdiff (by linarith) (by positivity) (norm_nonneg _)
    _ = 2 * ‖ψ - φ‖ := mul_comm _ _

/-- Householder state-preparation unitary mapping `ket init` to an arbitrary unit vector `v`. -/
noncomputable def prepKetUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (init : α) (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α := by
  let u : EuclideanSpace ℂ α := ket init
  let c : ℂ := inner ℂ u v
  let ω : ℂ := if c = 0 then 1 else -((‖c‖ : ℂ) / c)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    split_ifs with hc
    · simp
    · rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hc)]
  have hω_mul : ω * c = -((‖c‖ : ℂ)) := by
    dsimp only [ω]
    split_ifs with hc
    · simp [hc]
    · field_simp [hc]
  have hω_conj_mul : starRingEnd ℂ ω * ω = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]
    norm_num
  let w : EuclideanSpace ℂ α := u - ω • v
  have hu_norm : ‖u‖ = 1 := norm_ket init
  have hw_inner : inner ℂ w w = ((2 + 2 * ‖c‖ : ℝ) : ℂ) := by
    have h1 : inner ℂ u u = 1 := by simp [inner_self_eq_norm_sq_to_K, hu_norm]
    have h2 : inner ℂ (ω • v) (ω • v) = 1 := by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
      simp [hω_conj_mul]
    have h3 : inner ℂ u (ω • v) = -((‖c‖ : ℂ)) := by
      rw [inner_smul_right]
      exact hω_mul
    have h4 : inner ℂ (ω • v) u = -((‖c‖ : ℂ)) := by
      rw [← inner_conj_symm, h3, map_neg, Complex.conj_ofReal]
    dsimp only [w]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, h4]
    push_cast
    ring
  let d : ℝ := 2 + 2 * ‖c‖
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let Hfun : EuclideanSpace ℂ α → EuclideanSpace ℂ α :=
    fun x => x - ((2 : ℂ) / (d : ℂ) * inner ℂ w x) • w
  have hH_inv : ∀ x, Hfun (Hfun x) = x := by
    intro x
    dsimp only [Hfun]
    rw [inner_sub_right, inner_smul_right, hw_inner]
    have hsimpl : (2 : ℂ) / (d : ℂ) * (inner ℂ w x - (2 : ℂ) / (d : ℂ) * inner ℂ w x * (d : ℂ)) =
        -((2 : ℂ) / (d : ℂ) * inner ℂ w x) := by
      field_simp [hd_ne]
      ring
    rw [hsimpl, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hH_norm : ∀ x, ‖Hfun x‖ = ‖x‖ := by
    intro x
    have hinner : inner ℂ (Hfun x) (Hfun x) = inner ℂ x x := by
      dsimp only [Hfun]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, hw_inner]
      have hconj : starRingEnd ℂ ((2 : ℂ) / (d : ℂ) * inner ℂ w x) =
          (2 : ℂ) / (d : ℂ) * inner ℂ x w := by
        rw [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, inner_conj_symm]
      rw [hconj]
      change inner ℂ x x - (2 : ℂ) / (d : ℂ) * inner ℂ w x * inner ℂ x w -
          ((2 : ℂ) / (d : ℂ) * inner ℂ x w * inner ℂ w x -
            (2 : ℂ) / (d : ℂ) * inner ℂ x w * ((2 : ℂ) / (d : ℂ) * inner ℂ w x * (d : ℂ))) =
        inner ℂ x x
      field_simp [hd_ne]
      ring
    have hsqC : ((‖Hfun x‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      simpa [inner_self_eq_norm_sq_to_K] using hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective hsqC)
  let H : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
    { toFun := Hfun
      invFun := Hfun
      map_add' := fun x y => by
        dsimp only [Hfun]
        rw [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun r x => by
        dsimp only [Hfun]
        rw [RingHom.id_apply, inner_smul_right,
          show (2 : ℂ) / (d : ℂ) * (r * inner ℂ w x) = r * ((2 : ℂ) / (d : ℂ) * inner ℂ w x) by
            ring,
          mul_smul, ← smul_sub]
      left_inv := hH_inv
      right_inv := hH_inv
      norm_map' := hH_norm }
  let scale : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
    { toFun := fun x => starRingEnd ℂ ω • x
      invFun := fun x => ω • x
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun r x => by rw [RingHom.id_apply, smul_comm]
      left_inv := fun x => by dsimp only; rw [smul_smul, mul_comm, hω_conj_mul, one_smul]
      right_inv := fun x => by dsimp only; rw [smul_smul, hω_conj_mul, one_smul]
      norm_map' := fun x => by
        change ‖starRingEnd ℂ ω • x‖ = ‖x‖
        rw [norm_smul, Complex.norm_conj, hω_norm, one_mul] }
  exact H.trans scale

/-- `prepKetUnitary init v hv` maps `ket init` to `v`. -/
theorem prepKetUnitary_ket {α : Type*} [Fintype α] [DecidableEq α]
    (init : α) (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) :
    prepKetUnitary init v hv (ket init) = v := by
  unfold prepKetUnitary
  dsimp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  set u : EuclideanSpace ℂ α := ket init
  set c : ℂ := inner ℂ u v
  set ω : ℂ := if c = 0 then 1 else -((‖c‖ : ℂ) / c)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    split_ifs with hc
    · simp
    · rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hc)]
  have hω_mul : ω * c = -((‖c‖ : ℂ)) := by
    dsimp only [ω]
    split_ifs with hc
    · simp [hc]
    · field_simp [hc]
  have hω_conj_mul : starRingEnd ℂ ω * ω = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]
    norm_num
  have hu_norm : ‖u‖ = 1 := norm_ket init
  have hwu : inner ℂ (u - ω • v) u = ((1 + ‖c‖ : ℝ) : ℂ) := by
    have h1 : inner ℂ u u = 1 := by simp [inner_self_eq_norm_sq_to_K, hu_norm]
    have h4 : inner ℂ (ω • v) u = -((‖c‖ : ℂ)) := by
      rw [← inner_conj_symm, inner_smul_right, hω_mul, map_neg, Complex.conj_ofReal]
    rw [inner_sub_left, h1, h4]
    push_cast
    ring
  have hd_ne : ((2 + 2 * ‖c‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 + 2 * ‖c‖).ne'
  have h1c : (1 + (‖c‖ : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖c‖).ne'
  have hcoeff : (2 : ℂ) / ((2 + 2 * ‖c‖ : ℝ) : ℂ) * inner ℂ (u - ω • v) u = 1 := by
    rw [hwu]
    push_cast
    field_simp [hd_ne, h1c]
  change starRingEnd ℂ ω •
      (u - ((2 : ℂ) / ((2 + 2 * ‖c‖ : ℝ) : ℂ) * inner ℂ (u - ω • v) u) • (u - ω • v)) = v
  rw [hcoeff, one_smul, sub_sub_cancel, smul_smul, hω_conj_mul, one_smul]

end HilbertHelpers

/-! ### Unitary `ValueQuery` Program Algebra (`QueryProg`) -/

section ExtendZero

/-- Extend an input array `x : ι → V` to `Option ι → V` by placing `0` at the parked no-op
address `none`. -/
@[expose] def extendZero {ι V : Type*} [Zero V] (x : ι → V) : Option ι → V
  | none => 0
  | some a => x a

@[simp]
theorem extendZero_none {ι V : Type*} [Zero V] (x : ι → V) : extendZero x none = 0 := rfl

@[simp]
theorem extendZero_some {ι V : Type*} [Zero V] (x : ι → V) (a : ι) :
    extendZero x (some a) = x a := rfl

end ExtendZero

section QueryProgDefs

/-- On any computational-basis state, `valueOracle addStep f` acts by
`|i, v, w⟩ ↦ |i, v + f i, w⟩`. -/
theorem valueOracle_addStep_ket {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    (f : Option ι → V) (i : Option ι) (v : V) (w : W) :
    valueOracle addStep f (ket (i, v, w)) = ket (i, v + f i, w) := by
  ext ⟨i', v', w'⟩
  rw [valueOracle_apply, addStep_apply, ket_apply]
  by_cases hi : i' = i
  · subst hi
    by_cases hw : w' = w
    · subst hw
      simp only [ket_apply, Prod.mk.injEq, true_and, and_true, sub_eq_iff_eq_add]
    · simp [ket_apply, hw]
  · simp [ket_apply, hi]

/-- Input-independent negation unitary on the value register: `|i, v, w⟩ ↦ |i, -v, w⟩`. -/
noncomputable def negVal {ι V W : Type*} [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W] :
    ValueState (Option ι) V W ≃ₗᵢ[ℂ] ValueState (Option ι) V W :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongrRight fun _ => Equiv.prodCongrLeft fun _ => Equiv.neg V)

theorem negVal_apply {ι V W : Type*} [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W]
    (ψ : ValueState (Option ι) V W) (i : Option ι) (v : V) (w : W) :
    (negVal ψ).ofLp (i, v, w) = ψ.ofLp (i, -v, w) := by rfl

/-- Uncomputing a forward additive QRAM query via input-independent negation:
`negVal ∘ valueOracle addStep f ∘ negVal = (valueOracle addStep f)⁻¹`. -/
theorem negVal_trans_valueOracle_trans_negVal {ι V W : Type*}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W] (f : Option ι → V) :
    (negVal.trans (valueOracle addStep f)).trans negVal =
      (valueOracle (W := W) addStep f).symm := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (valueOracle addStep f).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext ⟨i, v, w⟩
  simp only [LinearIsometryEquiv.trans_apply, valueOracle_apply, addStep_apply, negVal_apply]
  have hv : -(-(v - f i) - f i) = v := by abel
  rw [hv]

/-- An input-independent unitary quantum query program over `ValueState (Option ι) V W` making
`queries` calls to the Word-QRAM oracle `valueOracle addStep (extendZero x)`. -/
structure QueryProg (ι V W : Type*) [Fintype ι] [Fintype V] [Fintype W] [AddCommGroup V] where
  /-- Number of QRAM oracle queries made by the program. -/
  queries : ℕ
  /-- Input-independent unitary transformations interleaved with the `queries` oracle calls. -/
  steps : Fin (queries + 1) → (ValueState (Option ι) V W ≃ₗᵢ[ℂ] ValueState (Option ι) V W)

namespace QueryProg

variable {ι V W W₁ W₂ : Type*}
  [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W] [Fintype W₁] [Fintype W₂]

/-- Partial evaluation of `P` through its first `k ≤ P.queries` oracle calls. -/
noncomputable def evalAux (P : QueryProg ι V W) (x : ι → V) :
    ∀ k : ℕ, k ≤ P.queries →
      (ValueState (Option ι) V W ≃ₗᵢ[ℂ] ValueState (Option ι) V W)
  | 0, _ => P.steps ⟨0, Nat.zero_lt_succ _⟩
  | k + 1, hk =>
    (evalAux P x k (Nat.le_of_succ_le hk)).trans
      ((valueOracle addStep (extendZero x)).trans (P.steps ⟨k + 1, Nat.succ_le_succ hk⟩))

/-- Full unitary semantics of `P` on input memory `x : ι → V`. -/
noncomputable def eval (P : QueryProg ι V W) (x : ι → V) :
    ValueState (Option ι) V W ≃ₗᵢ[ℂ] ValueState (Option ι) V W :=
  P.evalAux x P.queries le_rfl

/-- Sequence of step isometries for direct execution via `Cslib.Quantum.runValue`. -/
noncomputable def toRunStep (P : QueryProg ι V W) :
    ℕ → ValueState (Option ι) V W →ₗᵢ[ℂ] ValueState (Option ι) V W :=
  fun t => if ht : t < P.queries + 1 then (P.steps ⟨t, ht⟩).toLinearIsometry else LinearIsometry.id

private theorem evalAux_eq_runValue (P : QueryProg ι V W) (x : ι → V)
    (ψ₀ : ValueState (Option ι) V W) :
    ∀ (k : ℕ) (hk : k ≤ P.queries),
      P.evalAux x k hk ψ₀ = runValue addStep P.toRunStep ψ₀ (extendZero x) k
  | 0, _ => by
    simp [evalAux, runValue, toRunStep]
  | k + 1, hk => by
    have hk' : k + 1 < P.queries + 1 := Nat.succ_le_succ hk
    simp only [evalAux, LinearIsometryEquiv.trans_apply, runValue, toRunStep, hk', ↓reduceDIte,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [evalAux_eq_runValue P x ψ₀ k (Nat.le_of_succ_le hk)]

/-- **Exact bridge to `Cslib.Quantum.runValue`**: evaluating `P` on `ψ₀` and `x` is identically
equal to `Cslib.Quantum.runValue Cslib.Quantum.addStep P.toRunStep ψ₀ (extendZero x) P.queries`. -/
theorem eval_eq_runValue (P : QueryProg ι V W) (x : ι → V) (ψ₀ : ValueState (Option ι) V W) :
    P.eval x ψ₀ = runValue addStep P.toRunStep ψ₀ (extendZero x) P.queries :=
  P.evalAux_eq_runValue x ψ₀ P.queries le_rfl

/-- Embed an input-independent unitary as a 0-query `QueryProg`. -/
noncomputable def ofUnitary (U : ValueState (Option ι) V W ≃ₗᵢ[ℂ] ValueState (Option ι) V W) :
    QueryProg ι V W where
  queries := 0
  steps _ := U

@[simp]
theorem queries_ofUnitary (U : ValueState (Option ι) V W ≃ₗᵢ[ℂ] ValueState (Option ι) V W) :
    (ofUnitary U).queries = 0 := by
  rw [ofUnitary]

@[simp]
theorem eval_ofUnitary (U : ValueState (Option ι) V W ≃ₗᵢ[ℂ] ValueState (Option ι) V W)
    (x : ι → V) : (ofUnitary U).eval x = U := by
  simp [eval, evalAux, ofUnitary]

/-- Embed an input-independent basis permutation as a 0-query `QueryProg`. -/
noncomputable def ofPerm (e : Equiv.Perm (Option ι × V × W)) : QueryProg ι V W :=
  ofUnitary (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e)

@[simp]
theorem queries_ofPerm (e : Equiv.Perm (Option ι × V × W)) : (ofPerm e).queries = 0 := by
  rw [ofPerm, queries_ofUnitary]

theorem eval_ofPerm_ket [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (e : Equiv.Perm (Option ι × V × W)) (x : ι → V) (p : Option ι × V × W) :
    (ofPerm e).eval x (ket p) = ket (e p) := by
  ext q
  simp only [ofPerm, eval_ofUnitary, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, ket_apply, Equiv.symm_apply_eq]

/-- A single forward QRAM oracle query. -/
noncomputable def singleQuery : QueryProg ι V W where
  queries := 1
  steps _ := LinearIsometryEquiv.refl ℂ _

@[simp]
theorem queries_singleQuery : (singleQuery (ι := ι) (V := V) (W := W)).queries = 1 := by
  rw [singleQuery]

@[simp]
theorem eval_singleQuery (x : ι → V) :
    (singleQuery (ι := ι) (V := V) (W := W)).eval x = valueOracle addStep (extendZero x) := by
  ext ψ p
  simp [singleQuery, eval, evalAux]

/-- Sequential composition `P.comp Q` (execute `P`, then `Q`) using `P.queries + Q.queries`
queries. -/
noncomputable def comp (P Q : QueryProg ι V W) : QueryProg ι V W where
  queries := P.queries + Q.queries
  steps t :=
    if hlt : t.val < P.queries then
      P.steps ⟨t.val, by omega⟩
    else if heq : t.val = P.queries then
      (P.steps ⟨P.queries, Nat.lt_succ_self _⟩).trans (Q.steps ⟨0, Nat.zero_lt_succ _⟩)
    else
      Q.steps ⟨t.val - P.queries, by omega⟩

@[simp]
theorem queries_comp (P Q : QueryProg ι V W) : (P.comp Q).queries = P.queries + Q.queries := by
  rw [comp]

private theorem evalAux_comp_left (P Q : QueryProg ι V W) (x : ι → V) :
    ∀ (k : ℕ) (hk : k < P.queries),
      (P.comp Q).evalAux x k (by rw [queries_comp]; omega) = P.evalAux x k hk.le
  | 0, hk => by
    simp [evalAux, comp, hk]
  | k + 1, hk => by
    have hprev := evalAux_comp_left P Q x k (Nat.lt_of_succ_lt hk)
    change ((P.comp Q).evalAux x k _).trans
      ((valueOracle addStep (extendZero x)).trans ((P.comp Q).steps ⟨k + 1, _⟩)) =
      (P.evalAux x k _).trans
        ((valueOracle addStep (extendZero x)).trans (P.steps ⟨k + 1, _⟩))
    rw [hprev]
    have hstep : (P.comp Q).steps ⟨k + 1, by rw [queries_comp]; omega⟩ =
        P.steps ⟨k + 1, by omega⟩ := by
      simp [comp, hk]
    rw [hstep]

private theorem evalAux_comp_mid (P Q : QueryProg ι V W) (x : ι → V) :
    (P.comp Q).evalAux x P.queries (by rw [queries_comp]; omega) =
      (P.eval x).trans (Q.steps ⟨0, Nat.zero_lt_succ _⟩) := by
  rcases P with ⟨q, steps⟩
  cases q with
  | zero =>
    simp [evalAux, eval, comp]
  | succ m =>
    let Pm : QueryProg ι V W := ⟨m + 1, steps⟩
    have hprev := evalAux_comp_left Pm Q x m (Nat.lt_succ_self m)
    change ((Pm.comp Q).evalAux x m _).trans
      ((valueOracle addStep (extendZero x)).trans ((Pm.comp Q).steps ⟨m + 1, _⟩)) = _
    rw [hprev]
    have hstep : (Pm.comp Q).steps ⟨m + 1, by rw [queries_comp]; dsimp [Pm]; omega⟩ =
        (steps ⟨m + 1, Nat.lt_succ_self _⟩).trans (Q.steps ⟨0, Nat.zero_lt_succ _⟩) := by
      simp [comp, Pm]
    rw [hstep]
    simp only [eval, evalAux, Pm]
    exact LinearIsometryEquiv.trans_assoc _ _ _

private theorem evalAux_comp_right (P Q : QueryProg ι V W) (x : ι → V) :
    ∀ (k : ℕ) (hk : k ≤ Q.queries),
      (P.comp Q).evalAux x (P.queries + k) (by rw [queries_comp]; omega) =
        (P.eval x).trans (Q.evalAux x k hk)
  | 0, _ => by
    simpa [evalAux] using evalAux_comp_mid P Q x
  | k + 1, hk => by
    have hprev := evalAux_comp_right P Q x k (Nat.le_of_succ_le hk)
    have h1 : ¬ (P.queries + (k + 1) < P.queries) := by omega
    have h2 : ¬ (P.queries + (k + 1) = P.queries) := by omega
    have hstep : (P.comp Q).steps ⟨P.queries + (k + 1), by rw [queries_comp]; omega⟩ =
        Q.steps ⟨k + 1, Nat.succ_le_succ hk⟩ := by
      simp only [comp, h1, h2, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp
      omega
    change ((P.comp Q).evalAux x (P.queries + k) _).trans
      ((valueOracle addStep (extendZero x)).trans
        ((P.comp Q).steps ⟨P.queries + (k + 1), _⟩)) = _
    rw [hprev, hstep]
    simp only [evalAux]
    exact (LinearIsometryEquiv.trans_assoc _ _ _).symm

@[simp]
theorem eval_comp (P Q : QueryProg ι V W) (x : ι → V) :
    (P.comp Q).eval x = (P.eval x).trans (Q.eval x) :=
  evalAux_comp_right P Q x Q.queries le_rfl

/-- Recursive construction of the exact inverse of a `QueryProg`, using `negVal` around each
forward QRAM oracle call. -/
private noncomputable def symmAux :
    ∀ (q : ℕ),
      (Fin (q + 1) → (ValueState (Option ι) V W ≃ₗᵢ[ℂ] ValueState (Option ι) V W)) →
      QueryProg ι V W
  | 0, steps => ofUnitary (steps ⟨0, Nat.zero_lt_succ 0⟩).symm
  | q + 1, steps =>
    let last := ofUnitary (steps ⟨q + 1, Nat.lt_succ_self _⟩).symm
    let invOracle := (ofUnitary negVal).comp (singleQuery.comp (ofUnitary negVal))
    let rest := symmAux q (fun t => steps ⟨t.val, by omega⟩)
    (last.comp invOracle).comp rest

private theorem queries_symmAux :
    ∀ (q : ℕ) (steps : Fin (q + 1) → (ValueState (Option ι) V W ≃ₗᵢ[ℂ] ValueState (Option ι) V W)),
      (symmAux q steps).queries = q
  | 0, _ => by rw [symmAux, queries_ofUnitary]
  | q + 1, steps => by
    simp [symmAux, queries_symmAux q]
    omega

private theorem eval_symmAux (x : ι → V) :
    ∀ (q : ℕ) (steps : Fin (q + 1) → (ValueState (Option ι) V W ≃ₗᵢ[ℂ] ValueState (Option ι) V W)),
      (symmAux q steps).eval x = (QueryProg.eval ⟨q, steps⟩ x).symm
  | 0, steps => by
    simp [symmAux, eval, evalAux, ofUnitary]
  | q + 1, steps => by
    have ih := eval_symmAux x q (fun t => steps ⟨t.val, by omega⟩)
    have hpref : (QueryProg.mk (q + 1) steps).eval x =
        ((QueryProg.mk q (fun t => steps ⟨t.val, by omega⟩)).eval x).trans
          ((valueOracle addStep (extendZero x)).trans (steps ⟨q + 1, Nat.lt_succ_self _⟩)) := by
      unfold eval
      have heq : ∀ (k : ℕ) (hk : k ≤ q),
          (QueryProg.mk (q + 1) steps).evalAux x k (by dsimp; omega) =
            (QueryProg.mk q (fun t => steps ⟨t.val, by omega⟩)).evalAux x k hk := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk => simp only [evalAux, ihk (Nat.le_of_succ_le hk)]
      change ((QueryProg.mk (q + 1) steps).evalAux x q (Nat.le_succ q)).trans _ = _
      rw [heq q le_rfl]
    have hinv : negVal.trans ((valueOracle (W := W) addStep (extendZero x)).trans negVal) =
        (valueOracle (W := W) addStep (extendZero x)).symm := by
      rw [LinearIsometryEquiv.trans_assoc]
      exact negVal_trans_valueOracle_trans_negVal (extendZero x)
    simp only [symmAux, eval_comp, eval_ofUnitary, eval_singleQuery, ih, hpref, hinv,
      LinearIsometryEquiv.symm_trans]

/-- Exact unitary inverse `P.symm` of `P` with identical query count `P.queries`. -/
noncomputable def symm (P : QueryProg ι V W) : QueryProg ι V W :=
  symmAux P.queries P.steps

@[simp]
theorem queries_symm (P : QueryProg ι V W) : P.symm.queries = P.queries :=
  queries_symmAux P.queries P.steps

@[simp]
theorem eval_symm (P : QueryProg ι V W) (x : ι → V) : P.symm.eval x = (P.eval x).symm := by
  cases P with
  | mk q steps => exact eval_symmAux x q steps

omit [AddCommGroup V] in
/-- Unitary workspace relabeling induced by `e : W₁ ≃ W₂`. -/
noncomputable def relabelUnitary (e : W₁ ≃ W₂) :
    ValueState (Option ι) V W₁ ≃ₗᵢ[ℂ] ValueState (Option ι) V W₂ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongrRight fun _ => Equiv.prodCongrRight fun _ => e)

omit [AddCommGroup V] in
theorem relabelUnitary_apply (e : W₁ ≃ W₂) (ψ : ValueState (Option ι) V W₁)
    (i : Option ι) (v : V) (w₂ : W₂) :
    (relabelUnitary e ψ).ofLp (i, v, w₂) = ψ.ofLp (i, v, e.symm w₂) := by rfl

omit [AddCommGroup V] in
theorem relabelUnitary_ket [DecidableEq ι] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]
    (e : W₁ ≃ W₂) (i : Option ι) (v : V) (w₁ : W₁) :
    relabelUnitary e (ket (i, v, w₁)) = ket (i, v, e w₁) := by
  ext ⟨i', v', w₂⟩
  simp only [relabelUnitary_apply, ket_apply, Prod.mk.injEq, Equiv.symm_apply_eq]

/-- Relabel the workspace of a `QueryProg` along an equivalence `e : W₁ ≃ W₂`. -/
noncomputable def relabel (e : W₁ ≃ W₂) (P : QueryProg ι V W₁) : QueryProg ι V W₂ where
  queries := P.queries
  steps t := (relabelUnitary e).symm.trans ((P.steps t).trans (relabelUnitary e))

@[simp]
theorem queries_relabel (e : W₁ ≃ W₂) (P : QueryProg ι V W₁) :
    (P.relabel e).queries = P.queries := by
  rw [relabel]

private theorem relabelUnitary_comm_valueOracle (e : W₁ ≃ W₂) (f : Option ι → V) :
    (relabelUnitary e).trans (valueOracle addStep f) =
      (valueOracle addStep f).trans (relabelUnitary e) := by
  ext ψ ⟨i, v, w₂⟩
  simp [relabelUnitary_apply, valueOracle_apply, addStep_apply]

@[simp]
theorem eval_relabel (e : W₁ ≃ W₂) (P : QueryProg ι V W₁) (x : ι → V) :
    (P.relabel e).eval x = (relabelUnitary e).symm.trans ((P.eval x).trans (relabelUnitary e)) := by
  have haux : ∀ (k : ℕ) (hk : k ≤ P.queries),
      (P.relabel e).evalAux x k (by rw [queries_relabel]; exact hk) =
        (relabelUnitary e).symm.trans ((P.evalAux x k hk).trans (relabelUnitary e)) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      change ((P.relabel e).evalAux x k _).trans
        ((valueOracle addStep (extendZero x)).trans ((P.relabel e).steps ⟨k + 1, _⟩)) = _
      rw [ih (Nat.le_of_succ_le hk)]
      ext ψ p
      have hcomm := LinearIsometryEquiv.congr_fun
        (relabelUnitary_comm_valueOracle (ι := ι) (V := V) e (extendZero x))
        ((P.evalAux x k (Nat.le_of_succ_le hk)) ((relabelUnitary e).symm ψ))
      simp only [evalAux, relabel, LinearIsometryEquiv.trans_apply] at hcomm ⊢
      rw [hcomm, LinearIsometryEquiv.symm_apply_apply]
  exact haux P.queries le_rfl

section MuxSlice

variable {G : Type*} [Fintype G]

omit [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W] [Fintype G] in
/-- Slice of a `ValueState (Option ι) V (W × G)` at fixed parameter `g : G`. -/
noncomputable def valSliceG (g : G) (ψ : ValueState (Option ι) V (W × G)) :
    ValueState (Option ι) V W :=
  WithLp.toLp 2 fun (i, v, w) => ψ.ofLp (i, v, w, g)

omit [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W] [Fintype G] in
theorem valSliceG_apply (g : G) (ψ : ValueState (Option ι) V (W × G))
    (i : Option ι) (v : V) (w : W) :
    (valSliceG g ψ).ofLp (i, v, w) = ψ.ofLp (i, v, w, g) := by rfl

omit [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W] [Fintype G] in
/-- Embed a `ValueState (Option ι) V W` into slice `g : G` of `ValueState (Option ι) V (W × G)`. -/
noncomputable def embedSliceG [DecidableEq G] (g : G) (ψ : ValueState (Option ι) V W) :
    ValueState (Option ι) V (W × G) :=
  WithLp.toLp 2 fun (i, v, w, g') => if g' = g then ψ.ofLp (i, v, w) else 0

omit [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W] [Fintype G] in
theorem embedSliceG_apply [DecidableEq G] (g : G) (ψ : ValueState (Option ι) V W)
    (i : Option ι) (v : V) (w : W) (g' : G) :
    (embedSliceG g ψ).ofLp (i, v, w, g') = if g' = g then ψ.ofLp (i, v, w) else 0 := by rfl

omit [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W] [Fintype G] in
theorem embedSliceG_ket [DecidableEq ι] [DecidableEq V] [DecidableEq W] [DecidableEq G]
    (g : G) (i : Option ι) (v : V) (w : W) :
    embedSliceG g (ket (i, v, w)) = ket (i, v, w, g) := by
  ext ⟨i', v', w', g'⟩
  by_cases hg : g' = g <;> simp [embedSliceG_apply, ket_apply, hg]

omit [AddCommGroup V] in
theorem norm_embedSliceG [DecidableEq G] (g : G) (ψ : ValueState (Option ι) V W) :
    ‖embedSliceG g ψ‖ = ‖ψ‖ := by
  have hsq : ‖embedSliceG g ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsplit :
        ∑ p : Option ι × V × W × G, ‖(embedSliceG g ψ).ofLp p‖ ^ 2 =
          ∑ p : Option ι × V × W, ∑ g' : G,
            ‖(embedSliceG g ψ).ofLp (p.1, p.2.1, p.2.2, g')‖ ^ 2 := by
      let e : (Option ι × V × W × G) ≃ (Option ι × V × W) × G :=
        { toFun := fun (i, v, w, g') => ((i, v, w), g')
          invFun := fun ((i, v, w), g') => (i, v, w, g')
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine (Fintype.sum_equiv e _
        (fun q => ‖(embedSliceG g ψ).ofLp (q.1.1, q.1.2.1, q.1.2.2, q.2)‖ ^ 2)
        fun ⟨_, _, _, _⟩ => rfl).trans ?_
      exact Fintype.sum_prod_type _
    rw [hsplit]
    refine Finset.sum_congr rfl fun ⟨i, v, w⟩ _ => ?_
    rw [Finset.sum_eq_single g]
    · simp [embedSliceG_apply]
    · intro g' _ hg'; simp [embedSliceG_apply, hg']
    · intro hmem; exact absurd (Finset.mem_univ g) hmem
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [AddCommGroup V] in
/-- Slice-controlled unitary applying `U g` independently on each `g`-slice. -/
noncomputable def muxUnitary
    (U : G → (ValueState (Option ι) V W ≃ₗᵢ[ℂ] ValueState (Option ι) V W)) :
    ValueState (Option ι) V (W × G) ≃ₗᵢ[ℂ] ValueState (Option ι) V (W × G) where
  toFun ψ := WithLp.toLp 2 fun (i, v, w, g) => (U g (valSliceG g ψ)).ofLp (i, v, w)
  invFun ψ := WithLp.toLp 2 fun (i, v, w, g) => ((U g).symm (valSliceG g ψ)).ofLp (i, v, w)
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, w, g⟩
    have hadd : valSliceG g (ψ₁ + ψ₂) = valSliceG g ψ₁ + valSliceG g ψ₂ := by ext ⟨_, _, _⟩; rfl
    simp [hadd]
  map_smul' c ψ := by
    ext ⟨i, v, w, g⟩
    have hsmul : valSliceG g (c • ψ) = c • valSliceG g ψ := by ext ⟨_, _, _⟩; rfl
    simp [hsmul]
  left_inv ψ := by
    ext ⟨i, v, w, g⟩
    have hs : valSliceG g (WithLp.toLp 2 fun (i', v', w', g') =>
        (U g' (valSliceG g' ψ)).ofLp (i', v', w')) = U g (valSliceG g ψ) := by
      ext ⟨_, _, _⟩; rfl
    simp [hs, valSliceG_apply]
  right_inv ψ := by
    ext ⟨i, v, w, g⟩
    have hs : valSliceG g (WithLp.toLp 2 fun (i', v', w', g') =>
        ((U g').symm (valSliceG g' ψ)).ofLp (i', v', w')) = (U g).symm (valSliceG g ψ) := by
      ext ⟨_, _, _⟩; rfl
    simp [hs, valSliceG_apply]
  norm_map' ψ := by
    have hsq :
        ‖(WithLp.toLp 2 fun (i, v, w, g) => (U g (valSliceG g ψ)).ofLp (i, v, w) :
            ValueState (Option ι) V (W × G))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      let e : (Option ι × V × W × G) ≃ G × (Option ι × V × W) :=
        { toFun := fun (i, v, w, g) => (g, (i, v, w))
          invFun := fun (g, (i, v, w)) => (i, v, w, g)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hlhs :
          ∑ p : Option ι × V × W × G,
              ‖(WithLp.toLp 2 fun (i, v, w, g) => (U g (valSliceG g ψ)).ofLp (i, v, w) :
                ValueState (Option ι) V (W × G)).ofLp p‖ ^ 2 =
            ∑ g : G, ∑ q : Option ι × V × W, ‖(U g (valSliceG g ψ)).ofLp q‖ ^ 2 :=
        (Fintype.sum_equiv e _ (fun q => ‖(U q.1 (valSliceG q.1 ψ)).ofLp q.2‖ ^ 2)
          fun ⟨_, _, _, _⟩ => rfl).trans (Fintype.sum_prod_type _)
      have hrhs :
          ∑ p : Option ι × V × W × G, ‖ψ.ofLp p‖ ^ 2 =
            ∑ g : G, ∑ q : Option ι × V × W, ‖(valSliceG g ψ).ofLp q‖ ^ 2 :=
        (Fintype.sum_equiv e _ (fun q => ‖(valSliceG q.1 ψ).ofLp q.2‖ ^ 2)
          fun ⟨_, _, _, _⟩ => rfl).trans (Fintype.sum_prod_type _)
      rw [hlhs, hrhs]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, (U g).norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Superposition multiplexing: run `P g` on slice `g : G` in parallel using `T` queries total. -/
noncomputable def mux (T : ℕ) (P : G → QueryProg ι V W) (hT : ∀ g, (P g).queries = T) :
    QueryProg ι V (W × G) where
  queries := T
  steps t := muxUnitary fun g => (P g).steps ⟨t.val, by rw [hT g]; exact t.isLt⟩

@[simp]
theorem queries_mux (T : ℕ) (P : G → QueryProg ι V W) (hT : ∀ g, (P g).queries = T) :
    (mux T P hT).queries = T := by
  rw [mux]

theorem valSliceG_eval_mux (T : ℕ) (P : G → QueryProg ι V W) (hT : ∀ g, (P g).queries = T)
    (x : ι → V) (g : G) (ψ : ValueState (Option ι) V (W × G)) :
    valSliceG g ((mux T P hT).eval x ψ) = (P g).eval x (valSliceG g ψ) := by
  have haux : ∀ (k : ℕ) (hk : k ≤ T),
      valSliceG g ((mux T P hT).evalAux x k (by rw [queries_mux]; exact hk) ψ) =
        (P g).evalAux x k (by rw [hT g]; exact hk) (valSliceG g ψ) := by
    intro k hk
    induction k with
    | zero =>
      ext ⟨i, v, w⟩
      rfl
    | succ k ih =>
      have hslice_ora : ∀ φ : ValueState (Option ι) V (W × G),
          valSliceG g (valueOracle addStep (extendZero x) φ) =
            valueOracle addStep (extendZero x) (valSliceG g φ) := by
        intro φ
        ext ⟨i, v, w⟩
        rw [valSliceG_apply, valueOracle_apply, addStep_apply, valueOracle_apply, addStep_apply,
          valSliceG_apply]
      have hstep : ∀ φ : ValueState (Option ι) V (W × G),
          valSliceG g ((mux T P hT).steps
              ⟨k + 1, by rw [queries_mux]; exact Nat.succ_le_succ hk⟩ φ) =
            (P g).steps ⟨k + 1, by rw [hT g]; exact Nat.succ_le_succ hk⟩ (valSliceG g φ) := by
        intro φ
        ext ⟨i, v, w⟩
        rfl
      change valSliceG g (((mux T P hT).steps ⟨k + 1, _⟩)
        (valueOracle addStep (extendZero x) ((mux T P hT).evalAux x k _ ψ))) = _
      rw [hstep, hslice_ora, ih (Nat.le_of_succ_le hk)]
      rfl
  have hfinal := haux T le_rfl
  simpa [eval, hT g] using hfinal

theorem eval_mux_embedSliceG [DecidableEq G] (T : ℕ) (P : G → QueryProg ι V W)
    (hT : ∀ g, (P g).queries = T) (x : ι → V) (g : G) (φ : ValueState (Option ι) V W) :
    (mux T P hT).eval x (embedSliceG g φ) = embedSliceG g ((P g).eval x φ) := by
  ext ⟨i, v, w, g'⟩
  have h := congrArg (fun u => u.ofLp (i, v, w))
    (valSliceG_eval_mux T P hT x g' (embedSliceG g φ))
  simp only [valSliceG_apply] at h
  rw [h, embedSliceG_apply]
  by_cases hg : g' = g
  · subst hg
    have hs : valSliceG g' (embedSliceG g' φ) = φ := by
      ext ⟨_, _, _⟩; simp [valSliceG_apply, embedSliceG_apply]
    simp [hs]
  · have hs : valSliceG g' (embedSliceG g φ) = 0 := by
      ext ⟨_, _, _⟩; simp [valSliceG_apply, embedSliceG_apply, hg]
    simp [hg, hs]

end MuxSlice

/-- Frame a `QueryProg` onto a larger workspace `W × G` leaving `G` untouched. -/
noncomputable def frame (G : Type*) [Fintype G] (P : QueryProg ι V W) :
    QueryProg ι V (W × G) :=
  mux P.queries (fun _ => P) (fun _ => rfl)

@[simp]
theorem queries_frame (G : Type*) [Fintype G] (P : QueryProg ι V W) :
    (P.frame G).queries = P.queries := by
  rw [frame, queries_mux]

theorem eval_frame_embedSliceG {G : Type*} [Fintype G] [DecidableEq G] (P : QueryProg ι V W)
    (x : ι → V) (g : G) (φ : ValueState (Option ι) V W) :
    (P.frame G).eval x (embedSliceG g φ) = embedSliceG g (P.eval x φ) :=
  eval_mux_embedSliceG P.queries (fun _ => P) (fun _ => rfl) x g φ

/-- Sequential composition of two basis-state-approximating programs accumulates ket errors
linearly by the triangle inequality and unitarity. -/
theorem norm_eval_comp_ket_sub_ket_le [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (P Q : QueryProg ι V W) (x : ι → V) (w₀ w₁ w₂ : W) {ε₁ ε₂ : ℝ}
    (hP : ‖P.eval x (ket (none, 0, w₀)) - ket (none, 0, w₁)‖ ≤ ε₁)
    (hQ : ‖Q.eval x (ket (none, 0, w₁)) - ket (none, 0, w₂)‖ ≤ ε₂) :
    ‖(P.comp Q).eval x (ket (none, 0, w₀)) - ket (none, 0, w₂)‖ ≤ ε₁ + ε₂ := by
  rw [eval_comp, LinearIsometryEquiv.trans_apply]
  calc
    ‖Q.eval x (P.eval x (ket (none, 0, w₀))) - ket (none, 0, w₂)‖
      ≤ ‖Q.eval x (P.eval x (ket (none, 0, w₀))) - Q.eval x (ket (none, 0, w₁))‖ +
          ‖Q.eval x (ket (none, 0, w₁)) - ket (none, 0, w₂)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖P.eval x (ket (none, 0, w₀)) - ket (none, 0, w₁)‖ +
          ‖Q.eval x (ket (none, 0, w₁)) - ket (none, 0, w₂)‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
    _ ≤ ε₁ + ε₂ := add_le_add hP hQ

end QueryProg

end QueryProgDefs

/-! ### Exact 4-Query Character-Mismatch QRAM Phase Oracle -/

section CharMismatchOracle

private def swapLoadPerm₁ {ι V G : Type*} [DecidableEq ι] (a₁ : G → ι) (inBounds : G → Bool) :
    Equiv.Perm (Option ι × V × (V × V) × Bool × G) where
  toFun := fun (idx, v, (v₁, v₂), b, g) =>
    (Equiv.swap none (if b && inBounds g then some (a₁ g) else none) idx, v₁, (v, v₂), b, g)
  invFun := fun (idx, v, (v₁, v₂), b, g) =>
    (Equiv.swap none (if b && inBounds g then some (a₁ g) else none) idx, v₁, (v, v₂), b, g)
  left_inv := fun (idx, v, (v₁, v₂), b, g) => by simp
  right_inv := fun (idx, v, (v₁, v₂), b, g) => by simp

private def swapLoadPerm₂ {ι V G : Type*} [DecidableEq ι] (a₂ : G → ι) (inBounds : G → Bool) :
    Equiv.Perm (Option ι × V × (V × V) × Bool × G) where
  toFun := fun (idx, v, (v₁, v₂), b, g) =>
    (Equiv.swap none (if b && inBounds g then some (a₂ g) else none) idx, v₂, (v₁, v), b, g)
  invFun := fun (idx, v, (v₁, v₂), b, g) =>
    (Equiv.swap none (if b && inBounds g then some (a₂ g) else none) idx, v₂, (v₁, v), b, g)
  left_inv := fun (idx, v, (v₁, v₂), b, g) => by simp
  right_inv := fun (idx, v, (v₁, v₂), b, g) => by simp

private noncomputable def mismatchPhaseGate {ι V G : Type*}
    [Fintype ι] [Fintype V] [DecidableEq V] [Fintype G]
    (inBounds forceBad : G → Bool) :
    ValueState (Option ι) V ((V × V) × Bool × G) ≃ₗᵢ[ℂ]
      ValueState (Option ι) V ((V × V) × Bool × G) :=
  let cond : Option ι × V × (V × V) × Bool × G → Bool := fun (_, _, (v₁, v₂), b, g) =>
    b && (forceBad g || (inBounds g && decide (v₁ ≠ v₂)))
  { toFun := fun ψ => WithLp.toLp 2 fun p => (if cond p then (-1 : ℂ) else 1) * ψ.ofLp p
    invFun := fun ψ => WithLp.toLp 2 fun p => (if cond p then (-1 : ℂ) else 1) * ψ.ofLp p
    map_add' := fun ψ₁ ψ₂ => by ext p; simp only [WithLp.ofLp_add, Pi.add_apply]; ring
    map_smul' := fun c ψ => by
      ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    left_inv := fun ψ => by ext p; cases h : cond p <;> simp [h]
    right_inv := fun ψ => by ext p; cases h : cond p <;> simp [h]
    norm_map' := fun ψ => by
      have hsq : ‖(WithLp.toLp 2 fun p => (if cond p then (-1 : ℂ) else 1) * ψ.ofLp p :
          ValueState (Option ι) V ((V × V) × Bool × G))‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun p _ => ?_
        cases h : cond p <;> simp [h]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Exact 4-query QRAM phase oracle computing
`(-1)^(b ∧ (forceBad g ∨ (inBounds g ∧ x (a₁ g) ≠ x (a₂ g))))` on parked clean basis states
`|none, 0, ((0, 0), b, g)⟩`. -/
noncomputable def charMismatchPhaseProg {ι V G : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype G]
    (a₁ a₂ : G → ι) (inBounds forceBad : G → Bool) :
    QueryProg ι V ((V × V) × Bool × G) :=
  let load₁ := (QueryProg.ofPerm (swapLoadPerm₁ a₁ inBounds)).comp
    (QueryProg.singleQuery.comp (QueryProg.ofPerm (swapLoadPerm₁ a₁ inBounds)))
  let load₂ := (QueryProg.ofPerm (swapLoadPerm₂ a₂ inBounds)).comp
    (QueryProg.singleQuery.comp (QueryProg.ofPerm (swapLoadPerm₂ a₂ inBounds)))
  let check := QueryProg.ofUnitary (mismatchPhaseGate inBounds forceBad)
  (((load₁.comp load₂).comp check).comp load₂.symm).comp load₁.symm

@[simp]
theorem queries_charMismatchPhaseProg {ι V G : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype G]
    (a₁ a₂ : G → ι) (inBounds forceBad : G → Bool) :
    (charMismatchPhaseProg (V := V) a₁ a₂ inBounds forceBad).queries = 4 := by
  simp [charMismatchPhaseProg]

/-- Exact action of `charMismatchPhaseProg` on clean parked basis states
`|none, 0, ((0, 0), b, g)⟩`: zero amplitude error (`η = 0`) using 4 QRAM queries. -/
theorem charMismatchPhaseProg_ket {ι V G : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype G] [DecidableEq G]
    (a₁ a₂ : G → ι) (inBounds forceBad : G → Bool) (x : ι → V) (b : Bool) (g : G) :
    (charMismatchPhaseProg a₁ a₂ inBounds forceBad).eval x (ket (none, 0, ((0, 0), b, g))) =
      (if b && (forceBad g || (inBounds g && decide (x (a₁ g) ≠ x (a₂ g)))) then (-1 : ℂ) else 1) •
        ket (none, 0, ((0, 0), b, g)) := by
  set load₁ := (QueryProg.ofPerm (swapLoadPerm₁ (V := V) a₁ inBounds)).comp
    (QueryProg.singleQuery.comp (QueryProg.ofPerm (swapLoadPerm₁ a₁ inBounds)))
  set load₂ := (QueryProg.ofPerm (swapLoadPerm₂ (V := V) a₂ inBounds)).comp
    (QueryProg.singleQuery.comp (QueryProg.ofPerm (swapLoadPerm₂ a₂ inBounds)))
  set v₁ : V := if b && inBounds g then x (a₁ g) else 0
  set v₂ : V := if b && inBounds g then x (a₂ g) else 0
  have hload₁ : load₁.eval x (ket (none, 0, ((0, 0), b, g))) = ket (none, 0, ((v₁, 0), b, g)) := by
    simp only [load₁, QueryProg.eval_comp, LinearIsometryEquiv.trans_apply,
      QueryProg.eval_ofPerm_ket, QueryProg.eval_singleQuery, swapLoadPerm₁, Equiv.coe_fn_mk,
      Equiv.swap_apply_left, valueOracle_addStep_ket, zero_add, Equiv.swap_apply_right]
    cases hb : b && inBounds g <;> simp [v₁, hb]
  have hload₂ :
      load₂.eval x (ket (none, 0, ((v₁, 0), b, g))) = ket (none, 0, ((v₁, v₂), b, g)) := by
    simp only [load₂, QueryProg.eval_comp, LinearIsometryEquiv.trans_apply,
      QueryProg.eval_ofPerm_ket, QueryProg.eval_singleQuery, swapLoadPerm₂, Equiv.coe_fn_mk,
      Equiv.swap_apply_left, valueOracle_addStep_ket, zero_add, Equiv.swap_apply_right]
    cases hb : b && inBounds g <;> simp [v₂, hb]
  have hcheck :
      mismatchPhaseGate inBounds forceBad
          (ket ((none : Option ι), (0 : V), ((v₁, v₂), b, g))) =
        (if b && (forceBad g || (inBounds g && decide (x (a₁ g) ≠ x (a₂ g)))) then
            (-1 : ℂ) else 1) •
          ket ((none : Option ι), (0 : V), ((v₁, v₂), b, g)) := by
    ext p
    simp only [mismatchPhaseGate, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, PiLp.smul_apply,
      smul_eq_mul, ket_apply]
    by_cases hp : p = (none, 0, ((v₁, v₂), b, g))
    · subst hp
      simp only [↓reduceIte, mul_one]
      cases b <;> cases h_in : inBounds g <;> simp [v₁, v₂, h_in]
    · simp [hp]
  have h1symm : (load₁.eval x).symm (ket (none, 0, ((v₁, 0), b, g))) =
      ket (none, 0, ((0, 0), b, g)) :=
    (load₁.eval x).symm_apply_eq.mpr hload₁.symm
  have h2symm : (load₂.eval x).symm (ket (none, 0, ((v₁, v₂), b, g))) =
      ket (none, 0, ((v₁, 0), b, g)) :=
    (load₂.eval x).symm_apply_eq.mpr hload₂.symm
  unfold charMismatchPhaseProg
  dsimp only
  simp only [QueryProg.eval_comp, QueryProg.eval_ofUnitary, QueryProg.eval_symm,
    LinearIsometryEquiv.trans_apply]
  change (load₁.eval x).symm ((load₂.eval x).symm
    (mismatchPhaseGate inBounds forceBad (load₂.eval x (load₁.eval x
      (ket (none, 0, ((0, 0), b, g))))))) = _
  rw [hload₁, hload₂, hcheck, map_smul, h2symm, map_smul, h1symm]

private def swapBoolKeyEquiv {V : Type*} {K : ℕ} :
    (V × V) × Bool × Fin K ≃ (V × V) × (Fin K × Bool) where
  toFun := fun (vv, b, k) => (vv, (k, b))
  invFun := fun (vv, (k, b)) => (vv, b, k)
  left_inv := fun (_, _, _) => rfl
  right_inv := fun (_, (_, _)) => rfl

/-- Exact 4-query QRAM character-mismatch phase oracle formatted directly for `groverOrProg`
with workspace `(V × V) × (Fin K × Bool)`. -/
noncomputable def charMismatchOracle {ι V : Type*} {K : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    (a₁ a₂ : Fin K → ι) (inBounds forceBad : Fin K → Bool) :
    QueryProg ι V ((V × V) × (Fin K × Bool)) :=
  (charMismatchPhaseProg a₁ a₂ inBounds forceBad).relabel swapBoolKeyEquiv

@[simp]
theorem queries_charMismatchOracle {ι V : Type*} {K : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    (a₁ a₂ : Fin K → ι) (inBounds forceBad : Fin K → Bool) :
    (charMismatchOracle (V := V) a₁ a₂ inBounds forceBad).queries = 4 := by
  simp [charMismatchOracle]

/-- Exact action of `charMismatchOracle` on clean parked basis states
`|none, 0, ((0, 0), (k, b))⟩`. -/
theorem charMismatchOracle_ket {ι V : Type*} {K : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    (a₁ a₂ : Fin K → ι) (inBounds forceBad : Fin K → Bool) (x : ι → V) (k : Fin K) (b : Bool) :
    (charMismatchOracle a₁ a₂ inBounds forceBad).eval x (ket (none, 0, ((0, 0), (k, b)))) =
      (if b && (forceBad k || (inBounds k && decide (x (a₁ k) ≠ x (a₂ k)))) then (-1 : ℂ) else 1) •
        ket (none, 0, ((0, 0), (k, b))) := by
  simp only [charMismatchOracle, QueryProg.eval_relabel, LinearIsometryEquiv.trans_apply]
  have h1 : (QueryProg.relabelUnitary (ι := ι) (V := V) swapBoolKeyEquiv).symm
      (ket ((none : Option ι), (0 : V), (((0 : V), (0 : V)), (k, b)))) =
      ket ((none : Option ι), (0 : V), (((0 : V), (0 : V)), b, k)) := by
    apply (QueryProg.relabelUnitary swapBoolKeyEquiv).injective
    rw [LinearIsometryEquiv.apply_symm_apply, QueryProg.relabelUnitary_ket]
    rfl
  rw [h1, charMismatchPhaseProg_ket, map_smul, QueryProg.relabelUnitary_ket]
  rfl

/-- `charMismatchOracle` preserves the `(k, b)` register diagonally on clean parked basis states. -/
theorem charMismatchOracle_diag {ι V : Type*} {K : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    (a₁ a₂ : Fin K → ι) (inBounds forceBad : Fin K → Bool) (x : ι → V)
    (k : Fin K) (b : Bool) (idx : Option ι) (v : V) (w_in : V × V)
    (k' : Fin K) (b' : Bool) (hne : (k', b') ≠ (k, b)) :
    ((charMismatchOracle a₁ a₂ inBounds forceBad).eval x
      (ket (none, 0, ((0, 0), (k, b))))).ofLp (idx, v, (w_in, (k', b'))) = 0 := by
  rw [charMismatchOracle_ket, PiLp.smul_apply, smul_eq_mul, ket_apply]
  have hne' : (idx, v, (w_in, (k', b'))) ≠ (none, 0, ((0, 0), (k, b))) := by
    intro h
    apply hne
    exact congrArg (fun p => p.2.2.2) h
  simp [hne']

end CharMismatchOracle

/-! ### Amplitude-Error Specification and Clean Uncomputation -/

section CleanUncomputation

/-- Orthogonal projection onto states whose output predicate `acc w` differs from `targetVal`. -/
noncomputable def wrongProj {ι V W : Type*} (acc : W → Bool) (targetVal : Bool)
    (ψ : ValueState (Option ι) V W) : ValueState (Option ι) V W :=
  WithLp.toLp 2 fun p => if acc p.2.2 ≠ targetVal then ψ.ofLp p else 0

theorem wrongProj_apply {ι V W : Type*} (acc : W → Bool) (targetVal : Bool)
    (ψ : ValueState (Option ι) V W) (p : Option ι × V × W) :
    (wrongProj acc targetVal ψ).ofLp p = if acc p.2.2 ≠ targetVal then ψ.ofLp p else 0 := by rfl

theorem norm_sq_wrongProj {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (acc : W → Bool) (targetVal : Bool) (ψ : ValueState (Option ι) V W) :
    ‖wrongProj acc targetVal ψ‖ ^ 2 =
      measureProb ψ (univ.filter fun p : Option ι × V × W => acc p.2.2 ≠ targetVal) := by
  rw [EuclideanSpace.norm_sq_eq, measureProb, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : acc p.2.2 ≠ targetVal <;> simp [wrongProj, h]

theorem norm_wrongProj_le {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (acc : W → Bool) (targetVal : Bool) (ψ : ValueState (Option ι) V W) :
    ‖wrongProj acc targetVal ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖wrongProj acc targetVal ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [norm_sq_wrongProj, ← measureProb_univ]
    exact measureProb_le_measureProb_univ ψ _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `P` computes the Boolean value `targetVal` from parked basis state `|none, 0, init⟩` into
output predicate `acc : W → Bool` with wrong-output amplitude norm at most `ε`. -/
@[expose] def ComputesAmp {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    (P : QueryProg ι V W) (x : ι → V) (init : W) (acc : W → Bool)
    (targetVal : Bool) (ε : ℝ) : Prop :=
  ‖wrongProj acc targetVal (P.eval x (ket (none, 0, init)))‖ ≤ ε

/-- Construct `ComputesAmp` directly from a wrong-projection norm bound. -/
theorem ComputesAmp.of_norm_wrongProj_le {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    {P : QueryProg ι V W} {x : ι → V} {init : W} {acc : W → Bool}
    {targetVal : Bool} {ε : ℝ}
    (h : ‖wrongProj acc targetVal (P.eval x (ket (none, 0, init)))‖ ≤ ε) :
    ComputesAmp P x init acc targetVal ε := h

/-- Any program approximating a deterministic parked ket `|none, 0, finalW⟩` within norm `ε`
satisfies `ComputesAmp` for `acc finalW` with error `≤ ε`. -/
theorem computesAmp_of_norm_sub_ket {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    {P : QueryProg ι V W} {x : ι → V} {init finalW : W} {acc : W → Bool} {ε : ℝ}
    (h : ‖P.eval x (ket (none, 0, init)) - ket (none, 0, finalW)‖ ≤ ε) :
    ComputesAmp P x init acc (acc finalW) ε := by
  unfold ComputesAmp
  have hsub : wrongProj acc (acc finalW) (P.eval x (ket (none, 0, init))) =
      wrongProj acc (acc finalW) (P.eval x (ket (none, 0, init)) - ket (none, 0, finalW)) := by
    ext ⟨i, v, w⟩
    by_cases hp : acc w = acc finalW
    · simp [wrongProj, hp]
    · have hne : (i, v, w) ≠ (none, 0, finalW) := by
        intro heq; apply hp; exact congrArg (fun p => acc p.2.2) heq
      simp [wrongProj, ket_apply, hp, hne]
  rw [hsub]
  exact (norm_wrongProj_le _ _ _).trans h

/-- Negating the output predicate negates the computed Boolean value with zero extra queries or
error. -/
theorem ComputesAmp.not {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    {P : QueryProg ι V W} {x : ι → V} {init : W} {acc : W → Bool}
    {targetVal : Bool} {ε : ℝ} (h : ComputesAmp P x init acc targetVal ε) :
    ComputesAmp P x init (fun w => !acc w) (!targetVal) ε := by
  unfold ComputesAmp at h ⊢
  have heq : wrongProj (fun w => !acc w) (!targetVal) (P.eval x (ket (none, 0, init))) =
      wrongProj acc targetVal (P.eval x (ket (none, 0, init))) := by
    ext p
    cases acc p.2.2 <;> cases targetVal <;> simp [wrongProj]
  rwa [heq]

theorem ComputesAmp.measureProb_true {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    {P : QueryProg ι V W} {x : ι → V} {init : W} {acc : W → Bool}
    {ε : ℝ} (h : ComputesAmp P x init acc true ε) :
    1 - ε ^ 2 ≤
      measureProb (P.eval x (ket (none, 0, init)))
        (univ.filter fun p : Option ι × V × W => acc p.2.2 = true) := by
  set ψ := P.eval x (ket (none, 0, init))
  have hnorm : ‖ψ‖ = 1 := by simp [ψ, norm_ket]
  have hcompl :
      (univ.filter fun p : Option ι × V × W => acc p.2.2 = true)ᶜ =
        univ.filter fun p : Option ι × V × W => acc p.2.2 ≠ true := by
    ext p; simp
  have hsq : measureProb ψ (univ.filter fun p : Option ι × V × W => acc p.2.2 ≠ true) ≤ ε ^ 2 := by
    rw [← norm_sq_wrongProj]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hmc := measureProb_compl ψ (univ.filter fun p : Option ι × V × W => acc p.2.2 = true)
  rw [hcompl, hnorm, one_pow] at hmc
  linarith

theorem ComputesAmp.measureProb_false {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    {P : QueryProg ι V W} {x : ι → V} {init : W} {acc : W → Bool}
    {ε : ℝ} (h : ComputesAmp P x init acc false ε) :
    measureProb (P.eval x (ket (none, 0, init)))
        (univ.filter fun p : Option ι × V × W => acc p.2.2 = true) ≤ ε ^ 2 := by
  set ψ := P.eval x (ket (none, 0, init))
  have hset : (univ.filter fun p : Option ι × V × W => acc p.2.2 = true) =
      univ.filter fun p : Option ι × V × W => acc p.2.2 ≠ false := by
    ext p; cases acc p.2.2 <;> simp
  rw [hset, ← norm_sq_wrongProj]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Controlled phase-flip unitary on `W × Bool`: negates states where `b && acc w = true`. -/
private noncomputable def ctrlPhaseFlip {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (acc : W → Bool) :
    ValueState (Option ι) V (W × Bool) ≃ₗᵢ[ℂ] ValueState (Option ι) V (W × Bool) where
  toFun ψ := WithLp.toLp 2 fun p => (if p.2.2.2 && acc p.2.2.1 then (-1 : ℂ) else 1) * ψ.ofLp p
  invFun ψ := WithLp.toLp 2 fun p => (if p.2.2.2 && acc p.2.2.1 then (-1 : ℂ) else 1) * ψ.ofLp p
  map_add' ψ₁ ψ₂ := by ext p; simp only [WithLp.ofLp_add, Pi.add_apply]; ring
  map_smul' c ψ := by ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv ψ := by ext p; cases h : p.2.2.2 && acc p.2.2.1 <;> simp [h]
  right_inv ψ := by ext p; cases h : p.2.2.2 && acc p.2.2.1 <;> simp [h]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun p => (if p.2.2.2 && acc p.2.2.1 then (-1 : ℂ) else 1) *
        ψ.ofLp p : ValueState (Option ι) V (W × Bool))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      cases h : p.2.2.2 && acc p.2.2.1 <;> simp [h]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Cleanly uncomputed controlled phase oracle `P⁻¹ · ctrlZ_{acc} · P` on `W × Bool`, using
`2 * P.queries` QRAM queries. -/
noncomputable def ctrlCleanPhaseProg {ι V W : Type*}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W]
    (P : QueryProg ι V W) (acc : W → Bool) :
    QueryProg ι V (W × Bool) :=
  ((P.frame Bool).comp (QueryProg.ofUnitary (ctrlPhaseFlip acc))).comp (P.symm.frame Bool)

@[simp]
theorem queries_ctrlCleanPhaseProg {ι V W : Type*}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W]
    (P : QueryProg ι V W) (acc : W → Bool) :
    (ctrlCleanPhaseProg P acc).queries = 2 * P.queries := by
  simp [ctrlCleanPhaseProg, two_mul]

/-- `ctrlCleanPhaseProg` leaves the `Bool` control qubit untouched (diagonal in `b`). -/
theorem ctrlCleanPhaseProg_diag {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    (P : QueryProg ι V W) (acc : W → Bool) (x : ι → V) (init : W) (b : Bool)
    (idx : Option ι) (v : V) (w : W) (b' : Bool) (hb : b' ≠ b) :
    ((ctrlCleanPhaseProg P acc).eval x (ket (none, 0, (init, b)))).ofLp (idx, v, (w, b')) = 0 := by
  set φ := P.eval x (ket (none, 0, init))
  have hembed : ket ((none : Option ι), (0 : V), (init, b)) =
      QueryProg.embedSliceG b (ket ((none : Option ι), (0 : V), init)) :=
    (QueryProg.embedSliceG_ket b (none : Option ι) (0 : V) init).symm
  have hstep1 :
      (P.frame Bool).eval x (ket (none, 0, (init, b))) = QueryProg.embedSliceG b φ := by
    rw [hembed, QueryProg.eval_frame_embedSliceG]
  have hstep2 :
      ctrlPhaseFlip acc (QueryProg.embedSliceG b φ) =
        QueryProg.embedSliceG b (WithLp.toLp 2 fun p =>
          (if b && acc p.2.2 then (-1 : ℂ) else 1) * φ.ofLp p) := by
    ext ⟨i', v', w', b''⟩
    by_cases h : b'' = b
    · subst h; simp [ctrlPhaseFlip, QueryProg.embedSliceG_apply]
    · simp [ctrlPhaseFlip, QueryProg.embedSliceG_apply, h]
  simp only [ctrlCleanPhaseProg, QueryProg.eval_comp, QueryProg.eval_ofUnitary,
    LinearIsometryEquiv.trans_apply, hstep1, hstep2, QueryProg.eval_frame_embedSliceG,
    QueryProg.embedSliceG_apply, hb, ↓reduceIte]

/-- **Clean phase-oracle error bound**: if `P` computes `targetVal` with amplitude error `≤ ε`,
then `ctrlCleanPhaseProg P acc` approximates `|none, 0, (init, b)⟩ ↦ (-1)^(b && targetVal)
|none, 0, (init, b)⟩` to within norm `2 * ε`. -/
theorem norm_ctrlCleanPhaseProg_sub_le {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    {P : QueryProg ι V W} {x : ι → V} {init : W} {acc : W → Bool} {targetVal : Bool} {ε : ℝ}
    (h : ComputesAmp P x init acc targetVal ε) (b : Bool) :
    ‖(ctrlCleanPhaseProg P acc).eval x (ket (none, 0, (init, b))) -
        (if b && targetVal then (-1 : ℂ) else 1) • ket (none, 0, (init, b))‖ ≤ 2 * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h
  set φ := P.eval x (ket (none, 0, init))
  have hembed : ket ((none : Option ι), (0 : V), (init, b)) =
      QueryProg.embedSliceG b (ket ((none : Option ι), (0 : V), init)) :=
    (QueryProg.embedSliceG_ket b (none : Option ι) (0 : V) init).symm
  have hstep1 :
      (P.frame Bool).eval x (ket (none, 0, (init, b))) = QueryProg.embedSliceG b φ := by
    rw [hembed, QueryProg.eval_frame_embedSliceG]
  have hback :
      ((P.symm.frame Bool).eval x) ((if b && targetVal then (-1 : ℂ) else 1) •
        QueryProg.embedSliceG b φ) =
          (if b && targetVal then (-1 : ℂ) else 1) • ket (none, 0, (init, b)) := by
    rw [map_smul, QueryProg.eval_frame_embedSliceG, QueryProg.eval_symm,
      LinearIsometryEquiv.symm_apply_apply, hembed]
  have hmain :
      (ctrlCleanPhaseProg P acc).eval x (ket (none, 0, (init, b))) -
          (if b && targetVal then (-1 : ℂ) else 1) • ket (none, 0, (init, b)) =
        (P.symm.frame Bool).eval x
          (ctrlPhaseFlip acc (QueryProg.embedSliceG b φ) -
            (if b && targetVal then (-1 : ℂ) else 1) • QueryProg.embedSliceG b φ) := by
    rw [map_sub, hback]
    simp only [ctrlCleanPhaseProg, QueryProg.eval_comp, QueryProg.eval_ofUnitary,
      LinearIsometryEquiv.trans_apply, hstep1]
  rw [hmain, LinearIsometryEquiv.norm_map]
  cases b with
  | false =>
    have hzero : ctrlPhaseFlip acc (QueryProg.embedSliceG false φ) -
        (1 : ℂ) • QueryProg.embedSliceG false φ = 0 := by
      ext ⟨i, v, w, b'⟩
      by_cases hb' : b' = false
      · subst hb'; simp [ctrlPhaseFlip, QueryProg.embedSliceG_apply]
      · simp [ctrlPhaseFlip, QueryProg.embedSliceG_apply, hb']
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hzero, norm_zero]
    linarith
  | true =>
    have hdiff : ctrlPhaseFlip acc (QueryProg.embedSliceG true φ) -
        (if targetVal then (-1 : ℂ) else 1) • QueryProg.embedSliceG true φ =
          ((if targetVal then (2 : ℂ) else -2)) •
            QueryProg.embedSliceG true (wrongProj acc targetVal φ) := by
      ext ⟨i, v, w, b'⟩
      by_cases hb' : b' = true
      · subst hb'
        cases targetVal <;> cases hacc : acc w <;>
          simp [ctrlPhaseFlip, wrongProj, QueryProg.embedSliceG_apply, hacc] <;> ring
      · cases targetVal <;> simp [ctrlPhaseFlip, QueryProg.embedSliceG_apply, hb']
    simp only [Bool.true_and]
    rw [hdiff, norm_smul, QueryProg.norm_embedSliceG]
    have hnorm2 : ‖(if targetVal then (2 : ℂ) else -2)‖ = 2 := by
      cases targetVal <;> norm_num
    rw [hnorm2]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Reversible CNOT permutation XORing `acc w` into a target `Bool` qubit. -/
private def cnotAccPerm {ι V W : Type*} (acc : W → Bool) :
    Equiv.Perm (Option ι × V × W × Bool) where
  toFun := fun (i, v, w, b) => (i, v, w, b ^^ acc w)
  invFun := fun (i, v, w, b) => (i, v, w, b ^^ acc w)
  left_inv := fun (_, _, w, b) => by dsimp only; cases b <;> cases acc w <;> rfl
  right_inv := fun (_, _, w, b) => by dsimp only; cases b <;> cases acc w <;> rfl

/-- Cleanly uncomputed bit oracle `P⁻¹ · CNOT_{acc → target} · P` on `W × Bool`, using
`2 * P.queries` QRAM queries. -/
noncomputable def cleanBitProg {ι V W : Type*}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W]
    (P : QueryProg ι V W) (acc : W → Bool) :
    QueryProg ι V (W × Bool) :=
  ((P.frame Bool).comp (QueryProg.ofPerm (cnotAccPerm acc))).comp (P.symm.frame Bool)

@[simp]
theorem queries_cleanBitProg {ι V W : Type*}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W]
    (P : QueryProg ι V W) (acc : W → Bool) :
    (cleanBitProg P acc).queries = 2 * P.queries := by
  simp [cleanBitProg, two_mul]

/-- **Clean bit-oracle error bound**: if `P` computes `targetVal` with amplitude error `≤ ε`,
then `cleanBitProg P acc` approximates `|none, 0, (init, b)⟩ ↦ |none, 0, (init, b ^^ targetVal)⟩`
to within norm `2 * ε`. -/
theorem norm_cleanBitProg_sub_le {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    {P : QueryProg ι V W} {x : ι → V} {init : W} {acc : W → Bool} {targetVal : Bool} {ε : ℝ}
    (h : ComputesAmp P x init acc targetVal ε) (b : Bool) :
    ‖(cleanBitProg P acc).eval x (ket (none, 0, (init, b))) -
        ket (none, 0, (init, b ^^ targetVal))‖ ≤ 2 * ε := by
  set φ := P.eval x (ket (none, 0, init))
  have hembed : ∀ b' : Bool, ket ((none : Option ι), (0 : V), (init, b')) =
      QueryProg.embedSliceG b' (ket ((none : Option ι), (0 : V), init)) :=
    fun b' => (QueryProg.embedSliceG_ket b' (none : Option ι) (0 : V) init).symm
  have hstep1 :
      (P.frame Bool).eval x (ket (none, 0, (init, b))) = QueryProg.embedSliceG b φ := by
    rw [hembed b, QueryProg.eval_frame_embedSliceG]
  have hback :
      (P.symm.frame Bool).eval x (QueryProg.embedSliceG (b ^^ targetVal) φ) =
        ket (none, 0, (init, b ^^ targetVal)) := by
    rw [QueryProg.eval_frame_embedSliceG, QueryProg.eval_symm,
      LinearIsometryEquiv.symm_apply_apply, hembed]
  have hmain :
      (cleanBitProg P acc).eval x (ket (none, 0, (init, b))) -
          ket (none, 0, (init, b ^^ targetVal)) =
        (P.symm.frame Bool).eval x
          ((QueryProg.ofPerm (cnotAccPerm acc)).eval x (QueryProg.embedSliceG b φ) -
            QueryProg.embedSliceG (b ^^ targetVal) φ) := by
    rw [map_sub, hback]
    simp only [cleanBitProg, QueryProg.eval_comp, LinearIsometryEquiv.trans_apply, hstep1]
  rw [hmain, LinearIsometryEquiv.norm_map]
  have hdiff_sq :
      ‖(QueryProg.ofPerm (cnotAccPerm acc)).eval x (QueryProg.embedSliceG b φ) -
          QueryProg.embedSliceG (b ^^ targetVal) φ‖ ^ 2 =
        2 * ‖wrongProj acc targetVal φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    let e : (Option ι × V × W × Bool) ≃ (Option ι × V × W) × Bool :=
      { toFun := fun (i, v, w, b') => ((i, v, w), b')
        invFun := fun ((i, v, w), b') => (i, v, w, b')
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsplit :
        ∑ p : Option ι × V × W × Bool,
            ‖((QueryProg.ofPerm (cnotAccPerm acc)).eval x (QueryProg.embedSliceG b φ) -
              QueryProg.embedSliceG (b ^^ targetVal) φ).ofLp p‖ ^ 2 =
          ∑ p : Option ι × V × W, ∑ b' : Bool,
            ‖((QueryProg.ofPerm (cnotAccPerm acc)).eval x (QueryProg.embedSliceG b φ) -
              QueryProg.embedSliceG (b ^^ targetVal) φ).ofLp (p.1, p.2.1, p.2.2, b')‖ ^ 2 :=
      (Fintype.sum_equiv e _
        (fun q =>
          ‖((QueryProg.ofPerm (cnotAccPerm acc)).eval x (QueryProg.embedSliceG b φ) -
            QueryProg.embedSliceG (b ^^ targetVal) φ).ofLp (q.1.1, q.1.2.1, q.1.2.2, q.2)‖ ^ 2)
        fun ⟨_, _, _, _⟩ => rfl).trans (Fintype.sum_prod_type _)
    rw [hsplit]
    refine Finset.sum_congr rfl fun ⟨i, v, w⟩ _ => ?_
    rw [Fintype.sum_bool]
    simp only [QueryProg.ofPerm, QueryProg.eval_ofUnitary, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, WithLp.ofLp_sub, Pi.sub_apply, cnotAccPerm, Equiv.coe_fn_symm_mk,
      QueryProg.embedSliceG_apply, wrongProj]
    cases b <;> cases targetVal <;> cases acc w <;> simp <;> ring
  have hle_sq :
      ‖(QueryProg.ofPerm (cnotAccPerm acc)).eval x (QueryProg.embedSliceG b φ) -
          QueryProg.embedSliceG (b ^^ targetVal) φ‖ ^ 2 ≤ (2 * ε) ^ 2 := by
    rw [hdiff_sq]
    have hsq : ‖wrongProj acc targetVal φ‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg ε]
  have hε : 0 ≤ ε := (norm_nonneg _).trans h
  exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hle_sq

end CleanUncomputation

end Papers.arxiv_2603_16297
