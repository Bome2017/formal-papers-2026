module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18692.Operators
public import Papers.arxiv_2609_18692.RegisterProgram
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Input-Access Lower Bounds

This module formalizes Sections 3.1–3.2 of Antoine Vinciguerra, *An Operator Approach to Register
Programs for Catalytic Computing* (`arXiv:2609.18692`).

## Main definitions

* `Papers.arxiv_2609_18692.progOp`: the formal exponential power-series operator in
  `PowerSeries (Module.End K (MvPolynomial (Fin r) K))` associated to a register program.
* `Papers.arxiv_2609_18692.polyScaleOp`: the operator power series `f(x) ∂_o` for `f ∈ K[X]`.

## Main results

* `Papers.arxiv_2609_18692.program_product` (`lem:program-product`): product representation
  `progOp P = ∏ exp(x D_i)` with locally nilpotent derivations `D_i` commuting with `∂_o`
  (assuming `f(0) = 0`; see also `program_product_general` for arbitrary `f(0)` and
  `program_product_nonzero_const_counterexample` witnessing why `f(0) = 0` is necessary for the
  unshifted product identity).
* `Papers.arxiv_2609_18692.one_two_calls_bound` (`thm:one-two-calls`):
  `DPass K r 1 = 1` and `DPass K r 2 = 1` for all `r ≥ 1`.
* `Papers.arxiv_2609_18692.three_calls_bound` (`thm:three-calls`):
  `DPass K r 3 ≤ 2` for all `r ≥ 1`, with equality for `r ≥ 2`.
* `Papers.arxiv_2609_18692.four_calls_necessary` (`cor:four-calls-necessary`):
  every passive clean register program computing a polynomial of degree `≥ 3` requires at least
  `4` input accesses, independently of the number of registers.
-/

public section

namespace Papers.arxiv_2609_18692

open Polynomial MvPolynomial PowerSeries Finset

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem lb_end_mul_apply {M : Type*} [AddCommGroup M] [Module K M]
    (f g : Module.End K M) (x : M) : (f * g) x = f (g x) := rfl

omit [CharZero K] in
private theorem lb_end_one_apply {M : Type*} [AddCommGroup M] [Module K M] (x : M) :
    (1 : Module.End K M) x = x := rfl

/-! ### Pullback automorphisms and operator power series of register programs -/

section ProgramOperators

variable {r : ℕ}

/-- Pullback `K`-algebra automorphism of `MvPolynomial (Fin r) K` induced by a call-free basic
instruction `R_i ← R_i + p` (`i ∉ p.vars`). -/
noncomputable def basicAlgEquiv (i : Fin r) (p : MvPolynomial (Fin r) K)
    (hvar : i ∉ p.vars) : MvPolynomial (Fin r) K ≃ₐ[K] MvPolynomial (Fin r) K :=
  let fwd : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin r) K :=
    MvPolynomial.aeval (Function.update (fun j => MvPolynomial.X j) i (MvPolynomial.X i + p))
  let bwd : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin r) K :=
    MvPolynomial.aeval (Function.update (fun j => MvPolynomial.X j) i (MvPolynomial.X i - p))
  have hfix : ∀ (u : MvPolynomial (Fin r) K),
      MvPolynomial.aeval (Function.update (fun j => MvPolynomial.X j) i u) p = p := by
    intro u
    calc
      MvPolynomial.aeval (Function.update (fun j => MvPolynomial.X j) i u) p
        = MvPolynomial.aeval (fun j => MvPolynomial.X j) p := by
            apply RegInstr.aeval_eq_of_eq_on_vars_aux
            intro k hk
            exact Function.update_of_ne (fun hki => by subst hki; exact hvar hk) _ _
      _ = p := AlgHom.congr_fun MvPolynomial.aeval_X_left p
  AlgEquiv.ofAlgHom fwd bwd
    (by
      ext j
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, fwd, bwd,
        MvPolynomial.aeval_X]
      by_cases hji : j = i
      · subst hji; simp [hfix]
      · simp [Function.update_of_ne hji])
    (by
      ext j
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, fwd, bwd,
        MvPolynomial.aeval_X]
      by_cases hji : j = i
      · subst hji; simp [hfix]
      · simp [Function.update_of_ne hji])

omit [CharZero K] in
@[simp] theorem basicAlgEquiv_X (i : Fin r) (p : MvPolynomial (Fin r) K)
    (hvar : i ∉ p.vars) (j : Fin r) :
    basicAlgEquiv i p hvar (MvPolynomial.X j) =
      Function.update (fun k => MvPolynomial.X k) i (MvPolynomial.X i + p) j := by
  simp [basicAlgEquiv]

omit [CharZero K] in
@[simp] theorem basicAlgEquiv_C (i : Fin r) (p : MvPolynomial (Fin r) K)
    (hvar : i ∉ p.vars) (a : K) :
    basicAlgEquiv i p hvar (MvPolynomial.C a) = MvPolynomial.C a :=
  AlgEquiv.commutes (basicAlgEquiv i p hvar) a

omit [CharZero K] in
/-- A passive basic instruction's pullback commutes with `pderiv o`. -/
theorem basicAlgEquiv_comm_pderiv {i o : Fin r} {p : MvPolynomial (Fin r) K}
    (hvar : i ∉ p.vars) (hpass : o ∉ p.vars) (q : MvPolynomial (Fin r) K) :
    MvPolynomial.pderiv o (basicAlgEquiv i p hvar q) =
      basicAlgEquiv i p hvar (MvPolynomial.pderiv o q) := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [basicAlgEquiv_C]; simp
  | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X q₁ j ih =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih]
    congr 1; congr 1
    rw [basicAlgEquiv_X]
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, map_add, MvPolynomial.pderiv_eq_zero_of_notMem_vars hpass, add_zero]
      by_cases hjo : j = o
      · subst hjo; simp
      · simp [MvPolynomial.pderiv_X_of_ne hjo]
    · rw [Function.update_of_ne hji]
      by_cases hjo : j = o
      · subst hjo; simp
      · simp [MvPolynomial.pderiv_X_of_ne hjo]

/-- Conjugate a `K`-derivation `D` by a `K`-algebra automorphism `E`. -/
noncomputable def conjDeriv (E : MvPolynomial (Fin r) K ≃ₐ[K] MvPolynomial (Fin r) K)
    (D : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K)) :
    Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K) where
  toLinearMap := E.toLinearMap * D.toLinearMap * E.symm.toLinearMap
  map_one_eq_zero' := by
    change E (D (E.symm 1)) = 0
    simp
  leibniz' a b := by
    change E (D (E.symm (a * b))) = a * E (D (E.symm b)) + b * E (D (E.symm a))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

omit [CharZero K] in
theorem conjDeriv_isLocallyNilpotent
    (E : MvPolynomial (Fin r) K ≃ₐ[K] MvPolynomial (Fin r) K)
    {D : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K)}
    (hln : IsLocallyNilpotent D) : IsLocallyNilpotent (conjDeriv E D) := by
  intro q
  obtain ⟨N, hN⟩ := hln (E.symm q)
  refine ⟨N, ?_⟩
  have hpow := (linear_conjugation_exponential E.toLinearEquiv D.toLinearMap).1 N
  change ((E.toLinearEquiv.toLinearMap * D.toLinearMap * E.toLinearEquiv.symm.toLinearMap) ^ N) q =
    0
  rw [hpow]
  change E ((D.toLinearMap ^ N) (E.symm q)) = 0
  rw [hN, map_zero]

omit [CharZero K] in
theorem conjDeriv_comm_pderiv
    {E : MvPolynomial (Fin r) K ≃ₐ[K] MvPolynomial (Fin r) K} {o : Fin r}
    (hE : ∀ q, MvPolynomial.pderiv o (E q) = E (MvPolynomial.pderiv o q))
    {D : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K)}
    (hD : opComm D.toLinearMap (MvPolynomial.pderiv o).toLinearMap = 0) :
    opComm (conjDeriv E D).toLinearMap (MvPolynomial.pderiv o).toLinearMap = 0 := by
  have hEinv : ∀ q, MvPolynomial.pderiv o (E.symm q) = E.symm (MvPolynomial.pderiv o q) := by
    intro q
    apply E.injective
    rw [← hE, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  have hDq : ∀ q, D (MvPolynomial.pderiv o q) = MvPolynomial.pderiv o (D q) := fun q =>
    LinearMap.congr_fun ((opComm_eq_zero_iff _ _).mp hD) q
  rw [opComm_eq_zero_iff]
  apply LinearMap.ext; intro q
  change E (D (E.symm (MvPolynomial.pderiv o q))) = MvPolynomial.pderiv o (E (D (E.symm q)))
  rw [← hEinv, hDq, hE]

omit [CharZero K] in
/-- Partial derivative `pderiv i` is locally nilpotent on `MvPolynomial (Fin r) K`. -/
theorem pderiv_isLocallyNilpotent (i : Fin r) :
    IsLocallyNilpotent (MvPolynomial.pderiv (R := K) i) := by
  intro q
  induction q using MvPolynomial.induction_on with
  | C a => refine ⟨1, ?_⟩; simp
  | add q₁ q₂ ih₁ ih₂ =>
    obtain ⟨N₁, h₁⟩ := ih₁
    obtain ⟨N₂, h₂⟩ := ih₂
    refine ⟨max N₁ N₂, ?_⟩
    rw [map_add, derivation_pow_eq_zero_of_le _ h₁ (le_max_left _ _),
      derivation_pow_eq_zero_of_le _ h₂ (le_max_right _ _), add_zero]
  | mul_X q₁ j ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 2, ?_⟩
    rw [derivation_pow_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkN : N ≤ k
    · rw [derivation_pow_eq_zero_of_le _ hN hkN, zero_mul, mul_zero]
    · have h2 : 2 ≤ N + 2 - k := by omega
      have hX2 : ((MvPolynomial.pderiv (R := K) i).toLinearMap ^ 2) (MvPolynomial.X j) = 0 := by
        rw [pow_two, lb_end_mul_apply]
        change MvPolynomial.pderiv i (MvPolynomial.pderiv i (MvPolynomial.X j)) = 0
        by_cases hji : j = i
        · subst hji; simp
        · simp [MvPolynomial.pderiv_X_of_ne hji]
      rw [derivation_pow_eq_zero_of_le _ hX2 h2, mul_zero, mul_zero]

omit [CharZero K] in
/-- Scalar multiple of a locally nilpotent derivation is locally nilpotent. -/
theorem smul_isLocallyNilpotent {A : Type*} [CommRing A] [Algebra K A]
    (c : K) {D : Derivation K A A} (hln : IsLocallyNilpotent D) :
    IsLocallyNilpotent (c • D) := by
  intro q
  obtain ⟨N, hN⟩ := hln q
  refine ⟨N, ?_⟩
  have hpow : ∀ n : ℕ, ((c • D).toLinearMap ^ n) q = c ^ n • (D.toLinearMap ^ n) q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', lb_end_mul_apply, ih, LinearMap.map_smul, pow_succ', mul_smul]
      change c ^ n • (c • D ((D.toLinearMap ^ n) q)) = c • c ^ n • (D.toLinearMap ^ (n + 1)) q
      rw [smul_comm, pow_succ', lb_end_mul_apply]; rfl
  rw [hpow N, hN, smul_zero]

/-- Formal power-series operator `progOp P ∈ PowerSeries (Module.End K (MvPolynomial (Fin r) K))`
representing a register program `P` (pullback action). -/
noncomputable def progOp :
    RegProg K r → PowerSeries (Module.End K (MvPolynomial (Fin r) K))
  | [] => 1
  | .basic i p h :: P => PowerSeries.C (basicAlgEquiv i p h).toLinearMap * progOp P
  | .input i lam :: P =>
      expOp ((lam • MvPolynomial.pderiv (R := K) i).toLinearMap) * progOp P

/-- Extract the `x^n`-coefficient polynomial in `MvPolynomial (Fin r) K` of a polynomial
in `MvPolynomial (Fin r) K[X]`, by taking the `n`-th coefficient of each monomial coefficient. -/
noncomputable def mvPolyCoeffX (n : ℕ) (p : MvPolynomial (Fin r) K[X]) :
    MvPolynomial (Fin r) K :=
  ∑ m ∈ p.support, MvPolynomial.monomial m ((p.coeff m).coeff n)

omit [CharZero K] in
@[simp] theorem coeff_mvPolyCoeffX (n : ℕ) (p : MvPolynomial (Fin r) K[X]) (m : Fin r →₀ ℕ) :
    (mvPolyCoeffX n p).coeff m = (p.coeff m).coeff n := by
  unfold mvPolyCoeffX
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [MvPolynomial.coeff_monomial, hbm]
    · intro h; exact absurd hm h
  · have hp0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hp0, Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbm : b ≠ m := fun heq => hm (heq ▸ hb)
    simp [MvPolynomial.coeff_monomial, hbm]

omit [CharZero K] in
theorem mvPolyCoeffX_C (n : ℕ) (f : K[X]) :
    mvPolyCoeffX (r := r) n (MvPolynomial.C f) = MvPolynomial.C (f.coeff n) := by
  ext m
  rw [coeff_mvPolyCoeffX, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

omit [CharZero K] in
theorem mvPolyCoeffX_X (n : ℕ) (i : Fin r) :
    mvPolyCoeffX n (MvPolynomial.X i : MvPolynomial (Fin r) K[X]) =
      if n = 0 then MvPolynomial.X i else 0 := by
  ext m
  rw [coeff_mvPolyCoeffX, MvPolynomial.coeff_X]
  split_ifs with h1 h2 h2
  · simp [MvPolynomial.coeff_X, h1, h2]
  · simp [Polynomial.coeff_one, h2]
  · simp [MvPolynomial.coeff_X, h1]
  · simp

omit [CharZero K] in
theorem mvPolyCoeffX_add (n : ℕ) (p q : MvPolynomial (Fin r) K[X]) :
    mvPolyCoeffX n (p + q) = mvPolyCoeffX n p + mvPolyCoeffX n q := by
  ext m; simp [AddMonoidAlgebra.coeff_add]

omit [CharZero K] in
theorem mvPolyCoeffX_mul (n : ℕ) (p q : MvPolynomial (Fin r) K[X]) :
    mvPolyCoeffX n (p * q) =
      ∑ ij ∈ antidiagonal n, mvPolyCoeffX ij.1 p * mvPolyCoeffX ij.2 q := by
  ext m
  rw [coeff_mvPolyCoeffX, MvPolynomial.coeff_mul]
  change Polynomial.lcoeff K n _ = _
  rw [map_sum]
  have hrhs : (∑ ij ∈ antidiagonal n, mvPolyCoeffX ij.1 p * mvPolyCoeffX ij.2 q).coeff m =
      ∑ ij ∈ antidiagonal n, ∑ ab ∈ antidiagonal m,
        (p.coeff ab.1).coeff ij.1 * (q.coeff ab.2).coeff ij.2 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab _ => by simp
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab _ => ?_
  change (p.coeff ab.1 * q.coeff ab.2).coeff n = _
  rw [Polynomial.coeff_mul]

omit [CharZero K] in
theorem mvPolyCoeffX_map_C (n : ℕ) (q : MvPolynomial (Fin r) K) :
    mvPolyCoeffX n (MvPolynomial.map Polynomial.C q) = if n = 0 then q else 0 := by
  ext m
  rw [coeff_mvPolyCoeffX, MvPolynomial.coeff_map, Polynomial.coeff_C]
  split_ifs with h <;> simp

/-- The operator `progOp P` agrees coefficientwise with symbolic execution `P.evalPoly`. -/
theorem coeff_progOp_apply (P : RegProg K r) (q : MvPolynomial (Fin r) K) (n : ℕ) :
    PowerSeries.coeff n (progOp P) q = mvPolyCoeffX n (MvPolynomial.aeval P.evalPoly q) := by
  induction P generalizing q n with
  | nil =>
    rw [progOp, PowerSeries.coeff_one]
    have hae : MvPolynomial.aeval (RegProg.evalPoly ([] : RegProg K r)) q =
        MvPolynomial.map Polynomial.C q := by
      induction q using MvPolynomial.induction_on with
      | C a => simp [RegProg.evalPoly_def]
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p₁ j ih =>
        rw [map_mul, ih, MvPolynomial.aeval_X, RegProg.evalPoly_def, RegProg.evalA_nil,
          map_mul, MvPolynomial.map_X]
    rw [hae, mvPolyCoeffX_map_C]
    split_ifs <;> simp
  | cons instr P ih =>
    let φ : MvPolynomial (Fin r) K[X] →ₐ[K[X]] MvPolynomial (Fin r) K[X] :=
      MvPolynomial.aeval (instr.evalA (MvPolynomial.C Polynomial.X) (fun j => MvPolynomial.X j))
    have heval : RegProg.evalPoly (instr :: P) = fun j => φ (RegProg.evalPoly P j) := by
      let φK : MvPolynomial (Fin r) K[X] →ₐ[K] MvPolynomial (Fin r) K[X] :=
        φ.restrictScalars K
      have h := RegProg.evalA_algHom φK P (MvPolynomial.C Polynomial.X) (fun j => MvPolynomial.X j)
      have hX : φK (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X := by simp [φK, φ]
      have hS : φK ∘ (fun j => MvPolynomial.X j) =
          instr.evalA (MvPolynomial.C Polynomial.X) (fun j => MvPolynomial.X j) := by
        funext j; simp [φK, φ]
      rw [hX, hS] at h
      funext j
      simp only [RegProg.evalPoly_def, RegProg.evalA_cons]
      exact (congr_fun h j).symm
    have hae : MvPolynomial.aeval (RegProg.evalPoly (instr :: P)) q =
        φ (MvPolynomial.aeval (RegProg.evalPoly P) q) := by
      have hcomp : (φ.restrictScalars K).comp (MvPolynomial.aeval (RegProg.evalPoly P)) =
          MvPolynomial.aeval (RegProg.evalPoly (instr :: P)) := by
        ext j; simp [heval]
      exact (AlgHom.congr_fun hcomp q).symm
    cases instr with
    | basic i p hvar =>
      rw [progOp, PowerSeries.coeff_C_mul, lb_end_mul_apply, ih, hae]
      have hφ : ∀ (F : MvPolynomial (Fin r) K[X]) (m : ℕ),
          mvPolyCoeffX m (φ F) = basicAlgEquiv i p hvar (mvPolyCoeffX m F) := by
        intro F
        induction F using MvPolynomial.induction_on with
        | C g =>
          intro m
          have h1 : φ (MvPolynomial.C g) = MvPolynomial.C g := by simp [φ]
          rw [h1, mvPolyCoeffX_C, basicAlgEquiv_C]
        | add F₁ F₂ ih₁ ih₂ =>
          intro m; rw [map_add, mvPolyCoeffX_add, mvPolyCoeffX_add, map_add, ih₁, ih₂]
        | mul_X F₁ j ihF =>
          intro m
          rw [map_mul, mvPolyCoeffX_mul, mvPolyCoeffX_mul, map_sum]
          refine Finset.sum_congr rfl fun ab _ => ?_
          rw [map_mul, ihF ab.1]
          congr 1
          simp only [φ, MvPolynomial.aeval_X, RegInstr.evalA_basic]
          rw [mvPolyCoeffX_X]
          by_cases hji : j = i
          · subst hji
            rw [Function.update_self, mvPolyCoeffX_add, mvPolyCoeffX_X]
            have hp_map : ∀ s : MvPolynomial (Fin r) K,
                MvPolynomial.aeval (fun k : Fin r =>
                  (MvPolynomial.X k : MvPolynomial (Fin r) K[X])) s =
                MvPolynomial.map Polynomial.C s := by
              intro s
              induction s using MvPolynomial.induction_on with
              | C a => simp
              | add s₁ s₂ ih₁ ih₂ => simp [ih₁, ih₂]
              | mul_X s₁ k ihs => simp [ihs]
            rw [hp_map p, mvPolyCoeffX_map_C]
            split_ifs <;> simp
          · rw [Function.update_of_ne hji, mvPolyCoeffX_X]
            split_ifs <;> simp [Function.update_of_ne hji]
      exact (hφ _ n).symm
    | input i lam =>
      rw [progOp, PowerSeries.coeff_mul, LinearMap.sum_apply, hae]
      let δ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K) :=
        lam • MvPolynomial.pderiv i
      have hln : IsLocallyNilpotent δ := smul_isLocallyNilpotent lam (pderiv_isLocallyNilpotent i)
      have hφ : ∀ (F : MvPolynomial (Fin r) K[X]) (m : ℕ),
          mvPolyCoeffX m (φ F) =
            ∑ km ∈ antidiagonal m,
              (((km.1.factorial : K)⁻¹) • (δ.toLinearMap ^ km.1)) (mvPolyCoeffX km.2 F) := by
        intro F
        induction F using MvPolynomial.induction_on with
        | C g =>
          intro m
          have h1 : φ (MvPolynomial.C g) = MvPolynomial.C g := by simp [φ]
          rw [h1, mvPolyCoeffX_C, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          rw [Finset.sum_eq_single 0]
          · simp [mvPolyCoeffX_C]
          · intro k _ hk0
            obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            rw [mvPolyCoeffX_C, LinearMap.smul_apply, pow_succ, lb_end_mul_apply]
            change _ • (δ.toLinearMap ^ k') (δ (MvPolynomial.C _)) = 0
            rw [MvPolynomial.derivation_C, map_zero, smul_zero]
          · intro h0; simp at h0
        | add F₁ F₂ ih₁ ih₂ =>
          intro m
          rw [map_add, mvPolyCoeffX_add, ih₁, ih₂, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun km _ => by rw [mvPolyCoeffX_add, map_add]
        | mul_X F₁ j ihF =>
          intro m
          rw [map_mul, mvPolyCoeffX_mul]
          have hX : ∀ k : ℕ, mvPolyCoeffX k (φ (MvPolynomial.X j)) =
              (((k.factorial : K)⁻¹) • (δ.toLinearMap ^ k)) (MvPolynomial.X j) := by
            intro k
            simp only [φ, MvPolynomial.aeval_X, RegInstr.evalA_input]
            by_cases hji : j = i
            · subst hji
              rw [Function.update_self, mvPolyCoeffX_add, mvPolyCoeffX_X,
                show algebraMap K (MvPolynomial (Fin r) K[X]) lam =
                  MvPolynomial.C (Polynomial.C lam) from rfl, ← MvPolynomial.C_mul, mvPolyCoeffX_C]
              cases k with
              | zero => simp
              | succ k =>
                cases k with
                | zero =>
                  simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Polynomial.coeff_C_mul_X,
                    pow_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
                  change MvPolynomial.C lam = lam • MvPolynomial.pderiv j (MvPolynomial.X j)
                  rw [MvPolynomial.pderiv_X_self, MvPolynomial.smul_eq_C_mul, mul_one]
                | succ k =>
                  rw [ite_eq_right (Nat.succ_ne_zero _), zero_add, Polynomial.coeff_C_mul_X,
                    ite_eq_right (by omega), MvPolynomial.C_0, LinearMap.smul_apply,
                    pow_succ, lb_end_mul_apply, pow_succ, lb_end_mul_apply]
                  change 0 = _ • (δ.toLinearMap ^ k) (δ (δ (MvPolynomial.X j)))
                  have hd1 : δ (MvPolynomial.X j) = MvPolynomial.C lam := by
                    change lam • MvPolynomial.pderiv j (MvPolynomial.X j) = MvPolynomial.C lam
                    rw [MvPolynomial.pderiv_X_self, MvPolynomial.smul_eq_C_mul, mul_one]
                  rw [hd1, MvPolynomial.derivation_C, map_zero, smul_zero]
            · rw [Function.update_of_ne hji, mvPolyCoeffX_X]
              cases k with
              | zero => simp
              | succ k =>
                rw [ite_eq_right (Nat.succ_ne_zero k), LinearMap.smul_apply,
                  pow_succ, lb_end_mul_apply]
                change 0 = _ • (δ.toLinearMap ^ k) (δ (MvPolynomial.X j))
                have hd0 : δ (MvPolynomial.X j) = 0 := by
                  change lam • MvPolynomial.pderiv i (MvPolynomial.X j) = 0
                  rw [MvPolynomial.pderiv_X_of_ne hji, smul_zero]
                rw [hd0, map_zero, smul_zero]
          have hStep :
              ∑ ab ∈ antidiagonal m,
                mvPolyCoeffX ab.1 (φ F₁) * mvPolyCoeffX ab.2 (φ (MvPolynomial.X j)) =
              ∑ km ∈ antidiagonal m,
                (((km.1.factorial : K)⁻¹) • (δ.toLinearMap ^ km.1))
                  (mvPolyCoeffX km.2 F₁ * MvPolynomial.X j) := by
            have hL :
                ∑ ab ∈ antidiagonal m,
                  mvPolyCoeffX ab.1 (φ F₁) * mvPolyCoeffX ab.2 (φ (MvPolynomial.X j)) =
                ∑ km ∈ antidiagonal m, ∑ pq ∈ antidiagonal km.1,
                  ((((pq.1.factorial : K)⁻¹) • (δ.toLinearMap ^ pq.1)) (mvPolyCoeffX km.2 F₁)) *
                  ((((pq.2.factorial : K)⁻¹) • (δ.toLinearMap ^ pq.2)) (MvPolynomial.X j)) := by
              have h1 :
                  ∑ ab ∈ antidiagonal m,
                    mvPolyCoeffX ab.1 (φ F₁) * mvPolyCoeffX ab.2 (φ (MvPolynomial.X j)) =
                  ∑ ab ∈ antidiagonal m, ∑ pq ∈ antidiagonal ab.1,
                    ((((pq.1.factorial : K)⁻¹) • (δ.toLinearMap ^ pq.1)) (mvPolyCoeffX pq.2 F₁)) *
                    ((((ab.2.factorial : K)⁻¹) • (δ.toLinearMap ^ ab.2)) (MvPolynomial.X j)) := by
                refine Finset.sum_congr rfl fun ab _ => ?_
                rw [ihF ab.1, hX ab.2, Finset.sum_mul]
              rw [h1, ← Finset.sum_sigma (antidiagonal m) (fun ab => antidiagonal ab.1)
                  (fun x =>
                    ((((x.2.1.factorial : K)⁻¹) • (δ.toLinearMap ^ x.2.1))
                      (mvPolyCoeffX x.2.2 F₁)) *
                    ((((x.1.2.factorial : K)⁻¹) • (δ.toLinearMap ^ x.1.2)) (MvPolynomial.X j))),
                ← Finset.sum_sigma (antidiagonal m) (fun km => antidiagonal km.1)
                  (fun x =>
                    ((((x.2.1.factorial : K)⁻¹) • (δ.toLinearMap ^ x.2.1))
                      (mvPolyCoeffX x.1.2 F₁)) *
                    ((((x.2.2.factorial : K)⁻¹) • (δ.toLinearMap ^ x.2.2)) (MvPolynomial.X j)))]
              refine Finset.sum_bij (fun x _ => ⟨(x.2.1 + x.1.2, x.2.2), (x.2.1, x.1.2)⟩)
                ?_ ?_ ?_ ?_
              · intro x hx
                simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
                exact ⟨by omega, trivial⟩
              · intro x hx y hy hxy
                simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
                have h1 := congrArg (fun z : Sigma (fun _ : ℕ × ℕ => ℕ × ℕ) => z.2.1) hxy
                have h2 := congrArg (fun z : Sigma (fun _ : ℕ × ℕ => ℕ × ℕ) => z.2.2) hxy
                have h3 := congrArg (fun z : Sigma (fun _ : ℕ × ℕ => ℕ × ℕ) => z.1.2) hxy
                dsimp only at h1 h2 h3
                exact Sigma.ext (Prod.ext (by omega) h2) (heq_of_eq (Prod.ext h1 h3))
              · intro z hz
                simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hz
                exact ⟨⟨(z.2.1 + z.1.2, z.2.2), (z.2.1, z.1.2)⟩,
                  by
                    simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
                    exact ⟨by omega, trivial⟩,
                  Sigma.ext (Prod.ext (by simp [hz.2]) rfl) (heq_of_eq rfl)⟩
              · intro _ _; rfl
            rw [hL]
            refine Finset.sum_congr rfl fun km _ => ?_
            rw [LinearMap.smul_apply, derivation_pow_mul, Finset.smul_sum,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkm : k ≤ km.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_mul_smul_comm,
              ← map_natCast (algebraMap K (MvPolynomial (Fin r) K)), ← Algebra.smul_def, smul_smul]
            congr 1
            have hcho := Nat.choose_mul_factorial_mul_factorial hkm
            have hf1 : (km.1.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hfmk : ((km.1 - k).factorial : K) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hchoK : (km.1.choose k : K) * (k.factorial : K) * ((km.1 - k).factorial : K) =
                (km.1.factorial : K) := by exact_mod_cast hcho
            field_simp [hf1, hfk, hfmk]
            linear_combination -hchoK
          rw [hStep]
          refine Finset.sum_congr rfl fun km _ => ?_
          congr 1
          rw [mvPolyCoeffX_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Finset.sum_eq_single km.2]
          · simp [mvPolyCoeffX_X]
          · intro k hk hkne
            have hlt : k < km.2 := by have := Finset.mem_range.mp hk; omega
            rw [mvPolyCoeffX_X, ite_eq_right (by omega), mul_zero]
          · intro hmem; simp at hmem
      rw [hφ _ n]
      refine Finset.sum_congr rfl fun km _ => ?_
      rw [lb_end_mul_apply, coeff_expOp, ih]

/-- Power series `f(x) • P` in `PowerSeries (Module.End K M)` for a polynomial `f ∈ K[X]`. -/
noncomputable def polyScaleOp {M : Type*} [AddCommGroup M] [Module K M]
    (f : K[X]) (P : Module.End K M) : PowerSeries (Module.End K M) :=
  PowerSeries.mk fun n => (f.coeff n) • P

omit [CharZero K] in
@[simp] theorem coeff_polyScaleOp {M : Type*} [AddCommGroup M] [Module K M]
    (f : K[X]) (P : Module.End K M) (n : ℕ) :
    PowerSeries.coeff n (polyScaleOp f P) = (f.coeff n) • P := by
  simp [polyScaleOp]

omit [CharZero K] in
theorem constantCoeff_polyScaleOp {M : Type*} [AddCommGroup M] [Module K M]
    (f : K[X]) (P : Module.End K M) :
    PowerSeries.constantCoeff (polyScaleOp f P) = (f.eval 0) • P := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_polyScaleOp,
    Polynomial.coeff_zero_eq_eval_zero]

omit [CharZero K] in
theorem polyScaleOp_pow {M : Type*} [AddCommGroup M] [Module K M]
    (f : K[X]) (P : Module.End K M) (k : ℕ) :
    (polyScaleOp f P) ^ k = polyScaleOp (f ^ k) (P ^ k) := by
  induction k with
  | zero =>
    ext n : 1; simp [PowerSeries.coeff_one, Polynomial.coeff_one]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    ext n : 1
    rw [PowerSeries.coeff_mul, coeff_polyScaleOp, Polynomial.coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_polyScaleOp, coeff_polyScaleOp, smul_mul_smul_comm]

/-- For `f ∈ K[X]` with `f(0) = 0`, `expZero (polyScaleOp f ∂_o)` acts on `MvPolynomial (Fin r) K`
as the translation `X o ↦ X o + f(x)`. -/
theorem coeff_expZero_polyScaleOp_pderiv (o : Fin r) {f : K[X]} (hf0 : f.eval 0 = 0)
    (q : MvPolynomial (Fin r) K) (n : ℕ) :
    PowerSeries.coeff n (expZero (polyScaleOp f (MvPolynomial.pderiv (R := K) o).toLinearMap)) q =
      mvPolyCoeffX n (MvPolynomial.aeval
        (Function.update (fun i => MvPolynomial.X i) o
          (MvPolynomial.X o + MvPolynomial.C f)) q) := by
  let dO : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K) :=
    MvPolynomial.pderiv o
  have h0 : PowerSeries.constantCoeff (polyScaleOp f dO.toLinearMap) = 0 := by
    rw [constantCoeff_polyScaleOp, hf0, zero_smul]
  have hmul : ∀ (g h : MvPolynomial (Fin r) K) (m : ℕ),
      PowerSeries.coeff m (expZero (polyScaleOp f dO.toLinearMap)) (g * h) =
        ∑ ij ∈ antidiagonal m,
          PowerSeries.coeff ij.1 (expZero (polyScaleOp f dO.toLinearMap)) g *
          PowerSeries.coeff ij.2 (expZero (polyScaleOp f dO.toLinearMap)) h := by
    intro g h m
    rw [coeff_expZero, LinearMap.sum_apply]
    have hstep1 :
        ∑ k ∈ Finset.range (m + 1),
          ((k.factorial : K)⁻¹ • PowerSeries.coeff m ((polyScaleOp f dO.toLinearMap) ^ k)) (g * h) =
        ∑ k ∈ Finset.range (m + 1), ∑ ab ∈ antidiagonal k,
          (((ab.1.factorial : K)⁻¹ * (ab.2.factorial : K)⁻¹) * (f ^ k).coeff m) •
            ((dO.toLinearMap ^ ab.1) g * (dO.toLinearMap ^ ab.2) h) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [polyScaleOp_pow, coeff_polyScaleOp, LinearMap.smul_apply, LinearMap.smul_apply,
        derivation_pow_mul, Finset.smul_sum, Finset.smul_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          (((a.factorial : K)⁻¹ * (b.factorial : K)⁻¹) * (f ^ k).coeff m) •
            ((dO.toLinearMap ^ a) g * (dO.toLinearMap ^ b) h))]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [← map_natCast (algebraMap K (MvPolynomial (Fin r) K)), ← Algebra.smul_def,
        smul_smul, smul_smul]
      congr 1
      have hcho := Nat.choose_mul_factorial_mul_factorial hak
      have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfa : (a.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      have hfka : ((k - a).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - a))
      have hchoK : (k.choose a : K) * (a.factorial : K) * ((k - a).factorial : K) =
          (k.factorial : K) := by exact_mod_cast hcho
      field_simp [hfk, hfa, hfka]
      linear_combination hchoK * (f ^ k).coeff m
    rw [hstep1]
    have hfpow0 : ∀ (a b : ℕ), m < a + b → (f ^ (a + b)).coeff m = 0 := by
      intro a b hab
      have hc := coeff_pow_eq_zero_of_lt (S := polyScaleOp f (1 : Module.End K K))
        (by rw [constantCoeff_polyScaleOp, hf0, zero_smul]) hab
      rw [polyScaleOp_pow, one_pow, coeff_polyScaleOp] at hc
      have h1 := LinearMap.congr_fun hc (1 : K)
      simpa using h1
    have hstep2 :
        ∑ k ∈ Finset.range (m + 1), ∑ ab ∈ antidiagonal k,
          (((ab.1.factorial : K)⁻¹ * (ab.2.factorial : K)⁻¹) * (f ^ k).coeff m) •
            ((dO.toLinearMap ^ ab.1) g * (dO.toLinearMap ^ ab.2) h) =
        ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          (((a.factorial : K)⁻¹ * (b.factorial : K)⁻¹) * (f ^ (a + b)).coeff m) •
            ((dO.toLinearMap ^ a) g * (dO.toLinearMap ^ b) h) := by
      rw [← Finset.sum_product']
      have hbij :
          ∑ k ∈ Finset.range (m + 1), ∑ ab ∈ antidiagonal k,
            (((ab.1.factorial : K)⁻¹ * (ab.2.factorial : K)⁻¹) * (f ^ k).coeff m) •
              ((dO.toLinearMap ^ ab.1) g * (dO.toLinearMap ^ ab.2) h) =
          ∑ ab ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
              (fun ab => ab.1 + ab.2 ≤ m),
            (((ab.1.factorial : K)⁻¹ * (ab.2.factorial : K)⁻¹) * (f ^ (ab.1 + ab.2)).coeff m) •
              ((dO.toLinearMap ^ ab.1) g * (dO.toLinearMap ^ ab.2) h) := by
        rw [← Finset.sum_sigma (Finset.range (m + 1)) antidiagonal
          (fun x => (((x.2.1.factorial : K)⁻¹ * (x.2.2.factorial : K)⁻¹) * (f ^ x.1).coeff m) •
            ((dO.toLinearMap ^ x.2.1) g * (dO.toLinearMap ^ x.2.2) h))]
        refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · intro x hx y hy hxy
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx hy
          exact Sigma.ext
            (hx.2.symm.trans ((congrArg (fun p : ℕ × ℕ => p.1 + p.2) hxy).trans hy.2))
            (heq_of_eq hxy)
        · intro ab hab
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
          exact ⟨⟨ab.1 + ab.2, ab⟩,
            by simp [Finset.mem_sigma, Finset.mem_antidiagonal]; omega, rfl⟩
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
          rw [hx.2]
      rw [hbij]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot => ?_
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      rw [hfpow0 ab.1 ab.2 (hnot hab), mul_zero, zero_smul]
    rw [hstep2]
    calc
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          (((a.factorial : K)⁻¹ * (b.factorial : K)⁻¹) * (f ^ (a + b)).coeff m) •
            ((dO.toLinearMap ^ a) g * (dO.toLinearMap ^ b) h)
        = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), ∑ ij ∈ antidiagonal m,
            (((a.factorial : K)⁻¹ * (f ^ a).coeff ij.1) • (dO.toLinearMap ^ a) g) *
            (((b.factorial : K)⁻¹ * (f ^ b).coeff ij.2) • (dO.toLinearMap ^ b) h) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [pow_add, Polynomial.coeff_mul, Finset.mul_sum, Finset.sum_smul]
            refine Finset.sum_congr rfl fun ij _ => ?_
            rw [smul_mul_smul_comm]
            congr 1; ring
      _ = ∑ ij ∈ antidiagonal m,
            (∑ a ∈ Finset.range (m + 1),
              ((a.factorial : K)⁻¹ * (f ^ a).coeff ij.1) • (dO.toLinearMap ^ a) g) *
            (∑ b ∈ Finset.range (m + 1),
              ((b.factorial : K)⁻¹ * (f ^ b).coeff ij.2) • (dO.toLinearMap ^ b) h) := by
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ij _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ ij ∈ antidiagonal m,
            PowerSeries.coeff ij.1 (expZero (polyScaleOp f dO.toLinearMap)) g *
            PowerSeries.coeff ij.2 (expZero (polyScaleOp f dO.toLinearMap)) h := by
            refine Finset.sum_congr rfl fun ij hij => ?_
            have hsum : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
            rw [coeff_expZero_eq_sum_of_le h0 (by omega : ij.1 ≤ m),
              coeff_expZero_eq_sum_of_le h0 (by omega : ij.2 ≤ m),
              LinearMap.sum_apply, LinearMap.sum_apply]
            congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;>
              simp [polyScaleOp_pow, smul_smul]
  induction q using MvPolynomial.induction_on generalizing n with
  | C c =>
    rw [MvPolynomial.aeval_C]
    change PowerSeries.coeff n (expZero (polyScaleOp f dO.toLinearMap)) (MvPolynomial.C c) =
      mvPolyCoeffX n (MvPolynomial.C (Polynomial.C c))
    rw [mvPolyCoeffX_C, Polynomial.coeff_C, coeff_expZero, LinearMap.sum_apply]
    cases n with
    | zero => simp
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n), MvPolynomial.C_0]
      refine Finset.sum_eq_zero fun k _ => ?_
      cases k with
      | zero => simp [PowerSeries.coeff_one]
      | succ k =>
        rw [polyScaleOp_pow, coeff_polyScaleOp, LinearMap.smul_apply, LinearMap.smul_apply,
          pow_succ dO.toLinearMap, lb_end_mul_apply]
        change _ • _ • (dO.toLinearMap ^ k) (dO (MvPolynomial.C c)) = 0
        simp [dO]
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, map_add, mvPolyCoeffX_add, ih₁, ih₂]
  | mul_X q₁ j ih =>
    rw [hmul, map_mul, mvPolyCoeffX_mul]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [ih ij.1]
    congr 1
    rw [MvPolynomial.aeval_X]
    by_cases hjo : j = o
    · subst hjo
      rw [Function.update_self, mvPolyCoeffX_add, mvPolyCoeffX_X, mvPolyCoeffX_C,
        coeff_expZero, LinearMap.sum_apply]
      cases h2 : ij.2 with
      | zero => simp [Polynomial.coeff_zero_eq_eval_zero, hf0]
      | succ m =>
        rw [ite_eq_right (Nat.succ_ne_zero m), zero_add, Finset.sum_eq_single 1]
        · simp [polyScaleOp, dO, MvPolynomial.smul_eq_C_mul]
        · intro k _ hk1
          cases k with
          | zero => simp [PowerSeries.coeff_one]
          | succ k =>
            cases k with
            | zero => exact absurd rfl hk1
            | succ k =>
              rw [polyScaleOp_pow, coeff_polyScaleOp, LinearMap.smul_apply, LinearMap.smul_apply,
                pow_succ dO.toLinearMap, lb_end_mul_apply,
                pow_succ dO.toLinearMap, lb_end_mul_apply]
              change _ • _ • (dO.toLinearMap ^ k) (dO (dO (MvPolynomial.X j))) = 0
              simp [dO]
        · intro hmem; simp only [Finset.mem_range, not_lt] at hmem; omega
    · rw [Function.update_of_ne hjo, mvPolyCoeffX_X, coeff_expZero, LinearMap.sum_apply]
      cases h2 : ij.2 with
      | zero => simp
      | succ m =>
        rw [ite_eq_right (Nat.succ_ne_zero m)]
        refine Finset.sum_eq_zero fun k _ => ?_
        cases k with
        | zero => simp [PowerSeries.coeff_one]
        | succ k =>
          rw [polyScaleOp_pow, coeff_polyScaleOp, LinearMap.smul_apply, LinearMap.smul_apply,
            pow_succ dO.toLinearMap, lb_end_mul_apply]
          change _ • _ • (dO.toLinearMap ^ k) (dO (MvPolynomial.X j)) = 0
          simp [dO, MvPolynomial.pderiv_X_of_ne hjo]

/-- If `P` cleanly computes `f` (with `f(0) = 0`), then `progOp P = exp(f(x) ∂_o)` in
`PowerSeries (Module.End K (MvPolynomial (Fin r) K))`. -/
theorem progOp_eq_expZero_of_clean {P : RegProg K r} {o : Fin r} {f : K[X]}
    (hc : P.CleanlyComputesPoly o f) (hf0 : f.eval 0 = 0) :
    progOp P = expZero (polyScaleOp f (MvPolynomial.pderiv (R := K) o).toLinearMap) := by
  ext n : 1
  apply LinearMap.ext; intro q
  rw [coeff_progOp_apply, coeff_expZero_polyScaleOp_pderiv o hf0, hc]

/-! ### Lemma 3.1 (`lem:program-product`): Product representation of passive programs -/

omit [CharZero K] in
/-- Helper decomposition for any passive register program (before imposing cleanliness):
`progOp P = (∏ exp(x D_i)) * C(B)` where `Ds.length = P.inputCount`, each `D_i` is locally
nilpotent and commutes with `∂_o`, and `B` is a passive algebra automorphism. -/
private theorem program_product_aux {P : RegProg K r} {o : Fin r} (hp : P.IsPassive o) :
    ∃ (Ds : List (Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K)))
      (B : MvPolynomial (Fin r) K ≃ₐ[K] MvPolynomial (Fin r) K),
      Ds.length = P.inputCount ∧
      (∀ D ∈ Ds, IsLocallyNilpotent D) ∧
      (∀ D ∈ Ds, opComm D.toLinearMap (MvPolynomial.pderiv (R := K) o).toLinearMap = 0) ∧
      (∀ q, MvPolynomial.pderiv o (B q) = B (MvPolynomial.pderiv o q)) ∧
      progOp P = (Ds.map fun D => expOp D.toLinearMap).prod * PowerSeries.C B.toLinearMap := by
  induction P with
  | nil =>
    refine ⟨[], AlgEquiv.refl, by simp, by simp, by simp, fun _ => rfl, ?_⟩
    simp only [progOp, List.map_nil, List.prod_nil, one_mul]
    exact (map_one PowerSeries.C).symm
  | cons instr P ih =>
    have h1 : instr.IsPassive o := hp instr (List.mem_cons_self ..)
    have hP : RegProg.IsPassive o P := fun i hi => hp i (List.mem_cons_of_mem _ hi)
    obtain ⟨Ds, B, hlen, hln, hcomm, hBp, hprod⟩ := ih hP
    cases instr with
    | basic i p hvar =>
      let E := basicAlgEquiv i p hvar
      have h1' : o ∉ p.vars := by simpa using h1
      have hEp : ∀ q, MvPolynomial.pderiv o (E q) = E (MvPolynomial.pderiv o q) :=
        fun q => basicAlgEquiv_comm_pderiv hvar h1' q
      refine ⟨Ds.map (conjDeriv E), B.trans E, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · intro D hD
        rcases List.mem_map.mp hD with ⟨D₀, hD₀, rfl⟩
        exact conjDeriv_isLocallyNilpotent E (hln D₀ hD₀)
      · intro D hD
        rcases List.mem_map.mp hD with ⟨D₀, hD₀, rfl⟩
        exact conjDeriv_comm_pderiv hEp (hcomm D₀ hD₀)
      · intro q
        simp only [AlgEquiv.trans_apply]
        rw [hEp, hBp]
      · have hconj_list : ∀ L : List (Derivation K (MvPolynomial (Fin r) K)
            (MvPolynomial (Fin r) K)),
            PowerSeries.C E.toLinearMap * (L.map fun D => expOp D.toLinearMap).prod =
            ((L.map (conjDeriv E)).map fun D => expOp D.toLinearMap).prod *
              PowerSeries.C E.toLinearMap := by
          intro L
          induction L with
          | nil => simp
          | cons D L ihL =>
            simp only [List.map_cons, List.prod_cons]
            have hinv : PowerSeries.C E.symm.toLinearMap * PowerSeries.C E.toLinearMap = 1 := by
              rw [← map_mul]
              have : E.symm.toLinearMap * E.toLinearMap = 1 := by apply LinearMap.ext; intro x; simp
              rw [this, map_one]
            have h1step := (linear_conjugation_exponential E.toLinearEquiv D.toLinearMap).2
            calc
              PowerSeries.C E.toLinearMap *
                  (expOp D.toLinearMap * (L.map fun D => expOp D.toLinearMap).prod)
                = (PowerSeries.C E.toLinearMap * expOp D.toLinearMap *
                    PowerSeries.C E.symm.toLinearMap) *
                    (PowerSeries.C E.toLinearMap * (L.map fun D => expOp D.toLinearMap).prod) := by
                    simp only [mul_assoc]
                    rw [← mul_assoc (PowerSeries.C E.symm.toLinearMap), hinv, one_mul]
              _ = expOp (conjDeriv E D).toLinearMap *
                    (((L.map (conjDeriv E)).map fun D => expOp D.toLinearMap).prod *
                      PowerSeries.C E.toLinearMap) := by
                    rw [ihL]; exact congrArg (· * _) h1step
              _ = _ := by simp only [mul_assoc]
        rw [progOp, hprod, ← mul_assoc, hconj_list Ds, mul_assoc, ← map_mul]
        rfl
    | input i lam =>
      let D₀ : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K) :=
        lam • MvPolynomial.pderiv i
      refine ⟨D₀ :: Ds, B, ?_, ?_, ?_, hBp, ?_⟩
      · simp [hlen, Nat.add_comm]
      · intro D hD
        rcases List.mem_cons.mp hD with rfl | hD'
        · exact smul_isLocallyNilpotent lam (pderiv_isLocallyNilpotent i)
        · exact hln D hD'
      · intro D hD
        rcases List.mem_cons.mp hD with rfl | hD'
        · rw [opComm_eq_zero_iff]
          apply LinearMap.ext; intro q
          change lam • MvPolynomial.pderiv i (MvPolynomial.pderiv o q) =
            MvPolynomial.pderiv o (lam • MvPolynomial.pderiv i q)
          rw [(MvPolynomial.pderiv o).map_smul, MvPolynomial.pderiv_comm]
        · exact hcomm D hD'
      · rw [progOp, hprod, List.map_cons, List.prod_cons, mul_assoc]

/-- **Lemma 3.1** (`lem:program-product` of `arXiv:2609.18692`, with the standing assumption
`f(0) = 0` made explicit):
for any passive clean register program `P` computing `f ∈ K[X]` with `f(0) = 0` and `t` input
accesses, there exist `t` locally nilpotent derivations `D_1, …, D_t` commuting with `∂_o` such
that `progOp P = ∏_{i} exp(x D_i)`. -/
theorem program_product {P : RegProg K r} {o : Fin r} {f : K[X]}
    (hp : P.IsPassive o) (hc : P.CleanlyComputes o f) (hf0 : f.eval 0 = 0) :
    ∃ (Ds : List (Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K))),
      Ds.length = P.inputCount ∧
      (∀ D ∈ Ds, IsLocallyNilpotent D) ∧
      (∀ D ∈ Ds, opComm D.toLinearMap (MvPolynomial.pderiv (R := K) o).toLinearMap = 0) ∧
      progOp P = (Ds.map fun D => expOp D.toLinearMap).prod := by
  have hcpoly : P.CleanlyComputesPoly o f :=
    RegProg.cleanlyComputes_iff_cleanlyComputesPoly.mp hc
  obtain ⟨Ds, B, hlen, hln, hcomm, _, hprod⟩ := program_product_aux hp
  have hcc : PowerSeries.constantCoeff (progOp P) = 1 := by
    rw [progOp_eq_expZero_of_clean hcpoly hf0, constantCoeff_expZero]
  have hcc_prod : ∀ L : List (Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K)),
      PowerSeries.constantCoeff ((L.map fun D => expOp D.toLinearMap).prod) = 1 := by
    intro L
    induction L with
    | nil => simp
    | cons D L ihL => simp [ihL]
  have hB : B.toLinearMap = 1 := by
    have h1 := congrArg PowerSeries.constantCoeff hprod
    rw [hcc, map_mul, hcc_prod Ds, one_mul, PowerSeries.constantCoeff_C] at h1
    exact h1.symm
  refine ⟨Ds, hlen, hln, hcomm, ?_⟩
  rw [hprod, hB, map_one, mul_one]

/-- Companion to **Lemma 3.1** without assuming `f(0) = 0`: the constant term `f(0)` contributes
the initial call-free translation factor `O ↦ O + f(0)` (`basicAlgEquiv o (C (f.eval 0))`). -/
theorem program_product_general {P : RegProg K r} {o : Fin r} {f : K[X]}
    (hp : P.IsPassive o) (hc : P.CleanlyComputes o f) :
    ∃ (Ds : List (Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K))),
      Ds.length = P.inputCount ∧
      (∀ D ∈ Ds, IsLocallyNilpotent D) ∧
      (∀ D ∈ Ds, opComm D.toLinearMap (MvPolynomial.pderiv (R := K) o).toLinearMap = 0) ∧
      progOp P = (Ds.map fun D => expOp D.toLinearMap).prod *
        PowerSeries.C (basicAlgEquiv o (MvPolynomial.C (f.eval 0)) (by simp)).toLinearMap := by
  have hcpoly : P.CleanlyComputesPoly o f :=
    RegProg.cleanlyComputes_iff_cleanlyComputesPoly.mp hc
  obtain ⟨Ds, B, hlen, hln, hcomm, _, hprod⟩ := program_product_aux hp
  have hcc_prod : ∀ L : List (Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K)),
      PowerSeries.constantCoeff ((L.map fun D => expOp D.toLinearMap).prod) = 1 := by
    intro L
    induction L with
    | nil => simp
    | cons D L ihL => simp [ihL]
  have hB : B.toLinearMap =
      (basicAlgEquiv o (MvPolynomial.C (f.eval 0)) (by simp)).toLinearMap := by
    apply LinearMap.ext; intro q
    have h1 := congrArg (fun F : PowerSeries (Module.End K (MvPolynomial (Fin r) K)) =>
      PowerSeries.coeff 0 F q) hprod
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hcc_prod Ds, one_mul,
      PowerSeries.constantCoeff_C] at h1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_progOp_apply, hcpoly] at h1
    rw [← h1]
    clear h1
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C]
      change mvPolyCoeffX 0 (MvPolynomial.C (Polynomial.C a)) = _
      rw [mvPolyCoeffX_C, Polynomial.coeff_C_zero]
      simp [basicAlgEquiv]
    | add q₁ q₂ ih₁ ih₂ => simp [map_add, mvPolyCoeffX_add, ih₁, ih₂]
    | mul_X q₁ j ih =>
      rw [map_mul, mvPolyCoeffX_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      change mvPolyCoeffX 0 _ * mvPolyCoeffX 0 _ = _
      rw [ih]
      have hmul' : (basicAlgEquiv o (MvPolynomial.C (f.eval 0)) (by simp)).toLinearMap
          (q₁ * MvPolynomial.X j) =
          (basicAlgEquiv o (MvPolynomial.C (f.eval 0)) (by simp)) q₁ *
          (basicAlgEquiv o (MvPolynomial.C (f.eval 0)) (by simp)) (MvPolynomial.X j) := by
        rw [AlgEquiv.toLinearMap_apply, map_mul]
      rw [hmul']
      congr 1
      rw [MvPolynomial.aeval_X]
      by_cases hjo : j = o
      · subst hjo
        rw [Function.update_self, mvPolyCoeffX_add, mvPolyCoeffX_X, mvPolyCoeffX_C,
          ite_eq_left rfl, Polynomial.coeff_zero_eq_eval_zero]
        simp [basicAlgEquiv]
      · rw [Function.update_of_ne hjo, mvPolyCoeffX_X, ite_eq_left rfl]
        simp [basicAlgEquiv, Function.update_of_ne hjo]
  refine ⟨Ds, hlen, hln, hcomm, ?_⟩
  rw [hprod, hB]

/-- Witness that `f(0) = 0` is strictly necessary for the unshifted product equality
`progOp P = ∏ exp(x D_i)` in `lem:program-product`: for the 0-call passive program
`O ← O + 1` computing the constant polynomial `1`, `constantCoeff (progOp P)` sends `O ↦ O + 1 ≠ O`,
whereas every product `∏ exp(x D_i)` has `constantCoeff = 1`. -/
theorem program_product_nonzero_const_counterexample :
    ∃ (P : RegProg ℚ 1),
      P.IsPassive 0 ∧ P.inputCount = 0 ∧ P.CleanlyComputes 0 (1 : ℚ[X]) ∧
      ¬ ∃ (Ds : List (Derivation ℚ (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ))),
          progOp P = (Ds.map fun D => expOp D.toLinearMap).prod := by
  let P : RegProg ℚ 1 := [.basic 0 1 (by simp)]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro instr hm
    simp only [P, List.mem_singleton] at hm
    subst hm
    simp
  · simp [P]
  · intro x s
    funext j
    fin_cases j
    simp [P]
  · rintro ⟨Ds, hEq⟩
    have hcc_prod : ∀ L : List (Derivation ℚ (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ)),
        PowerSeries.constantCoeff ((L.map fun D => expOp D.toLinearMap).prod) = 1 := by
      intro L; induction L with | nil => simp | cons _ _ ih => simp [ih]
    have h0 := congrArg (fun F : PowerSeries (Module.End ℚ (MvPolynomial (Fin 1) ℚ)) =>
      PowerSeries.constantCoeff F (MvPolynomial.X 0)) hEq
    rw [hcc_prod Ds] at h0
    simp only [P, progOp, mul_one, PowerSeries.constantCoeff_C, AlgEquiv.toLinearMap_apply,
      lb_end_one_apply, basicAlgEquiv_X, Function.update_self] at h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h0
    simp at h1

/-! ### Section 3.2: Lower bounds for one, two, and three calls -/

omit [CharZero K] in
/-- Helper: prepend `O ← O - f(0)` to any passive clean program for `f`, producing a passive clean
program for `f - C (f.eval 0)` with the same input-access count. -/
private theorem shift_to_zero_const {P : RegProg K r} {o : Fin r} {f : K[X]}
    (hp : P.IsPassive o) (hc : P.CleanlyComputes o f) :
    let P' : RegProg K r := .basic o (MvPolynomial.C (-f.eval 0)) (by simp) :: P
    P'.IsPassive o ∧ P'.inputCount = P.inputCount ∧
      P'.CleanlyComputes o (f - Polynomial.C (f.eval 0)) := by
  intro P'
  refine ⟨?_, by simp [P'], ?_⟩
  · intro instr hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp
    · exact hp instr hm'
  · intro x s
    simp only [P', RegProg.eval_def, RegProg.evalA_cons, RegInstr.evalA_basic,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    have hs := hc x (Function.update s o (s o + -f.eval 0))
    rw [RegProg.eval_def] at hs
    rw [hs]
    funext j
    by_cases hjo : j = o
    · subst hjo
      simp only [Function.update_self, Polynomial.eval_sub, Polynomial.eval_C]
      ring
    · simp [Function.update_of_ne hjo]

/-- Helper: pad a list of derivations of length `≤ k` with zero derivations to length `k`. -/
private theorem pad_derivs {Ds : List (Derivation K (MvPolynomial (Fin r) K)
    (MvPolynomial (Fin r) K))} {o : Fin r} {k : ℕ}
    (hlen : Ds.length ≤ k)
    (hcomm : ∀ D ∈ Ds, opComm D.toLinearMap (MvPolynomial.pderiv (R := K) o).toLinearMap = 0) :
    ∃ Ds' : List (Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K)),
      Ds'.length = k ∧
      (∀ D ∈ Ds', opComm D.toLinearMap (MvPolynomial.pderiv (R := K) o).toLinearMap = 0) ∧
      (Ds'.map fun D => expOp D.toLinearMap).prod =
        (Ds.map fun D => expOp D.toLinearMap).prod := by
  refine ⟨Ds ++ List.replicate (k - Ds.length) 0, ?_, ?_, ?_⟩
  · simp; omega
  · intro D hD
    rcases List.mem_append.mp hD with h1 | h2
    · exact hcomm D h1
    · rw [List.mem_replicate.mp h2 |>.2]
      rw [opComm_eq_zero_iff]; simp
  · rw [List.map_append, List.prod_append]
    have hrep : ∀ m : ℕ,
        ((List.replicate m (0 : Derivation K (MvPolynomial (Fin r) K) (MvPolynomial (Fin r) K))).map
          fun D => expOp D.toLinearMap).prod = 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        simp only [List.replicate_succ, List.map_cons, List.prod_cons, ih, mul_one]
        exact (exponentials_commutativity (0 : Module.End K (MvPolynomial (Fin r) K)) 0).1
    rw [hrep, mul_one]

/-- Degree bound for at most two input accesses: every `f ∈ RP_K^pass(r, 2)` has `deg f ≤ 1`. -/
theorem natDegree_le_one_of_inRPPass_two {r : ℕ} {f : K[X]} (hf : InRPPass K r 2 f) :
    f.natDegree ≤ 1 := by
  rcases hf with ⟨o, P, hp, hcnt, hc⟩
  obtain ⟨hp', hcnt', hc'⟩ := shift_to_zero_const hp hc
  set g := f - Polynomial.C (f.eval 0)
  have hg0 : g.eval 0 = 0 := by simp [g]
  obtain ⟨Ds, hlen, _, hcomm, hprod⟩ := program_product hp' hc' hg0
  obtain ⟨Ds', hlen', hcomm', hprod'⟩ := pad_derivs (k := 2) (by omega) hcomm
  rcases Ds' with _ | ⟨D₁, _ | ⟨D₂, _ | ⟨_, _⟩⟩⟩
  · simp at hlen'
  · simp at hlen'
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod'
    rw [← hprod'] at hprod
    have hcpoly' := RegProg.cleanlyComputes_iff_cleanlyComputesPoly.mp hc'
    rw [progOp_eq_expZero_of_clean hcpoly' hg0] at hprod
    let dO := (MvPolynomial.pderiv (R := K) o).toLinearMap
    have h1 := congrArg (PowerSeries.coeff 1) hprod
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_expOp, pow_zero,
      pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, one_mul,
      coeff_expZero, PowerSeries.coeff_one, polyScaleOp, PowerSeries.coeff_mk] at h1
    have hsumD : D₁.toLinearMap + D₂.toLinearMap = (g.coeff 1) • dO := by
      simpa [add_comm] using h1.symm
    have hD1_comm : opComm D₁.toLinearMap dO = 0 := hcomm' D₁ (by simp)
    have hD1D2 : opComm D₁.toLinearMap D₂.toLinearMap = 0 := by
      have hD2 : D₂.toLinearMap = (g.coeff 1) • dO - D₁.toLinearMap :=
        eq_sub_of_add_eq' hsumD
      rw [hD2, opComm_eq_zero_iff, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        (opComm_eq_zero_iff D₁.toLinearMap dO).mp hD1_comm]
    have hcollapse : expOp D₁.toLinearMap * expOp D₂.toLinearMap = expOp ((g.coeff 1) • dO) := by
      rw [(exponentials_commutativity D₁.toLinearMap D₂.toLinearMap).2.2 hD1D2, hsumD]
    rw [hcollapse] at hprod
    have hg_coeff : ∀ n : ℕ, 2 ≤ n → g.coeff n = 0 := by
      intro n hn
      have hEval := congrArg (fun F : PowerSeries (Module.End K (MvPolynomial (Fin r) K)) =>
        PowerSeries.coeff n F (MvPolynomial.X o)) hprod
      rw [coeff_expZero_polyScaleOp_pderiv o hg0, MvPolynomial.aeval_X, Function.update_self,
        mvPolyCoeffX_add, mvPolyCoeffX_X, mvPolyCoeffX_C, ite_eq_right (by omega),
        zero_add] at hEval
      rw [coeff_expOp, LinearMap.smul_apply] at hEval
      have hpow0 : (((g.coeff 1) • dO) ^ n) (MvPolynomial.X o) = 0 := by
        have h2 : (((g.coeff 1) • dO) ^ 2) (MvPolynomial.X o) = 0 := by
          rw [pow_two, lb_end_mul_apply, LinearMap.smul_apply, LinearMap.smul_apply]
          change g.coeff 1 • MvPolynomial.pderiv o (g.coeff 1 • MvPolynomial.pderiv o
            (MvPolynomial.X o)) = 0
          simp
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [add_comm, pow_add, lb_end_mul_apply, h2, map_zero]
      rw [hpow0, smul_zero] at hEval
      simpa using hEval
    rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
    intro n hn
    have hn2 : 2 ≤ n := by
      have : 1 < n := WithBot.coe_lt_coe.mp hn
      omega
    have hgn : g.coeff n = 0 := hg_coeff n hn2
    simpa [g, Polynomial.coeff_C, show n ≠ 0 by omega] using hgn
  · simp at hlen'

/-- **Theorem 3.2** (`thm:one-two-calls` of `arXiv:2609.18692`):
over any field `K` of characteristic `0`, for every `r ≥ 1`,
`D_{r,K}^pass(1) = D_{r,K}^pass(2) = 1`. -/
theorem one_two_calls_bound {r : ℕ} (hr : 1 ≤ r) :
    DPass K r 1 = 1 ∧ DPass K r 2 = 1 := by
  have hX1 : InRPPass K r 1 Polynomial.X := (X_inRPPassPoly hr).inRPPass
  have hX2 : InRPPass K r 2 Polynomial.X := by
    rcases hX1 with ⟨o, P, hp, hcnt, hc⟩
    exact ⟨o, P, hp, by omega, hc⟩
  have hle2 : DPass K r 2 ≤ 1 := by
    rw [DPass_le_iff]
    intro f _ hin
    exact_mod_cast natDegree_le_one_of_inRPPass_two hin
  have hle1 : DPass K r 1 ≤ 1 := by
    rw [DPass_le_iff]
    intro f _ hin
    rcases hin with ⟨o, P, hp, hcnt, hc⟩
    exact_mod_cast natDegree_le_one_of_inRPPass_two ⟨o, P, hp, by omega, hc⟩
  have hge1 : (1 : ℕ∞) ≤ DPass K r 1 := by
    have := le_DPass_of_inRPPass (Polynomial.X_ne_zero (R := K)) hX1
    simpa using this
  have hge2 : (1 : ℕ∞) ≤ DPass K r 2 := by
    have := le_DPass_of_inRPPass (Polynomial.X_ne_zero (R := K)) hX2
    simpa using this
  exact ⟨le_antisymm hle1 hge1, le_antisymm hle2 hge2⟩

/-- Degree bound for at most three input accesses: every `f ∈ RP_K^pass(r, 3)` has `deg f ≤ 2`. -/
theorem natDegree_le_two_of_inRPPass_three {r : ℕ} {f : K[X]} (hf : InRPPass K r 3 f) :
    f.natDegree ≤ 2 := by
  rcases hf with ⟨o, P, hp, hcnt, hc⟩
  obtain ⟨hp', hcnt', hc'⟩ := shift_to_zero_const hp hc
  set g := f - Polynomial.C (f.eval 0)
  have hg0 : g.eval 0 = 0 := by simp [g]
  obtain ⟨Ds, hlen, _, hcomm, hprod⟩ := program_product hp' hc' hg0
  obtain ⟨Ds', hlen', hcomm', hprod'⟩ := pad_derivs (k := 3) (by omega) hcomm
  rcases Ds' with _ | ⟨D₁, _ | ⟨D₂, _ | ⟨D₃, _ | ⟨_, _⟩⟩⟩⟩
  · simp at hlen'
  · simp at hlen'
  · simp at hlen'
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod'
    rw [← hprod'] at hprod
    have hcpoly' := RegProg.cleanlyComputes_iff_cleanlyComputesPoly.mp hc'
    rw [progOp_eq_expZero_of_clean hcpoly' hg0] at hprod
    let dO := (MvPolynomial.pderiv (R := K) o).toLinearMap
    let d₁ := D₁.toLinearMap
    let d₂ := D₂.toLinearMap
    let d₃ := D₃.toLinearMap
    have hD1o : opComm d₁ dO = 0 := hcomm' D₁ (by simp)
    have hD2o : opComm d₂ dO = 0 := hcomm' D₂ (by simp)
    have h12o : opComm (-(d₁ + d₂)) dO = 0 := by
      rw [opComm_eq_zero_iff, neg_mul, mul_neg, add_mul, mul_add,
        (opComm_eq_zero_iff _ _).mp hD1o, (opComm_eq_zero_iff _ _).mp hD2o]
    set c := g.coeff 1
    have h1 := congrArg (PowerSeries.coeff 1) hprod
    have hcoeff1_prod : PowerSeries.coeff 1 (expOp d₁ * (expOp d₂ * expOp d₃)) = d₁ + d₂ + d₃ := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_expOp, pow_zero,
        pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, one_mul]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_expOp, constantCoeff_expOp,
        mul_one]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_expOp, pow_zero,
        Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, one_mul, mul_one]
      norm_num
      abel
    have hcoeff1_rhs : PowerSeries.coeff 1 (expZero (polyScaleOp g dO)) = c • dO := by
      rw [coeff_expZero, Finset.sum_range_succ, Finset.sum_range_one]
      simp [PowerSeries.coeff_one, polyScaleOp, c]
    rw [hcoeff1_prod, hcoeff1_rhs] at h1
    have hd3 : d₃ = -(d₁ + d₂) + c • dO := by
      have : d₁ + d₂ + d₃ = c • dO := h1.symm
      rw [← this]; abel
    have hexp3 : expOp d₃ = expOp (-(d₁ + d₂)) * expOp (c • dO) := by
      rw [hd3]
      have hcomm3 : opComm (-(d₁ + d₂)) (c • dO) = 0 := by
        rw [opComm_eq_zero_iff, mul_smul_comm, smul_mul_assoc,
          (opComm_eq_zero_iff _ _).mp h12o]
      exact ((exponentials_commutativity (-(d₁ + d₂)) (c • dO)).2.2 hcomm3).symm
    set h := g - Polynomial.C c * Polynomial.X
    have hh0 : h.eval 0 = 0 := by simp [h, hg0]
    have hh1 : h.coeff 1 = 0 := by simp [h, c]
    have hcancel_rhs : expZero (polyScaleOp g dO) * expOp (-(c • dO)) =
        expZero (polyScaleOp h dO) := by
      rw [expOp_eq_expZero]
      have hps_comm : polyScaleOp g dO * PowerSeries.monomial 1 (-(c • dO)) =
          PowerSeries.monomial 1 (-(c • dO)) * polyScaleOp g dO := by
        ext n : 1
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        dsimp only
        rw [← Finset.sum_range_reflect
          (fun k => PowerSeries.coeff k (polyScaleOp g dO) *
            PowerSeries.coeff (n - k) (PowerSeries.monomial 1 (-(c • dO)))) (n + 1)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : n + 1 - 1 - k = n - k := by omega
        have hsub2 : n - (n - k) = k := by omega
        rw [hsub, hsub2, coeff_polyScaleOp, PowerSeries.coeff_monomial]
        split_ifs
        · simp only [mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_neg, smul_smul]
          rw [mul_comm c (g.coeff (n - k))]
        · simp
      rw [expZero_add_of_comm (by rw [constantCoeff_polyScaleOp, hg0, zero_smul])
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial]; simp)
        hps_comm]
      congr 1
      ext n : 1
      rw [map_add, coeff_polyScaleOp, coeff_polyScaleOp, PowerSeries.coeff_monomial]
      cases n with
      | zero => simp [h]
      | succ n =>
        cases n with
        | zero => simp [h, c]
        | succ n => simp [h]
    have hloop : expOp d₁ * expOp d₂ * expOp (-(d₁ + d₂)) = expZero (polyScaleOp h dO) := by
      calc
        expOp d₁ * expOp d₂ * expOp (-(d₁ + d₂))
          = (expOp d₁ * (expOp d₂ * (expOp (-(d₁ + d₂)) * expOp (c • dO)))) *
              expOp (-(c • dO)) := by
              simp only [mul_assoc]
              rw [(exponentials_commutativity (c • dO) (c • dO)).2.1, mul_one]
        _ = expZero (polyScaleOp g dO) * expOp (-(c • dO)) := by
              rw [← hexp3, ← hprod]
        _ = expZero (polyScaleOp h dO) := hcancel_rhs
    have h2 := congrArg (PowerSeries.coeff 2) hloop
    have hcoeff2_lhs : PowerSeries.coeff 2 (expOp d₁ * expOp d₂ * expOp (-(d₁ + d₂))) =
        ((2 : K)⁻¹) • opComm d₁ d₂ := by
      have hexp2 : ∀ A B : Module.End K (MvPolynomial (Fin r) K),
          PowerSeries.coeff 2 (expOp A * expOp B) =
            ((2 : K)⁻¹) • (A ^ 2) + A * B + ((2 : K)⁻¹) • (B ^ 2) := by
        intro A B
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_expOp]
        norm_num
        simp [add_assoc, add_comm, add_left_comm]
      have hexp1 : ∀ A B : Module.End K (MvPolynomial (Fin r) K),
          PowerSeries.coeff 1 (expOp A * expOp B) = A + B := by
        intro A B
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_expOp]
        norm_num
        simp [add_comm]
      have hexp0 : ∀ A B : Module.End K (MvPolynomial (Fin r) K),
          PowerSeries.coeff 0 (expOp A * expOp B) = 1 := by
        intro A B
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_expOp,
          constantCoeff_expOp, mul_one]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        hexp0, hexp1, hexp2, coeff_expOp]
      norm_num
      have hsq : (d₁ + d₂) ^ 2 = d₁ ^ 2 + d₁ * d₂ + d₂ * d₁ + d₂ ^ 2 := by
        simp only [sq, add_mul, mul_add]
        abel
      have hneg_sq : (-(d₁ + d₂)) ^ 2 = (d₁ + d₂) ^ 2 := neg_sq _
      rw [show (-d₂ + -d₁) = -(d₁ + d₂) by abel, hneg_sq, hsq, opComm_def]
      apply LinearMap.ext; intro q
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.neg_apply, lb_end_mul_apply, pow_two, map_add, map_neg, smul_add, smul_sub,
        neg_add]
      simp only [one_div, Algebra.smul_def]
      have hhalf : algebraMap K (MvPolynomial (Fin r) K) (2⁻¹) * 2 = 1 := by
        rw [(map_ofNat (algebraMap K (MvPolynomial (Fin r) K)) 2).symm,
          ← map_mul, inv_mul_cancel₀ (two_ne_zero (α := K)), map_one]
      linear_combination (d₁ (d₁ q) + d₂ (d₁ q) + d₂ (d₂ q)) * hhalf
    have hcoeff2_rhs : PowerSeries.coeff 2 (expZero (polyScaleOp h dO)) = (h.coeff 2) • dO := by
      rw [coeff_expZero]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, inv_one, one_smul,
        polyScaleOp_pow, coeff_polyScaleOp]
      have h1_0 : (1 : K[X]).coeff 2 = 0 := by rw [Polynomial.coeff_one]; simp
      have hh2 : (h ^ 2).coeff 2 = 0 := by
        rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hh0' : h.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hh0]
        simp [hh0', hh1]
      rw [h1_0, zero_smul, zero_add, hh2, zero_smul, smul_zero, add_zero]
    rw [hcoeff2_lhs, hcoeff2_rhs] at h2
    have hcomm12 : opComm d₁ d₂ = (2 * h.coeff 2) • dO := by
      have := congrArg (fun x => (2 : K) • x) h2
      simpa [smul_smul, mul_inv_cancel₀ (two_ne_zero (α := K))] using this
    have hP : opComm (opComm d₁ d₂) d₁ = 0 := by
      rw [hcomm12, opComm_eq_zero_iff, smul_mul_assoc, mul_smul_comm,
        ((opComm_eq_zero_iff d₁ dO).mp hD1o).symm]
    have hQ : opComm (opComm d₁ d₂) d₂ = 0 := by
      rw [hcomm12, opComm_eq_zero_iff, smul_mul_assoc, mul_smul_comm,
        ((opComm_eq_zero_iff d₂ dO).mp hD2o).symm]
    have hbch := bch_commute hP hQ
    rw [hcomm12, smul_smul, inv_mul_cancel_left₀ (two_ne_zero (α := K))] at hbch
    have hloop2 : expZero (polyScaleOp h dO) =
        expZero (PowerSeries.monomial 2 ((h.coeff 2) • dO)) := by
      rw [← hloop, hbch, expOp_eq_expZero]
      have hC0 : (PowerSeries.monomial 1 (d₁ + d₂) + PowerSeries.monomial 2 ((h.coeff 2) • dO)) *
          PowerSeries.monomial 1 (-(d₁ + d₂)) =
          PowerSeries.monomial 1 (-(d₁ + d₂)) *
            (PowerSeries.monomial 1 (d₁ + d₂) + PowerSeries.monomial 2 ((h.coeff 2) • dO)) := by
        rw [add_mul, mul_add, monomial_mul_monomial_ps, monomial_mul_monomial_ps,
          monomial_mul_monomial_ps, monomial_mul_monomial_ps]
        have hcomm_sum : (d₁ + d₂) * dO = dO * (d₁ + d₂) := by
          rw [add_mul, mul_add, (opComm_eq_zero_iff _ _).mp hD1o, (opComm_eq_zero_iff _ _).mp hD2o]
        simp only [mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, hcomm_sum, smul_neg]
      rw [expZero_add_of_comm
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_add,
            PowerSeries.coeff_monomial, PowerSeries.coeff_monomial]; simp)
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial]; simp)
        hC0]
      congr 1
      ext n : 1
      simp only [map_add, PowerSeries.coeff_monomial]
      split_ifs <;> first | omega | abel
    have hh_coeff : ∀ n : ℕ, 3 ≤ n → h.coeff n = 0 := by
      intro n hn
      have hEval := congrArg (fun F : PowerSeries (Module.End K (MvPolynomial (Fin r) K)) =>
        PowerSeries.coeff n F (MvPolynomial.X o)) hloop2
      rw [coeff_expZero_polyScaleOp_pderiv o hh0, MvPolynomial.aeval_X, Function.update_self,
        mvPolyCoeffX_add, mvPolyCoeffX_X, mvPolyCoeffX_C, ite_eq_right (by omega),
        zero_add] at hEval
      have hpow : ∀ k : ℕ, (PowerSeries.monomial 2 ((h.coeff 2) • dO)) ^ k =
          PowerSeries.monomial (2 * k) (((h.coeff 2) • dO) ^ k) := by
        intro k
        induction k with
        | zero => ext m : 1; simp [PowerSeries.coeff_one]
        | succ k ihk =>
          rw [pow_succ, ihk, monomial_mul_monomial_ps, pow_succ, Nat.mul_succ]
      have hrhs0 : PowerSeries.coeff n
          (expZero (PowerSeries.monomial 2 ((h.coeff 2) • dO))) (MvPolynomial.X o) = 0 := by
        rw [coeff_expZero, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hpow k, LinearMap.smul_apply, PowerSeries.coeff_monomial]
        cases k with
        | zero => simp [show n ≠ 0 by omega]
        | succ k =>
          cases k with
          | zero => simp [show n ≠ 2 by omega]
          | succ k =>
            split_ifs with hnk
            · have h2 : (((h.coeff 2) • dO) ^ 2) (MvPolynomial.X o) = 0 := by
                rw [pow_two, lb_end_mul_apply, LinearMap.smul_apply, LinearMap.smul_apply]
                change h.coeff 2 • MvPolynomial.pderiv o (h.coeff 2 • MvPolynomial.pderiv o
                  (MvPolynomial.X o)) = 0
                simp
              rw [show k + 1 + 1 = k + 2 by omega, pow_add, lb_end_mul_apply, h2, map_zero,
                smul_zero]
            · simp
      rw [hrhs0] at hEval
      simpa using hEval
    rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
    intro n hn
    have hn3 : 3 ≤ n := by
      have : 2 < n := WithBot.coe_lt_coe.mp hn
      omega
    have hhn : h.coeff n = 0 := hh_coeff n hn3
    have hCX : (Polynomial.C c * Polynomial.X).coeff n = 0 := by
      rw [Polynomial.coeff_C_mul_X]
      simp [show n ≠ 1 by omega]
    have hC0 : (Polynomial.C (f.eval 0)).coeff n = 0 := by
      rw [Polynomial.coeff_C]
      simp [show n ≠ 0 by omega]
    simp only [h, g, Polynomial.coeff_sub, hCX, hC0, sub_zero] at hhn
    exact hhn
  · simp at hlen'

/-- **Theorem 3.3** (`thm:three-calls` of `arXiv:2609.18692`):
over any field `K` of characteristic `0`, `D_{r,K}^pass(3) ≤ 2` for every `r ≥ 1`, and equality
`D_{r,K}^pass(3) = 2` holds for every `r ≥ 2`. -/
theorem three_calls_bound :
    (∀ r : ℕ, 1 ≤ r → DPass K r 3 ≤ 2) ∧
    (∀ r : ℕ, 2 ≤ r → DPass K r 3 = 2) := by
  have hle : ∀ r : ℕ, 1 ≤ r → DPass K r 3 ≤ 2 := by
    intro r _
    rw [DPass_le_iff]
    intro f _ hin
    exact_mod_cast natDegree_le_two_of_inRPPass_three hin
  refine ⟨hle, fun r hr => le_antisymm (hle r (by omega)) ?_⟩
  have h2 : InRPPassPoly K 2 3 (Polynomial.X ^ 2) :=
    finiteDiff_power_inRPPassPoly (d := 2) (Or.inl (ringChar.eq_zero))
  have hr2 : InRPPass K r 3 (Polynomial.X ^ 2) := (embedProg_inRPPassPoly hr h2).inRPPass
  have hne : (Polynomial.X ^ 2 : K[X]) ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hge := le_DPass_of_inRPPass hne hr2
  simpa using hge

/-- **Corollary 3.3.1** (`cor:four-calls-necessary` of `arXiv:2609.18692`):
every passive-output register program over a characteristic-`0` field `K` that cleanly computes a
polynomial `P ∈ K[X]` of degree at least `3` requires at least `4` input accesses, independently
of the number of registers. -/
theorem four_calls_necessary {r : ℕ} {o : Fin r} {P : RegProg K r} {f : K[X]}
    (hdeg : 3 ≤ f.natDegree) (hp : P.IsPassive o) (hc : P.CleanlyComputes o f) :
    4 ≤ P.inputCount := by
  by_contra hlt
  push Not at hlt
  have hle2 := natDegree_le_two_of_inRPPass_three ⟨o, P, hp, by omega, hc⟩
  omega

end ProgramOperators

end Papers.arxiv_2609_18692
