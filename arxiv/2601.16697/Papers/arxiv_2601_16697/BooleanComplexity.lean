module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitomi Mori, Yuta Kikuchi, Marcello
   Benedetti, Matthias Rosenkranz, "Sparsity-dependent Complexity Lower Bound of Quantum Linear
   System Solvers", arXiv:2601.16697, https://arxiv.org/abs/2601.16697, DOI:
   https://doi.org/10.1088/2058-9565/ae89e0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Papers.arxiv_2601_16697.Defs
import CslibFrontier.Computability.QueryComplexity.Quantum.AmbainisAdversary
import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Query Complexity of `PARITY` and `PARITY ∘ OR`

Unconditional proofs under standard Lean axioms of Lemmas 1, 2, 4 (`lem:parity`,
`lem:parity_unbounded`, `lem:parity_or_unbounded`), the Ambainis lower bound of Lemma 3
(`lem:parity_or`), and Appendix A (`app:composition`) of Mori, Kikuchi, Benedetti, and
Rosenkranz, *"Sparsity-dependent Complexity Lower Bound of Quantum Linear System Solvers"*
(`arXiv:2601.16697`). The matching `O(n √m)` upper bound of Lemma 3 is in
`Papers.arxiv_2601_16697.ParityOrUpperBound`.

## Main definitions

* `Papers.arxiv_2601_16697.SignRepresents`: sign-representation of a partial Boolean function
  `(P, f)` by a real function on the Boolean cube.
* `Papers.arxiv_2601_16697.signDegree`: threshold (sign) degree `sdeg(P, f)`.
* `Papers.arxiv_2601_16697.orSignPoly`, `parityOrSignPoly`: explicit sign-representing
  polynomials from Appendix A (Eqs. `A.1`–`A.2`).

## Main results

* `Papers.arxiv_2601_16697.unboundedQuantumQueryComplexity_eq_ceil_half_signDegree`:
  `UQ(P, f) = ⌈sdeg(P, f) / 2⌉` for every partial Boolean function `(P, f)` (Montanaro–
  Nishimura–Raymond 2011, Theorem 3.4, proved unconditionally).
* `Papers.arxiv_2601_16697.boundedQuantumQueryComplexity_parity` (Lemma 1, `lem:parity`):
  `Q_ε(PARITY_n) = ⌈n / 2⌉ = Θ(n)` for every `0 < ε ≤ 1 / 2`.
* `Papers.arxiv_2601_16697.unboundedQuantumQueryComplexity_parity` (Lemma 2,
  `lem:parity_unbounded`): `UQ(PARITY_n) = ⌈n / 2⌉ = Θ(n)`.
* `Papers.arxiv_2601_16697.parityOr_bounded_lower_bound` (Lemma 3 lower bound,
  `lem:parity_or`): `ε² · n √m / 2 ≤ T` for any `T`-query algorithm with bias `ε`.
* `Papers.arxiv_2601_16697.signDegree_parityOr`,
  `Papers.arxiv_2601_16697.unboundedQuantumQueryComplexity_parityOr` (Lemma 4,
  `lem:parity_or_unbounded`, and Appendix A, `app:composition`):
  `sdeg(PARITY_n ∘ OR_m) = n = sdeg(PARITY_n) · sdeg(OR_m)` and
  `UQ(PARITY_n ∘ OR_m) = ⌈n / 2⌉ = Θ(n)`.
-/

public section

namespace Papers.arxiv_2601_16697

open Finset Function Cslib Cslib.BitString Cslib.Quantum

/-! ### Sign representation, threshold degree `sdeg`, and `UQ(f) = ⌈sdeg(f) / 2⌉` -/

/-- A real function `p` on `{0, 1}^N` sign-represents a partial Boolean function `(P, f)` if
`p(x) > 0` whenever `P x` and `f x = true`, and `p(x) < 0` whenever `P x` and `f x = false`. -/
def SignRepresents {N : ℕ} (P : BitString N → Prop) (f : BitString N → Bool)
    (p : BitString N → ℝ) : Prop :=
  ∀ x, P x → (f x = true → 0 < p x) ∧ (f x = false → p x < 0)

/-- Threshold (sign) degree `sdeg(P, f)`: minimum multilinear polynomial degree of a real
function sign-representing `(P, f)`. -/
noncomputable def signDegree {N : ℕ} (P : BitString N → Prop) (f : BitString N → Bool) : ℕ :=
  sInf {d : ℕ | ∃ p : BitString N → ℝ, p ∈ lowDegree ℝ (Fin N) d ∧ SignRepresents P f p}

/-- Every partial Boolean function on `N` bits admits a sign-representation of degree `≤ N`. -/
theorem signDegree_set_nonempty {N : ℕ} (P : BitString N → Prop) (f : BitString N → Bool) :
    {d : ℕ | ∃ p : BitString N → ℝ, p ∈ lowDegree ℝ (Fin N) d ∧ SignRepresents P f p}.Nonempty := by
  refine ⟨N, fun x => -signVal (f x), ?_, fun x _ => ?_⟩
  · simpa [Fintype.card_fin] using mem_lowDegree_self (R := ℝ) (fun x => -signVal (f x))
  · cases hfx : f x <;> constructor <;> intro h <;>
      first | exact Bool.noConfusion h | norm_num [signVal, hfx]

/-- Upper bound on `signDegree` from an explicit sign-representing low-degree function. -/
theorem signDegree_le_of_signRepresents {N d : ℕ} {P : BitString N → Prop}
    {f : BitString N → Bool} {p : BitString N → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin N) d) (hs : SignRepresents P f p) :
    signDegree P f ≤ d :=
  Nat.sInf_le ⟨p, hp, hs⟩

/-- Existence of a sign-representing polynomial attaining `signDegree P f`. -/
theorem exists_signRepresents_signDegree {N : ℕ} (P : BitString N → Prop)
    (f : BitString N → Bool) :
    ∃ p : BitString N → ℝ, p ∈ lowDegree ℝ (Fin N) (signDegree P f) ∧ SignRepresents P f p :=
  Nat.sInf_mem (signDegree_set_nonempty P f)

/-- `sdeg(P, f) ≤ N`. -/
theorem signDegree_le_card {N : ℕ} (P : BitString N → Prop) (f : BitString N → Bool) :
    signDegree P f ≤ N :=
  signDegree_le_of_signRepresents
    (by simpa [Fintype.card_fin] using mem_lowDegree_self (R := ℝ) (fun x => -signVal (f x)))
    (fun x _ => by cases hfx : f x <;> constructor <;> intro h <;>
      first | exact Bool.noConfusion h | norm_num [signVal, hfx])

/-- **Lower bound `sdeg(P, f) ≤ 2 T`**: any `T`-query quantum algorithm solving `(P, f)` with
positive bias yields a sign-representing polynomial of degree at most `2 T`. -/
theorem signDegree_le_two_mul_of_quantumQuerySolvesWithBias {N T : ℕ} {ε : ℝ}
    {P : BitString N → Prop} {f : BitString N → Bool}
    (h : QuantumQuerySolvesWithBias P f T ε) :
    signDegree P f ≤ 2 * T := by
  obtain ⟨W, hW, U, ψ₀, S, _, hε, h1, h0⟩ := exists_measureProb_of_quantumQuerySolvesWithBias h
  refine signDegree_le_of_signRepresents (p := fun x => measureProb (run U ψ₀ x T) S - 1 / 2) ?_ ?_
  · exact Submodule.sub_mem _ (measureProb_run_mem_lowDegree U ψ₀ T S)
      (const_mem_lowDegree (2 * T) (1 / 2 : ℝ))
  · intro x hx
    exact ⟨fun hf => by linarith [h1 x hx hf], fun hf => by linarith [h0 x hx hf]⟩

/-- Lower bound `⌈sdeg(P, f) / 2⌉ ≤ T` from `QuantumQuerySolvesWithBias P f T ε`. -/
theorem ceil_half_signDegree_le_of_quantumQuerySolvesWithBias {N T : ℕ} {ε : ℝ}
    {P : BitString N → Prop} {f : BitString N → Bool}
    (h : QuantumQuerySolvesWithBias P f T ε) :
    (signDegree P f + 1) / 2 ≤ T := by
  have hle := signDegree_le_two_mul_of_quantumQuerySolvesWithBias h
  omega

/-- Helper: product of `signVal (x i)` over `L.take T` times `L.drop T` equals `chi ℝ S x`. -/
private theorem list_prod_take_mul_drop_eq_chi {N : ℕ} (S : Finset (Fin N)) (T : ℕ)
    (x : BitString N) :
    ((S.sort (· ≤ ·) |>.take T).map fun i => signVal (x i)).prod *
      ((S.sort (· ≤ ·) |>.drop T).map fun i => signVal (x i)).prod =
      chi ℝ S x := by
  rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have htf : (S.sort (· ≤ ·)).toFinset = S := by
    ext i; simp
  rw [← List.prod_toFinset _ hnd, htf, chi_eq_prod_signVal]

/-- Helper: running a sequence of `T` queries scheduled by a list `L` of length `≤ T` multiplies
the amplitude at `(i₀, false)` by `∏_{i ∈ L} signVal (x i)`. -/
private theorem prod_option_getElem_eq_list_prod {N : ℕ} (L : List (Fin N)) :
    ∀ {T : ℕ}, L.length ≤ T → ∀ (x : BitString N),
    ∏ s ∈ range T, (match L[s]? with | some i => (signVal (x i) : ℂ) | none => 1) =
      ((L.map fun i => signVal (x i)).prod : ℂ) := by
  induction L with
  | nil =>
    intro T _ x
    simp
  | cons a L' ih =>
    intro T hL x
    cases T with
    | zero => simp at hL
    | succ T' =>
      rw [Finset.prod_range_succ', List.map_cons, List.prod_cons, Complex.ofReal_mul, mul_comm]
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [ih (Nat.succ_le_succ_iff.mp hL) x]

/-- **Explicit `⌈d / 2⌉`-query quantum algorithm realizing any degree-`d` polynomial `p`**:
Given `p ∈ lowDegree ℝ (Fin N) d` with Fourier `ℓ¹`-norm `C = ∑_{|S| ≤ d} |p̂(S)| > 0`, there is
a `⌈d / 2⌉`-query algorithm whose computational-basis acceptance probability on EVERY input `x`
is `1 / 2 + p(x) / (2 C)`. This simultaneously proves the upper bound of Montanaro–Nishimura–
Raymond (2011) Theorem 3.4 AND yields the exact `⌈n / 2⌉`-query algorithm for `PARITY_n` (when
`p = -χ_univ`, `C = 1`). -/
theorem exists_quantum_alg_of_lowDegree {N d : ℕ} (hN : 0 < N) {p : BitString N → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin N) d)
    (hC : 0 < ∑ S ∈ univ.filter (fun S : Finset (Fin N) => #S ≤ d), |fourierCoeff p S|) :
    ∃ (W : Type) (_ : Fintype W) (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
      (S_acc : Finset (Fin N × Bool × W)),
      ‖ψ₀‖ = 1 ∧
      ∀ x : BitString N,
        measureProb (run U ψ₀ x ((d + 1) / 2)) S_acc =
          1 / 2 + p x /
            (2 * ∑ S ∈ univ.filter (fun S : Finset (Fin N) => #S ≤ d), |fourierCoeff p S|) := by
  classical
  let T : ℕ := (d + 1) / 2
  let F : Finset (Finset (Fin N)) := univ.filter fun S => #S ≤ d
  let c : Finset (Fin N) → ℝ := fourierCoeff p
  let C : ℝ := ∑ S ∈ F, |c S|
  have hCpos : 0 < C := hC
  let i₀ : Fin N := ⟨0, hN⟩
  let W := Finset (Fin N) × Bool
  -- Split each `S ∈ F` into two lists of length `≤ T`.
  let halfList (g : W) : List (Fin N) :=
    if g.2 then (g.1.sort (· ≤ ·)).drop T else (g.1.sort (· ≤ ·)).take T
  have hhalf_len (S : Finset (Fin N)) (hS : S ∈ F) (b : Bool) :
      (halfList (S, b)).length ≤ T := by
    have hcard : (S.sort (· ≤ ·)).length ≤ d := by
      rw [Finset.length_sort]
      exact (mem_filter.mp hS).2
    cases b <;> simp only [halfList, Bool.false_eq_true, ↓reduceIte, List.length_take,
      List.length_drop] <;> omega
  -- Swap permutation routing the `t`-th query of `halfList g` to `(i₀, false)`.
  let sw (g : W) (t : ℕ) : Equiv.Perm (Fin N × Bool) :=
    match (halfList g)[t]? with
    | some i => Equiv.swap (i₀, false) (i, true)
    | none => 1
  have hsw_sq (g : W) (t : ℕ) (q : Fin N × Bool) : sw g t (sw g t q) = q := by
    simp only [sw]
    cases (halfList g)[t]? with
    | none => rfl
    | some i => exact Equiv.swap_apply_self _ _ _
  let liftSwap (t : ℕ) : Equiv.Perm (Fin N × Bool × W) :=
    { toFun := fun (i, b, g) => ((sw g t (i, b)).1, (sw g t (i, b)).2, g)
      invFun := fun (i, b, g) => ((sw g t (i, b)).1, (sw g t (i, b)).2, g)
      left_inv := fun (i, b, g) => by
        dsimp only
        rw [Prod.mk.eta, hsw_sq]
      right_inv := fun (i, b, g) => by
        dsimp only
        rw [Prod.mk.eta, hsw_sq] }
  let Pswap (t : ℕ) : State N W →ₗᵢ[ℂ] State N W := (permute (liftSwap t)).toLinearIsometry
  -- Hadamard gate on the second (`Bool`) component of `W = Finset (Fin N) × Bool`.
  let hadW : State N W →ₗᵢ[ℂ] State N W :=
    { toFun := fun ψ => WithLp.toLp 2 fun (i, b, S, bit) =>
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (ψ.ofLp (i, b, S, false) + (if bit then -1 else 1) * ψ.ofLp (i, b, S, true))
      map_add' := fun ψ φ => by ext ⟨i, b, S, bit⟩; simp [mul_add]; ring
      map_smul' := fun a ψ => by
        ext ⟨i, b, S, bit⟩
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      norm_map' := fun ψ => by
        have hsq : ‖(WithLp.toLp 2 fun (i, b, S, bit) =>
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (ψ.ofLp (i, b, S, false) + (if bit then -1 else 1) * ψ.ofLp (i, b, S, true)) :
              State N W)‖ ^ 2 = ‖ψ‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, W, Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => sum_congr rfl fun S _ => ?_
          have hinv : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = (2 : ℝ)⁻¹ := by
            rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
              Real.sq_sqrt (by norm_num)]
          rw [Fintype.sum_bool, Fintype.sum_bool]
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, norm_mul, mul_pow, hinv]
          have hpar := parallelogram_law_with_norm ℂ (ψ.ofLp (i, b, S, false))
            (ψ.ofLp (i, b, S, true))
          have hsub : ψ.ofLp (i, b, S, false) + -ψ.ofLp (i, b, S, true) =
              ψ.ofLp (i, b, S, false) - ψ.ofLp (i, b, S, true) := sub_eq_add_neg _ _
          rw [hsub]
          nlinarith [sq_nonneg ‖ψ.ofLp (i, b, S, false)‖, sq_nonneg ‖ψ.ofLp (i, b, S, true)‖]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  -- Unit initial state supported on `(i₀, false, S, bit)` for `S ∈ F`.
  let initAmp (S : Finset (Fin N)) (bit : Bool) : ℂ :=
    if S ∈ F then
      ((Real.sqrt (|c S| / (2 * C)) *
        (if bit then 1 else if 0 ≤ c S then 1 else -1) : ℝ) : ℂ)
    else 0
  let ψ₀ : State N W := WithLp.toLp 2 fun (i, b, S, bit) =>
    if i = i₀ ∧ b = false then initAmp S bit else 0
  have hψ₀ : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [ψ₀]
      rw [sum_eq_single i₀]
      · rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have htrue_zero : ∑ w : W, ‖(WithLp.toLp 2 fun (i, b, S, bit) =>
            if i = i₀ ∧ b = false then initAmp S bit else 0 : State N W).ofLp (i₀, true, w)‖ ^ 2 =
            0 :=
          sum_eq_zero fun ⟨S, bit⟩ _ => by simp
        rw [htrue_zero, zero_add, Fintype.sum_prod_type]
        have hterm (S : Finset (Fin N)) :
            ∑ bit : Bool, ‖(WithLp.toLp 2 fun (i, b, S, bit) =>
              if i = i₀ ∧ b = false then initAmp S bit else 0 : State N W).ofLp
                (i₀, false, S, bit)‖ ^ 2 = if S ∈ F then |c S| / C else 0 := by
          by_cases hS : S ∈ F
          · simp only [hS, and_self, Bool.false_eq_true, ↓reduceIte, Fintype.sum_bool, initAmp,
              Complex.norm_real]
            have hnn : 0 ≤ |c S| / (2 * C) := by positivity
            rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_one, mul_pow,
              Real.sq_sqrt hnn]
            have hsgn : (if 0 ≤ c S then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
            rw [hsgn, mul_one]
            field_simp [hCpos.ne']
            ring
          · change ∑ bit : Bool, ‖if i₀ = i₀ ∧ false = false then initAmp S bit else 0‖ ^ 2 =
              if S ∈ F then |c S| / C else 0
            simp [initAmp, hS]
        rw [sum_congr rfl fun S _ => hterm S]
        simp only [sum_ite_mem, univ_inter, ← sum_div]
        exact div_self hCpos.ne'
      · intro i _ hi
        refine sum_eq_zero fun ⟨b, S, bit⟩ _ => ?_
        simp [hi]
      · intro habs; exact absurd (mem_univ i₀) habs
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ψ₀])
  -- Assemble the `T`-query algorithm `U`.
  let U : ℕ → State N W →ₗᵢ[ℂ] State N W := fun t =>
    if T = 0 then
      if t = 0 then hadW else LinearIsometry.id
    else if t = 0 then Pswap 0
    else if t < T then (Pswap t).comp (Pswap (t - 1))
    else if t = T then hadW.comp (Pswap (T - 1))
    else LinearIsometry.id
  let S_acc : Finset (Fin N × Bool × W) := univ.filter fun p => p.2.2.2 = false
  refine ⟨W, inferInstance, U, ψ₀, S_acc, hψ₀, fun x => ?_⟩
  -- Define the partial phase product after `t` queries.
  let phaseProd (t : ℕ) (g : W) : ℂ :=
    ∏ s ∈ range t, match (halfList g)[s]? with | some i => (signVal (x i) : ℂ) | none => 1
  let midState (t : ℕ) : State N W := WithLp.toLp 2 fun (i, b, S, bit) =>
    if i = i₀ ∧ b = false then phaseProd t (S, bit) * initAmp S bit else 0
  -- Single-query action: `Pswap t (phaseOracle x (Pswap t (midState t))) = midState (t + 1)`.
  have hquery_step (t : ℕ) :
      Pswap t (phaseOracle x (Pswap t (midState t))) = midState (t + 1) := by
    ext ⟨i, b, S, bit⟩
    simp only [Pswap, LinearIsometryEquiv.coe_toLinearIsometry, permute_apply, phaseOracle_apply,
      liftSwap, Equiv.coe_fn_symm_mk, midState]
    have hback := hsw_sq (S, bit) t (i, b)
    rw [Prod.mk.eta, hback]
    by_cases hib : i = i₀ ∧ b = false
    · rcases hib with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, phaseProd, prod_range_succ]
      have hfac : (if (sw (S, bit) t (i₀, false)).2 && x (sw (S, bit) t (i₀, false)).1
            then (-1 : ℂ) else 1) =
          match (halfList (S, bit))[t]? with | some j => (signVal (x j) : ℂ) | none => 1 := by
        have haux (opt : Option (Fin N)) :
            (if ((match opt with | some i => Equiv.swap (i₀, false) (i, true) | none => 1)
                (i₀, false)).2 &&
              x ((match opt with | some i => Equiv.swap (i₀, false) (i, true) | none => 1)
                (i₀, false)).1 then (-1 : ℂ) else 1) =
            match opt with | some j => (signVal (x j) : ℂ) | none => 1 := by
          cases opt with
          | none => simp
          | some j =>
            simp only [Equiv.swap_apply_left, Bool.true_and]
            cases x j <;> simp [signVal]
        exact haux (halfList (S, bit))[t]?
      rw [hfac]
      ring
    · simp [hib]
  have hmid0 : midState 0 = ψ₀ := by
    ext ⟨i, b, S, bit⟩
    simp [midState, phaseProd, ψ₀]
  -- Evaluate `run U ψ₀ x T = hadW (midState T)`.
  have hrun_eq : run U ψ₀ x T = hadW (midState T) := by
    rcases Nat.eq_zero_or_pos T with hT0 | hTpos
    · rw [hT0, hmid0]
      simp only [run, U, hT0, ↓reduceIte]
    · have hinv : ∀ t < T, run U ψ₀ x t = Pswap t (midState t) := by
        intro t ht
        induction t with
        | zero =>
          rw [hmid0]
          simp only [run, U, Nat.ne_of_gt hTpos, ↓reduceIte]
        | succ t ih =>
          rw [run, ih (by omega)]
          simp only [U, Nat.ne_of_gt hTpos, Nat.succ_ne_zero, ht, ↓reduceIte,
            LinearIsometry.coe_comp, Function.comp_apply, Nat.add_sub_cancel, hquery_step]
      cases hT : T with
      | zero => omega
      | succ T' =>
        rw [run]
        have hprev := hinv T' (by omega)
        rw [hprev]
        simp only [U, hT, Nat.succ_ne_zero, lt_self_iff_false, ↓reduceIte, LinearIsometry.coe_comp,
          Function.comp_apply, Nat.add_sub_cancel, hquery_step]
  -- Compute `measureProb (hadW (midState T)) S_acc`.
  rw [hrun_eq]
  have hprob : measureProb (hadW (midState T)) S_acc =
      ∑ S ∈ F, |c S| / (2 * C) *
        (1 + (if 0 ≤ c S then 1 else -1) * chi ℝ S x) := by
    rw [measureProb, sum_filter, Fintype.sum_prod_type]
    rw [sum_eq_single i₀]
    · rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue_zero : ∑ w : W, (if w.2 = false then ‖(hadW (midState T)).ofLp (i₀, true, w)‖ ^ 2
          else 0) = 0 := by
        refine sum_eq_zero fun ⟨S, bit⟩ _ => ?_
        split_ifs
        · simp [hadW, midState]
        · rfl
      rw [htrue_zero, zero_add, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte, zero_add]
      have hterm (S : Finset (Fin N)) :
          ‖(hadW (midState T)).ofLp (i₀, false, S, false)‖ ^ 2 =
            if S ∈ F then |c S| / (2 * C) * (1 + (if 0 ≤ c S then 1 else -1) * chi ℝ S x)
            else 0 := by
        by_cases hS : S ∈ F
        · simp only [hS, ↓reduceIte, hadW, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            WithLp.ofLp_toLp, midState, and_self, Bool.false_eq_true, one_mul, initAmp]
          set a : ℝ := ((S.sort (· ≤ ·) |>.take T).map fun i => signVal (x i)).prod
          set b : ℝ := ((S.sort (· ≤ ·) |>.drop T).map fun i => signVal (x i)).prod
          have ha_eq : phaseProd T (S, false) = (a : ℂ) :=
            prod_option_getElem_eq_list_prod (halfList (S, false)) (hhalf_len S hS false) x
          have hb_eq : phaseProd T (S, true) = (b : ℂ) :=
            prod_option_getElem_eq_list_prod (halfList (S, true)) (hhalf_len S hS true) x
          have ha_sq : a ^ 2 = 1 := by
            have hprod_sq (L : List (Fin N)) :
                ((L.map fun i => signVal (x i)).prod) ^ 2 = 1 := by
              induction L with
              | nil => simp
              | cons i L ih =>
                rw [List.map_cons, List.prod_cons, mul_pow, ih, mul_one]
                cases x i <;> norm_num [signVal]
            exact hprod_sq _
          have hb_sq : b ^ 2 = 1 := by
            have hprod_sq (L : List (Fin N)) :
                ((L.map fun i => signVal (x i)).prod) ^ 2 = 1 := by
              induction L with
              | nil => simp
              | cons i L ih =>
                rw [List.map_cons, List.prod_cons, mul_pow, ih, mul_one]
                cases x i <;> norm_num [signVal]
            exact hprod_sq _
          have hab : a * b = chi ℝ S x := list_prod_take_mul_drop_eq_chi S T x
          rw [ha_eq, hb_eq]
          have hreal_expr :
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                ((a : ℂ) * ((Real.sqrt (|c S| / (2 * C)) *
                  (if 0 ≤ c S then (1 : ℝ) else -1) : ℝ) : ℂ) +
                (b : ℂ) * ((Real.sqrt (|c S| / (2 * C)) * 1 : ℝ) : ℂ)) =
              (((Real.sqrt 2)⁻¹ * (Real.sqrt (|c S| / (2 * C)) *
                (a * (if 0 ≤ c S then 1 else -1) + b)) : ℝ) : ℂ) := by
            push_cast; ring
          rw [hreal_expr, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
            inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
          have hsgn_sq : (if 0 ≤ c S then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
          have hsq_expand : (a * (if 0 ≤ c S then 1 else -1) + b) ^ 2 =
              2 * (1 + (if 0 ≤ c S then 1 else -1) * chi ℝ S x) := by
            calc (a * (if 0 ≤ c S then 1 else -1) + b) ^ 2
                = a ^ 2 * (if 0 ≤ c S then 1 else -1) ^ 2 + b ^ 2 +
                    2 * (if 0 ≤ c S then 1 else -1) * (a * b) := by ring
              _ = 1 * 1 + 1 + 2 * (if 0 ≤ c S then 1 else -1) * chi ℝ S x := by
                    rw [ha_sq, hsgn_sq, hb_sq, hab]
              _ = 2 * (1 + (if 0 ≤ c S then 1 else -1) * chi ℝ S x) := by ring
          rw [hsq_expand]
          ring
        · simp [hS, hadW, midState, initAmp]
      simp_rw [hterm, sum_ite_mem, univ_inter]
    · intro i _ hi
      refine sum_eq_zero fun ⟨b, S, bit⟩ _ => ?_
      split_ifs
      · simp [hadW, midState, hi]
      · rfl
    · intro habs; exact absurd (mem_univ i₀) habs
  rw [hprob]
  -- Simplify `∑ S ∈ F, |c S| / (2 C) * (1 + sgn(c S) * chi ℝ S x) = 1 / 2 + p x / (2 C)`.
  have hp_eq : p x = ∑ S ∈ F, c S * chi ℝ S x := by
    rw [← sum_fourierCoeff_mul_chi p x]
    symm
    refine sum_subset (subset_univ F) fun S _ hS => ?_
    have hgt : d < #S := not_le.mp (by simpa [F] using hS)
    simp [c, fourierCoeff_eq_zero_of_mem_lowDegree hp hgt]
  have hsplit : ∑ S ∈ F, |c S| / (2 * C) * (1 + (if 0 ≤ c S then 1 else -1) * chi ℝ S x) =
      (∑ S ∈ F, |c S|) / (2 * C) + (∑ S ∈ F, c S * chi ℝ S x) / (2 * C) := by
    rw [sum_div, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    have habs_sgn : |c S| * (if 0 ≤ c S then (1 : ℝ) else -1) = c S := by
      split_ifs with hcs
      · rw [abs_of_nonneg hcs, mul_one]
      · rw [abs_of_neg (not_le.mp hcs)]; ring
    calc |c S| / (2 * C) * (1 + (if 0 ≤ c S then 1 else -1) * chi ℝ S x)
        = |c S| / (2 * C) +
            (|c S| * (if 0 ≤ c S then 1 else -1)) * chi ℝ S x / (2 * C) := by
            field_simp [hCpos.ne']
      _ = |c S| / (2 * C) + c S * chi ℝ S x / (2 * C) := by rw [habs_sgn]
  rw [hsplit, ← hp_eq]
  change C / (2 * C) + p x / (2 * C) = 1 / 2 + p x / (2 * C)
  field_simp [hCpos.ne']

/-- **Upper bound `UQ(P, f) ≤ ⌈sdeg(P, f) / 2⌉`**: for `N ≥ 1`, any degree-`d` sign-representing
polynomial for `(P, f)` gives a `⌈d / 2⌉`-query quantum algorithm solving `(P, f)` with some
positive bias `ε > 0`. -/
theorem exists_quantumQuerySolvesWithBias_of_signRepresents {N d : ℕ} (hN : 0 < N)
    {P : BitString N → Prop} {f : BitString N → Bool} {p : BitString N → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin N) d) (hs : SignRepresents P f p) :
    ∃ ε : ℝ, QuantumQuerySolvesWithBias P f ((d + 1) / 2) ε := by
  classical
  by_cases hP : ∃ x : BitString N, P x
  · let F : Finset (Finset (Fin N)) := univ.filter fun S => #S ≤ d
    let C : ℝ := ∑ S ∈ F, |fourierCoeff p S|
    obtain ⟨x₀, hx₀⟩ := hP
    have hp_ne : p x₀ ≠ 0 := by
      cases hfx : f x₀
      · exact ((hs x₀ hx₀).2 hfx).ne
      · exact ((hs x₀ hx₀).1 hfx).ne'
    have hCpos : 0 < C := by
      have hCnn : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
      rcases hCnn.eq_or_lt with hC0 | hCpos
      · exfalso
        have hall : ∀ S ∈ F, fourierCoeff p S = 0 := fun S hS =>
          abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hC0.symm S hS)
        have hpx0 : p x₀ = 0 := by
          rw [← sum_fourierCoeff_mul_chi p x₀]
          refine sum_eq_zero fun S _ => ?_
          by_cases hS : S ∈ F
          · simp [hall S hS]
          · have hgt : d < #S := not_le.mp (by simpa [F] using hS)
            simp [fourierCoeff_eq_zero_of_mem_lowDegree hp hgt]
        exact hp_ne hpx0
      · exact hCpos
    obtain ⟨W, hW, U, ψ₀, S_acc, hψ₀, hprob⟩ := exists_quantum_alg_of_lowDegree hN hp hCpos
    let D : Finset (BitString N) := univ.filter fun x => P x
    have hDne : D.Nonempty := ⟨x₀, mem_filter.mpr ⟨mem_univ _, hx₀⟩⟩
    let m : ℝ := D.inf' hDne fun x => |p x|
    have hmpos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro x hx
      have hPx : P x := (mem_filter.mp hx).2
      cases hfx : f x
      · exact abs_pos.mpr ((hs x hPx).2 hfx).ne
      · exact abs_pos.mpr ((hs x hPx).1 hfx).ne'
    refine ⟨m / (2 * C), quantumQuerySolvesWithBias_of_measureProb (by positivity) U hψ₀ S_acc
      (fun x hx hf => ?_) (fun x hx hf => ?_)⟩
    · rw [hprob x]
      have hpx : 0 < p x := (hs x hx).1 hf
      have hle : m ≤ p x := by
        have := Finset.inf'_le (f := fun y => |p y|) (mem_filter.mpr ⟨mem_univ x, hx⟩)
        rwa [abs_of_pos hpx] at this
      have hdiv : m / (2 * C) ≤ p x / (2 * C) := div_le_div_of_nonneg_right hle (by positivity)
      linarith
    · rw [hprob x]
      have hpx : p x < 0 := (hs x hx).2 hf
      have hle : m ≤ -p x := by
        have := Finset.inf'_le (f := fun y => |p y|) (mem_filter.mpr ⟨mem_univ x, hx⟩)
        rwa [abs_of_neg hpx] at this
      have hdiv : m / (2 * C) ≤ -p x / (2 * C) := div_le_div_of_nonneg_right hle (by positivity)
      rw [neg_div] at hdiv
      change 1 / 2 + p x / (2 * C) ≤ 1 / 2 - m / (2 * C)
      linarith
  · push Not at hP
    refine ⟨1 / 2, quantumQuerySolvesWithBias_of_measureProb (W := Unit) (by norm_num)
      (fun _ => LinearIsometry.id) (ψ₀ := ket (⟨0, hN⟩, false, ())) (norm_ket _) ∅
      (fun x hx => absurd hx (hP x)) (fun x hx => absurd hx (hP x))⟩

/-- **Montanaro–Nishimura–Raymond Theorem 3.4** (`arXiv:1007.3587`, cited at Section 2 line 207):
for every partial Boolean function `(P, f)` on `N ≥ 1` bits,
`UQ(P, f) = ⌈sdeg(P, f) / 2⌉`. -/
theorem unboundedQuantumQueryComplexity_eq_ceil_half_signDegree {N : ℕ} (hN : 0 < N)
    (P : BitString N → Prop) (f : BitString N → Bool) :
    unboundedQuantumQueryComplexity P f = (signDegree P f + 1) / 2 := by
  obtain ⟨p, hp, hs⟩ := exists_signRepresents_signDegree P f
  obtain ⟨ε, hup⟩ := exists_quantumQuerySolvesWithBias_of_signRepresents hN hp hs
  refine le_antisymm (unboundedQuantumQueryComplexity_le hup) ?_
  exact le_unboundedQuantumQueryComplexity ⟨_, ε, hup⟩ fun T _ hT =>
    ceil_half_signDegree_le_of_quantumQuerySolvesWithBias hT

/-! ### Lemmas 1 & 2 (`lem:parity` and `lem:parity_unbounded`): `PARITY_n` -/

/-- The threshold (sign) degree of `PARITY_n` equals `n`. -/
theorem signDegree_parity (n : ℕ) : signDegree (fun _ => True) (parityFun n) = n := by
  refine le_antisymm (signDegree_le_card _ _) ?_
  obtain ⟨p, hp, hs⟩ := exists_signRepresents_signDegree (fun _ => True) (parityFun n)
  by_contra hlt
  have hlt' : signDegree (fun _ => True) (parityFun n) < n := not_le.mp hlt
  have hfc : fourierCoeff p univ = 0 :=
    fourierCoeff_eq_zero_of_mem_lowDegree hp (by simpa [Fintype.card_fin] using hlt')
  rw [fourierCoeff_eq_sum] at hfc
  have hsum_zero : ∑ x : BitString n, p x * chi ℝ univ x = 0 := by
    have h2 : (2 : ℝ) ^ Fintype.card (Fin n) ≠ 0 := by positivity
    exact (div_eq_zero_iff.mp hfc).resolve_right h2
  have hneg : ∀ x : BitString n, p x * chi ℝ univ x < 0 := by
    intro x
    have hchi : chi ℝ univ x = signVal (parityFun n x) := by
      rw [parityFun_apply, Cslib.parity, ← chi_eq_signVal_parityOn]
    rw [hchi]
    cases hfx : parityFun n x
    · have hp_neg : p x < 0 := (hs x trivial).2 hfx
      simp [signVal, hp_neg]
    · have hp_pos : 0 < p x := (hs x trivial).1 hfx
      simp only [signVal_true, mul_neg, mul_one, neg_lt_zero]
      exact hp_pos
  have hsum_neg : ∑ x : BitString n, p x * chi ℝ univ x < 0 :=
    Finset.sum_neg (fun x _ => hneg x) Finset.univ_nonempty
  linarith

/-- **Lemma 2 (`lem:parity_unbounded`)**: The unbounded-error quantum query complexity of
`PARITY_n` is `UQ(PARITY_n) = ⌈n / 2⌉ = Θ(n)` (for `n ≥ 1`). -/
theorem unboundedQuantumQueryComplexity_parity {n : ℕ} (hn : 0 < n) :
    unboundedQuantumQueryComplexity (fun _ => True) (parityFun n) = (n + 1) / 2 := by
  rw [unboundedQuantumQueryComplexity_eq_ceil_half_signDegree hn, signDegree_parity]

/-- Exact `⌈n / 2⌉`-query quantum algorithm computing `PARITY_n` with zero error (bias `1 / 2`). -/
theorem parity_exact_upper_bound {n : ℕ} (hn : 0 < n) :
    QuantumQuerySolvesWithBias (fun _ => True) (parityFun n) ((n + 1) / 2) (1 / 2) := by
  classical
  let p : BitString n → ℝ := fun x => -chi ℝ univ x
  have hp : p ∈ lowDegree ℝ (Fin n) n := by
    have h1 : chi ℝ (univ : Finset (Fin n)) ∈ lowDegree ℝ (Fin n) n := by
      simpa [Fintype.card_fin] using chi_mem_lowDegree (F := ℝ) (univ : Finset (Fin n))
    exact Submodule.neg_mem _ h1
  have hfc (S : Finset (Fin n)) : fourierCoeff p S = if S = univ then -1 else 0 := by
    have hneg : fourierCoeff p S = -fourierCoeff (chi ℝ univ) S := by
      change fourierCoeff (-chi ℝ univ) S = -fourierCoeff (chi ℝ univ) S
      exact (fourierCoeffₗ S).map_neg (chi ℝ univ)
    rw [hneg, fourierCoeff_chi]
    by_cases h : S = univ
    · subst h; simp
    · simp [h, Ne.symm h]
  let F : Finset (Finset (Fin n)) := univ.filter fun S => #S ≤ n
  have hF : F = univ := by
    ext S
    simp [F, card_le_univ S |>.trans_eq (Fintype.card_fin n)]
  have hC : ∑ S ∈ F, |fourierCoeff p S| = 1 := by
    rw [hF]
    simp_rw [hfc]
    rw [sum_eq_single univ]
    · simp
    · intro S _ hS; simp [hS]
    · intro habs; exact absurd (mem_univ univ) habs
  obtain ⟨W, hW, U, ψ₀, S_acc, hψ₀, hprob⟩ :=
    exists_quantum_alg_of_lowDegree hn hp (by rw [hC]; norm_num)
  refine quantumQuerySolvesWithBias_of_measureProb (by norm_num) U hψ₀ S_acc
    (fun x _ hf => ?_) (fun x _ hf => ?_)
  · rw [hprob x, hC]
    have hchi : chi ℝ univ x = signVal (parityFun n x) := by
      rw [parityFun_apply, Cslib.parity, ← chi_eq_signVal_parityOn]
    simp [p, hchi, hf, signVal]
  · rw [hprob x, hC]
    have hchi : chi ℝ univ x = signVal (parityFun n x) := by
      rw [parityFun_apply, Cslib.parity, ← chi_eq_signVal_parityOn]
    simp [p, hchi, hf, signVal]
    norm_num

/-- **Lemma 1 (`lem:parity`)**: For every `n ≥ 1` and every bounded-error bias `0 < ε ≤ 1 / 2`,
the bounded-error quantum query complexity of `PARITY_n` is `Q_ε(PARITY_n) = ⌈n / 2⌉ = Θ(n)`. -/
theorem boundedQuantumQueryComplexity_parity {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    boundedQuantumQueryComplexity (fun _ => True) (parityFun n) ε = (n + 1) / 2 := by
  have hup : QuantumQuerySolvesWithBias (fun _ => True) (parityFun n) ((n + 1) / 2) ε := by
    obtain ⟨W, hW, U, ψ₀, S_acc, hψ₀, _, h1, h0⟩ :=
      exists_measureProb_of_quantumQuerySolvesWithBias (parity_exact_upper_bound hn)
    exact quantumQuerySolvesWithBias_of_measureProb hε0 U hψ₀ S_acc
      (fun x hx hf => by linarith [h1 x hx hf])
      (fun x hx hf => by linarith [h0 x hx hf])
  refine le_antisymm (boundedQuantumQueryComplexity_le hup) ?_
  refine le_boundedQuantumQueryComplexity ⟨(n + 1) / 2, hup⟩ fun T hT => ?_
  have := ceil_half_signDegree_le_of_quantumQuerySolvesWithBias hT
  rwa [signDegree_parity] at this

/-! ### Lemma 3 (`lem:parity_or`): Bounded-error `PARITY_n ∘ OR_m` has `Q = Θ(n √m)` -/

/-- Number of `true` bits in block `t` of `X : BitString (n * m)`. -/
private def blockWeight (n m : ℕ) (X : BitString (n * m)) (t : Fin n) : ℕ :=
  #{i : Fin m | X (finProdFinEquiv (t, i)) = true}

/-- Number of blocks of `X : BitString (n * m)` that contain at least one `true` bit. -/
private def activeBlockCount (n m : ℕ) (X : BitString (n * m)) : ℕ :=
  #{t : Fin n | partialOrFun m (blockOf n m X t) = true}

/-- Under `parityOrPromise`, `parityOrFun n m X = decide (Odd (activeBlockCount n m X))`. -/
private theorem parityOrFun_eq_odd_activeBlockCount {n m : ℕ} (X : BitString (n * m)) :
    parityOrFun n m X = decide (Odd (activeBlockCount n m X)) := by
  have hcard : ∀ (s : Finset (Fin n)) (g : Fin n → Bool),
      Cslib.parityOn s g = decide (Odd #{t ∈ s | g t = true}) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [Cslib.parityOn_empty]
    | @insert a s ha ih =>
      rw [Cslib.parityOn_insert ha, ih, Finset.filter_insert]
      cases hga : g a
      · simp
      · simp only [↓reduceIte, Finset.card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)]
        cases hodd : decide (Odd #{t ∈ s | g t = true})
        · have heven : ¬Odd #{t ∈ s | g t = true} := of_decide_eq_false hodd
          have hodd' : Odd (#{t ∈ s | g t = true} + 1) := by
            rcases Nat.even_or_odd #{t ∈ s | g t = true} with ⟨r, hr⟩ | ho
            · exact ⟨r, by omega⟩
            · exact absurd ho heven
          simp [hodd']
        · have ho : Odd #{t ∈ s | g t = true} := of_decide_eq_true hodd
          have heven' : ¬Odd (#{t ∈ s | g t = true} + 1) := by
            rcases ho with ⟨r, hr⟩
            intro ⟨r', hr'⟩; omega
          simp [heven']
  rw [parityOrFun_apply, parityFun_apply, Cslib.parity, hcard]
  rfl

/-- **Lemma 3 lower bound (`lem:parity_or`)**: any `T`-query quantum algorithm solving
`PARITY_n ∘ OR_m` on `parityOrPromise n m` with bias `ε` (`0 < ε ≤ 1 / 2`) satisfies
`ε² · n √m / 2 ≤ T` (and in fact `(1 - √(1 - 4ε²)) · n √m / 4 ≤ T`). -/
theorem parityOr_bounded_lower_bound {n m T : ℕ} {ε : ℝ}
    (hε1 : ε ≤ 1 / 2)
    (h : QuantumQuerySolvesWithBias (parityOrPromise n m) (parityOrFun n m) T ε) :
    ε ^ 2 * (n : ℝ) * Real.sqrt m / 2 ≤ T := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨W, hW, U, ψ₀, S_acc, hψ₀, hε0, h1, h0⟩ :=
    exists_measureProb_of_quantumQuerySolvesWithBias h
  let k : ℕ := n / 2
  have hk_lt : k < n := Nat.div_lt_self hn (by norm_num)
  let A : Finset (BitString (n * m)) :=
    univ.filter fun X => parityOrPromise n m X ∧ activeBlockCount n m X = k
  let B : Finset (BitString (n * m)) :=
    univ.filter fun Y => parityOrPromise n m Y ∧ activeBlockCount n m Y = k + 1
  -- Construct a concrete witness in `A` (first `k` blocks have bit `0` set to `true`).
  have hA : A.Nonempty := by
    let X₀ : BitString (n * m) := fun idx =>
      decide ((finProdFinEquiv.symm idx).1.val < k ∧ (finProdFinEquiv.symm idx).2.val = 0)
    refine ⟨X₀, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · rw [parityOrPromise_iff]
      intro t
      rw [orPromise_iff]
      intro i j hi hj
      simp only [blockOf_apply, X₀, Equiv.symm_apply_apply, decide_eq_true_eq] at hi hj
      exact Fin.ext (hi.2.trans hj.2.symm)
    · have hset : univ.filter (fun t : Fin n => partialOrFun m (blockOf n m X₀ t) = true) =
          univ.filter (fun t : Fin n => t.val < k) := by
        ext t
        simp only [mem_filter, mem_univ, true_and, partialOrFun_eq_true_iff, blockOf_apply, X₀,
          Equiv.symm_apply_apply, decide_eq_true_eq]
        exact ⟨fun ⟨_, ht, _⟩ => ht, fun ht => ⟨⟨0, hm⟩, ht, rfl⟩⟩
      rw [activeBlockCount, hset]
      have hcard : #(univ.filter fun t : Fin n => t.val < k) = k := by
        have hbij : #(univ.filter fun t : Fin n => t.val < k) = #(univ : Finset (Fin k)) := by
          refine Finset.card_bij (fun t ht => ⟨t.val, (mem_filter.mp ht).2⟩)
            (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k)) h))
            (fun r _ => ⟨⟨r.val, lt_trans r.isLt hk_lt⟩,
              mem_filter.mpr ⟨mem_univ _, r.isLt⟩, rfl⟩)
        simpa using hbij
      exact hcard
  -- Helper: flipping bit `(t, i)` in an inactive block `t` of `X ∈ A` lands in `B`.
  have hdegA : ∀ X ∈ A, (n - k) * m ≤ #{idx | update X idx (!X idx) ∈ B} := by
    intro X hX
    obtain ⟨hpromX, hcntX⟩ := (mem_filter.mp hX).2
    let Z : Finset (Fin n) := univ.filter fun t => partialOrFun m (blockOf n m X t) = false
    have hZcard : Z.card = n - k := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (p := fun t => partialOrFun m (blockOf n m X t) = true)
      have hneg : (univ.filter fun t : Fin n => ¬partialOrFun m (blockOf n m X t) = true) = Z := by
        ext t; simp [Z]
      rw [hneg, card_univ, Fintype.card_fin] at hsum
      change activeBlockCount n m X + Z.card = n at hsum
      omega
    calc (n - k) * m = #(Z ×ˢ (univ : Finset (Fin m))) := by
          rw [card_product, hZcard, card_univ, Fintype.card_fin]
      _ ≤ #{idx | update X idx (!X idx) ∈ B} := by
          refine card_le_card_of_injOn (fun p : Fin n × Fin m => finProdFinEquiv p)
            (fun ⟨t₀, i₀⟩ hp => ?_)
            (fun _ _ _ _ h => finProdFinEquiv.injective h)
          have ht₀ : partialOrFun m (blockOf n m X t₀) = false :=
            (mem_filter.mp (mem_product.mp hp).1).2
          have hfalse_all : ∀ i : Fin m, X (finProdFinEquiv (t₀, i)) = false := by
            intro i
            simpa [blockOf_apply] using partialOrFun_eq_false_iff.mp ht₀ i
          let Y := update X (finProdFinEquiv (t₀, i₀)) (!X (finProdFinEquiv (t₀, i₀)))
          refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
          · rw [parityOrPromise_iff]
            intro t
            rw [orPromise_iff]
            intro i j hi hj
            by_cases ht : t = t₀
            · subst ht
              have hi0 : i = i₀ := by
                by_contra hne
                have heq : Y (finProdFinEquiv (t, i)) = X (finProdFinEquiv (t, i)) :=
                  update_of_ne (fun h => hne (congrArg Prod.snd (finProdFinEquiv.injective h))) _ _
                rw [blockOf_apply] at hi
                change Y (finProdFinEquiv (t, i)) = true at hi
                rw [heq, hfalse_all i] at hi; exact Bool.noConfusion hi
              have hj0 : j = i₀ := by
                by_contra hne
                have heq : Y (finProdFinEquiv (t, j)) = X (finProdFinEquiv (t, j)) :=
                  update_of_ne (fun h => hne (congrArg Prod.snd (finProdFinEquiv.injective h))) _ _
                rw [blockOf_apply] at hj
                change Y (finProdFinEquiv (t, j)) = true at hj
                rw [heq, hfalse_all j] at hj; exact Bool.noConfusion hj
              exact hi0.trans hj0.symm
            · have hbi : blockOf n m Y t = blockOf n m X t := by
                funext r
                rw [blockOf_apply, blockOf_apply]
                exact update_of_ne (fun h => ht (congrArg Prod.fst (finProdFinEquiv.injective h)))
                  _ _
              rw [hbi] at hi hj
              exact orPromise_iff.mp (parityOrPromise_iff.mp hpromX t) i j hi hj
          · have hsetY : univ.filter (fun t : Fin n => partialOrFun m (blockOf n m Y t) = true) =
                insert t₀
                  (univ.filter fun t : Fin n => partialOrFun m (blockOf n m X t) = true) := by
              ext t
              by_cases ht : t = t₀
              · subst ht
                have hYtrue : Y (finProdFinEquiv (t, i₀)) = true := by
                  simp [Y, hfalse_all i₀]
                simp only [mem_filter, mem_univ, true_and, mem_insert, true_or, iff_true,
                  partialOrFun_eq_true_iff, blockOf_apply]
                exact ⟨i₀, hYtrue⟩
              · have hbi : blockOf n m Y t = blockOf n m X t := by
                  funext r
                  rw [blockOf_apply, blockOf_apply]
                  exact update_of_ne
                    (fun h => ht (congrArg Prod.fst (finProdFinEquiv.injective h))) _ _
                simp [ht, hbi]
            rw [activeBlockCount, hsetY, card_insert_of_notMem]
            · exact congrArg (· + 1) hcntX
            · simp [ht₀]
  -- Helper: flipping the unique `true` bit in any active block `t` of `Y ∈ B` lands in `A`.
  have hdegB : ∀ Y ∈ B, k + 1 ≤ #{idx | update Y idx (!Y idx) ∈ A} := by
    intro Y hY
    obtain ⟨hpromY, hcntY⟩ := (mem_filter.mp hY).2
    let Act : Finset (Fin n) := univ.filter fun t => partialOrFun m (blockOf n m Y t) = true
    have hhex : ∀ t ∈ Act, ∃ i : Fin m, Y (finProdFinEquiv (t, i)) = true := fun t ht => by
      simpa [blockOf_apply] using partialOrFun_eq_true_iff.mp (mem_filter.mp ht).2
    choose g hg using fun t : {t // t ∈ Act} => hhex t.1 t.2
    calc k + 1 = Act.card := hcntY.symm
      _ = #(Act.attach) := (card_attach).symm
      _ ≤ #{idx | update Y idx (!Y idx) ∈ A} := by
          refine card_le_card_of_injOn (fun t : {t // t ∈ Act} => finProdFinEquiv (t.1, g t))
            (fun t _ => ?_)
            (fun a _ b _ h => Subtype.ext (congrArg Prod.fst (finProdFinEquiv.injective h)))
          let t₀ := t.1
          let i₀ := g t
          have hi₀ : Y (finProdFinEquiv (t₀, i₀)) = true := hg t
          let X := update Y (finProdFinEquiv (t₀, i₀)) (!Y (finProdFinEquiv (t₀, i₀)))
          have hXfalse : ∀ i : Fin m, X (finProdFinEquiv (t₀, i)) = false := by
            intro i
            by_cases hi : i = i₀
            · subst hi; simp [X, hi₀]
            · have heq : X (finProdFinEquiv (t₀, i)) = Y (finProdFinEquiv (t₀, i)) :=
                update_of_ne (fun h => hi (congrArg Prod.snd (finProdFinEquiv.injective h))) _ _
              rw [heq]
              by_contra hne
              have hyt : Y (finProdFinEquiv (t₀, i)) = true := by
                cases h : Y (finProdFinEquiv (t₀, i)) <;> simp_all
              exact hi (orPromise_iff.mp (parityOrPromise_iff.mp hpromY t₀) i i₀
                (by simpa [blockOf_apply] using hyt) (by simpa [blockOf_apply] using hi₀))
          refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
          · rw [parityOrPromise_iff]
            intro s
            rw [orPromise_iff]
            intro i j hi hj
            by_cases hs : s = t₀
            · subst hs
              rw [blockOf_apply] at hi
              change X (finProdFinEquiv (t₀, i)) = true at hi
              rw [hXfalse i] at hi; exact Bool.noConfusion hi
            · have hbi : blockOf n m X s = blockOf n m Y s := by
                funext r
                rw [blockOf_apply, blockOf_apply]
                exact update_of_ne (fun h => hs (congrArg Prod.fst (finProdFinEquiv.injective h)))
                  _ _
              rw [hbi] at hi hj
              exact orPromise_iff.mp (parityOrPromise_iff.mp hpromY s) i j hi hj
          · have hsetX : univ.filter (fun s : Fin n => partialOrFun m (blockOf n m X s) = true) =
                Act.erase t₀ := by
              ext s
              by_cases hs : s = t₀
              · subst hs
                simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, not_true_eq_false,
                  false_and, iff_false, partialOrFun_eq_true_iff, blockOf_apply]
                rintro ⟨i, hi⟩
                rw [hXfalse i] at hi; exact Bool.noConfusion hi
              · have hbi : blockOf n m X s = blockOf n m Y s := by
                  funext r
                  rw [blockOf_apply, blockOf_apply]
                  exact update_of_ne
                    (fun h => hs (congrArg Prod.fst (finProdFinEquiv.injective h))) _ _
                simp [Act, hs, hbi]
            rw [activeBlockCount, hsetX, card_erase_of_mem t.2]
            have hAct : Act.card = k + 1 := hcntY
            omega
  -- Overlap bound across `(X, Y)` with `X ∈ A, Y ∈ B` (opposite parities!).
  let e : ℝ := 1 / 2 - ε
  have he2 : 2 * e ≤ 1 := by simp only [e]; linarith
  have hδ : ∀ X ∈ A, ∀ idx, update X idx (!X idx) ∈ B →
      ‖inner ℂ (run U ψ₀ X T) (run U ψ₀ (update X idx (!X idx)) T)‖ ≤
        2 * Real.sqrt (e * (1 - e)) := by
    intro X hX idx hY
    have hpromX : parityOrPromise n m X := (mem_filter.mp hX).2.1
    have hcntX : activeBlockCount n m X = k := (mem_filter.mp hX).2.2
    have hpromY : parityOrPromise n m (update X idx (!X idx)) := (mem_filter.mp hY).2.1
    have hcntY : activeBlockCount n m (update X idx (!X idx)) = k + 1 := (mem_filter.mp hY).2.2
    have hrunX : ‖run U ψ₀ X T‖ = 1 := by rw [norm_run, hψ₀]
    have hrunY : ‖run U ψ₀ (update X idx (!X idx)) T‖ = 1 := by rw [norm_run, hψ₀]
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hfX : parityOrFun n m X = false := by
        rw [parityOrFun_eq_odd_activeBlockCount, hcntX]
        exact decide_eq_false fun ⟨r', hr'⟩ => by omega
      have hfY : parityOrFun n m (update X idx (!X idx)) = true := by
        rw [parityOrFun_eq_odd_activeBlockCount, hcntY]
        exact decide_eq_true ⟨r, by omega⟩
      rw [norm_inner_symm]
      exact norm_inner_le_two_mul_sqrt_of_measureProb (S := S_acc) hrunY hrunX
        (by simp only [e]; linarith [h1 _ hpromY hfY])
        (by simp only [e]; linarith [h0 _ hpromX hfX]) he2
    · have hfX : parityOrFun n m X = true := by
        rw [parityOrFun_eq_odd_activeBlockCount, hcntX]
        exact decide_eq_true ⟨r, by omega⟩
      have hfY : parityOrFun n m (update X idx (!X idx)) = false := by
        rw [parityOrFun_eq_odd_activeBlockCount, hcntY]
        exact decide_eq_false fun ⟨r', hr'⟩ => by omega
      exact norm_inner_le_two_mul_sqrt_of_measureProb (S := S_acc) hrunX hrunY
        (by simp only [e]; linarith [h1 _ hpromX hfX])
        (by simp only [e]; linarith [h0 _ hpromY hfY]) he2
  -- Apply Ambainis's single-bit-flip adversary bound!
  have hamb := one_sub_mul_sqrt_le_two_mul_of_neighbors U hψ₀ T hA hδ hdegA hdegB
  -- Bound `1 - 2 √(e (1 - e)) ≥ 2 ε²` and `√((n - k) * m * (k + 1)) ≥ n * √m / 2`.
  have hfactor : 2 * ε ^ 2 ≤ 1 - 2 * Real.sqrt (e * (1 - e)) := by
    have hnn : 0 ≤ e * (1 - e) :=
      mul_nonneg (by simp only [e]; linarith) (by simp only [e]; linarith)
    have hsq : (2 * Real.sqrt (e * (1 - e))) ^ 2 ≤ (1 - 2 * ε ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn]
      have hid : 2 ^ 2 * (e * (1 - e)) = 1 - 4 * ε ^ 2 := by simp only [e]; ring
      rw [hid]
      nlinarith [sq_nonneg (ε ^ 2)]
    have h1 : 0 ≤ 1 - 2 * ε ^ 2 := by nlinarith
    have hle : 2 * Real.sqrt (e * (1 - e)) ≤ 1 - 2 * ε ^ 2 :=
      (sq_le_sq₀ (by positivity) h1).mp hsq
    linarith
  have hprod_nat : n ^ 2 ≤ 4 * ((n - k) * (k + 1)) := by
    have hk2 : 2 * k ≤ n ∧ n ≤ 2 * k + 1 := ⟨Nat.mul_div_le n 2, by omega⟩
    have hsub : n = (n - k) + k := by omega
    nlinarith
  have hsqrt_lb : (n : ℝ) * Real.sqrt m / 2 ≤
      Real.sqrt (((n - k) * m : ℕ) * ((k + 1 : ℕ) : ℝ)) := by
    have hsq : ((n : ℝ) * Real.sqrt m / 2) ^ 2 ≤
        (((n - k) * m : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      have hreal : (n : ℝ) ^ 2 ≤ 4 * (((n - k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        exact_mod_cast hprod_nat
      have hmul := mul_le_mul_of_nonneg_right hreal (Nat.cast_nonneg (α := ℝ) m)
      push_cast at hmul ⊢
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hcomb : (2 * ε ^ 2) * ((n : ℝ) * Real.sqrt m / 2) ≤ 2 * (T : ℝ) := by
    calc (2 * ε ^ 2) * ((n : ℝ) * Real.sqrt m / 2)
        ≤ (1 - 2 * Real.sqrt (e * (1 - e))) *
            Real.sqrt (((n - k) * m : ℕ) * ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul hfactor hsqrt_lb (by positivity) (by linarith [hfactor, sq_nonneg ε])
      _ ≤ 2 * (T : ℝ) := by simpa [Nat.cast_mul] using hamb
  linarith

/-! ### Lemma 4 (`lem:parity_or_unbounded`) & Appendix A (`app:composition`) -/

/-- Explicit degree-1 sign-representing polynomial for partial `OR_m`:
`g(x) = ∑_{i=1}^m x_i - 1 / 2` (Appendix A, Eq. `A.1`, line 496). -/
noncomputable def orSignPoly (m : ℕ) (x : BitString m) : ℝ :=
  (∑ i : Fin m, bitVal ℝ (x i)) - 1 / 2

/-- `orSignPoly m` has degree at most `1`. -/
theorem orSignPoly_mem_lowDegree (m : ℕ) : orSignPoly m ∈ lowDegree ℝ (Fin m) 1 := by
  have heq : orSignPoly m = (∑ i : Fin m, fun x : BitString m => bitVal ℝ (x i)) -
      fun _ => (1 / 2 : ℝ) := by
    funext x; simp [orSignPoly]
  rw [heq]
  exact Submodule.sub_mem _ (sum_mem_lowDegree _ fun i _ => bitVal_mem_lowDegree i)
    (const_mem_lowDegree 1 (1 / 2 : ℝ))

/-- `orSignPoly m` takes exact values `+1/2` (when `f_OR = 1`) and `-1/2` (when `f_OR = 0`)
under `orPromise m` (Appendix A, line 498). -/
theorem orSignPoly_eq {m : ℕ} {x : BitString m} (hx : orPromise m x) :
    orSignPoly m x = if partialOrFun m x = true then 1 / 2 else -1 / 2 := by
  rw [orSignPoly, ← bitVal_partialOrFun_eq_sum hx]
  cases partialOrFun m x <;> norm_num [bitVal]

/-- `orSignPoly m` sign-represents `(orPromise m, partialOrFun m)`. -/
theorem signRepresents_orSignPoly (m : ℕ) :
    SignRepresents (orPromise m) (partialOrFun m) (orSignPoly m) := by
  intro x hx
  rw [orSignPoly_eq hx]
  exact ⟨fun hf => by simp [hf], fun hf => by simp [hf]; norm_num⟩

/-- The threshold degree of partial `OR_m` is `1` for every `m ≥ 1`. -/
theorem signDegree_partialOr {m : ℕ} (hm : 0 < m) :
    signDegree (orPromise m) (partialOrFun m) = 1 := by
  refine le_antisymm (signDegree_le_of_signRepresents (orSignPoly_mem_lowDegree m)
    (signRepresents_orSignPoly m)) ?_
  by_contra hlt
  have h0 : signDegree (orPromise m) (partialOrFun m) = 0 := by omega
  obtain ⟨p, hp, hs⟩ := exists_signRepresents_signDegree (orPromise m) (partialOrFun m)
  rw [h0] at hp
  have hconst : ∀ x y : BitString m, p x = p y := by
    intro x y
    rw [← sum_fourierCoeff_mul_chi p x, ← sum_fourierCoeff_mul_chi p y]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; simp [chi]
    · have hpos : 0 < #S := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      simp [fourierCoeff_eq_zero_of_mem_lowDegree hp hpos]
  let x0 : BitString m := fun _ => false
  let x1 : BitString m := marked ⟨0, hm⟩
  have hpx0 : p x0 < 0 := (hs x0 (orPromise_iff.mpr fun _ _ h => by simp [x0] at h)).2
    (partialOrFun_eq_false_iff.mpr fun _ => rfl)
  have hpx1 : 0 < p x1 := (hs x1 (orPromise_iff.mpr fun i j hi hj => by
      simp [x1, marked] at hi hj; exact hi.trans hj.symm)).1
    (partialOrFun_eq_true_iff.mpr ⟨⟨0, hm⟩, by simp [x1, marked]⟩)
  linarith [hconst x0 x1]

/-- Explicit degree-`n` sign-representing polynomial for `PARITY_n ∘ OR_m`:
`h(X) = (-1)^{n + 1} ∏_{t=1}^n g_t(X_t)` (Appendix A, Eq. `A.2`, line 501). -/
noncomputable def parityOrSignPoly (n m : ℕ) (X : BitString (n * m)) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * ∏ t : Fin n, orSignPoly m (blockOf n m X t)

/-- `parityOrSignPoly n m` has degree at most `n`. -/
theorem parityOrSignPoly_mem_lowDegree (n m : ℕ) :
    parityOrSignPoly n m ∈ lowDegree ℝ (Fin (n * m)) n := by
  have heq : parityOrSignPoly n m = (-1 : ℝ) ^ (n + 1) •
      ∏ t : Fin n, fun X : BitString (n * m) => orSignPoly m (blockOf n m X t) := by
    funext X
    simp [parityOrSignPoly, Finset.prod_apply]
  rw [heq]
  refine Submodule.smul_mem _ _ ?_
  have hprod := prod_mem_lowDegree (R := ℝ) (ι := Fin (n * m)) (univ : Finset (Fin n)) (a := 1)
    (f := fun t X => orSignPoly m (blockOf n m X t)) (fun t _ => ?_)
  · simpa [card_univ, Fintype.card_fin] using hprod
  · have hblk : (fun X : BitString (n * m) => orSignPoly m (blockOf n m X t)) =
        (∑ i : Fin m, fun X : BitString (n * m) => bitVal ℝ (X (finProdFinEquiv (t, i)))) -
        fun _ => (1 / 2 : ℝ) := by
      funext X; simp [orSignPoly, blockOf_apply]
    rw [hblk]
    exact Submodule.sub_mem _ (sum_mem_lowDegree _ fun i _ => bitVal_mem_lowDegree _)
      (const_mem_lowDegree 1 (1 / 2 : ℝ))

/-- `parityOrSignPoly n m` sign-represents `(parityOrPromise n m, parityOrFun n m)`
(Appendix A, line 503). -/
theorem signRepresents_parityOrSignPoly (n m : ℕ) :
    SignRepresents (parityOrPromise n m) (parityOrFun n m) (parityOrSignPoly n m) := by
  intro X hX
  have hval : parityOrSignPoly n m X = (-signVal (parityOrFun n m X)) * (1 / 2 : ℝ) ^ n := by
    have hprod : ∏ t : Fin n, orSignPoly m (blockOf n m X t) =
        (-1 : ℝ) ^ n * (∏ t : Fin n, signVal (partialOrFun m (blockOf n m X t))) *
          (1 / 2 : ℝ) ^ n := by
      calc ∏ t : Fin n, orSignPoly m (blockOf n m X t)
          = ∏ t : Fin n,
              ((-1 : ℝ) * signVal (partialOrFun m (blockOf n m X t)) * (1 / 2 : ℝ)) := by
              refine prod_congr rfl fun t _ => ?_
              rw [orSignPoly_eq (parityOrPromise_iff.mp hX t)]
              cases partialOrFun m (blockOf n m X t) <;> norm_num [signVal]
        _ = (∏ _t : Fin n, (-1 : ℝ)) * (∏ t : Fin n, signVal (partialOrFun m (blockOf n m X t))) *
              (∏ _t : Fin n, (1 / 2 : ℝ)) := by
              rw [prod_mul_distrib, prod_mul_distrib]
        _ = _ := by simp [prod_const, card_univ, Fintype.card_fin]
    have hchi : ∏ t : Fin n, signVal (partialOrFun m (blockOf n m X t)) =
        signVal (parityOrFun n m X) := by
      have h1 : chi ℝ (univ : Finset (Fin n)) (fun t => partialOrFun m (blockOf n m X t)) =
          ∏ t : Fin n, signVal (partialOrFun m (blockOf n m X t)) :=
        chi_eq_prod_signVal (univ : Finset (Fin n)) (fun t => partialOrFun m (blockOf n m X t))
      rw [← h1, chi_eq_signVal_parityOn, parityOrFun_apply, parityFun_apply, Cslib.parity]
    rw [parityOrSignPoly, hprod, hchi]
    have hpow : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
      rw [← pow_add, show n + 1 + n = 2 * n + 1 by omega, pow_succ, pow_mul]
      norm_num
    calc (-1 : ℝ) ^ (n + 1) *
          ((-1 : ℝ) ^ n * signVal (parityOrFun n m X) * (1 / 2 : ℝ) ^ n)
        = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n) * signVal (parityOrFun n m X) * (1 / 2 : ℝ) ^ n := by
          ring
      _ = _ := by rw [hpow]; ring
  rw [hval]
  cases parityOrFun n m X
  · simp only [signVal_false, neg_mul, one_mul, Bool.false_eq_true, false_implies, true_and]
    exact fun _ => neg_lt_zero.mpr (by positivity)
  · simp only [signVal_true, neg_neg, one_mul, Bool.true_eq_false, false_implies, and_true]
    exact fun _ => by positivity

/-- Zero-padding map `x ↦ ((x_1, 0, …, 0), …, (x_n, 0, …, 0))` reducing `PARITY_n` to
`PARITY_n ∘ OR_m` (Appendix A, line 492). -/
def padZeros (n m : ℕ) (x : BitString n) : BitString (n * m) :=
  fun idx => if (finProdFinEquiv.symm idx).2.val = 0 then x (finProdFinEquiv.symm idx).1 else false

/-- Zero-padded inputs satisfy `parityOrPromise n m`. -/
theorem parityOrPromise_padZeros {n m : ℕ} (x : BitString n) :
    parityOrPromise n m (padZeros n m x) := by
  rw [parityOrPromise_iff]
  intro t
  rw [orPromise_iff]
  intro i j hi hj
  simp only [blockOf_apply, padZeros, Equiv.symm_apply_apply] at hi hj
  have hi0 : i.val = 0 := by by_contra h; simp [h] at hi
  have hj0 : j.val = 0 := by by_contra h; simp [h] at hj
  exact Fin.ext (hi0.trans hj0.symm)

/-- Zero-padding preserves parity: `f_{PAR-OR}(padZeros x) = f_PAR(x)` for `m ≥ 1`. -/
theorem parityOrFun_padZeros {n m : ℕ} (hm : 0 < m) (x : BitString n) :
    parityOrFun n m (padZeros n m x) = parityFun n x := by
  rw [parityOrFun_apply]
  congr 1
  funext t
  cases hxt : x t
  · refine partialOrFun_eq_false_iff.mpr fun i => ?_
    simp only [blockOf_apply, padZeros, Equiv.symm_apply_apply, hxt, ite_self]
  · refine partialOrFun_eq_true_iff.mpr ⟨⟨0, hm⟩, ?_⟩
    simp only [blockOf_apply, padZeros, Equiv.symm_apply_apply, ↓reduceIte, hxt]

/-- Restricting a low-degree polynomial along `padZeros` preserves its degree bound. -/
private theorem comp_padZeros_mem_lowDegree {n m d : ℕ} {p : BitString (n * m) → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin (n * m)) d) :
    (fun x : BitString n => p (padZeros n m x)) ∈ lowDegree ℝ (Fin n) d := by
  induction hp using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    by_cases hzero : ∀ idx ∈ S, (finProdFinEquiv.symm idx).2.val = 0
    · let T : Finset (Fin n) := S.image fun idx => (finProdFinEquiv.symm idx).1
      have hTcard : #T ≤ d := (Finset.card_image_le).trans hS
      have hmon : (fun x : BitString n => monomial ℝ S (padZeros n m x)) = monomial ℝ T := by
        funext x
        simp only [monomial_apply]
        have hiff : (∀ idx ∈ S, padZeros n m x idx = true) ↔ ∀ t ∈ T, x t = true := by
          constructor
          · intro h t ht
            obtain ⟨idx, hidxS, rfl⟩ := mem_image.mp ht
            have h1 := h idx hidxS
            simp only [padZeros, hzero idx hidxS, ↓reduceIte] at h1
            exact h1
          · intro h idx hidxS
            have h1 := h (finProdFinEquiv.symm idx).1 (mem_image_of_mem _ hidxS)
            simp only [padZeros, hzero idx hidxS, ↓reduceIte]
            exact h1
        simp [hiff]
      rw [hmon]
      exact monomial_mem_lowDegree hTcard
    · push Not at hzero
      obtain ⟨idx, hidxS, hidxne⟩ := hzero
      have hzero_fun : (fun x : BitString n => monomial ℝ S (padZeros n m x)) = 0 := by
        funext x
        simp only [monomial_apply, Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false,
          not_forall]
        exact ⟨idx, hidxS, by simp only [padZeros, hidxne, ↓reduceIte, Bool.false_eq_true,
          not_false_eq_true]⟩
      rw [hzero_fun]
      exact Submodule.zero_mem _
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => exact Submodule.smul_mem _ c ih

/-- **Exact threshold degree of `PARITY_n ∘ OR_m`** (Section 2 line 209 & Appendix A):
`sdeg(PARITY_n ∘ OR_m) = n = sdeg(PARITY_n) · sdeg(OR_m)` for every `m ≥ 1`. -/
theorem signDegree_parityOr {n m : ℕ} (hm : 0 < m) :
    signDegree (parityOrPromise n m) (parityOrFun n m) = n := by
  refine le_antisymm
    (signDegree_le_of_signRepresents (parityOrSignPoly_mem_lowDegree n m)
      (signRepresents_parityOrSignPoly n m)) ?_
  obtain ⟨p, hp, hs⟩ :=
    exists_signRepresents_signDegree (parityOrPromise n m) (parityOrFun n m)
  have hle : signDegree (fun _ => True) (parityFun n) ≤
      signDegree (parityOrPromise n m) (parityOrFun n m) := by
    refine signDegree_le_of_signRepresents (comp_padZeros_mem_lowDegree hp) (fun x _ => ?_)
    have := hs (padZeros n m x) (parityOrPromise_padZeros x)
    rwa [parityOrFun_padZeros hm x] at this
  rwa [signDegree_parity] at hle

/-- Multiplicativity of threshold degree for `PARITY_n ∘ OR_m` (Section 2, line 209):
`sdeg(PARITY_n ∘ OR_m) = sdeg(PARITY_n) · sdeg(OR_m)` for `m ≥ 1`. -/
theorem signDegree_parityOr_eq_mul {n m : ℕ} (hm : 0 < m) :
    signDegree (parityOrPromise n m) (parityOrFun n m) =
      signDegree (fun _ => True) (parityFun n) * signDegree (orPromise m) (partialOrFun m) := by
  rw [signDegree_parityOr hm, signDegree_parity, signDegree_partialOr hm, mul_one]

/-- **Unbounded-error `OR_m` takes 1 query** (Section 2, line 201): `UQ(OR_m) = 1` for `m ≥ 1`. -/
theorem unboundedQuantumQueryComplexity_partialOr {m : ℕ} (hm : 0 < m) :
    unboundedQuantumQueryComplexity (orPromise m) (partialOrFun m) = 1 := by
  rw [unboundedQuantumQueryComplexity_eq_ceil_half_signDegree hm, signDegree_partialOr hm]

/-- **Lemma 4 (`lem:parity_or_unbounded`)**: For every `n ≥ 1` and `m ≥ 1`, the unbounded-error
quantum query complexity of `PARITY_n ∘ OR_m` is `UQ(PARITY_n ∘ OR_m) = ⌈n / 2⌉ = Θ(n)`. -/
theorem unboundedQuantumQueryComplexity_parityOr {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    unboundedQuantumQueryComplexity (parityOrPromise n m) (parityOrFun n m) = (n + 1) / 2 := by
  rw [unboundedQuantumQueryComplexity_eq_ceil_half_signDegree (Nat.mul_pos hn hm),
    signDegree_parityOr hm]

end Papers.arxiv_2601_16697
