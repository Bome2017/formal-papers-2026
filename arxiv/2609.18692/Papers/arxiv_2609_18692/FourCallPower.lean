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

public import Papers.arxiv_2609_18692.Transgression
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Four-Call Powering

This module completes the proof of **Theorem 2.3** (`thm:uniform-four-call-power`, Section 4.3)
of Antoine Vinciguerra, *An Operator Approach to Register Programs for Catalytic Computing*
(`arXiv:2609.18692`).

## Main results

* `Papers.arxiv_2609_18692.transport_denomLe_power`: transports any bounded-denominator rational
  clean passive register program computing `X ^ d` with coefficients in `DenomLe N = ℤ[1 / N!]`
  to any field `K` of characteristic `0` or `> N`.
* `Papers.arxiv_2609_18692.uniform_four_call_power_poly` and
  `Papers.arxiv_2609_18692.uniform_four_call_power` (`thm:uniform-four-call-power`):
  for every `r ≥ 2` and every field `K` of characteristic `0` or `> 2r - 1`,
  `X ^ (2 * r - 1) ∈ RP_K^pass(r, 4)` (both symbolically and pointwise).
-/

public section

namespace Papers.arxiv_2609_18692

open Polynomial MvPolynomial

/-! ### Bounded-denominator lifting of rational register programs -/

/-- Predicate asserting that all polynomial/scalar coefficients of a rational instruction lie in
`DenomLe N = ℤ[1/N!]`. -/
def RegInstr.CoeffsInDenomLe {s : ℕ} (N : ℕ) : RegInstr ℚ s → Prop
  | .basic _ p _ => Papers.arxiv_2609_18692.CoeffsInDenomLe N p
  | .input _ c => c ∈ DenomLe N

/-- Predicate asserting that every instruction of a rational register program has coefficients in
`DenomLe N`. -/
abbrev RegProg.CoeffsInDenomLe {s : ℕ} (N : ℕ) (P : RegProg ℚ s) : Prop :=
  ∀ instr ∈ P, instr.CoeffsInDenomLe N

private theorem vars_liftDenomLe_subset {σ : Type*} {N : ℕ} (p : MvPolynomial σ ℚ)
    (hp : CoeffsInDenomLe N p) : (liftDenomLe p hp).vars ⊆ p.vars := by
  intro i hi
  rw [MvPolynomial.mem_vars_iff_mem_support] at hi ⊢
  rcases hi with ⟨m, hm, him⟩
  refine ⟨m, ?_, him⟩
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  intro h0
  apply hm
  have h1 : ((liftDenomLe p hp).coeff m : ℚ) = p.coeff m := by
    have hmap := congrArg (fun q : MvPolynomial σ ℚ => q.coeff m) (map_subtype_liftDenomLe p hp)
    rw [MvPolynomial.coeff_map] at hmap
    exact hmap
  exact Subtype.ext (by rw [h1, h0]; rfl)

/-- Lift a rational instruction with `DenomLe N` coefficients to `RegInstr (DenomLe N) s`. -/
noncomputable def RegInstr.liftDenomLe {s N : ℕ} :
    (instr : RegInstr ℚ s) → instr.CoeffsInDenomLe N → RegInstr (DenomLe N) s
  | .basic i p hvar, h =>
    .basic i (Papers.arxiv_2609_18692.liftDenomLe p h)
      (fun hm => hvar (vars_liftDenomLe_subset p h hm))
  | .input i c, h => .input i ⟨c, h⟩

private theorem RegInstr.map_subtype_liftDenomLe {s N : ℕ} (instr : RegInstr ℚ s)
    (h : instr.CoeffsInDenomLe N) :
    (instr.liftDenomLe h).map (DenomLe N).subtype = instr := by
  cases instr with
  | basic i p hvar =>
    simp only [RegInstr.liftDenomLe, RegInstr.map_basic]
    congr 1
    exact Papers.arxiv_2609_18692.map_subtype_liftDenomLe p h
  | input i c =>
    simp [RegInstr.liftDenomLe]

private theorem RegInstr.isPassive_liftDenomLe {s N : ℕ} {o : Fin s} (instr : RegInstr ℚ s)
    (h : instr.CoeffsInDenomLe N) (hp : instr.IsPassive o) :
    (instr.liftDenomLe h).IsPassive o := by
  cases instr with
  | basic i p hvar =>
    rw [RegInstr.isPassive_basic] at hp
    rw [RegInstr.liftDenomLe, RegInstr.isPassive_basic]
    exact fun hm => hp (vars_liftDenomLe_subset p h hm)
  | input i c =>
    rw [RegInstr.liftDenomLe]
    exact RegInstr.isPassive_input o i (⟨c, h⟩ : DenomLe N)

/-- Lift a rational register program with `DenomLe N` coefficients to `RegProg (DenomLe N) s`. -/
noncomputable def RegProg.liftDenomLe {s N : ℕ} :
    (P : RegProg ℚ s) → P.CoeffsInDenomLe N → RegProg (DenomLe N) s
  | [], _ => []
  | instr :: P, h =>
    instr.liftDenomLe (h instr (List.mem_cons_self ..)) ::
      RegProg.liftDenomLe P (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem RegProg.map_subtype_liftDenomLe {s N : ℕ} (P : RegProg ℚ s)
    (h : P.CoeffsInDenomLe N) :
    (RegProg.liftDenomLe P h).map (DenomLe N).subtype = P := by
  induction P with
  | nil => simp [RegProg.liftDenomLe]
  | cons instr P ih =>
    simp only [RegProg.liftDenomLe, RegProg.map_cons]
    congr 1
    · exact RegInstr.map_subtype_liftDenomLe instr _
    · exact ih _

theorem RegProg.inputCount_liftDenomLe {s N : ℕ} (P : RegProg ℚ s)
    (h : P.CoeffsInDenomLe N) :
    (RegProg.liftDenomLe P h).inputCount = P.inputCount := by
  have hmap := RegProg.map_subtype_liftDenomLe P h
  have hc := congrArg RegProg.inputCount hmap
  simpa [RegProg.inputCount_map] using hc

theorem RegProg.isPassive_liftDenomLe {s N : ℕ} {o : Fin s} (P : RegProg ℚ s)
    (h : P.CoeffsInDenomLe N) (hp : P.IsPassive o) :
    (RegProg.liftDenomLe P h).IsPassive o := by
  induction P with
  | nil => intro i hi; simp [RegProg.liftDenomLe] at hi
  | cons instr P ih =>
    intro i hi
    simp only [RegProg.liftDenomLe, List.mem_cons] at hi
    rcases hi with rfl | hmem
    · exact RegInstr.isPassive_liftDenomLe instr _ (hp instr (List.mem_cons_self ..))
    · exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
        (fun j hj => hp j (List.mem_cons_of_mem _ hj)) i hmem

theorem liftDenomLe_clean {s N d : ℕ} {o : Fin s} {P : RegProg ℚ s}
    (hden : P.CoeffsInDenomLe N) (hclean : P.CleanlyComputesPoly o (Polynomial.X ^ d)) :
    (RegProg.liftDenomLe P hden).CleanlyComputesPoly o (Polynomial.X ^ d) := by
  let Plift : RegProg (DenomLe N) s := RegProg.liftDenomLe P hden
  let ψ : MvPolynomial (Fin s) (DenomLe N)[X] →+* MvPolynomial (Fin s) ℚ[X] :=
    MvPolynomial.map (Polynomial.mapRingHom (DenomLe N).subtype)
  have hψ_inj : Function.Injective ψ :=
    MvPolynomial.map_injective _ (Polynomial.map_injective _ Subtype.val_injective)
  have h1 := RegProg.evalA_map_poly (DenomLe N).subtype Plift
    (MvPolynomial.C Polynomial.X) (fun i => MvPolynomial.X i)
  dsimp only at h1
  have hx : ψ (MvPolynomial.C Polynomial.X) = (MvPolynomial.C Polynomial.X) := by simp [ψ]
  have hs : ψ ∘ (fun i : Fin s => MvPolynomial.X i) = fun i => MvPolynomial.X i := by
    ext i; simp [ψ]
  have hPlift_map : Plift.map (DenomLe N).subtype = P := RegProg.map_subtype_liftDenomLe P hden
  rw [hPlift_map, show MvPolynomial.map (Polynomial.mapRingHom (DenomLe N).subtype) = ψ from rfl,
    hx, hs] at h1
  rw [RegProg.cleanlyComputesPoly_iff]
  funext j
  apply hψ_inj
  have hj := congr_fun h1 j
  rw [← RegProg.evalPoly_def, Function.comp_apply, ← RegProg.evalPoly_def] at hj
  rw [← hj, hclean]
  by_cases hjo : j = o
  · subst hjo; simp [ψ]
  · simp [Function.update_of_ne hjo, ψ]

/-- Transport a rational register program with coefficients in `DenomLe N` that symbolically
cleanly computes `X^d` to any field `K` of characteristic `0` or `> N`. -/
theorem transport_denomLe_power {K : Type*} [Field K] {s N d : ℕ}
    (hchar : ringChar K = 0 ∨ N < ringChar K)
    {o : Fin s} {P : RegProg ℚ s}
    (hden : P.CoeffsInDenomLe N) (hpass : P.IsPassive o)
    (hclean : P.CleanlyComputesPoly o (Polynomial.X ^ d)) :
    InRPPassPoly K s P.inputCount (Polynomial.X ^ d) := by
  let Plift := RegProg.liftDenomLe P hden
  let φ : DenomLe N →+* K := denomLeToField hchar
  refine ⟨o, Plift.map φ, RegProg.isPassive_map φ (RegProg.isPassive_liftDenomLe P hden hpass),
    ?_, ?_⟩
  · rw [RegProg.inputCount_map, RegProg.inputCount_liftDenomLe]
  · simpa [Polynomial.map_pow, Polynomial.map_X] using (liftDenomLe_clean hden hclean).map φ

/-! ### Explicit 1-call `DenomLe (2*a + 1)` implementation of `exp(x δ)` -/

/-- Forward triangular basic-instruction sequence updating registers `m, …, 1` in reverse order. -/
private noncomputable def triFwdQ {a : ℕ} (ha : 1 ≤ a)
    (h : Fin a → MvPolynomial (Fin a) ℚ)
    (hvar : ∀ i : Fin a, ∀ j ∈ (h i).vars, j.1 < i.1) :
    ∀ k : ℕ, k + 1 ≤ a → RegProg ℚ a
  | 0, _ => []
  | k + 1, hk =>
    let idx : Fin a := ⟨k + 1, by omega⟩
    .basic idx (h idx) (fun hm => lt_irrefl _ (hvar idx idx hm)) ::
      triFwdQ ha h hvar k (by omega)

/-- Inverse triangular basic-instruction sequence updating registers `1, …, m` in forward order. -/
private noncomputable def triInvQ {a : ℕ} (ha : 1 ≤ a)
    (h : Fin a → MvPolynomial (Fin a) ℚ)
    (hvar : ∀ i : Fin a, ∀ j ∈ (h i).vars, j.1 < i.1) :
    ∀ k : ℕ, k + 1 ≤ a → RegProg ℚ a
  | 0, _ => []
  | k + 1, hk =>
    let idx : Fin a := ⟨k + 1, by omega⟩
    triInvQ ha h hvar k (by omega) ++
      [.basic idx (-(h idx)) (fun hm =>
        lt_irrefl _ (hvar idx idx (by simpa [MvPolynomial.vars_neg] using hm)))]

private theorem triFwdQ_inputCount {a : ℕ} (ha : 1 ≤ a)
    (h : Fin a → MvPolynomial (Fin a) ℚ)
    (hvar : ∀ i : Fin a, ∀ j ∈ (h i).vars, j.1 < i.1) (k : ℕ) (hk : k + 1 ≤ a) :
    (triFwdQ ha h hvar k hk).inputCount = 0 := by
  induction k with
  | zero => simp [triFwdQ]
  | succ k ih => simp [triFwdQ, ih (by omega)]

private theorem triInvQ_inputCount {a : ℕ} (ha : 1 ≤ a)
    (h : Fin a → MvPolynomial (Fin a) ℚ)
    (hvar : ∀ i : Fin a, ∀ j ∈ (h i).vars, j.1 < i.1) (k : ℕ) (hk : k + 1 ≤ a) :
    (triInvQ ha h hvar k hk).inputCount = 0 := by
  induction k with
  | zero => simp [triInvQ]
  | succ k ih => simp [triInvQ, ih (by omega)]

private theorem triFwdQ_denom {a N : ℕ} (ha : 1 ≤ a)
    (h : Fin a → MvPolynomial (Fin a) ℚ)
    (hvar : ∀ i : Fin a, ∀ j ∈ (h i).vars, j.1 < i.1)
    (hden : ∀ i : Fin a, CoeffsInDenomLe N (h i)) (k : ℕ) (hk : k + 1 ≤ a) :
    (triFwdQ ha h hvar k hk).CoeffsInDenomLe N := by
  induction k with
  | zero => intro instr hi; simp [triFwdQ] at hi
  | succ k ih =>
    intro instr hi
    simp only [triFwdQ, List.mem_cons] at hi
    rcases hi with rfl | hmem
    · exact hden ⟨k + 1, by omega⟩
    · exact ih (by omega) instr hmem

private theorem triInvQ_denom {a N : ℕ} (ha : 1 ≤ a)
    (h : Fin a → MvPolynomial (Fin a) ℚ)
    (hvar : ∀ i : Fin a, ∀ j ∈ (h i).vars, j.1 < i.1)
    (hden : ∀ i : Fin a, CoeffsInDenomLe N (h i)) (k : ℕ) (hk : k + 1 ≤ a) :
    (triInvQ ha h hvar k hk).CoeffsInDenomLe N := by
  induction k with
  | zero => intro instr hi; simp [triInvQ] at hi
  | succ k ih =>
    intro instr hi
    simp only [triInvQ, List.mem_append, List.mem_singleton] at hi
    rcases hi with hmem | rfl
    · exact ih (by omega) instr hmem
    · exact coeffsInDenomLe_neg (hden ⟨k + 1, by omega⟩)

private theorem triFwdQ_evalA {a : ℕ} (ha : 1 ≤ a) {A : Type*} [CommRing A] [Algebra ℚ A]
    (h : Fin a → MvPolynomial (Fin a) ℚ)
    (hvar : ∀ i : Fin a, ∀ j ∈ (h i).vars, j.1 < i.1)
    (k : ℕ) (hk : k + 1 ≤ a) (x : A) (s : Fin a → A) :
    (triFwdQ ha h hvar k hk).evalA x s =
      fun j => if 1 ≤ j.1 ∧ j.1 ≤ k then s j + MvPolynomial.aeval s (h j) else s j := by
  induction k generalizing s with
  | zero => funext j; rw [triFwdQ, RegProg.evalA_nil, ite_eq_right (by omega)]
  | succ k ih =>
    simp only [triFwdQ, RegProg.evalA_cons, RegInstr.evalA_basic]
    rw [ih (by omega)]
    funext j
    have hlt_eq : ∀ i : Fin a, i.1 ≤ k →
        MvPolynomial.aeval (Function.update s ⟨k + 1, by omega⟩
          (s ⟨k + 1, by omega⟩ + MvPolynomial.aeval s (h ⟨k + 1, by omega⟩))) (h i) =
        MvPolynomial.aeval s (h i) := by
      intro i hi
      apply RegInstr.aeval_eq_of_eq_on_vars_aux
      intro l hl
      have hli : l.1 < i.1 := hvar i l hl
      exact Function.update_of_ne (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
        _ _
    by_cases hjk : j.1 = k + 1
    · have hj : j = ⟨k + 1, by omega⟩ := Fin.ext hjk
      rw [hj]; simp
    · have hne : j ≠ ⟨k + 1, by omega⟩ := fun heq => hjk (congrArg Fin.val heq)
      rw [Function.update_of_ne hne]
      by_cases h1 : 1 ≤ j.1 ∧ j.1 ≤ k
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩, hlt_eq j h1.2]
      · have h2 : ¬(1 ≤ j.1 ∧ j.1 ≤ k + 1) := by omega
        rw [ite_eq_right h1, ite_eq_right h2]

private theorem triInvQ_triFwdQ_evalA {a : ℕ} (ha : 1 ≤ a) {A : Type*} [CommRing A] [Algebra ℚ A]
    (h : Fin a → MvPolynomial (Fin a) ℚ)
    (hvar : ∀ i : Fin a, ∀ j ∈ (h i).vars, j.1 < i.1)
    (k : ℕ) (hk : k + 1 ≤ a) (x : A) (s : Fin a → A) :
    (triInvQ ha h hvar k hk).evalA x
      (fun j => if 1 ≤ j.1 ∧ j.1 ≤ k then s j + MvPolynomial.aeval s (h j) else s j) = s := by
  induction k generalizing s with
  | zero => funext j; rw [triInvQ, RegProg.evalA_nil, ite_eq_right (by omega)]
  | succ k ih =>
    simp only [triInvQ, RegProg.evalA_append]
    let s' : Fin a → A :=
      Function.update s ⟨k + 1, by omega⟩
        (s ⟨k + 1, by omega⟩ + MvPolynomial.aeval s (h ⟨k + 1, by omega⟩))
    have hfun : (fun j : Fin a =>
        if 1 ≤ j.1 ∧ j.1 ≤ k + 1 then s j + MvPolynomial.aeval s (h j) else s j) =
      (fun j : Fin a =>
        if 1 ≤ j.1 ∧ j.1 ≤ k then s' j + MvPolynomial.aeval s' (h j) else s' j) := by
      funext j
      by_cases hjk : j.1 = k + 1
      · have hj : j = ⟨k + 1, by omega⟩ := Fin.ext hjk
        rw [hj]; simp [s']
      · have hne : j ≠ ⟨k + 1, by omega⟩ := fun heq => hjk (congrArg Fin.val heq)
        have hs'j : s' j = s j := Function.update_of_ne hne _ _
        by_cases h1 : 1 ≤ j.1 ∧ j.1 ≤ k
        · rw [ite_eq_left ⟨h1.1, by omega⟩, ite_eq_left h1, hs'j]
          congr 1
          apply RegInstr.aeval_eq_of_eq_on_vars_aux
          intro l hl
          have hli := hvar j l hl
          exact (Function.update_of_ne
            (fun heq => by have := congrArg Fin.val heq; simp at this; omega) _ _).symm
        · have h2 : ¬(1 ≤ j.1 ∧ j.1 ≤ k + 1) := by omega
          rw [ite_eq_right h2, ite_eq_right h1, hs'j]
    rw [hfun, ih (by omega) s']
    simp only [RegProg.evalA_cons, RegProg.evalA_nil, RegInstr.evalA_basic, map_neg]
    have haeval : MvPolynomial.aeval s' (h ⟨k + 1, by omega⟩) =
        MvPolynomial.aeval s (h ⟨k + 1, by omega⟩) := by
      apply RegInstr.aeval_eq_of_eq_on_vars_aux
      intro l hl
      have hli := hvar ⟨k + 1, by omega⟩ l hl
      exact Function.update_of_ne
        (fun heq => by have := congrArg Fin.val heq; simp at this; omega) _ _
    rw [haeval]
    funext j
    by_cases hjk : j = ⟨k + 1, by omega⟩
    · subst hjk; simp [s']
    · simp [s', Function.update_of_ne hjk]

/-- Explicit 1-call implementation of `exp(x δ)` with denominator control `DenomLe N` when `δ`
annihilates all variables at power `M` (`M ≤ N + 1`), preserves `CoeffsInDenomLe N`, and
satisfies `δ(X 0) = C c` with `c, c⁻¹ ∈ DenomLe N`. -/
private theorem one_call_denomLe {a N M : ℕ} (ha : 1 ≤ a) (hMN : M ≤ N + 1) (hM1 : 1 ≤ M)
    (δ : Derivation ℚ (MvPolynomial (Fin a) ℚ) (MvPolynomial (Fin a) ℚ))
    (hstri : IsStrictlyTriangular δ) (hln : IsLocallyNilpotent δ)
    (hpowM : ∀ i : Fin a, (δ.toLinearMap ^ M) (MvPolynomial.X i) = 0)
    (hδ_den : ∀ p : MvPolynomial (Fin a) ℚ, CoeffsInDenomLe N p → CoeffsInDenomLe N (δ p))
    {c : ℚ} (hc : c ≠ 0) (hc_den : c ∈ DenomLe N) (hcinv_den : c⁻¹ ∈ DenomLe N)
    (h0 : δ (MvPolynomial.X ⟨0, by omega⟩) = MvPolynomial.C c)
    (hwt : ∀ (k : ℕ) (hk : k + 1 < a), ∃ α : ℚ,
      δ (MvPolynomial.X ⟨k + 1, hk⟩) = α • MvPolynomial.X ⟨k, by omega⟩) :
    ∃ P : RegProg ℚ a,
      P.inputCount = 1 ∧
      P.CoeffsInDenomLe N ∧
      (∀ instr ∈ P, match instr with
        | .basic i p _ => ∀ d ∈ p.support, wtDeg d = i.1 + 1
        | .input i _ => i = ⟨0, ha⟩) ∧
      ∀ i : Fin a, P.evalPoly i = expDerivMvPoly δ hln (MvPolynomial.X i) := by
  let z0 : Fin a := ⟨0, by omega⟩
  let t0 : MvPolynomial (Fin a) ℚ := -(c⁻¹) • MvPolynomial.X z0
  have hdt0 : δ t0 = -1 := by
    change δ (-(c⁻¹) • MvPolynomial.X z0) = -1
    rw [δ.map_smul, h0, MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul,
      neg_mul, inv_mul_cancel₀ hc, map_neg, map_one]
  let V : Fin a → MvPolynomial (Fin a) ℚ := fun i =>
    if i.1 = 0 then MvPolynomial.X z0
    else ∑ n ∈ Finset.range M,
      ((n.factorial : ℚ)⁻¹) • (t0 ^ n * (δ.toLinearMap ^ n) (MvPolynomial.X i))
  let h : Fin a → MvPolynomial (Fin a) ℚ := fun i =>
    if i.1 = 0 then 0
    else ∑ n ∈ Finset.Ico 1 M,
      ((n.factorial : ℚ)⁻¹) • (t0 ^ n * (δ.toLinearMap ^ n) (MvPolynomial.X i))
  have hV_eq : ∀ i : Fin a, 1 ≤ i.1 → V i = MvPolynomial.X i + h i := by
    intro i hi
    have hne : i.1 ≠ 0 := by omega
    simp only [V, h, hne, ↓reduceIte]
    rw [← Finset.sum_range_add_sum_Ico _ hM1]; simp
  have hvars_t0 : ∀ j ∈ t0.vars, j.1 = 0 := by
    intro j hj
    have h1 : t0 = MvPolynomial.C (-(c⁻¹)) * MvPolynomial.X z0 := by
      simp [t0, MvPolynomial.smul_eq_C_mul]
    rw [h1] at hj
    have h2 := MvPolynomial.vars_mul _ _ hj
    simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
      Finset.mem_singleton] at h2
    simp [h2, z0]
  have hvar : ∀ i : Fin a, ∀ j ∈ (h i).vars, j.1 < i.1 := by
    intro i j hj
    by_cases hi0 : i.1 = 0
    · simp only [h, hi0, ↓reduceIte, MvPolynomial.vars_0, Finset.notMem_empty] at hj
    · simp only [h, hi0, ↓reduceIte] at hj
      rcases Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hj) with ⟨n, hn, hjn⟩
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      rw [MvPolynomial.smul_eq_C_mul] at hjn
      have hjn' := MvPolynomial.vars_mul _ _ hjn
      simp only [MvPolynomial.vars_C, Finset.empty_union] at hjn'
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hjn') with ha' | hb'
      · have h0j := hvars_t0 j (MvPolynomial.vars_pow _ _ ha'); omega
      · exact vars_derivation_pow_lt hstri hn1 j hb'
  have hdV : ∀ i : Fin a, 1 ≤ i.1 → δ (V i) = 0 := by
    intro i hi
    have hne : i.1 ≠ 0 := by omega
    simp only [V, hne, ↓reduceIte, map_sum]
    have hterm : ∀ n : ℕ,
        δ (((n.factorial : ℚ)⁻¹) • (t0 ^ n * (δ.toLinearMap ^ n) (MvPolynomial.X i))) =
        ((n.factorial : ℚ)⁻¹) • (t0 ^ n * (δ.toLinearMap ^ (n + 1)) (MvPolynomial.X i)) -
        (if n = 0 then 0 else
          (((n - 1).factorial : ℚ)⁻¹) •
            (t0 ^ (n - 1) * (δ.toLinearMap ^ n) (MvPolynomial.X i))) := by
      intro n
      have hsucc_d : δ ((δ.toLinearMap ^ n) (MvPolynomial.X i)) =
          (δ.toLinearMap ^ (n + 1)) (MvPolynomial.X i) := by
        rw [pow_succ', mul_apply_eq_comp]; rfl
      rw [δ.map_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        Derivation.leibniz_pow, hdt0, hsucc_d]
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [smul_add, sub_eq_add_neg]
        congr 1
        have hfac : ((n + 1).factorial : ℚ)⁻¹ * ((n + 1 : ℕ) : ℚ) = (n.factorial : ℚ)⁻¹ := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
          have hne' : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          field_simp [hne']
        rw [smul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, mul_neg, mul_one, smul_neg, mul_neg,
          smul_neg, mul_smul_comm, smul_smul, hfac, mul_comm]
    rw [Finset.sum_congr rfl fun n _ => hterm n]
    let seq : ℕ → MvPolynomial (Fin a) ℚ := fun n =>
      if n = 0 then 0
      else (((n - 1).factorial : ℚ)⁻¹) • (t0 ^ (n - 1) * (δ.toLinearMap ^ n) (MvPolynomial.X i))
    have htele :
        ∑ n ∈ Finset.range M,
          (((n.factorial : ℚ)⁻¹) • (t0 ^ n * (δ.toLinearMap ^ (n + 1)) (MvPolynomial.X i)) -
            (if n = 0 then 0 else
              (((n - 1).factorial : ℚ)⁻¹) •
                (t0 ^ (n - 1) * (δ.toLinearMap ^ n) (MvPolynomial.X i)))) =
        ∑ n ∈ Finset.range M, (seq (n + 1) - seq n) := by
      refine Finset.sum_congr rfl fun n _ => ?_; simp [seq]
    rw [htele, Finset.sum_range_sub seq M]
    have hM0 : M ≠ 0 := by omega
    simp [seq, hM0, hpowM i]
  have hden_h : ∀ i : Fin a, CoeffsInDenomLe N (h i) := by
    have ht0_den : CoeffsInDenomLe N t0 :=
      coeffsInDenomLe_smul (Subring.neg_mem _ hcinv_den) (coeffsInDenomLe_X N z0)
    have hpow_den : ∀ (i : Fin a) (n : ℕ),
        CoeffsInDenomLe N ((δ.toLinearMap ^ n) (MvPolynomial.X i)) := by
      intro i n
      induction n with
      | zero => simpa using coeffsInDenomLe_X N i
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hδ_den _ ih
    have hfac_inv : ∀ n ≤ N, ((n.factorial : ℚ)⁻¹) ∈ DenomLe N := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
        exact Subring.mul_mem _ (natCast_inv_mem_denomLe (by omega)) (ih (by omega))
    intro i
    by_cases hi0 : i.1 = 0
    · simp only [h, hi0, ↓reduceIte]; exact coeffsInDenomLe_zero N
    · simp only [h, hi0, ↓reduceIte]
      refine coeffsInDenomLe_sum _ fun n hn => ?_
      have hnM : n < M := (Finset.mem_Ico.mp hn).2
      exact coeffsInDenomLe_smul (hfac_inv n (by omega))
        (coeffsInDenomLe_mul (coeffsInDenomLe_pow ht0_den n) (hpow_den i n))
  let PiFwd : RegProg ℚ a := triFwdQ ha h hvar (a - 1) (by omega)
  let PiInv : RegProg ℚ a := triInvQ ha h hvar (a - 1) (by omega)
  let P : RegProg ℚ a := PiFwd ++ [RegInstr.input z0 c] ++ PiInv
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · simp [P, PiFwd, PiInv, triFwdQ_inputCount, triInvQ_inputCount]
  · intro instr hmem
    simp only [P, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (h1 | rfl) | h2
    · exact triFwdQ_denom ha h hvar hden_h (a - 1) (by omega) instr h1
    · exact hc_den
    · exact triInvQ_denom ha h hvar hden_h (a - 1) (by omega) instr h2
  · have hpow_wt : ∀ (n : ℕ) (i : Fin a) (d : Fin a →₀ ℕ),
        d ∈ ((δ.toLinearMap ^ n) (MvPolynomial.X i)).support → wtDeg d + n = i.1 + 1 := by
      intro n
      induction n with
      | zero =>
        intro i d hd; simp only [pow_zero, one_apply_eq_self, MvPolynomial.support_X,
          Finset.mem_singleton] at hd; subst hd; simp [wtDeg_single]
      | succ n ih =>
        intro i d hd
        rw [pow_succ, mul_apply_eq_comp] at hd
        change d ∈ ((δ.toLinearMap ^ n) (δ (MvPolynomial.X i))).support at hd
        cases hi : i.1 with
        | zero =>
          rw [show i = z0 from Fin.ext hi, h0] at hd
          cases n with
          | zero =>
            simp only [pow_zero, one_apply_eq_self] at hd
            have hne := MvPolynomial.mem_support_iff.mp hd
            rw [MvPolynomial.coeff_C] at hne; split_ifs at hne with h0d
            · subst h0d; simp [wtDeg_def]
            · exact absurd rfl hne
          | succ n =>
            rw [pow_succ, mul_apply_eq_comp] at hd
            change d ∈ ((δ.toLinearMap ^ n) (δ (MvPolynomial.C c))).support at hd
            simp [MvPolynomial.derivation_C] at hd
        | succ k =>
          obtain ⟨α, hα⟩ := hwt k (by omega)
          rw [show i = ⟨k + 1, by omega⟩ from Fin.ext hi, hα, map_smul] at hd
          have hih := ih ⟨k, by omega⟩ d (MvPolynomial.support_smul hd)
          dsimp only at hih; omega
    have hh_wt : ∀ (i : Fin a) (d : Fin a →₀ ℕ), d ∈ (h i).support → wtDeg d = i.1 + 1 := by
      intro i d hd
      by_cases hi0 : i.1 = 0
      · simp [h, hi0] at hd
      · simp only [h, hi0, ↓reduceIte] at hd
        have hne := MvPolynomial.mem_support_iff.mp hd
        rw [MvPolynomial.coeff_sum] at hne
        obtain ⟨n, hn, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have hmem := MvPolynomial.support_smul (MvPolynomial.mem_support_iff.mpr hne')
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmem) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
        have hd1 : wtDeg d₁ = n := by
          rw [show t0 ^ n = (-(c⁻¹)) ^ n • (MvPolynomial.X z0) ^ n by rw [← smul_pow]] at hd₁
          have h1 := MvPolynomial.support_smul hd₁
          rw [MvPolynomial.X_pow_eq_monomial] at h1
          have h2 := MvPolynomial.mem_support_iff.mp h1
          rw [MvPolynomial.coeff_monomial] at h2; split_ifs at h2 with heq
          · subst heq; simp [wtDeg_single, z0]
          · exact absurd rfl h2
        have hd2 := hpow_wt n i d₂ hd₂
        rw [wtDeg_add]; omega
    have hfwd_wt : ∀ (k : ℕ) (hk : k + 1 ≤ a) (instr : RegInstr ℚ a),
        instr ∈ triFwdQ ha h hvar k hk → match instr with
          | .basic i p _ => ∀ d ∈ p.support, wtDeg d = i.1 + 1
          | .input i _ => i = z0 := by
      intro k; induction k with
      | zero => intro _ _ hi; simp [triFwdQ] at hi
      | succ k ih =>
        intro hk instr hi; simp only [triFwdQ, List.mem_cons] at hi
        rcases hi with rfl | hm
        · exact hh_wt ⟨k + 1, by omega⟩
        · exact ih (by omega) instr hm
    have hinv_wt : ∀ (k : ℕ) (hk : k + 1 ≤ a) (instr : RegInstr ℚ a),
        instr ∈ triInvQ ha h hvar k hk → match instr with
          | .basic i p _ => ∀ d ∈ p.support, wtDeg d = i.1 + 1
          | .input i _ => i = z0 := by
      intro k; induction k with
      | zero => intro _ _ hi; simp [triInvQ] at hi
      | succ k ih =>
        intro hk instr hi; simp only [triInvQ, List.mem_append, List.mem_singleton] at hi
        rcases hi with hm | rfl
        · exact ih (by omega) instr hm
        · intro d hd; rw [MvPolynomial.support_neg] at hd; exact hh_wt ⟨k + 1, by omega⟩ d hd
    intro instr hmem
    simp only [P, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (h1 | rfl) | h2
    · exact hfwd_wt (a - 1) (by omega) instr h1
    · rfl
    · exact hinv_wt (a - 1) (by omega) instr h2
  · let E : Fin a → MvPolynomial (Fin a) ℚ[X] :=
      fun i => expDerivMvPoly δ hln (MvPolynomial.X i)
    have hPiE : PiFwd.evalA (MvPolynomial.C Polynomial.X) E =
        (PiFwd ++ [RegInstr.input z0 c]).evalPoly := by
      rw [RegProg.evalPoly_def, RegProg.evalA_append]
      simp only [PiFwd, triFwdQ_evalA, RegProg.evalA_cons, RegProg.evalA_nil, RegInstr.evalA_input]
      funext i
      by_cases hi0 : i.1 = 0
      · have hi : i = z0 := Fin.ext hi0
        rw [hi]
        simp only [z0, nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte,
          Function.update_self, E]
        rw [expDerivMvPoly_of_deriv_eq_C δ hln h0, MvPolynomial.map_X]
        congr 1
        rw [show algebraMap ℚ (MvPolynomial (Fin a) ℚ[X]) c =
          MvPolynomial.C (Polynomial.C c) from rfl, ← MvPolynomial.C_mul]
      · have hi1 : 1 ≤ i.1 := by omega
        have him : i.1 ≤ a - 1 := by omega
        have hne : i ≠ z0 := fun heq => hi0 (congrArg Fin.val heq)
        rw [ite_eq_left ⟨hi1, him⟩, Function.update_of_ne hne, ite_eq_left ⟨hi1, him⟩]
        have hLHS : E i + MvPolynomial.aeval E (h i) = expDerivMvPoly δ hln (V i) := by
          rw [hV_eq i hi1, expDerivMvPoly_add, expDerivMvPoly_eq_aeval δ hln (h i)]
        rw [hLHS, expDerivMvPoly_of_deriv_eq_zero δ hln (hdV i hi1), hV_eq i hi1, map_add,
          MvPolynomial.map_X]
        congr 1
        have hmap : MvPolynomial.aeval (fun j : Fin a =>
            (MvPolynomial.X j : MvPolynomial (Fin a) ℚ[X])) (h i) =
            MvPolynomial.map Polynomial.C (h i) := by
          induction h i using MvPolynomial.induction_on with
          | C r => simp
          | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
          | mul_X p₁ j ih => simp [ih]
        exact hmap.symm
    have hfinal : P.evalPoly = E := by
      have h1 : PiInv.evalA (MvPolynomial.C Polynomial.X)
          (PiFwd.evalA (MvPolynomial.C Polynomial.X) E) = E := by
        simpa [PiFwd, PiInv, triFwdQ_evalA] using triInvQ_triFwdQ_evalA ha h hvar (a - 1)
          (by omega) (MvPolynomial.C Polynomial.X) E
      rw [← h1, hPiE, ← RegProg.evalPoly_append]
    intro i; exact congr_fun hfinal i

/-! ### Properties of `B`, `A/2`, `-D` for the four-call rational program -/

private theorem deriv_preserves_denomLe {a N : ℕ}
    (δ : Derivation ℚ (MvPolynomial (Fin a) ℚ) (MvPolynomial (Fin a) ℚ))
    (hgen : ∀ i : Fin a, CoeffsInDenomLe N (δ (MvPolynomial.X i)))
    (p : MvPolynomial (Fin a) ℚ) (hp : CoeffsInDenomLe N p) :
    CoeffsInDenomLe N (δ p) := by
  have hmon : ∀ d : Fin a →₀ ℕ, CoeffsInDenomLe N (δ (MvPolynomial.monomial d (1 : ℚ))) := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero =>
      rw [show MvPolynomial.monomial (0 : Fin a →₀ ℕ) (1 : ℚ) = 1 by simp, δ.map_one_eq_zero]
      exact coeffsInDenomLe_zero N
    | add d₁ d₂ ih₁ ih₂ =>
      rw [show MvPolynomial.monomial (d₁ + d₂) (1 : ℚ) =
        MvPolynomial.monomial d₁ (1 : ℚ) * MvPolynomial.monomial d₂ (1 : ℚ) by
          rw [MvPolynomial.monomial_mul_monomial, mul_one], δ.leibniz, smul_eq_mul, smul_eq_mul]
      have hmd : ∀ e : Fin a →₀ ℕ, CoeffsInDenomLe N (MvPolynomial.monomial e (1 : ℚ)) := by
        intro e
        rw [MvPolynomial.monomial_eq, map_one, one_mul]
        refine Finset.prod_induction _ (CoeffsInDenomLe N) (fun _ _ h₁ h₂ =>
          coeffsInDenomLe_mul h₁ h₂) (coeffsInDenomLe_one N) (fun i _ =>
          coeffsInDenomLe_pow (coeffsInDenomLe_X N i) _)
      exact coeffsInDenomLe_add (coeffsInDenomLe_mul (hmd d₁) ih₂)
        (coeffsInDenomLe_mul (hmd d₂) ih₁)
    | single i n =>
      rw [MvPolynomial.X_pow_eq_monomial.symm, Derivation.leibniz_pow, smul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℚ]
      exact coeffsInDenomLe_smul (natCast_mem_denomLe N n)
        (coeffsInDenomLe_mul (coeffsInDenomLe_pow (coeffsInDenomLe_X N i) _) (hgen i))
  rw [p.as_sum, map_sum]
  refine coeffsInDenomLe_sum _ fun d _ => ?_
  rw [show MvPolynomial.monomial d (p.coeff d) = p.coeff d • MvPolynomial.monomial d (1 : ℚ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], δ.map_smul]
  have hcd : p.coeff d ∈ DenomLe N := by
    have hmap := congrArg (fun q : MvPolynomial (Fin a) ℚ => q.coeff d)
      (map_subtype_liftDenomLe p hp)
    rw [MvPolynomial.coeff_map] at hmap
    rw [← hmap]
    exact ((liftDenomLe p hp).coeff d).2
  exact coeffsInDenomLe_smul hcd (hmon d)

private theorem linear_deriv_pow_X_eq_zero {a : ℕ} (ha : 1 ≤ a) (α : ℚ)
    (δ : Derivation ℚ (MvPolynomial (Fin a) ℚ) (MvPolynomial (Fin a) ℚ))
    (h0 : ∃ c : ℚ, δ (MvPolynomial.X ⟨0, by omega⟩) = MvPolynomial.C c)
    (hsucc : ∀ (k : ℕ) (hk : k + 1 < a),
      δ (MvPolynomial.X ⟨k + 1, hk⟩) = (α * ((a - (k + 1) : ℕ) : ℚ)) •
        MvPolynomial.X ⟨k, by omega⟩) :
    ∀ i : Fin a, (δ.toLinearMap ^ (a + 1)) (MvPolynomial.X i) = 0 := by
  have hstep : ∀ k : ℕ, (hk : k < a) →
      (δ.toLinearMap ^ (k + 2)) (MvPolynomial.X ⟨k, hk⟩) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rcases h0 with ⟨c, hc⟩
      rw [show (0 + 2 : ℕ) = 1 + 1 from rfl, pow_succ, mul_apply_eq_comp]
      change δ (δ (MvPolynomial.X ⟨0, hk⟩)) = 0
      rw [hc, MvPolynomial.derivation_C]
    | succ k ih =>
      intro hk
      rw [show k + 1 + 2 = (k + 2) + 1 from by omega, pow_succ, mul_apply_eq_comp]
      change (δ.toLinearMap ^ (k + 2)) (δ (MvPolynomial.X ⟨k + 1, hk⟩)) = 0
      rw [hsucc k hk, map_smul, ih (by omega), smul_zero]
  intro i
  exact derivation_pow_eq_zero_of_le δ (hstep i.1 i.2) (by omega)

private theorem expDerivMvEnd_comp_neg {a : ℕ}
    (δ : Derivation ℚ (MvPolynomial (Fin a) ℚ) (MvPolynomial (Fin a) ℚ))
    (hln : IsLocallyNilpotent δ) (hln' : IsLocallyNilpotent (-δ)) :
    (expDerivMvEnd ℚ δ hln).comp (expDerivMvEnd ℚ (-δ) hln') =
      AlgHom.id ℚ[X] (MvPolynomial (Fin a) ℚ[X]) := by
  have hneg_pow : ∀ (n : ℕ) (p : MvPolynomial (Fin a) ℚ),
      ((-δ).toLinearMap ^ n) p = ((-1 : ℚ) ^ n) • ((δ.toLinearMap ^ n) p) := by
    intro n
    induction n with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      rw [pow_succ' (-δ).toLinearMap, mul_apply_eq_comp, pow_succ' δ.toLinearMap,
        mul_apply_eq_comp]
      change (-δ).toLinearMap (((-δ).toLinearMap ^ n) p) =
        ((-1 : ℚ) ^ (n + 1)) • (δ ((δ.toLinearMap ^ n) p))
      rw [ih p, LinearMap.map_smul, pow_succ', mul_smul]
      change ((-1 : ℚ) ^ n) • (-δ ((δ.toLinearMap ^ n) p)) =
        (-1 : ℚ) • (((-1 : ℚ) ^ n) • (δ ((δ.toLinearMap ^ n) p)))
      rw [smul_neg, neg_one_smul]
  apply MvPolynomial.algHom_ext; intro j
  simp only [AlgHom.comp_apply, AlgHom.id_apply]
  have hX1 : expDerivMvEnd ℚ (-δ) hln' (MvPolynomial.X j) =
      expDerivMvPoly (-δ) hln' (MvPolynomial.X j) := by
    simpa using expDerivMvEnd_map_C ℚ (-δ) hln' (MvPolynomial.X j)
  rw [hX1]
  obtain ⟨N, hN⟩ := hln (MvPolynomial.X j)
  have hN' : ((-δ).toLinearMap ^ N) (MvPolynomial.X j) = 0 := by
    rw [hneg_pow, hN, smul_zero]
  rw [expDerivMvPoly_eq_sum (-δ) hln' hN', map_sum]
  have hinner : ∀ n ∈ Finset.range N,
      expDerivMvEnd ℚ δ hln
        (MvPolynomial.C (Polynomial.monomial n ((n.factorial : ℚ)⁻¹)) *
          MvPolynomial.map Polynomial.C (((-δ).toLinearMap ^ n) (MvPolynomial.X j))) =
      ∑ m ∈ Finset.range N,
        MvPolynomial.C (Polynomial.monomial (n + m)
          (((n.factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) *
        MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ (n + m)) (MvPolynomial.X j)) := by
    intro n _
    have hcomm_n : expDerivMvEnd ℚ δ hln
        (MvPolynomial.C (Polynomial.monomial n ((n.factorial : ℚ)⁻¹))) =
        MvPolynomial.C (Polynomial.monomial n ((n.factorial : ℚ)⁻¹)) :=
      (expDerivMvEnd ℚ δ hln).commutes (Polynomial.monomial n ((n.factorial : ℚ)⁻¹))
    rw [map_mul, hcomm_n, expDerivMvEnd_map_C, hneg_pow]
    have hNm : (δ.toLinearMap ^ N) (((-1 : ℚ) ^ n) • (δ.toLinearMap ^ n) (MvPolynomial.X j)) =
        0 := by
      rw [map_smul, ← mul_apply_eq_comp, ← pow_add, add_comm]
      rw [derivation_pow_eq_zero_of_le δ hN (Nat.le_add_left N n), smul_zero]
    rw [expDerivMvPoly_eq_sum δ hln hNm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, ← mul_apply_eq_comp, ← pow_add, add_comm m n,
      MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
    have hCmul : MvPolynomial.C (Polynomial.monomial n ((n.factorial : ℚ)⁻¹)) *
        (MvPolynomial.C (Polynomial.monomial m ((m.factorial : ℚ)⁻¹)) *
          (MvPolynomial.C (Polynomial.C ((-1 : ℚ) ^ n)) *
            MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ (n + m)) (MvPolynomial.X j)))) =
        MvPolynomial.C (Polynomial.monomial (n + m)
          (((n.factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) *
        MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ (n + m)) (MvPolynomial.X j)) := by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      rw [Polynomial.monomial_mul_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul]
      ring
    exact hCmul
  rw [Finset.sum_congr rfl hinner]
  have hreidx :
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        MvPolynomial.C (Polynomial.monomial (n + m)
          (((n.factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) *
        MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ (n + m)) (MvPolynomial.X j)) =
      ∑ k ∈ Finset.range N,
        (∑ n ∈ Finset.range (k + 1),
          MvPolynomial.C (Polynomial.monomial k
            (((n.factorial : ℚ)⁻¹ * ((k - n).factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n))) *
        MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ k) (MvPolynomial.X j)) := by
    have hsplit : ∀ n ∈ Finset.range N,
        ∑ m ∈ Finset.range N,
          MvPolynomial.C (Polynomial.monomial (n + m)
            (((n.factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) *
          MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ (n + m)) (MvPolynomial.X j)) =
        ∑ k ∈ Finset.Ico n N,
          MvPolynomial.C (Polynomial.monomial k
            (((n.factorial : ℚ)⁻¹ * ((k - n).factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) *
          MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ k) (MvPolynomial.X j)) := by
      intro n hn
      have hnN : n < N := Finset.mem_range.mp hn
      have htrunc : ∑ m ∈ Finset.range N,
          MvPolynomial.C (Polynomial.monomial (n + m)
            (((n.factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) *
          MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ (n + m)) (MvPolynomial.X j)) =
          ∑ m ∈ Finset.range (N - n),
          MvPolynomial.C (Polynomial.monomial (n + m)
            (((n.factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) *
          MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ (n + m)) (MvPolynomial.X j)) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hmn => ?_
        have hge : N ≤ n + m := by
          simp only [Finset.mem_range, not_lt] at hmn; omega
        rw [derivation_pow_eq_zero_of_le δ hN hge, map_zero, mul_zero]
      rw [htrunc]
      refine Finset.sum_bij (fun m _ => n + m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Ico]; omega
      · intro m₁ _ m₂ _ h; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk
        exact ⟨k - n, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _; simp
    rw [Finset.sum_congr rfl hsplit]
    have hswap :
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.Ico n N,
          MvPolynomial.C (Polynomial.monomial k
            (((n.factorial : ℚ)⁻¹ * ((k - n).factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) *
          MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ k) (MvPolynomial.X j)) =
        ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range (k + 1),
          MvPolynomial.C (Polynomial.monomial k
            (((n.factorial : ℚ)⁻¹ * ((k - n).factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) *
          MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ k) (MvPolynomial.X j)) := by
      have h1 : ∀ n ∈ Finset.range N,
          ∑ k ∈ Finset.Ico n N,
            MvPolynomial.C (Polynomial.monomial k
              (((n.factorial : ℚ)⁻¹ * ((k - n).factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) *
            MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ k) (MvPolynomial.X j)) =
          ∑ k ∈ Finset.range N, if n ≤ k then
            MvPolynomial.C (Polynomial.monomial k
              (((n.factorial : ℚ)⁻¹ * ((k - n).factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) *
            MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ k) (MvPolynomial.X j)) else 0 := by
        intro n _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k < N := Finset.mem_range.mp hk
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  rw [hreidx]
  have hvan_k : ∀ k ∈ Finset.range N, k ≠ 0 →
      (∑ n ∈ Finset.range (k + 1),
        (MvPolynomial.C (Polynomial.monomial k
          (((n.factorial : ℚ)⁻¹ * ((k - n).factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) :
            MvPolynomial (Fin a) ℚ[X])) = 0 := by
    intro k _ hk0
    have hcoef : ∑ n ∈ Finset.range (k + 1),
        ((n.factorial : ℚ)⁻¹ * ((k - n).factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n = 0 := by
      have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmul : (k.factorial : ℚ) * (∑ n ∈ Finset.range (k + 1),
          ((n.factorial : ℚ)⁻¹ * ((k - n).factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n) =
          ((-1 : ℚ) + 1) ^ k := by
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hch := Nat.choose_mul_factorial_mul_factorial hnk
        have hchQ : (k.choose n : ℚ) * (n.factorial : ℚ) * ((k - n).factorial : ℚ) =
            (k.factorial : ℚ) := by exact_mod_cast hch
        have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hkn_ne : ((k - n).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - n))
        rw [one_pow, mul_one, ← hchQ]
        field_simp [hn_ne, hkn_ne]
      rw [neg_add_cancel, zero_pow hk0] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hfac_ne
    have hsum_mon : ∑ n ∈ Finset.range (k + 1),
        (MvPolynomial.C (Polynomial.monomial k
          (((n.factorial : ℚ)⁻¹ * ((k - n).factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) :
            MvPolynomial (Fin a) ℚ[X]) =
        MvPolynomial.C (Polynomial.monomial k (∑ n ∈ Finset.range (k + 1),
          ((n.factorial : ℚ)⁻¹ * ((k - n).factorial : ℚ)⁻¹) * (-1 : ℚ) ^ n)) := by
      rw [← map_sum]
      congr 1
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, ← Finset.sum_mul, map_sum]
    rw [hsum_mon, hcoef, Polynomial.monomial_zero_right, map_zero]
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp only [pow_zero, one_apply_eq_self] at hN
    exact absurd hN (MvPolynomial.X_ne_zero j)
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0; rw [hvan_k k hk hk0, zero_mul]
    · intro h0; exact absurd (Finset.mem_range.mpr hNpos) h0

private theorem evalA_eq_algHom_comp {s : ℕ} (P : RegProg ℚ s)
    (e : MvPolynomial (Fin s) ℚ[X] →ₐ[ℚ[X]] MvPolynomial (Fin s) ℚ[X])
    (st : Fin s → MvPolynomial (Fin s) ℚ[X])
    (hP : ∀ j : Fin s, P.evalPoly j = e (MvPolynomial.X j)) :
    P.evalA (MvPolynomial.C Polynomial.X) st =
      fun j => MvPolynomial.aeval (R := ℚ[X]) st (e (MvPolynomial.X j)) := by
  rw [RegProg.evalA_eq_evalPoly]
  funext j
  rw [hP j]
  have h1 : MvPolynomial.eval₂Hom (Polynomial.aeval (MvPolynomial.C Polynomial.X :
      MvPolynomial (Fin s) ℚ[X])).toRingHom st =
      (MvPolynomial.aeval (R := ℚ[X]) st).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp only [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_C]
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X]
        change MvPolynomial.C (Polynomial.C c) * MvPolynomial.C Polynomial.X ^ n =
          MvPolynomial.C (Polynomial.C c * Polynomial.X ^ n)
        rw [map_mul, map_pow]
    · intro k; simp
  exact RingHom.congr_fun h1 (e (MvPolynomial.X j))

private theorem aeval_end_comp {s : ℕ}
    (e₁ e₂ : MvPolynomial (Fin s) ℚ[X] →ₐ[ℚ[X]] MvPolynomial (Fin s) ℚ[X]) :
    (fun j : Fin s => MvPolynomial.aeval (fun k => e₁ (MvPolynomial.X k)) (e₂ (MvPolynomial.X j)))
      = fun j => (e₁.comp e₂) (MvPolynomial.X j) := by
  funext j
  have h : MvPolynomial.aeval (fun k => e₁ (MvPolynomial.X k)) = e₁ := by
    apply MvPolynomial.algHom_ext; intro k; simp
  rw [h]; rfl

/-! ### **Theorem 2.3** (`thm:uniform-four-call-power`): Uniform four-call powering -/

/-- Explicit four-call passive rational register program on `r = a + 1` registers (`r ≥ 3`)
with coefficients in `DenomLe (2 * r - 1)` symbolically computing `X ^ (2 * r - 1)`, together
with the weight-homogeneity structure of every instruction. -/
theorem four_call_rat_exists {a : ℕ} (ha : 2 ≤ a) :
    ∃ P : RegProg ℚ (a + 1),
      P.IsPassive (Fin.last a) ∧
      P.inputCount = 4 ∧
      P.CoeffsInDenomLe (2 * a + 1) ∧
      (∀ instr ∈ P, match instr with
        | .basic i p _ =>
            Fin.last a ∉ p.vars ∧
            (∀ j : Fin a, i = Fin.castSucc j →
              ∀ d ∈ p.support, ∑ k : Fin a, (k.1 + 1) * d (Fin.castSucc k) = j.1 + 1) ∧
            (i = Fin.last a →
              ∃ q : MvPolynomial (Fin a) ℚ, p = MvPolynomial.rename Fin.castSucc q ∧
                (q = -(centeredEquiv ℚ a (by omega)).symm (Phi_sol ℚ a (by omega)) ∨
                 q = (centeredEquiv ℚ a (by omega)).symm (Phi_sol ℚ a (by omega)) -
                   (centeredEquiv ℚ a (by omega)).symm (Psi_sol ℚ a (by omega)) ∨
                 q = (centeredEquiv ℚ a (by omega)).symm (Psi_sol ℚ a (by omega)) -
                   (centeredEquiv ℚ a (by omega)).symm (Phi_sol ℚ a (by omega)) ∨
                 q = (centeredEquiv ℚ a (by omega)).symm (Phi_sol ℚ a (by omega))))
        | .input i _ => i = Fin.castSucc ⟨0, by omega⟩) ∧
      P.CleanlyComputesPoly (Fin.last a) (Polynomial.X ^ (2 * a + 1)) := by
  have ha1 : 1 ≤ a := by omega
  obtain ⟨hBs, hBln, hAs, hAln, hNs, hNln, hB0, hA0, hN0, hBne, hAne, hNne⟩ :=
    prop_triangularity ℚ ha
  have hB_succ : ∀ (k : ℕ) (hk : k + 1 < a),
      B_deriv ℚ a (MvPolynomial.X ⟨k + 1, hk⟩) =
        ((-1) * ((a - (k + 1) : ℕ) : ℚ)) • MvPolynomial.X ⟨k, by omega⟩ := fun k hk => by
    rw [B_deriv_X_succ ℚ hk, MvPolynomial.smul_eq_C_mul]; congr 1; simp
  have hA_succ : ∀ (k : ℕ) (hk : k + 1 < a),
      Ahalf_deriv ℚ a (MvPolynomial.X ⟨k + 1, hk⟩) =
        (1 * ((a - (k + 1) : ℕ) : ℚ)) • MvPolynomial.X ⟨k, by omega⟩ := fun k hk => by
    rw [Ahalf_deriv_apply, A_deriv_apply, L_deriv_X_of_ne_zero ℚ (Nat.succ_ne_zero k),
      B_deriv_X_succ ℚ hk, zero_sub, smul_neg, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    rw [← mul_assoc, ← mul_assoc, ← neg_mul, ← map_mul, ← map_mul, ← map_neg]
    congr 2; ring
  have hN_succ : ∀ (k : ℕ) (hk : k + 1 < a),
      negD_deriv ℚ a (MvPolynomial.X ⟨k + 1, hk⟩) =
        ((-1) * ((a - (k + 1) : ℕ) : ℚ)) • MvPolynomial.X ⟨k, by omega⟩ := fun k hk => by
    rw [negD_deriv_eq]
    change -(D_deriv ℚ a (MvPolynomial.X ⟨k + 1, hk⟩)) = _
    rw [D_deriv_apply, L_deriv_X_of_ne_zero ℚ (Nat.succ_ne_zero k), B_deriv_X_succ ℚ hk,
      zero_sub, neg_neg, MvPolynomial.smul_eq_C_mul]
    congr 1; simp
  have hB_pow : ∀ i : Fin a, ((B_deriv ℚ a).toLinearMap ^ (a + 1)) (MvPolynomial.X i) = 0 :=
    linear_deriv_pow_X_eq_zero ha1 (-1) (B_deriv ℚ a) ⟨-(a : ℚ), hB0⟩ hB_succ
  have hA_pow : ∀ i : Fin a, ((Ahalf_deriv ℚ a).toLinearMap ^ (a + 1)) (MvPolynomial.X i) = 0 :=
    linear_deriv_pow_X_eq_zero ha1 1 (Ahalf_deriv ℚ a) ⟨3 * (a : ℚ) / 2, hA0⟩ hA_succ
  have hN_pow : ∀ i : Fin a, ((negD_deriv ℚ a).toLinearMap ^ (a + 1)) (MvPolynomial.X i) = 0 :=
    linear_deriv_pow_X_eq_zero ha1 (-1) (negD_deriv ℚ a) ⟨-2 * (a : ℚ), hN0⟩ hN_succ
  have hB_den : ∀ p : MvPolynomial (Fin a) ℚ,
      CoeffsInDenomLe (2 * a + 1) p → CoeffsInDenomLe (2 * a + 1) (B_deriv ℚ a p) :=
    deriv_preserves_denomLe (B_deriv ℚ a) fun i => by
      cases i with | mk k hk =>
      cases k with
      | zero => rw [hB0]; exact coeffsInDenomLe_C (Subring.neg_mem _ (natCast_mem_denomLe _ _))
      | succ k =>
        rw [B_deriv_X_succ ℚ hk]
        exact coeffsInDenomLe_mul (coeffsInDenomLe_C (Subring.neg_mem _ (natCast_mem_denomLe _ _)))
          (coeffsInDenomLe_X _ _)
  have hA_den : ∀ p : MvPolynomial (Fin a) ℚ,
      CoeffsInDenomLe (2 * a + 1) p → CoeffsInDenomLe (2 * a + 1) (Ahalf_deriv ℚ a p) :=
    deriv_preserves_denomLe (Ahalf_deriv ℚ a) fun i => by
      cases i with | mk k hk =>
      cases k with
      | zero =>
        rw [hA0]
        have h2 : (3 * (a : ℚ)) / ((2 : ℕ) : ℚ) ∈ DenomLe (2 * a + 1) :=
          div_natCast_mem_denomLe
            (Subring.mul_mem _ (natCast_mem_denomLe _ 3) (natCast_mem_denomLe _ a)) (by omega)
        exact coeffsInDenomLe_C (by simpa using h2)
      | succ k =>
        rw [hA_succ k hk, one_mul, MvPolynomial.smul_eq_C_mul]
        exact coeffsInDenomLe_mul (coeffsInDenomLe_C (natCast_mem_denomLe _ _))
          (coeffsInDenomLe_X _ _)
  have hN_den : ∀ p : MvPolynomial (Fin a) ℚ,
      CoeffsInDenomLe (2 * a + 1) p → CoeffsInDenomLe (2 * a + 1) (negD_deriv ℚ a p) :=
    deriv_preserves_denomLe (negD_deriv ℚ a) fun i => by
      cases i with | mk k hk =>
      cases k with
      | zero =>
        rw [hN0]
        exact coeffsInDenomLe_C (Subring.mul_mem _ (intCast_mem_denomLe _ (-2))
          (natCast_mem_denomLe _ a))
      | succ k =>
        rw [hN_succ k hk, neg_one_mul, MvPolynomial.smul_eq_C_mul]
        exact coeffsInDenomLe_mul (coeffsInDenomLe_C (Subring.neg_mem _ (natCast_mem_denomLe _ _)))
          (coeffsInDenomLe_X _ _)
  obtain ⟨PB, hPB_cnt, hPB_den, hPB_wt, hPB_eval⟩ := one_call_denomLe ha1 (by omega) (by omega)
    (B_deriv ℚ a) hBs hBln hB_pow hB_den hBne
    (Subring.neg_mem _ (natCast_mem_denomLe _ a))
    (by rw [inv_neg]; exact Subring.neg_mem _ (natCast_inv_mem_denomLe (by omega))) hB0
    (fun k hk => ⟨_, hB_succ k hk⟩)
  obtain ⟨PA, hPA_cnt, hPA_den, hPA_wt, hPA_eval⟩ := one_call_denomLe ha1 (by omega) (by omega)
    (Ahalf_deriv ℚ a) hAs hAln hA_pow hA_den hAne
    (by
      have h2 : (3 * (a : ℚ)) / ((2 : ℕ) : ℚ) ∈ DenomLe (2 * a + 1) :=
        div_natCast_mem_denomLe
          (Subring.mul_mem _ (natCast_mem_denomLe _ 3) (natCast_mem_denomLe _ a)) (by omega)
      simpa using h2)
    (by
      rw [inv_div, div_eq_mul_inv, mul_inv]
      have h3inv : ((3 : ℚ)⁻¹) ∈ DenomLe (2 * a + 1) := by
        simpa using natCast_inv_mem_denomLe (N := 2 * a + 1) (n := 3) (by omega)
      exact Subring.mul_mem _ (natCast_mem_denomLe _ 2)
        (Subring.mul_mem _ h3inv (natCast_inv_mem_denomLe (n := a) (by omega)))) hA0
    (fun k hk => ⟨_, hA_succ k hk⟩)
  obtain ⟨PN, hPN_cnt, hPN_den, hPN_wt, hPN_eval⟩ := one_call_denomLe ha1 (by omega) (by omega)
    (negD_deriv ℚ a) hNs hNln hN_pow hN_den hNne
    (Subring.mul_mem _ (intCast_mem_denomLe _ (-2)) (natCast_mem_denomLe _ a))
    (by
      rw [mul_inv, inv_neg]
      have h2inv : ((2 : ℚ)⁻¹) ∈ DenomLe (2 * a + 1) := by
        simpa using natCast_inv_mem_denomLe (N := 2 * a + 1) (n := 2) (by omega)
      exact Subring.mul_mem _ (Subring.neg_mem _ h2inv)
        (natCast_inv_mem_denomLe (n := a) (by omega))) hN0
    (fun k hk => ⟨_, hN_succ k hk⟩)
  let φY : MvPolynomial (Fin a) ℚ := (centeredEquiv ℚ a ha1).symm (Phi_sol ℚ a ha1)
  let ψY : MvPolynomial (Fin a) ℚ := (centeredEquiv ℚ a ha1).symm (Psi_sol ℚ a ha1)
  have hφ_den : CoeffsInDenomLe (2 * a + 1) φY := coeffsInDenomLe_Phi_sol_y ha
  have hψ_den : CoeffsInDenomLe (2 * a + 1) ψY := coeffsInDenomLe_Psi_sol_y ha
  let eWork : Fin a → Fin (a + 1) := Fin.castSucc
  have heWork_inj : Function.Injective eWork := Fin.castSucc_injective a
  have heWork_ne : ∀ j : Fin a, eWork j ≠ Fin.last a := Fin.castSucc_ne_last
  let mkOut : MvPolynomial (Fin a) ℚ → RegInstr ℚ (a + 1) := fun p =>
    .basic (Fin.last a) (MvPolynomial.rename eWork p) (by
      intro hm
      rcases Finset.mem_image.mp (MvPolynomial.vars_rename eWork p hm) with ⟨j, _, hje⟩
      exact heWork_ne j hje)
  let liftInstr : RegInstr ℚ a → RegInstr ℚ (a + 1) := fun instr =>
    match instr with
    | .basic i p hvar =>
      .basic (eWork i) (MvPolynomial.rename eWork p) (by
        intro hm
        rcases Finset.mem_image.mp (MvPolynomial.vars_rename eWork p hm) with ⟨j, hj, hje⟩
        exact hvar (heWork_inj hje ▸ hj))
    | .input i c => .input (eWork i) c
  let liftProg : RegProg ℚ a → RegProg ℚ (a + 1) := List.map liftInstr
  have hlift_cnt : ∀ Q : RegProg ℚ a, (liftProg Q).inputCount = Q.inputCount := by
    intro Q
    induction Q with
    | nil => simp [liftProg]
    | cons instr Q ih =>
      simp only [liftProg, List.map_cons, RegProg.inputCount_cons] at ih ⊢
      cases instr <;> simp [liftInstr, ih]
  have hlift_pass : ∀ Q : RegProg ℚ a, (liftProg Q).IsPassive (Fin.last a) := by
    intro Q instr hmem
    rcases List.mem_map.mp hmem with ⟨i₀, _, rfl⟩
    cases i₀ with
    | basic i p hvar =>
      dsimp only [liftInstr]
      rw [RegInstr.isPassive_basic]
      intro hm
      rcases Finset.mem_image.mp (MvPolynomial.vars_rename eWork p hm) with ⟨j, _, hje⟩
      exact heWork_ne j hje
    | input i c => exact RegInstr.isPassive_input _ _ _
  have hlift_den : ∀ Q : RegProg ℚ a, Q.CoeffsInDenomLe (2 * a + 1) →
      (liftProg Q).CoeffsInDenomLe (2 * a + 1) := by
    intro Q hQ instr hmem
    rcases List.mem_map.mp hmem with ⟨instr₀, hmem₀, rfl⟩
    cases instr₀ with
    | basic i p hvar =>
      change CoeffsInDenomLe (2 * a + 1) (MvPolynomial.rename eWork p)
      rw [MvPolynomial.rename_eq_aeval]
      exact coeffsInDenomLe_aeval (hQ _ hmem₀) fun j => coeffsInDenomLe_X _ _
    | input i c => exact hQ _ hmem₀
  have hlift_evalA : ∀ (Q : RegProg ℚ a) (x : MvPolynomial (Fin (a + 1)) ℚ[X])
      (st : Fin (a + 1) → MvPolynomial (Fin (a + 1)) ℚ[X]),
      (liftProg Q).evalA x st ∘ eWork = Q.evalA x (st ∘ eWork) ∧
        (liftProg Q).evalA x st (Fin.last a) = st (Fin.last a) := by
    intro Q x st
    induction Q generalizing st with
    | nil => exact ⟨by simp [liftProg], by simp [liftProg]⟩
    | cons instr Q ih =>
      simp only [liftProg, List.map_cons, RegProg.evalA_cons] at ih ⊢
      have hstep : (liftInstr instr).evalA x st ∘ eWork = instr.evalA x (st ∘ eWork) ∧
          (liftInstr instr).evalA x st (Fin.last a) = st (Fin.last a) := by
        cases instr with
        | basic i p hvar =>
          refine ⟨?_, ?_⟩
          · funext j
            simp only [liftInstr, RegInstr.evalA_basic, Function.comp_apply]
            by_cases hji : j = i
            · subst hji; simp [MvPolynomial.aeval_rename]
            · simp [Function.update_of_ne hji, Function.update_of_ne (heWork_inj.ne hji)]
          · simp [liftInstr, RegInstr.evalA_basic, Function.update_of_ne (heWork_ne i).symm]
        | input i c =>
          refine ⟨?_, ?_⟩
          · funext j
            simp only [liftInstr, RegInstr.evalA_input, Function.comp_apply]
            by_cases hji : j = i
            · subst hji; simp
            · simp [Function.update_of_ne hji, Function.update_of_ne (heWork_inj.ne hji)]
          · simp [liftInstr, RegInstr.evalA_input, Function.update_of_ne (heWork_ne i).symm]
      obtain ⟨ih1, ih2⟩ := ih ((liftInstr instr).evalA x st)
      exact ⟨by rw [ih1, hstep.1], by rw [ih2, hstep.2]⟩
  have hmkOut_den : ∀ p, CoeffsInDenomLe (2 * a + 1) p →
      (mkOut p).CoeffsInDenomLe (2 * a + 1) := by
    intro p hp
    change CoeffsInDenomLe (2 * a + 1) (MvPolynomial.rename eWork p)
    rw [MvPolynomial.rename_eq_aeval]
    exact coeffsInDenomLe_aeval hp fun j => coeffsInDenomLe_X _ _
  let P : RegProg ℚ (a + 1) :=
    [mkOut (-φY)] ++ liftProg PA ++
    [mkOut (φY - ψY)] ++ liftProg PB ++
    [mkOut (ψY - φY)] ++ liftProg PA ++
    [mkOut φY] ++ liftProg PN
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · -- Passiveness in `Fin.last a`
    intro instr hmem
    have hmk_pass : ∀ p, (mkOut p).IsPassive (Fin.last a) := by
      intro p
      dsimp only [mkOut]
      rw [RegInstr.isPassive_basic]
      intro hm
      rcases Finset.mem_image.mp (MvPolynomial.vars_rename eWork p hm) with ⟨j, _, hje⟩
      exact heWork_ne j hje
    simp only [P, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with ((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h
    · exact hmk_pass _
    · exact hlift_pass _ _ h
    · exact hmk_pass _
    · exact hlift_pass _ _ h
    · exact hmk_pass _
    · exact hlift_pass _ _ h
    · exact hmk_pass _
    · exact hlift_pass _ _ h
  · -- Exactly 4 input accesses
    simp [P, mkOut, hlift_cnt, hPA_cnt, hPB_cnt, hPN_cnt]
  · -- Bounded denominators `DenomLe (2 * a + 1)`
    intro instr hmem
    simp only [P, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with ((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h
    · exact hmkOut_den _ (coeffsInDenomLe_neg hφ_den)
    · exact hlift_den _ hPA_den _ h
    · exact hmkOut_den _ (coeffsInDenomLe_sub hφ_den hψ_den)
    · exact hlift_den _ hPB_den _ h
    · exact hmkOut_den _ (coeffsInDenomLe_sub hψ_den hφ_den)
    · exact hlift_den _ hPA_den _ h
    · exact hmkOut_den _ hφ_den
    · exact hlift_den _ hPN_den _ h
  · -- Structural weight-homogeneity of work and output instructions
    have hlift_wt : ∀ (Q : RegProg ℚ a),
        (∀ instr ∈ Q, match instr with
          | .basic i p _ => ∀ d ∈ p.support, wtDeg d = i.1 + 1
          | .input i _ => i = ⟨0, ha1⟩) →
        ∀ instr ∈ liftProg Q, match instr with
          | .basic i p _ =>
              Fin.last a ∉ p.vars ∧
              (∀ j : Fin a, i = Fin.castSucc j →
                ∀ d ∈ p.support, ∑ k : Fin a, (k.1 + 1) * d (Fin.castSucc k) = j.1 + 1) ∧
              (i = Fin.last a →
                ∃ q : MvPolynomial (Fin a) ℚ, p = MvPolynomial.rename Fin.castSucc q ∧
                  (q = -φY ∨ q = φY - ψY ∨ q = ψY - φY ∨ q = φY))
          | .input i _ => i = Fin.castSucc ⟨0, ha1⟩ := by
      intro Q hQ instr hmem
      rcases List.mem_map.mp hmem with ⟨i₀, hi₀, rfl⟩
      have h0 := hQ i₀ hi₀
      cases i₀ with
      | basic i p hvar =>
        refine ⟨fun hm => ?_, fun j hij d hd => ?_, fun hlast => absurd hlast (heWork_ne i)⟩
        · rcases Finset.mem_image.mp (MvPolynomial.vars_rename eWork p hm) with ⟨k, _, hke⟩
          exact heWork_ne k hke
        · have hij' : i = j := heWork_inj hij
          subst hij'
          rw [MvPolynomial.support_rename_of_injective heWork_inj, Finset.mem_image] at hd
          rcases hd with ⟨m, hm, rfl⟩
          have hwt := h0 m hm
          rw [wtDeg_def] at hwt
          simpa [show ∀ k : Fin a, k.castSucc = eWork k from fun _ => rfl,
            Finsupp.mapDomain_apply_of_injective heWork_inj] using hwt
      | input i c => exact congrArg Fin.castSucc h0
    have hmk_wt : ∀ (q : MvPolynomial (Fin a) ℚ),
        (q = -φY ∨ q = φY - ψY ∨ q = ψY - φY ∨ q = φY) →
        match mkOut q with
        | .basic i p _ =>
            Fin.last a ∉ p.vars ∧
            (∀ j : Fin a, i = Fin.castSucc j →
              ∀ d ∈ p.support, ∑ k : Fin a, (k.1 + 1) * d (Fin.castSucc k) = j.1 + 1) ∧
            (i = Fin.last a →
              ∃ q' : MvPolynomial (Fin a) ℚ, p = MvPolynomial.rename Fin.castSucc q' ∧
                (q' = -φY ∨ q' = φY - ψY ∨ q' = ψY - φY ∨ q' = φY))
        | .input i _ => i = Fin.castSucc ⟨0, ha1⟩ := by
      intro q hq
      refine ⟨fun hm => ?_, fun j hj => absurd hj.symm (heWork_ne j), fun _ => ⟨q, rfl, hq⟩⟩
      rcases Finset.mem_image.mp (MvPolynomial.vars_rename eWork q hm) with ⟨k, _, hke⟩
      exact heWork_ne k hke
    intro instr hmem
    simp only [P, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with ((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h
    · exact hmk_wt _ (Or.inl rfl)
    · exact hlift_wt _ hPA_wt _ h
    · exact hmk_wt _ (Or.inr (Or.inl rfl))
    · exact hlift_wt _ hPB_wt _ h
    · exact hmk_wt _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact hlift_wt _ hPA_wt _ h
    · exact hmk_wt _ (Or.inr (Or.inr (Or.inr rfl)))
    · exact hlift_wt _ hPN_wt _ h
  · -- Clean symbolic computation of `X ^ (2 * a + 1)`
    let eA := expDerivMvEnd ℚ (Ahalf_deriv ℚ a) hAln
    let eB := expDerivMvEnd ℚ (B_deriv ℚ a) hBln
    let eD := expDerivMvEnd ℚ (D_deriv ℚ a) (D_deriv_locallyNilpotent ℚ a)
    let eN := expDerivMvEnd ℚ (negD_deriv ℚ a) hNln
    let liftW : MvPolynomial (Fin a) ℚ[X] →ₐ[ℚ[X]] MvPolynomial (Fin (a + 1)) ℚ[X] :=
      MvPolynomial.rename eWork
    have hstep_work : ∀ (Q : RegProg ℚ a)
        (e : MvPolynomial (Fin a) ℚ[X] →ₐ[ℚ[X]] MvPolynomial (Fin a) ℚ[X])
        (hQ : ∀ j : Fin a, Q.evalPoly j = e (MvPolynomial.X j))
        (w : Fin a → MvPolynomial (Fin a) ℚ[X]) (out : MvPolynomial (Fin (a + 1)) ℚ[X]),
        let st : Fin (a + 1) → MvPolynomial (Fin (a + 1)) ℚ[X] :=
          Fin.snoc (fun j => liftW (w j)) out
        (liftProg Q).evalA (MvPolynomial.C Polynomial.X) st =
          Fin.snoc (fun j => liftW (MvPolynomial.aeval (R := ℚ[X]) w (e (MvPolynomial.X j))))
            out := by
      intro Q e hQ w out st
      obtain ⟨hcomp, hlast⟩ := hlift_evalA Q (MvPolynomial.C Polynomial.X) st
      funext k
      refine Fin.lastCases ?_ ?_ k
      · rw [Fin.snoc_last, hlast]; simp [st]
      · intro j
        rw [Fin.snoc_castSucc]
        have hj := congr_fun hcomp j
        simp only [Function.comp_apply, eWork] at hj
        rw [hj]
        have hst_comp : st ∘ eWork = liftW ∘ w := by
          funext l; simp [st, eWork]
        rw [hst_comp]
        have hlift_CX : liftW (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X := by
          simp [liftW]
        rw [← hlift_CX]
        have halg := congr_fun (RegProg.evalA_algHom (liftW.restrictScalars ℚ) Q
          (MvPolynomial.C Polynomial.X) w) j
        simp only [Function.comp_apply, AlgHom.coe_restrictScalars'] at halg
        rw [← halg, evalA_eq_algHom_comp Q e w hQ]
    have hstep_out : ∀ (p : MvPolynomial (Fin a) ℚ)
        (w : Fin a → MvPolynomial (Fin a) ℚ[X]) (out : MvPolynomial (Fin (a + 1)) ℚ[X]),
        (mkOut p).evalA (MvPolynomial.C Polynomial.X) (Fin.snoc (fun j => liftW (w j)) out) =
          Fin.snoc (fun j => liftW (w j)) (out + liftW (MvPolynomial.aeval w p)) := by
      intro p w out
      simp only [mkOut, RegInstr.evalA_basic]
      funext k
      refine Fin.lastCases ?_ ?_ k
      · simp only [Function.update_self, Fin.snoc_last, MvPolynomial.aeval_rename]
        congr 1
        have hcomp : Fin.snoc (fun j => liftW (w j)) out ∘ eWork = liftW ∘ w := by
          funext j; simp [eWork]
        rw [hcomp]
        have hhom : MvPolynomial.aeval (R := ℚ) (liftW ∘ w) =
            (liftW.restrictScalars ℚ).comp (MvPolynomial.aeval (R := ℚ) w) := by
          apply MvPolynomial.algHom_ext; intro j; simp
        exact AlgHom.congr_fun hhom p
      · intro j
        rw [Function.update_of_ne (Fin.castSucc_ne_last j), Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hinit : (fun i : Fin (a + 1) => (MvPolynomial.X i : MvPolynomial (Fin (a + 1)) ℚ[X])) =
        Fin.snoc (fun j : Fin a => liftW (MvPolynomial.X j)) (MvPolynomial.X (Fin.last a)) := by
      funext k
      refine Fin.lastCases ?_ ?_ k
      · simp
      · intro j; simp [liftW, eWork]
    have hPA_e : ∀ j, PA.evalPoly j = eA (MvPolynomial.X j) := fun j => by
      rw [hPA_eval j]; simpa [eA] using (expDerivMvEnd_map_C ℚ (Ahalf_deriv ℚ a) hAln
        (MvPolynomial.X j)).symm
    have hPB_e : ∀ j, PB.evalPoly j = eB (MvPolynomial.X j) := fun j => by
      rw [hPB_eval j]; simpa [eB] using (expDerivMvEnd_map_C ℚ (B_deriv ℚ a) hBln
        (MvPolynomial.X j)).symm
    have hPN_e : ∀ j, PN.evalPoly j = eN (MvPolynomial.X j) := fun j => by
      rw [hPN_eval j]; simpa [eN] using (expDerivMvEnd_map_C ℚ (negD_deriv ℚ a) hNln
        (MvPolynomial.X j)).symm
    let w0 : Fin a → MvPolynomial (Fin a) ℚ[X] := fun j => MvPolynomial.X j
    let w1 : Fin a → MvPolynomial (Fin a) ℚ[X] := fun j => eA (MvPolynomial.X j)
    let w2 : Fin a → MvPolynomial (Fin a) ℚ[X] := fun j => (eA.comp eB) (MvPolynomial.X j)
    let w3 : Fin a → MvPolynomial (Fin a) ℚ[X] := fun j => eD (MvPolynomial.X j)
    have hA0 : ∀ j, MvPolynomial.aeval (R := ℚ[X]) w0 (eA (MvPolynomial.X j)) = w1 j := by
      intro j
      have hid : MvPolynomial.aeval (R := ℚ[X]) w0 =
          AlgHom.id ℚ[X] (MvPolynomial (Fin a) ℚ[X]) := by
        apply MvPolynomial.algHom_ext; intro k; simp [w0]
      rw [hid]; rfl
    have hB1 : ∀ j, MvPolynomial.aeval (R := ℚ[X]) w1 (eB (MvPolynomial.X j)) = w2 j :=
      fun j => congr_fun (aeval_end_comp eA eB) j
    have hA2 : ∀ j, MvPolynomial.aeval (R := ℚ[X]) w2 (eA (MvPolynomial.X j)) = w3 j := by
      intro j
      rw [congr_fun (aeval_end_comp (eA.comp eB) eA) j]
      have hstr := strang_identity ℚ ha1
      have h1 : ((eA.comp eB).comp eA) (MvPolynomial.X j) =
          (eA.comp (eB.comp eA)) (MvPolynomial.X j) := rfl
      rw [h1, hstr]
    have hN3 : ∀ j, MvPolynomial.aeval (R := ℚ[X]) w3 (eN (MvPolynomial.X j)) = w0 j := by
      intro j
      rw [congr_fun (aeval_end_comp eD eN) j]
      have hN_eq : eN = expDerivMvEnd ℚ (-D_deriv ℚ a)
          (by rw [← negD_deriv_eq]; exact hNln) := by
        dsimp only [eN]
        congr 1
        exact negD_deriv_eq ℚ a
      rw [hN_eq]
      have hinv := expDerivMvEnd_comp_neg (D_deriv ℚ a) (D_deriv_locallyNilpotent ℚ a)
        (by rw [← negD_deriv_eq]; exact hNln)
      exact AlgHom.congr_fun hinv (MvPolynomial.X j)
    -- Step through the 8 stages of `P`
    rw [RegProg.cleanlyComputesPoly_iff, RegProg.evalPoly_def, hinit]
    simp only [P, RegProg.evalA_append, RegProg.evalA_cons, RegProg.evalA_nil]
    rw [hstep_out (-φY) w0, hstep_work PA eA hPA_e w0]
    simp_rw [hA0]
    rw [hstep_out (φY - ψY) w1, hstep_work PB eB hPB_e w1]
    simp_rw [hB1]
    rw [hstep_out (ψY - φY) w2, hstep_work PA eA hPA_e w2]
    simp_rw [hA2]
    rw [hstep_out φY w3, hstep_work PN eN hPN_e w3]
    simp_rw [hN3]
    -- Identify the accumulated output polynomial using `T_map_sol`
    have hout :
        MvPolynomial.aeval w0 (-φY) + MvPolynomial.aeval w1 (φY - ψY) +
          MvPolynomial.aeval w2 (ψY - φY) + MvPolynomial.aeval w3 φY =
        (MvPolynomial.C Polynomial.X : MvPolynomial (Fin a) ℚ[X]) ^ (2 * a + 1) := by
      have hT := T_map_sol ℚ ha
      let conv : MvPolynomial (Fin a) ℚ[X] →ₐ[ℚ[X]] MvPolynomial (Fin a) ℚ[X] :=
        MvPolynomial.aeval fun j => MvPolynomial.map Polynomial.C (centeredToYHom ℚ a ha1
          (MvPolynomial.X j))
      have hconv_P0 :
          ((centeredToMonicPoly ℚ a ha1).map (MvPolynomial.map Polynomial.C)).map conv.toRingHom =
          monicStatePolyLift ℚ a := by
        rw [Polynomial.map_map]
        have hcomp : conv.toRingHom.comp (MvPolynomial.map Polynomial.C) =
            (MvPolynomial.map Polynomial.C).comp (centeredToYHom ℚ a ha1).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [conv]
          · intro j; simp [conv]
        have hback : (centeredToMonicPoly ℚ a ha1).map (centeredToYHom ℚ a ha1).toRingHom =
            monicStatePoly ℚ a := by
          rw [centeredToMonicPoly_def, Polynomial.map_comp, map_centeredStatePoly_centeredToY,
            Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          have hh : centeredToYHom ℚ a ha1 (MvPolynomial.X ⟨0, by omega⟩) =
              -((a : ℚ)⁻¹) • MvPolynomial.X ⟨0, by omega⟩ := by
            rw [centeredToYHom_def]; simp
          change ((monicStatePoly ℚ a).comp _).comp
            (Polynomial.X - Polynomial.C (centeredToYHom ℚ a ha1 _)) = _
          rw [hh, Polynomial.comp_assoc]
          simp [Polynomial.add_comp]
        rw [hcomp, ← Polynomial.map_map, hback, monicStatePolyLift_def]
      have hconv_CX : conv (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X :=
        conv.commutes Polynomial.X
      have hconv_C2 : conv (algebraMap ℚ (MvPolynomial (Fin a) ℚ[X]) (2 : ℚ)⁻¹) =
          algebraMap ℚ (MvPolynomial (Fin a) ℚ[X]) (2 : ℚ)⁻¹ := by
        change conv (MvPolynomial.C (Polynomial.C (2 : ℚ)⁻¹)) = _
        exact conv.commutes (Polynomial.C (2 : ℚ)⁻¹)
      have hconv_sA : ∀ Q : Polynomial (MvPolynomial (Fin a) ℚ[X]),
          (shiftAhalf ℚ a (MvPolynomial.C Polynomial.X) Q).map conv.toRingHom =
            shiftAhalf ℚ a (MvPolynomial.C Polynomial.X) (Q.map conv.toRingHom) := by
        intro Q
        simp only [shiftAhalf_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hconv_CX, hconv_C2]
      have hconv_sB : ∀ Q : Polynomial (MvPolynomial (Fin a) ℚ[X]),
          (shiftB (MvPolynomial.C Polynomial.X) Q).map conv.toRingHom =
            shiftB (MvPolynomial.C Polynomial.X) (Q.map conv.toRingHom) := by
        intro Q
        simp only [shiftB_def, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
          Polynomial.map_comp, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hconv_CX]
      have hconv_ev : ∀ (Φ : MvPolynomial (Fin a) ℚ)
          (Q : Polynomial (MvPolynomial (Fin a) ℚ[X])),
          conv (evalAtMonicCentered ℚ ha1 Φ Q) =
            evalAtMonic ℚ a ((centeredEquiv ℚ a ha1).symm Φ) (Q.map conv.toRingHom) := by
        intro Φ Q
        rw [evalAtMonicCentered_def, evalAtMonic_def, evalAtMonic_def]
        have hhom : (conv.restrictScalars ℚ).comp
            (MvPolynomial.aeval (R := ℚ) (fun j : Fin a => Q.coeff (a - 1 - j.1))) =
            MvPolynomial.aeval (R := ℚ)
              (fun j : Fin a => (Q.map conv.toRingHom).coeff (a - 1 - j.1)) := by
          apply MvPolynomial.algHom_ext; intro j
          simp [Polynomial.coeff_map]
        exact AlgHom.congr_fun hhom ((centeredEquiv ℚ a ha1).symm Φ)
      obtain ⟨hB_st, hA_st, _⟩ := expDerivMvPoly_state_formulas ℚ ha1
      have hmap_e : ∀ (δ : Derivation ℚ (MvPolynomial (Fin a) ℚ) (MvPolynomial (Fin a) ℚ))
          (hln : IsLocallyNilpotent δ),
          (monicStatePolyLift ℚ a).map (expDerivMvEnd ℚ δ hln).toRingHom =
            (monicStatePoly ℚ a).map (expDerivMvPolyHom ℚ δ hln) := by
        intro δ hln
        rw [monicStatePolyLift_def, Polynomial.map_map]
        refine poly_ext fun k => ?_
        rw [Polynomial.coeff_map, Polynomial.coeff_map, RingHom.comp_apply,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, expDerivMvEnd_map_C,
          expDerivMvPolyHom_apply]
      have hP1_eq : stateP1 ℚ a (MvPolynomial.C Polynomial.X) (monicStatePolyLift ℚ a) =
          (monicStatePolyLift ℚ a).map eA.toRingHom := by
        rw [stateP1_def, hmap_e, hA_st]
      have hP2_eq : stateP2 ℚ a (MvPolynomial.C Polynomial.X) (monicStatePolyLift ℚ a) =
          (monicStatePolyLift ℚ a).map (eA.comp eB).toRingHom := by
        rw [stateP2_def, hP1_eq,
          show (eA.comp eB).toRingHom = eA.toRingHom.comp eB.toRingHom from rfl,
          ← Polynomial.map_map]
        have hB_map : (monicStatePolyLift ℚ a).map eB.toRingHom =
            shiftB (MvPolynomial.C Polynomial.X) (monicStatePolyLift ℚ a) := by
          rw [hmap_e, hB_st]
        rw [hB_map]
        have heA_CX : eA (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X :=
          eA.commutes Polynomial.X
        simp only [shiftB_def, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, heA_CX]
      have hP3_eq : stateP3 ℚ a (MvPolynomial.C Polynomial.X) (monicStatePolyLift ℚ a) =
          (monicStatePolyLift ℚ a).map eD.toRingHom := by
        have hstr : (eA.comp eB).comp eA = eD := by
          have hs := strang_identity ℚ ha1
          change eA.comp (eB.comp eA) = eD at hs
          exact hs
        rw [stateP3_def, hP2_eq, ← hstr,
          show ((eA.comp eB).comp eA).toRingHom = (eA.comp eB).toRingHom.comp eA.toRingHom from rfl,
          ← Polynomial.map_map]
        have hA_map : (monicStatePolyLift ℚ a).map eA.toRingHom =
            shiftAhalf ℚ a (MvPolynomial.C Polynomial.X) (monicStatePolyLift ℚ a) := by
          rw [hmap_e, hA_st]
        rw [hA_map]
        have heAB_CX :
            (eA.comp eB) (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X := by
          simp [eA, eB]
        have heAB_C2 : (eA.comp eB) (algebraMap ℚ (MvPolynomial (Fin a) ℚ[X]) (2 : ℚ)⁻¹) =
            algebraMap ℚ (MvPolynomial (Fin a) ℚ[X]) (2 : ℚ)⁻¹ := by
          change (eA.comp eB) (MvPolynomial.C (Polynomial.C (2 : ℚ)⁻¹)) = _
          exact (eA.comp eB).commutes _
        simp only [shiftAhalf_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, heAB_CX, heAB_C2]
      have hev_map : ∀ (f : MvPolynomial (Fin a) ℚ)
          (e : MvPolynomial (Fin a) ℚ[X] →ₐ[ℚ[X]] MvPolynomial (Fin a) ℚ[X]),
          evalAtMonic ℚ a f ((monicStatePolyLift ℚ a).map e.toRingHom) =
            MvPolynomial.aeval (fun j => e (MvPolynomial.X j)) f := by
        intro f e
        rw [evalAtMonic_def]
        refine AlgHom.congr_fun ?_ f
        congr 1; funext j
        rw [Polynomial.coeff_map, monicStatePolyLift_def, Polynomial.coeff_map,
          coeff_monicStatePoly_sub, MvPolynomial.map_X]; rfl
      have hev_P0 : ∀ f : MvPolynomial (Fin a) ℚ,
          evalAtMonic ℚ a f (monicStatePolyLift ℚ a) = MvPolynomial.aeval w0 f := by
        intro f
        rw [evalAtMonic_def]
        refine AlgHom.congr_fun ?_ f
        congr 1; funext j
        rw [monicStatePolyLift_def, Polynomial.coeff_map, coeff_monicStatePoly_sub,
          MvPolynomial.map_X]
      have hconvT := congrArg conv hT
      rw [map_pow, hconv_CX] at hconvT
      rw [← hconvT, T_map_def]
      simp only [map_add, map_sub, hconv_ev, stateP1_def, stateP2_def, stateP3_def,
        hconv_sA, hconv_sB, hconv_P0]
      have hP1' : shiftAhalf ℚ a (MvPolynomial.C Polynomial.X) (monicStatePolyLift ℚ a) =
          (monicStatePolyLift ℚ a).map eA.toRingHom := by rw [← stateP1_def, hP1_eq]
      have hP2' : shiftB (MvPolynomial.C Polynomial.X)
          (shiftAhalf ℚ a (MvPolynomial.C Polynomial.X) (monicStatePolyLift ℚ a)) =
          (monicStatePolyLift ℚ a).map (eA.comp eB).toRingHom := by
        rw [← stateP1_def, ← stateP2_def, hP2_eq]
      have hP3' : shiftAhalf ℚ a (MvPolynomial.C Polynomial.X)
          (shiftB (MvPolynomial.C Polynomial.X)
            (shiftAhalf ℚ a (MvPolynomial.C Polynomial.X) (monicStatePolyLift ℚ a))) =
          (monicStatePolyLift ℚ a).map eD.toRingHom := by
        rw [← hP3_eq, stateP3_def, stateP2_def, stateP1_def]
      rw [hP3', hP2', hP1']
      simp_rw [hev_P0, hev_map]
      simp only [map_neg]
      dsimp only [φY, ψY, w0, w1, w2, w3]
      ring
    funext k
    refine Fin.lastCases ?_ ?_ k
    · simp only [Fin.snoc_last, Function.update_self]
      have hsum_out :
          MvPolynomial.X (Fin.last a) + liftW (MvPolynomial.aeval w0 (-φY)) +
            liftW (MvPolynomial.aeval w1 (φY - ψY)) +
            liftW (MvPolynomial.aeval w2 (ψY - φY)) +
            liftW (MvPolynomial.aeval w3 φY) =
          MvPolynomial.X (Fin.last a) +
            liftW (MvPolynomial.aeval w0 (-φY) + MvPolynomial.aeval w1 (φY - ψY) +
              MvPolynomial.aeval w2 (ψY - φY) + MvPolynomial.aeval w3 φY) := by
        simp only [map_add]; ring
      rw [hsum_out, hout, map_pow]
      have hlift_CX : liftW (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X := by
        simp [liftW]
      rw [hlift_CX, ← map_pow]
    · intro j
      rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last j)]
      simp [w0, liftW, eWork]

/-- **Theorem 2.3** (`thm:uniform-four-call-power` of `arXiv:2609.18692`, symbolic form):
for every `r ≥ 2` and every field `K` of characteristic `0` or characteristic `p > 2r - 1`,
`X ^ (2 * r - 1)` is symbolically cleanly computable by a passive `r`-register program using at
most `4` input accesses. -/
theorem uniform_four_call_power_poly {K : Type*} [Field K] {r : ℕ} (hr : 2 ≤ r)
    (hchar : ringChar K = 0 ∨ 2 * r - 1 < ringChar K) :
    InRPPassPoly K r 4 (Polynomial.X ^ (2 * r - 1)) := by
  by_cases hr2 : r = 2
  · subst hr2
    exact finiteDiff_power_inRPPassPoly (K := K) (d := 3) hchar
  · have ha : 2 ≤ r - 1 := by omega
    obtain ⟨P, hpass, hcnt, hden, _, hclean⟩ := four_call_rat_exists ha
    have htr := transport_denomLe_power (K := K) (N := 2 * (r - 1) + 1) (d := 2 * (r - 1) + 1)
      (by rwa [show 2 * (r - 1) + 1 = 2 * r - 1 by omega]) hden hpass hclean
    rw [hcnt] at htr
    have hreq : r - 1 + 1 = r := by omega
    have hdeq : 2 * (r - 1) + 1 = 2 * r - 1 := by omega
    rw [hreq, hdeq] at htr
    exact htr

/-- **Theorem 2.3** (`thm:uniform-four-call-power` of `arXiv:2609.18692`, pointwise form):
for every `r ≥ 2` and every field `K` of characteristic `0` or characteristic `p > 2r - 1`,
`X ^ (2 * r - 1) ∈ RP_K^pass(r, 4)`. -/
theorem uniform_four_call_power {K : Type*} [Field K] {r : ℕ} (hr : 2 ≤ r)
    (hchar : ringChar K = 0 ∨ 2 * r - 1 < ringChar K) :
    InRPPass K r 4 (Polynomial.X ^ (2 * r - 1)) :=
  (uniform_four_call_power_poly hr hchar).inRPPass


end Papers.arxiv_2609_18692
