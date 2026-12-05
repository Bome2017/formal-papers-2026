module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago ${ }^{\text {® }}$, "Optimal
   Lower Bounds for Symmetric Modular Circuits", lipics-icalp-2026-187, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.187. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_187.ModCircuit
public import Papers.lipics_icalp_2026_187.BinomialPeriod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Symmetric Modular Circuit Upper Bounds (Section 5)

Formalizes `ℤ_{pq}`-expressions (Definition 21), realisation as depth-2 `MOD_m`-circuits of output
type `q` (Lemma 22), symmetric `ℤ_{pq}`-expressions for prime-power non-divisibility indicators
`t_{q^ν}` (Lemma 23), the depth-2 `Sym_n`-symmetric upper bound for `AND_n` (Theorem 20), and the
recursive `Aut(T_n^k)`-symmetric depth-`2h` upper bound for `AND_n` (Theorem 24).
-/

namespace Papers.lipics_icalp_2026_187

open scoped BigOperators

public section

section ZpqExpressions

/-- The indicator map `b : ℤ_p → ℤ_q` mapping `0 ↦ 0` and nonzero residues to `1`. -/
@[expose] def bMod (p q : ℕ) (z : ZMod p) : ZMod q :=
  if z = 0 then 0 else 1

/-- A single weighted term `α * b(∑ β_i x_i + c mod p)` of a `ℤ_{pq}`-expression. -/
structure ZpqTerm (p q : ℕ) (ι : Type*) where
  /-- Outer scalar coefficient in `ZMod q`. -/
  coeff : ZMod q
  /-- Linear form coefficients modulo `p`. -/
  weights : ι → ZMod p
  /-- Constant shift modulo `p`. -/
  shift : ZMod p

/-- **Definition 21**: An indexed `ℤ_{pq}`-expression `∑_{j} α_j * b(∑_i β_{j,i} x_i + c_j mod p)`
evaluated in `ℤ_q`. -/
structure ZpqExpr (p q : ℕ) (ι : Type*) where
  /-- Number of terms in the expression. -/
  numTerms : ℕ
  /-- Indexed family of terms. -/
  term : Fin numTerms → ZpqTerm p q ι

/-- Evaluate a single `ZpqTerm` on Boolean input `x` in `ZMod q`. -/
@[expose] def ZpqTerm.eval {p q : ℕ} {ι : Type*} [Fintype ι] (t : ZpqTerm p q ι)
    (x : ι → Bool) : ZMod q :=
  t.coeff * bMod p q ((∑ i : ι, t.weights i * (if x i then 1 else 0)) + t.shift)

/-- Evaluate a `ZpqExpr` on Boolean input `x` by summing its terms in `ZMod q`. -/
@[expose] def ZpqExpr.eval {p q : ℕ} {ι : Type*} [Fintype ι] (e : ZpqExpr p q ι)
    (x : ι → Bool) : ZMod q :=
  ∑ j : Fin e.numTerms, (e.term j).eval x

/-- Symmetry of a `ℤ_{pq}`-expression: every permutation `π ∈ Γ` acts on the term index set
`Fin e.numTerms` so that terms permute equivariantly. -/
@[expose] def ZpqExpr.IsSymmetric {p q : ℕ} {ι : Type*} (e : ZpqExpr p q ι)
    (Γ : Subgroup (Equiv.Perm ι)) : Prop :=
  ∃ φ : Γ →* Equiv.Perm (Fin e.numTerms),
    ∀ (π : Γ) (j : Fin e.numTerms),
      (e.term (φ π j)).coeff = (e.term j).coeff ∧
      (e.term (φ π j)).shift = (e.term j).shift ∧
      (∀ i : ι, (e.term (φ π j)).weights (π.1 i) = (e.term j).weights i)

/-- A `MOD_m`-circuit of output type `q`: an underlying `ModCircuit m ι` together with
designated outgoing wire multiplicities summed modulo `q`. Its depth includes the outgoing wires
when any gate has nonzero outgoing multiplicity. -/
structure ModOutputCircuit (m q : ℕ) (ι : Type*) [Fintype ι] where
  /-- Underlying `MOD_m`-circuit. -/
  circuit : ModCircuit m ι
  /-- Multiplicity of outgoing wires from each gate into the `ZMod q` output sum. -/
  outWireMult : Fin circuit.numGates → ℕ

/-- Evaluate a `ModOutputCircuit` in `ZMod q`. -/
@[expose] def ModOutputCircuit.eval {m q : ℕ} {ι : Type*} [Fintype ι]
    (C : ModOutputCircuit m q ι) (x : ι → Bool) : ZMod q :=
  ∑ g : Fin C.circuit.numGates,
    (C.outWireMult g : ZMod q) * (if C.circuit.evalGate x g then 1 else 0)

/-- Depth of a `ModOutputCircuit` including outgoing wires. -/
@[expose] def ModOutputCircuit.depth {m q : ℕ} {ι : Type*} [Fintype ι]
    (C : ModOutputCircuit m q ι) : ℕ :=
  Finset.univ.sup fun g =>
    if 0 < C.outWireMult g then C.circuit.gateDepth g + 1 else 0

/-- `Γ`-symmetry of a `ModOutputCircuit`, preserving the underlying circuit and outgoing
wire multiplicities. -/
@[expose] def ModOutputCircuit.IsSymmetric {m q : ℕ} {ι : Type*} [Fintype ι]
    (C : ModOutputCircuit m q ι) (Γ : Subgroup (Equiv.Perm ι)) : Prop :=
  ∃ φ : Γ →* C.circuit.Aut,
    (∀ π : Γ, C.circuit.actionHom (φ π) = π.1) ∧
    (∀ (π : Γ) (g : Fin C.circuit.numGates), C.outWireMult ((φ π).1 g) = C.outWireMult g)

/-- Nonzero wire sum modulo `m` iff the `ZMod p` sum is nonzero when scaled by `m / p`. -/
private lemma mod_mul_div_ne_zero_iff {m p s : ℕ} (hm : 0 < m) (hp : p ∣ m) :
    (((m / p) * s : ℕ) : ZMod m) ≠ 0 ↔ (s : ZMod p) ≠ 0 := by
  rw [ne_eq, ne_eq, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  apply not_congr
  have hmp : (m / p) * p = m := Nat.div_mul_cancel hp
  have hq : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hp)
    (Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hp; omega)
  constructor
  · intro h
    conv_lhs at h => rw [← hmp]
    exact (Nat.mul_dvd_mul_iff_left hq).1 h
  · intro h
    conv_lhs => rw [← hmp]
    exact Nat.mul_dvd_mul_left (m / p) h

/-- **Lemma 22**: Every `ℤ_{pq}`-expression (`p, q ∣ m`, `m > 0`) can be realised by a depth-2
`MOD_m`-circuit of output type `q`, preserving any symmetry group `Γ`. -/
theorem lemma_22_zpqExpr_realisable {p q m : ℕ} {ι : Type*} [Fintype ι]
    (hm : 0 < m) (hp : p ∣ m) (hq : 0 < q) (e : ZpqExpr p q ι) :
    ∃ C : ModOutputCircuit m q ι,
      C.depth ≤ 2 ∧
      C.circuit.numGates = Fintype.card ι + 1 + e.numTerms ∧
      C.circuit.numWires ≤ (Fintype.card ι + 1) * m * e.numTerms ∧
      (∀ x, C.eval x = e.eval x) ∧
      (∀ g, 0 < C.outWireMult g → C.outWireMult g < q) ∧
      (∀ Γ, e.IsSymmetric Γ → C.IsSymmetric Γ) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let V := ι ⊕ Option (Fin e.numTerms)
  let eV : V ≃ Fin (Fintype.card ι + 1 + e.numTerms) := by
    have hcard : Fintype.card V = Fintype.card ι + 1 + e.numTerms := by
      simp only [V, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
      omega
    exact Fintype.equivFinOfCardEq hcard
  let Rnz : Finset (ZMod m) := Finset.univ.filter fun z => z ≠ 0
  let Rzero : Finset (ZMod m) := {0}
  let labelV : V → GateLabel m ι := fun v => match v with
    | Sum.inl i => GateLabel.input i
    | Sum.inr none => GateLabel.mod Rzero
    | Sum.inr (some _) => GateLabel.mod Rnz
  let wireMultV : V → V → ℕ := fun u v => match u, v with
    | Sum.inl i, Sum.inr (some j) => (m / p) * ((e.term j).weights i).val
    | Sum.inr none, Sum.inr (some j) => (m / p) * ((e.term j).shift).val
    | _, _ => 0
  let rankV : V → ℕ := fun v => match v with
    | Sum.inl _ => 0
    | Sum.inr none => 0
    | Sum.inr (some _) => 1
  let baseCircuit : ModCircuit m ι :=
    { numGates := Fintype.card ι + 1 + e.numTerms
      label := fun g => labelV (eV.symm g)
      wireMult := fun g₁ g₂ => wireMultV (eV.symm g₁) (eV.symm g₂)
      rank := fun g => rankV (eV.symm g)
      outputGate := eV (Sum.inr none)
      rank_lt_of_wire := by
        intro g₁ g₂ hw
        rcases hu : eV.symm g₁ with i | opt₁ <;>
          rcases hv : eV.symm g₂ with i' | opt₂
        · simp [wireMultV, hu, hv] at hw
        · cases opt₂ with
          | none => simp [wireMultV, hu, hv] at hw
          | some j => simp [rankV]
        · simp [wireMultV, hu, hv] at hw
        · cases opt₁ with
          | none =>
            cases opt₂ with
            | none => simp [wireMultV, hu, hv] at hw
            | some j => simp [rankV]
          | some j₁ => simp [wireMultV, hu, hv] at hw
      input_no_wires := by
        intro g₁ g₂ i hlab
        rcases hv : eV.symm g₂ with i' | opt
        · rcases hu : eV.symm g₁ with i₁ | opt₁ <;> simp [wireMultV]
        · cases opt with
          | none => simp [labelV, hv] at hlab
          | some j => simp [labelV, hv] at hlab
      input_unique := by
        intro i
        refine ⟨eV (Sum.inl i), by simp [labelV], fun g hg => ?_⟩
        rcases hv : eV.symm g with i' | opt
        · simp only [labelV, hv] at hg
          have hi' : i' = i := GateLabel.input.inj hg
          subst hi'
          exact (Equiv.symm_apply_eq eV).1 hv
        · cases opt <;> simp [labelV, hv] at hg }
  let outMult : Fin baseCircuit.numGates → ℕ := fun g => match eV.symm g with
    | Sum.inr (some j) => ((e.term j).coeff).val
    | _ => 0
  let C : ModOutputCircuit m q ι := ⟨baseCircuit, outMult⟩
  have hconst_eval : ∀ x, baseCircuit.evalGate x (eV (Sum.inr none)) = true := by
    intro x
    rw [baseCircuit.evalGate_mod x (g := eV (Sum.inr none)) (R := Rzero)
      (by simp [baseCircuit, labelV])]
    have hzero : ∀ u, baseCircuit.wireMult u (eV (Sum.inr none)) = 0 := fun u => by
      change wireMultV (eV.symm u) (eV.symm (eV (Sum.inr none))) = 0
      rw [Equiv.symm_apply_apply]
      rcases eV.symm u with i | opt <;> simp [wireMultV]
    simp [hzero, Rzero]
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hp; omega
  have hterm_eval : ∀ x j,
      baseCircuit.evalGate x (eV (Sum.inr (some j))) =
        decide (((∑ i : ι, (e.term j).weights i * (if x i then 1 else 0)) +
          (e.term j).shift) ≠ 0) := by
    intro x j
    rw [baseCircuit.evalGate_mod x (g := eV (Sum.inr (some j))) (R := Rnz)
      (by simp [baseCircuit, labelV])]
    have hsum_eq : (∑ u : Fin baseCircuit.numGates,
        baseCircuit.wireMult u (eV (Sum.inr (some j))) *
          if baseCircuit.evalGate x u then 1 else 0) =
        (m / p) * ((∑ i : ι, ((e.term j).weights i).val * (if x i then 1 else 0)) +
          ((e.term j).shift).val) := by
      have h_eq1 : (∑ u : Fin baseCircuit.numGates,
          baseCircuit.wireMult u (eV (Sum.inr (some j))) *
            if baseCircuit.evalGate x u then 1 else 0) =
          ∑ v : V, wireMultV v (Sum.inr (some j)) *
            if baseCircuit.evalGate x (eV v) then 1 else 0 :=
        Fintype.sum_equiv eV.symm
          (fun u => baseCircuit.wireMult u (eV (Sum.inr (some j))) *
            if baseCircuit.evalGate x u then 1 else 0)
          (fun v => wireMultV v (Sum.inr (some j)) *
            if baseCircuit.evalGate x (eV v) then 1 else 0)
          (fun u => by
            change wireMultV (eV.symm u) (eV.symm (eV (Sum.inr (some j)))) *
              (if baseCircuit.evalGate x u then 1 else 0) = _
            rw [eV.symm_apply_apply, eV.apply_symm_apply])
      rw [h_eq1, Fintype.sum_sum_type, Fintype.sum_option]
      have h_in : ∀ i, baseCircuit.evalGate x (eV (Sum.inl i)) = x i := fun i =>
        baseCircuit.evalGate_input x (g := eV (Sum.inl i)) (by simp [baseCircuit, labelV])
      have h_none : baseCircuit.evalGate x (eV (Sum.inr none)) = true := hconst_eval x
      have h_none_w : wireMultV (Sum.inr none) (Sum.inr (some j)) =
          (m / p) * ((e.term j).shift).val := rfl
      have h_some_w : ∀ j' : Fin e.numTerms,
          wireMultV (Sum.inr (some j')) (Sum.inr (some j)) = 0 := fun _ => rfl
      simp only [h_none, ↓reduceIte, mul_one, h_some_w, zero_mul, Finset.sum_const_zero,
        add_zero]
      have hin_sum : (∑ i : ι, wireMultV (Sum.inl i) (Sum.inr (some j)) *
          if baseCircuit.evalGate x (eV (Sum.inl i)) then 1 else 0) =
          ∑ i : ι, (m / p) * (((e.term j).weights i).val * if x i then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h_in i]
        change (m / p) * ((e.term j).weights i).val * _ = _
        rw [mul_assoc]
      rw [hin_sum, ← Finset.mul_sum, h_none_w, mul_add]
    rw [hsum_eq]
    have : NeZero p := ⟨hp_pos.ne'⟩
    have hiff : (((m / p) * ((∑ i : ι, ((e.term j).weights i).val * if x i then 1 else 0) +
        ((e.term j).shift).val) : ℕ) : ZMod m) ∈ Rnz ↔
        ((∑ i : ι, (e.term j).weights i * (if x i then 1 else 0)) + (e.term j).shift) ≠ 0 := by
      simp only [Rnz, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mod_mul_div_ne_zero_iff hm hp]
      push_cast
      simp only [ZMod.natCast_zmod_val]
    exact decide_eq_decide.mpr hiff
  refine ⟨C, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · refine Finset.sup_le fun g _ => ?_
    split_ifs with hw
    · have hdep : C.circuit.gateDepth g ≤ 1 := by
        change baseCircuit.gateDepth g ≤ 1
        rw [baseCircuit.gateDepth_eq_sup]
        refine Finset.sup_le fun u _ => ?_
        by_cases hu : 0 < baseCircuit.wireMult u g
        · simp only [hu, ↓reduceIte]
          have hru : baseCircuit.rank u = 0 := by
            have hlt := baseCircuit.rank_lt_of_wire u g hu
            have hrg : baseCircuit.rank g ≤ 1 := by
              change rankV (eV.symm g) ≤ 1
              rcases eV.symm g with i | opt <;> [simp [rankV]; cases opt <;> simp [rankV]]
            omega
          have hdu0 : baseCircuit.gateDepth u = 0 := by
            rw [baseCircuit.gateDepth_eq_sup]
            apply Nat.eq_zero_of_le_zero
            refine Finset.sup_le fun w _ => ?_
            by_cases hwu : 0 < baseCircuit.wireMult w u
            · have := baseCircuit.rank_lt_of_wire w u hwu; omega
            · simp [hwu]
          omega
        · simp [hu]
      omega
    · omega
  · have hw_eq : C.circuit.numWires =
        ∑ u : V, ∑ v : V, wireMultV u v := by
      change (∑ g₁, ∑ g₂, wireMultV (eV.symm g₁) (eV.symm g₂)) = _
      rw [Fintype.sum_equiv eV.symm _ (fun u => ∑ g₂, wireMultV u (eV.symm g₂))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact Fintype.sum_equiv eV.symm _ (fun v => wireMultV u v) (fun _ => rfl)
    rw [hw_eq, Finset.sum_comm]
    rw [Fintype.sum_sum_type, Fintype.sum_option]
    have h_inl : ∀ i : ι, (∑ u : V, wireMultV u (Sum.inl i)) = 0 := fun i =>
      Finset.sum_eq_zero fun u _ => by rcases u with i' | opt <;> simp [wireMultV]
    have h_none : (∑ u : V, wireMultV u (Sum.inr none)) = 0 :=
      Finset.sum_eq_zero fun u _ => by
        rcases u with i' | opt
        · simp [wireMultV]
        · cases opt <;> simp [wireMultV]
    simp only [h_inl, Finset.sum_const_zero, h_none, zero_add]
    have : NeZero p := ⟨hp_pos.ne'⟩
    have hj_le : ∀ j : Fin e.numTerms, (∑ u : V, wireMultV u (Sum.inr (some j))) ≤
        (Fintype.card ι + 1) * m := by
      intro j
      rw [Fintype.sum_sum_type, Fintype.sum_option]
      have h_some_zero : (∑ j' : Fin e.numTerms, wireMultV (Sum.inr (some j')) (Sum.inr (some j))) =
          0 := by simp [wireMultV]
      rw [h_some_zero, add_zero]
      have h_none_le : wireMultV (Sum.inr none) (Sum.inr (some j)) ≤ m := by
        change (m / p) * ((e.term j).shift).val ≤ m
        have hlt : ((e.term j).shift).val ≤ p := (ZMod.val_lt _).le
        calc (m / p) * ((e.term j).shift).val ≤ (m / p) * p := Nat.mul_le_mul_left _ hlt
          _ = m := Nat.div_mul_cancel hp
      have h_inl_le : (∑ i : ι, wireMultV (Sum.inl i) (Sum.inr (some j))) ≤
          Fintype.card ι * m := by
        calc (∑ i : ι, wireMultV (Sum.inl i) (Sum.inr (some j)))
            ≤ ∑ _i : ι, m := by
              refine Finset.sum_le_sum fun i _ => ?_
              change (m / p) * ((e.term j).weights i).val ≤ m
              calc (m / p) * ((e.term j).weights i).val ≤ (m / p) * p :=
                    Nat.mul_le_mul_left _ (ZMod.val_lt _).le
                _ = m := Nat.div_mul_cancel hp
          _ = Fintype.card ι * m := by simp
      linarith
    calc (∑ j : Fin e.numTerms, ∑ u : V, wireMultV u (Sum.inr (some j)))
        ≤ ∑ _j : Fin e.numTerms, (Fintype.card ι + 1) * m :=
          Finset.sum_le_sum fun j _ => hj_le j
      _ = (Fintype.card ι + 1) * m * e.numTerms := by simp [mul_comm]
  · intro x
    have h_eq2 : C.eval x = ∑ v : V, (outMult (eV v) : ZMod q) *
        if baseCircuit.evalGate x (eV v) then 1 else 0 := by
      change (∑ g : Fin baseCircuit.numGates,
        (outMult g : ZMod q) * if baseCircuit.evalGate x g then 1 else 0) = _
      exact Fintype.sum_equiv eV.symm
        (fun g => (outMult g : ZMod q) * if baseCircuit.evalGate x g then 1 else 0)
        (fun v => (outMult (eV v) : ZMod q) * if baseCircuit.evalGate x (eV v) then 1 else 0)
        (fun g => by rw [eV.apply_symm_apply])
    rw [h_eq2, Fintype.sum_sum_type, Fintype.sum_option]
    have h_inl : ∀ i : ι, (outMult (eV (Sum.inl i)) : ZMod q) = 0 := fun i => by
      simp [outMult]
    have h_none : (outMult (eV (Sum.inr none)) : ZMod q) = 0 := by simp [outMult]
    simp only [h_inl, zero_mul, Finset.sum_const_zero, h_none, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : NeZero q := ⟨hq.ne'⟩
    have hout_j : (outMult (eV (Sum.inr (some j))) : ZMod q) = (e.term j).coeff := by
      simp [outMult]
    rw [hout_j, hterm_eval x j]
    simp only [ZpqTerm.eval, bMod]
    by_cases hzero : (∑ i : ι, (e.term j).weights i * if x i then 1 else 0) + (e.term j).shift = 0
    · simp
    · simp
  · intro g hg
    have : NeZero q := ⟨hq.ne'⟩
    change 0 < (match eV.symm g with | Sum.inr (some j) => ((e.term j).coeff).val | _ => 0) at hg
    change (match eV.symm g with | Sum.inr (some j) => ((e.term j).coeff).val | _ => 0) < q
    cases h : eV.symm g with
    | inl i => simp [h] at hg
    | inr opt =>
      cases opt with
      | none => simp [h] at hg
      | some j => simp only; exact ZMod.val_lt ((e.term j).coeff)
  · rintro Γ ⟨φ, hφ⟩
    let actV : Γ → V → V := fun π v => match v with
      | Sum.inl i => Sum.inl (π.1 i)
      | Sum.inr none => Sum.inr none
      | Sum.inr (some j) => Sum.inr (some (φ π j))
    let actEquiv : Γ → Equiv.Perm V := fun π =>
      { toFun := actV π
        invFun := actV π⁻¹
        left_inv := fun v => by
          cases v with
          | inl i => simp [actV]
          | inr opt =>
            cases opt with
            | none => rfl
            | some j => simp [actV]
        right_inv := fun v => by
          cases v with
          | inl i => simp [actV]
          | inr opt =>
            cases opt with
            | none => rfl
            | some j => simp [actV] }
    let actGate : Γ →* Equiv.Perm (Fin baseCircuit.numGates) :=
      { toFun := fun π => eV.symm.trans ((actEquiv π).trans eV)
        map_one' := by
          apply Equiv.ext; intro g
          simp only [Equiv.Perm.coe_one, id_eq, Equiv.trans_apply]
          have h1 : actEquiv 1 (eV.symm g) = eV.symm g := by
            rcases eV.symm g with i | opt
            · simp [actEquiv, actV]
            · cases opt <;> simp [actEquiv, actV]
          rw [h1, eV.apply_symm_apply]
        map_mul' := fun π₁ π₂ => by
          apply Equiv.ext; intro g
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.trans_apply,
            eV.symm_apply_apply]
          congr 1
          rcases eV.symm g with i | opt
          · simp [actEquiv, actV]
          · cases opt <;> simp [actEquiv, actV] }
    have hAut : ∀ π : Γ, actGate π ∈ baseCircuit.Aut := by
      intro π
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [actGate, baseCircuit, actEquiv, actV]
      · intro g₁ g₂
        change wireMultV (eV.symm (actGate π g₁)) (eV.symm (actGate π g₂)) =
          wireMultV (eV.symm g₁) (eV.symm g₂)
        have hact1 : eV.symm (actGate π g₁) = actV π (eV.symm g₁) := by
          simp [actGate, actEquiv]
        have hact2 : eV.symm (actGate π g₂) = actV π (eV.symm g₂) := by
          simp [actGate, actEquiv]
        rw [hact1, hact2]
        rcases eV.symm g₁ with i₁ | opt₁ <;> rcases eV.symm g₂ with i₂ | opt₂
        · rfl
        · cases opt₂ with
          | none => rfl
          | some j => simp only [actV, wireMultV, (hφ π j).2.2]
        · cases opt₁ <;> rfl
        · cases opt₁ with
          | none =>
            cases opt₂ with
            | none => rfl
            | some j => simp only [actV, wireMultV, (hφ π j).2.1]
          | some j₁ =>
            cases opt₂ <;> rfl
      · intro g R hlab
        change labelV (eV.symm (actGate π g)) = GateLabel.mod R
        have hact : eV.symm (actGate π g) = actV π (eV.symm g) := by
          simp [actGate, actEquiv]
        rw [hact]
        change labelV (eV.symm g) = GateLabel.mod R at hlab
        rcases h : eV.symm g with i | opt
        · simp [labelV, h] at hlab
        · cases opt with
          | none => simp only [h, labelV] at hlab; simpa [actV, labelV] using hlab
          | some j => simp only [h, labelV] at hlab; simpa [actV, labelV] using hlab
      · intro g
        change (∃ i, labelV (eV.symm g) = GateLabel.input i) ↔
          (∃ i, labelV (eV.symm (actGate π g)) = GateLabel.input i)
        have hact : eV.symm (actGate π g) = actV π (eV.symm g) := by
          simp [actGate, actEquiv]
        rw [hact]
        rcases eV.symm g with i | opt
        · exact ⟨fun _ => ⟨π.1 i, by simp [actV, labelV]⟩, fun _ => ⟨i, by simp [labelV]⟩⟩
        · cases opt <;> simp [actV, labelV]
    let φ' : Γ →* baseCircuit.Aut :=
      { toFun := fun π => ⟨actGate π, hAut π⟩
        map_one' := Subtype.ext (map_one actGate)
        map_mul' := fun π₁ π₂ => Subtype.ext (map_mul actGate π₁ π₂) }
    refine ⟨φ', ?_, ?_⟩
    · intro π
      apply Equiv.Perm.ext; intro i
      apply baseCircuit.inputGate_injective
      rw [← baseCircuit.actionHom_inputGate (φ' π) i]
      have hinp : baseCircuit.inputGate i = eV (Sum.inl i) :=
        (baseCircuit.eq_inputGate_of_label (g := eV (Sum.inl i))
          (by simp [baseCircuit, labelV])).symm
      have hinp2 : baseCircuit.inputGate (π.1 i) = eV (Sum.inl (π.1 i)) :=
        (baseCircuit.eq_inputGate_of_label (g := eV (Sum.inl (π.1 i)))
          (by simp [baseCircuit, labelV])).symm
      rw [hinp, hinp2]
      simp [φ', actGate, actEquiv, actV]
    · intro π g
      change outMult (actGate π g) = outMult g
      have hact : eV.symm (actGate π g) = actV π (eV.symm g) := by
        simp [actGate, actEquiv]
      dsimp only [outMult]
      rw [hact]
      rcases eV.symm g with i | opt
      · rfl
      · cases opt with
        | none => rfl
        | some j => simp [actV, (hφ π j).1]

lemma ModOutputCircuit.gateDepth_le_of_outWireMult_pos {m q : ℕ} {ι : Type*} [Fintype ι]
    (C : ModOutputCircuit m q ι) (hdep : C.depth ≤ 2) {g : Fin C.circuit.numGates}
    (hg : 0 < C.outWireMult g) : C.circuit.gateDepth g ≤ 1 := by
  have h1 : (if 0 < C.outWireMult g then C.circuit.gateDepth g + 1 else 0) ≤ C.depth :=
    Finset.le_sup (f := fun u => if 0 < C.outWireMult u then C.circuit.gateDepth u + 1 else 0)
      (Finset.mem_univ g)
  simp only [hg, ↓reduceIte] at h1
  omega

/-- The non-divisibility indicator `t_{q^ν}(x)` taking value `0` in `ZMod q` iff
`q ^ ν ∣ zeroWeight x`, and `1` otherwise. -/
@[expose] def tModPow (q ν : ℕ) {ι : Type*} [Fintype ι] (x : ι → Bool) : ZMod q :=
  if q ^ ν ∣ zeroWeight x then 0 else 1

theorem tModPow_eq_ite (q ν : ℕ) {ι : Type*} [Fintype ι] (x : ι → Bool) :
    tModPow q ν x = if q ^ ν ∣ zeroWeight x then 0 else 1 := rfl

private lemma choose_add_mul_prime_pow_modEq {q ν d : ℕ} (hq : q.Prime) (hν : 1 ≤ ν)
    (hdq : d < q ^ ν) (a c : ℕ) :
    (a + q ^ ν * c).choose d ≡ a.choose d [MOD q] := by
  have hper : choosePeriod q (q ^ ν - 1) ∣ q ^ ν := by
    rw [choosePeriod_eq_prod_primeFactors hq.ne_zero (q ^ ν - 1)]
    rw [hq.primeFactors, Finset.prod_singleton, Nat.Prime.factorization_self hq]
    refine pow_dvd_pow q ?_
    by_cases hsub : q ^ ν - 1 = 0
    · have : 1 < q ^ ν := one_lt_pow₀ hq.one_lt (by omega)
      omega
    · have hlog : Nat.log q (q ^ ν - 1) < ν :=
        (Nat.log_lt_iff_lt_pow hq.one_lt hsub).2 (Nat.sub_lt (pow_pos hq.pos ν) one_pos)
      omega
  rcases hper with ⟨k, hk⟩
  have hdk : d ≤ q ^ ν - 1 := Nat.le_pred_of_lt hdq
  rw [hk, mul_assoc]
  generalize k * c = m
  induction m with
  | zero => simp; rfl
  | succ m ih =>
    rw [mul_add, mul_one, ← add_assoc]
    exact (choose_add_choosePeriod_modEq hdk _).trans ih

private lemma choose_dvd_of_prime_pow_dvd {q ν d w : ℕ} (hq : q.Prime) (hν : 1 ≤ ν)
    (hd1 : 1 ≤ d) (hdq : d < q ^ ν) (hw : q ^ ν ∣ w) :
    q ∣ w.choose d := by
  rcases hw with ⟨c, rfl⟩
  have hmod := choose_add_mul_prime_pow_modEq hq hν hdq 0 c
  rw [zero_add, Nat.choose_eq_zero_of_lt hd1] at hmod
  exact Nat.dvd_of_mod_eq_zero hmod

private lemma choose_modEq_rem_of_prime_pow {q ν d w : ℕ} (hq : q.Prime) (hν : 1 ≤ ν)
    (hdq : d < q ^ ν) :
    w.choose d ≡ (w % q ^ ν).choose d [MOD q] := by
  have hdiv : w = w % q ^ ν + q ^ ν * (w / q ^ ν) := by
    have := Nat.div_add_mod w (q ^ ν)
    linarith
  conv_lhs => rw [hdiv]
  exact choose_add_mul_prime_pow_modEq hq hν hdq (w % q ^ ν) (w / q ^ ν)

private lemma tModPow_binomial_expansion {q ν n : ℕ} (hq : q.Prime) (hν : 1 ≤ ν)
    {w : ℕ} (hw : w ≤ n) :
    (if q ^ ν ∣ w then (0 : ZMod q) else 1) =
      ∑ d ∈ Finset.Ico 1 (min (q ^ ν) (n + 1)),
        ((-1 : ZMod q) ^ (d - 1)) * (w.choose d : ZMod q) := by
  have h_sum_top : (∑ d ∈ Finset.Ico 1 (min (q ^ ν) (n + 1)),
      ((-1 : ZMod q) ^ (d - 1)) * (w.choose d : ZMod q)) =
      ∑ d ∈ Finset.Ico 1 (q ^ ν),
        ((-1 : ZMod q) ^ (d - 1)) * (w.choose d : ZMod q) := by
    by_cases hqn : q ^ ν ≤ n + 1
    · simp [min_eq_left hqn]
    · have hnq : n + 1 ≤ q ^ ν := by omega
      rw [min_eq_right hnq]
      symm
      rw [← Finset.sum_Ico_consecutive
        (f := fun d => ((-1 : ZMod q) ^ (d - 1)) * (w.choose d : ZMod q))
        (m := 1) (n := n + 1) (k := q ^ ν) (by omega) hnq]
      have hzero : (∑ d ∈ Finset.Ico (n + 1) (q ^ ν),
          ((-1 : ZMod q) ^ (d - 1)) * (w.choose d : ZMod q)) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [Finset.mem_Ico] at hd
        have hlt : w < d := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
      simp [hzero]
  rw [h_sum_top]
  by_cases hdvd : q ^ ν ∣ w
  · simp only [hdvd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.mem_Ico] at hd
    have hdvd_ch : q ∣ w.choose d := choose_dvd_of_prime_pow_dvd hq hν hd.1 hd.2 hdvd
    have hz : (w.choose d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (w.choose d) q).2 hdvd_ch
    simp [hz]
  · simp only [hdvd, ↓reduceIte]
    let r := w % q ^ ν
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => hdvd (Nat.dvd_of_mod_eq_zero hr0)
    have hr_lt : r < q ^ ν := Nat.mod_lt w (pow_pos hq.pos ν)
    have hcongr : (∑ d ∈ Finset.Ico 1 (q ^ ν),
        ((-1 : ZMod q) ^ (d - 1)) * (w.choose d : ZMod q)) =
        ∑ d ∈ Finset.Ico 1 (q ^ ν),
          ((-1 : ZMod q) ^ (d - 1)) * (r.choose d : ZMod q) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_Ico] at hd
      have hmod := choose_modEq_rem_of_prime_pow (w := w) hq hν hd.2
      rw [(ZMod.natCast_eq_natCast_iff (w.choose d) (r.choose d) q).2 hmod]
    have hr_trunc : (∑ d ∈ Finset.Ico 1 (q ^ ν),
        ((-1 : ZMod q) ^ (d - 1)) * (r.choose d : ZMod q)) =
        ∑ d ∈ Finset.Ico 1 (r + 1),
          ((-1 : ZMod q) ^ (d - 1)) * (r.choose d : ZMod q) := by
      symm
      rw [← Finset.sum_Ico_consecutive
        (f := fun d => ((-1 : ZMod q) ^ (d - 1)) * (r.choose d : ZMod q))
        (m := 1) (n := r + 1) (k := q ^ ν) (by omega) (by omega)]
      have hzero : (∑ d ∈ Finset.Ico (r + 1) (q ^ ν),
          ((-1 : ZMod q) ^ (d - 1)) * (r.choose d : ZMod q)) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [Finset.mem_Ico] at hd
        simp [Nat.choose_eq_zero_of_lt (by omega : r < d)]
      simp [hzero]
    rw [hcongr, hr_trunc]
    have hbin : (((-1 : ZMod q) + 1) ^ r) =
        ∑ d ∈ Finset.range (r + 1), (-1 : ZMod q) ^ d * (r.choose d : ZMod q) := by
      rw [add_pow]
      simp [mul_comm]
    have hzero_pow : ((-1 : ZMod q) + 1) ^ r = 0 := by
      rw [neg_add_cancel, zero_pow hr_pos.ne']
    rw [hzero_pow, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive
        (f := fun d => (-1 : ZMod q) ^ d * (r.choose d : ZMod q))
        (m := 0) (n := 1) (k := r + 1) (by omega) (by omega)] at hbin
    have hhead : (∑ d ∈ Finset.Ico 0 1, (-1 : ZMod q) ^ d * (r.choose d : ZMod q)) = 1 := by
      have : Finset.Ico 0 1 = {0} := rfl
      rw [this, Finset.sum_singleton]
      simp
    rw [hhead] at hbin
    have hsum_neg : (∑ d ∈ Finset.Ico 1 (r + 1),
        (-1 : ZMod q) ^ d * (r.choose d : ZMod q)) = -1 :=
      eq_neg_of_add_eq_zero_right hbin.symm
    have hflip : (∑ d ∈ Finset.Ico 1 (r + 1),
        ((-1 : ZMod q) ^ (d - 1)) * (r.choose d : ZMod q)) =
        -(∑ d ∈ Finset.Ico 1 (r + 1), (-1 : ZMod q) ^ d * (r.choose d : ZMod q)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_Ico] at hd
      have hdpow : (-1 : ZMod q) ^ d = - ((-1 : ZMod q) ^ (d - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd.1, pow_add, pow_one]
        ring
      rw [hdpow]
      ring
    rw [hflip, hsum_neg, neg_neg]

private lemma poly_coeff_sum {R : Type*} [Semiring R] {α : Type*} (s : Finset α)
    (f : α → Polynomial R) (k : ℕ) :
    (∑ a ∈ s, f a).coeff k = ∑ a ∈ s, (f a).coeff k := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]

private lemma cyclotomicPoly_natDegree {p q : ℕ} (hp : 2 ≤ p) (hq : 1 < q) :
    (∑ j ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod q)) ^ j).natDegree = p - 1 ∧
    (∑ j ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod q)) ^ j).Monic := by
  let Φ : Polynomial (ZMod q) := ∑ j ∈ Finset.range p, Polynomial.X ^ j
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 (by omega)
  have hcoeff_ge : ∀ k, p ≤ k → Φ.coeff k = 0 := fun k hk => by
    simp only [Φ, poly_coeff_sum, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp [show k ≠ j by omega]
  have hcoeff_top : Φ.coeff (p - 1) = 1 := by
    simp only [Φ, poly_coeff_sum, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (p - 1)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.2 (by omega))
  have hdeg_le : Φ.natDegree ≤ p - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => hcoeff_ge k (by omega)
  have hdeg_ge : p - 1 ≤ Φ.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact one_ne_zero)
  have hdeg : Φ.natDegree = p - 1 := le_antisymm hdeg_le hdeg_ge
  refine ⟨hdeg, ?_⟩
  change Φ.coeff Φ.natDegree = 1
  rw [hdeg, hcoeff_top]

private lemma one_sub_X_mul_invPoly {p q : ℕ} (hp : 1 ≤ p) :
    (1 - (Polynomial.X : Polynomial (ZMod q))) *
      (∑ j ∈ Finset.range p,
        ((p - 1 - j : ℕ) : Polynomial (ZMod q)) * Polynomial.X ^ j) =
      (p : Polynomial (ZMod q)) -
        ∑ j ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod q)) ^ j := by
  let uP : Polynomial (ZMod q) :=
    ∑ j ∈ Finset.range p, ((p - 1 - j : ℕ) : Polynomial (ZMod q)) * Polynomial.X ^ j
  let Φ : Polynomial (ZMod q) := ∑ j ∈ Finset.range p, Polynomial.X ^ j
  change (1 - Polynomial.X) * uP = (p : Polynomial (ZMod q)) - Φ
  ext k
  rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_sub]
  have huP_coeff : ∀ m : ℕ,
      uP.coeff m = if m < p then ((p - 1 - m : ℕ) : ZMod q) else 0 := by
    intro m
    simp only [uP, poly_coeff_sum]
    have hterm : ∀ j, (((p - 1 - j : ℕ) : Polynomial (ZMod q)) * Polynomial.X ^ j).coeff m =
        if j = m then ((p - 1 - j : ℕ) : ZMod q) else 0 := fun j => by
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
      by_cases hjm : m = j
      · subst hjm; simp
      · simp [hjm, Ne.symm hjm]
    simp_rw [hterm]
    split_ifs with hm
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hj; simp [hj]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.2 hm)
    · refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp [show j ≠ m by omega]
  have hΦ_coeff : ∀ m : ℕ, Φ.coeff m = if m < p then (1 : ZMod q) else 0 := by
    intro m
    simp only [Φ, poly_coeff_sum, Polynomial.coeff_X_pow]
    split_ifs with hm
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.2 hm)
    · refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp [show m ≠ j by omega]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, sub_zero, huP_coeff 0, hΦ_coeff 0]
    have hp_lt : 0 < p := hp
    simp only [hp_lt, ↓reduceIte]
    have hnat0 : ((p : Polynomial (ZMod q)).coeff 0) = (p : ZMod q) := by
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_zero]
    rw [hnat0]
    have hsub : p - 1 - 0 = p - 1 := by omega
    rw [hsub]
    have hnat : (p - 1 : ℕ) + 1 = p := Nat.sub_add_cancel hp
    calc ((p - 1 : ℕ) : ZMod q) = ((p - 1 : ℕ) : ZMod q) + 1 - 1 := by ring
      _ = (((p - 1 + 1 : ℕ) : ZMod q)) - 1 := by push_cast; rfl
      _ = (p : ZMod q) - 1 := by rw [hnat]
  | succ k =>
    rw [Polynomial.coeff_X_mul, huP_coeff (k + 1), huP_coeff k, hΦ_coeff (k + 1)]
    have hnat0 : ((p : Polynomial (ZMod q)).coeff (k + 1)) = 0 := by
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_succ]
    rw [hnat0]
    by_cases hk1 : k + 1 < p
    · have hk : k < p := by omega
      simp only [hk1, ↓reduceIte, hk, zero_sub]
      have heq : p - 1 - k = (p - 1 - (k + 1)) + 1 := by omega
      rw [heq]
      push_cast
      ring
    · by_cases hk : k < p
      · have hkp : k = p - 1 := by omega
        subst hkp
        simp [hk1, hk]
      · simp [hk1, hk]

private lemma cyclotomic_dvd_X_pow_sub_X_pow_mod {p q : ℕ} (a : ℕ) :
    (∑ j ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod q)) ^ j) ∣
      (Polynomial.X ^ a - Polynomial.X ^ (a % p)) := by
  let Φ : Polynomial (ZMod q) := ∑ j ∈ Finset.range p, Polynomial.X ^ j
  have h1 : Φ ∣ Polynomial.X ^ p - 1 := by
    refine ⟨Polynomial.X - 1, ?_⟩
    rw [Finset.sum_mul]
    have h_diff : ∀ j ∈ Finset.range p,
        (Polynomial.X : Polynomial (ZMod q)) ^ j * (Polynomial.X - 1) =
          Polynomial.X ^ (j + 1) - Polynomial.X ^ j := fun j _ => by ring
    rw [Finset.sum_congr rfl h_diff,
      Finset.sum_range_sub (fun j => (Polynomial.X : Polynomial (ZMod q)) ^ j) p]
    simp
  have h2 : Φ ∣ Polynomial.X ^ (p * (a / p)) - 1 := by
    have hk : ∀ k : ℕ, Φ ∣ Polynomial.X ^ (p * k) - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : (Polynomial.X : Polynomial (ZMod q)) ^ (p * (k + 1)) - 1 =
            Polynomial.X ^ p * (Polynomial.X ^ (p * k) - 1) + (Polynomial.X ^ p - 1) := by
          rw [mul_add, mul_one, pow_add]; ring
        rw [hstep]
        exact dvd_add (ih.mul_left _) h1
    exact hk (a / p)
  have ha : a = a % p + p * (a / p) := by
    have := Nat.div_add_mod a p
    linarith
  have hfac : (Polynomial.X : Polynomial (ZMod q)) ^ a - Polynomial.X ^ (a % p) =
      Polynomial.X ^ (a % p) * (Polynomial.X ^ (p * (a / p)) - 1) := by
    conv_lhs => arg 1; arg 2; rw [ha]
    rw [pow_add]
    ring
  rw [hfac]
  exact h2.mul_left _

private lemma dvd_prod_sub_prod_of_dvd_sub {R : Type*} [CommRing R] {Φ : R} {ι : Type*}
    (I : Finset ι) (f g : ι → R) (h : ∀ i ∈ I, Φ ∣ f i - g i) :
    Φ ∣ (∏ i ∈ I, f i) - (∏ i ∈ I, g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := h a (Finset.mem_insert_self a I)
    have hI := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hsplit : f a * ∏ i ∈ I, f i - g a * ∏ i ∈ I, g i =
        (f a - g a) * (∏ i ∈ I, f i) + g a * ((∏ i ∈ I, f i) - (∏ i ∈ I, g i)) := by ring
    rw [hsplit]
    exact dvd_add (hfa.mul_right _) (hI.mul_left _)

private lemma modByMonic_coeff0_sum {q : ℕ} {Φ : Polynomial (ZMod q)}
    {α : Type*} (s : Finset α) (f : α → Polynomial (ZMod q)) :
    ((∑ a ∈ s, f a) %ₘ Φ).coeff 0 = ∑ a ∈ s, (f a %ₘ Φ).coeff 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Polynomial.add_modByMonic, Polynomial.coeff_add, ih]

private lemma coeff0_C_mul_modByMonic {R : Type*} [CommRing R] [Nontrivial R]
    (c : R) (f Φ : Polynomial R) (hΦ : Φ.Monic) :
    ((Polynomial.C c * f) %ₘ Φ).coeff 0 = c * (f %ₘ Φ).coeff 0 := by
  have hdvd : Φ ∣ Polynomial.C c * f - Polynomial.C c * (f %ₘ Φ) := by
    refine ⟨Polynomial.C c * (f /ₘ Φ), ?_⟩
    have hdiv := Polynomial.modByMonic_add_div f Φ
    calc Polynomial.C c * f - Polynomial.C c * (f %ₘ Φ)
        = Polynomial.C c * (f - f %ₘ Φ) := by ring
      _ = Polynomial.C c * (Φ * (f /ₘ Φ)) := by rw [eq_sub_of_add_eq' hdiv]
      _ = Φ * (Polynomial.C c * (f /ₘ Φ)) := by ring
  have hmod_eq : (Polynomial.C c * f) %ₘ Φ = (Polynomial.C c * (f %ₘ Φ)) %ₘ Φ := by
    have h0 : (Polynomial.C c * f - Polynomial.C c * (f %ₘ Φ)) %ₘ Φ = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hΦ).2 hdvd
    rw [Polynomial.sub_modByMonic] at h0
    exact sub_eq_zero.1 h0
  have hdeg_le : (Polynomial.C c * (f %ₘ Φ)).degree ≤ (f %ₘ Φ).degree := by
    have h1 := Polynomial.degree_mul_le (Polynomial.C c) (f %ₘ Φ)
    have h2 : (Polynomial.C c).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
    calc (Polynomial.C c * (f %ₘ Φ)).degree
        ≤ (Polynomial.C c).degree + (f %ₘ Φ).degree := h1
      _ ≤ (0 : WithBot ℕ) + (f %ₘ Φ).degree := by gcongr
      _ = (f %ₘ Φ).degree := zero_add _
  have hdeg_lt : (Polynomial.C c * (f %ₘ Φ)).degree < Φ.degree :=
    lt_of_le_of_lt hdeg_le (Polynomial.degree_modByMonic_lt f hΦ)
  rw [hmod_eq, (Polynomial.modByMonic_eq_self_iff hΦ).2 hdeg_lt, Polynomial.coeff_C_mul]

private lemma choose_le_pow_self (n d : ℕ) : n.choose d ≤ n ^ d := by
  calc n.choose d ≤ d.factorial * n.choose d :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)
    _ = n.descFactorial d := (Nat.descFactorial_eq_factorial_mul_choose n d).symm
    _ ≤ n ^ d := Nat.descFactorial_le_pow n d

/-- **Lemma 23**: For distinct primes `p ≠ q` dividing `m` and any `ν : ℕ`, the function `t_{q^ν}`
is expressible as a `Sym_n`-symmetric `ℤ_{pq}`-expression with at most
`q ^ ν * (Fintype.card ι) ^ (q ^ ν) * 2 ^ (q ^ ν) * (2 * p)` terms, and is realised by a
depth-2 `Sym_n`-symmetric `MOD_m`-circuit of output type `q`. -/
theorem lemma_23_mod_power_indicator {p q ν m : ℕ} {ι : Type*} [Fintype ι]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hm : 0 < m) (hpm : p ∣ m) (_hqm : q ∣ m) :
    ∃ e : ZpqExpr p q ι,
      e.numTerms ≤ q ^ ν * (Fintype.card ι) ^ (q ^ ν) * 2 ^ (q ^ ν) * (2 * p) ∧
      (∀ x, e.eval x = tModPow q ν x) ∧
      e.IsSymmetric ⊤ ∧
      ∃ C : ModOutputCircuit m q ι,
        C.depth ≤ 2 ∧
        C.circuit.numGates = Fintype.card ι + 1 + e.numTerms ∧
        C.circuit.numWires ≤ (Fintype.card ι + 1) * m * e.numTerms ∧
        (∀ x, C.eval x = tModPow q ν x) ∧
        (∀ g, 0 < C.outWireMult g → C.outWireMult g < q) ∧
        C.IsSymmetric ⊤ := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 hq.one_lt.ne'
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hν : ν = 0
  · subst hν
    let e : ZpqExpr p q ι :=
      { numTerms := 0
        term := Fin.elim0 }
    have heval : ∀ x, e.eval x = tModPow q 0 x := fun x => by
      simp [e, ZpqExpr.eval, tModPow]
    have hsym : e.IsSymmetric ⊤ :=
      ⟨1, fun π j => Fin.elim0 j⟩
    obtain ⟨C, hdep, hng, hnw, hceval, hout, hcsym⟩ :=
      lemma_22_zpqExpr_realisable hm hpm hq.pos e
    exact ⟨e, Nat.zero_le _, heval, hsym, C, hdep, hng, hnw, fun x => (hceval x).trans (heval x),
      hout, hcsym ⊤ hsym⟩
  have hν_pos : 1 ≤ ν := Nat.pos_of_ne_zero hν
  let R := Polynomial (ZMod q)
  let Φ : R := ∑ j ∈ Finset.range p, Polynomial.X ^ j
  obtain ⟨hΦ_deg, hΦ_monic⟩ := cyclotomicPoly_natDegree (q := q) hp.two_le hq.one_lt
  let invSumP : R :=
    ∑ j ∈ Finset.range p, ((p - 1 - j : ℕ) : R) * Polynomial.X ^ j
  let pInv : ZMod q := (p : ZMod q)⁻¹
  let uPoly : R := Polynomial.C pInv * invSumP
  have hu_inv : Φ ∣ 1 - uPoly * (1 - Polynomial.X) := by
    have hid := one_sub_X_mul_invPoly (p := p) (q := q) hp.pos
    change (1 - Polynomial.X) * invSumP = (p : R) - Φ at hid
    refine ⟨Polynomial.C pInv, ?_⟩
    have hmul : Polynomial.C pInv * ((1 - Polynomial.X) * invSumP) =
        Polynomial.C pInv * ((p : R) - Φ) := by rw [hid]
    have hCp : Polynomial.C pInv * (p : R) = 1 := by
      dsimp only [pInv]
      rw [← Polynomial.C_eq_natCast, ← Polynomial.C_mul, mul_comm,
        ZMod.coe_mul_inv_eq_one p ((Nat.coprime_primes hp hq).2 hpq), map_one]
    calc 1 - uPoly * (1 - Polynomial.X)
        = Polynomial.C pInv * (p : R) - Polynomial.C pInv * ((1 - Polynomial.X) * invSumP) := by
            rw [hCp]; simp [uPoly]; ring
      _ = Polynomial.C pInv * (p : R) - Polynomial.C pInv * ((p : R) - Φ) := by rw [hmul]
      _ = Φ * Polynomial.C pInv := by ring
  let L : R → ZMod q := fun f => (f %ₘ Φ).coeff 0
  have hL_congr : ∀ {f g : R}, Φ ∣ f - g → L f = L g := fun {f g} hfg => by
    have hmod : (f - g) %ₘ Φ = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hΦ_monic).2 hfg
    rw [Polynomial.sub_modByMonic] at hmod
    have hrem : f %ₘ Φ = g %ₘ Φ := sub_eq_zero.1 hmod
    simp [L, hrem]
  have hL_add : ∀ f g : R, L (f + g) = L f + L g := fun f g => by
    simp only [L]
    rw [Polynomial.add_modByMonic, Polynomial.coeff_add]
  have hL_smul : ∀ (c : ZMod q) (f : R), L (Polynomial.C c * f) = c * L f := fun c f =>
    coeff0_C_mul_modByMonic c f Φ hΦ_monic
  have hL_one : L 1 = 1 := by
    have hdeg1 : (1 : R).degree < Φ.degree := by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hΦ_monic.ne_zero, hΦ_deg]
      simpa using Nat.cast_lt (α := WithBot ℕ).2 (show 0 < p - 1 by have := hp.two_le; omega)
    have hmod1 : (1 : R) %ₘ Φ = 1 := (Polynomial.modByMonic_eq_self_iff hΦ_monic).2 hdeg1
    simp [L, hmod1]
  have hL_X_pow_rem : ∀ r < p,
      L (Polynomial.X ^ r) = bMod p q ((r : ZMod p) + 1) - bMod p q (r : ZMod p) := by
    intro r hr
    have hb : bMod p q ((r : ZMod p) + 1) - bMod p q (r : ZMod p) =
        if r = 0 then (1 : ZMod q) else if r = p - 1 then -1 else 0 := by
      by_cases hr0 : r = 0
      · subst hr0
        have h1ne : (1 : ZMod p) ≠ 0 := by
          rw [← Nat.cast_one, ne_eq, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt one_pos hp.one_lt
        simp [bMod, h1ne]
      · have hr_ne : (r : ZMod p) ≠ 0 := by
          rw [ne_eq, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) hr
        by_cases hrp : r = p - 1
        · subst hrp
          have hr1_eq : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
            have : (p - 1 : ℕ) + 1 = p := Nat.sub_add_cancel hp.pos
            calc ((p - 1 : ℕ) : ZMod p) + 1 = (((p - 1 + 1 : ℕ) : ZMod p)) := by push_cast; rfl
              _ = (p : ZMod p) := by rw [this]
              _ = 0 := ZMod.natCast_self p
          simp [bMod, hr0, hr_ne, hr1_eq]
        · have hr1_ne : (r : ZMod p) + 1 ≠ 0 := by
            have heq : (r : ZMod p) + 1 = ((r + 1 : ℕ) : ZMod p) := by push_cast; rfl
            rw [heq, ne_eq, ZMod.natCast_eq_zero_iff]
            exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          simp [bMod, hr0, hrp, hr_ne, hr1_ne]
    rw [hb]
    by_cases hrp : r = p - 1
    · subst hrp
      have hsub_deg : (Polynomial.X ^ (p - 1) - Φ).degree < Φ.degree := by
        rw [Polynomial.degree_eq_natDegree hΦ_monic.ne_zero, hΦ_deg]
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro k hk
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
        simp only [Φ]
        rw [poly_coeff_sum]
        simp_rw [Polynomial.coeff_X_pow]
        by_cases hk_eq : k = p - 1
        · subst hk_eq
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single (p - 1)]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro hmem; exfalso; exact hmem (Finset.mem_range.2 (by omega))
        · simp only [hk_eq, ↓reduceIte]
          have : (∑ x ∈ Finset.range p, if k = x then (1 : ZMod q) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [Finset.mem_range] at hj
            simp [show k ≠ j by omega]
          simp [this]
      have hmod_eq : (Polynomial.X ^ (p - 1)) %ₘ Φ = Polynomial.X ^ (p - 1) - Φ := by
        have hself := (Polynomial.modByMonic_eq_self_iff hΦ_monic).2 hsub_deg
        calc (Polynomial.X ^ (p - 1)) %ₘ Φ
            = ((Polynomial.X ^ (p - 1) - Φ) + Φ * 1) %ₘ Φ := by congr 1; ring
          _ = (Polynomial.X ^ (p - 1) - Φ) %ₘ Φ := by
              rw [Polynomial.add_modByMonic, mul_one,
                (Polynomial.modByMonic_eq_zero_iff_dvd hΦ_monic).2 dvd_rfl, add_zero]
          _ = Polynomial.X ^ (p - 1) - Φ := hself
      have hp0 : ¬ p - 1 = 0 := by have := hp.two_le; omega
      simp only [hp0, ↓reduceIte]
      simp only [L, hmod_eq]
      have hne0 : ¬ (0 = p - 1) := Ne.symm hp0
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
      simp only [hne0, ↓reduceIte, zero_sub]
      simp only [Φ]
      rw [poly_coeff_sum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [Polynomial.coeff_X_pow, Ne.symm hj]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.2 hp.pos)
    · have hr_lt_deg : (Polynomial.X ^ r : R).degree < Φ.degree := by
        rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hΦ_monic.ne_zero, hΦ_deg]
        simpa using Nat.cast_lt (α := WithBot ℕ).2 (show r < p - 1 by omega)
      have hmod_eq : (Polynomial.X ^ r : R) %ₘ Φ = Polynomial.X ^ r :=
        (Polynomial.modByMonic_eq_self_iff hΦ_monic).2 hr_lt_deg
      simp only [L, hmod_eq, hrp, ↓reduceIte]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hr0' : ¬ (0 = r) := fun h => hr0 h.symm
        simp [hr0, hr0']
  have hL_X_pow : ∀ a : ℕ,
      L (Polynomial.X ^ a) = bMod p q ((a : ZMod p) + 1) - bMod p q (a : ZMod p) := by
    intro a
    have hdvd := cyclotomic_dvd_X_pow_sub_X_pow_mod (p := p) (q := q) a
    rw [hL_congr hdvd, hL_X_pow_rem (a % p) (Nat.mod_lt a hp.pos)]
    have hmodp : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := ZMod.natCast_mod a p
    rw [hmodp]
  let cFn (d k : ℕ) (j : Fin (p - 1)) : ZMod q :=
    ((uPoly ^ d * (-Polynomial.X) ^ (d - k)) %ₘ Φ).coeff j.val
  have hcoeff_mod : ∀ d k : ℕ,
      Φ ∣ uPoly ^ d * (-Polynomial.X) ^ (d - k) -
        ∑ j : Fin (p - 1), Polynomial.C (cFn d k j) * Polynomial.X ^ j.val := by
    intro d k
    let rem := (uPoly ^ d * (-Polynomial.X) ^ (d - k)) %ₘ Φ
    have hΦ_ne1 : Φ ≠ 1 := by
      intro h1
      have := congrArg Polynomial.natDegree h1
      rw [hΦ_deg, Polynomial.natDegree_one] at this
      have := hp.two_le
      omega
    have hdeg : rem.natDegree < p - 1 := by
      rw [← hΦ_deg]
      exact Polynomial.natDegree_modByMonic_lt _ hΦ_monic hΦ_ne1
    have hsum_eq : rem =
      ∑ j : Fin (p - 1), Polynomial.C (rem.coeff j.val) * Polynomial.X ^ j.val := by
      have h1 : rem =
        ∑ j ∈ Finset.range (p - 1), Polynomial.C (rem.coeff j) * Polynomial.X ^ j := by
        ext m
        simp only [poly_coeff_sum, Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m < p - 1
        · rw [Finset.sum_eq_single m]
          · simp
          · intro j _ hj; simp only [ite_eq_right_iff]; intro heq; exact absurd heq.symm hj
          · intro hmem; exfalso; exact hmem (Finset.mem_range.2 hm)
        · have hz : rem.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hz]
          symm
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hne : m ≠ j := by omega
          simp [hne]
      conv_lhs => rw [h1, ← Fin.sum_univ_eq_sum_range]
    have hrem_eq : ∀ j : Fin (p - 1), rem.coeff j.val = cFn d k j := fun _ => rfl
    simp_rw [← hrem_eq, ← hsum_eq]
    exact ⟨(uPoly ^ d * (-Polynomial.X) ^ (d - k)) /ₘ Φ, by
      have hdiv := Polynomial.modByMonic_add_div (uPoly ^ d * (-Polynomial.X) ^ (d - k)) Φ
      exact (eq_sub_of_add_eq' hdiv).symm⟩
  let D := min (q ^ ν) (Fintype.card ι + 1)
  let DSet : Finset ℕ := Finset.Ico 1 D
  let TIdx :=
    { x : DSet × Finset ι × Finset ι × Fin (p - 1) × Bool //
      x.2.1.card = x.1.1 ∧ x.2.2.1 ⊆ x.2.1 }
  let TSig :=
    Σ d : DSet,
      Σ I : {I : Finset ι // I ∈ (Finset.univ : Finset ι).powersetCard d.1},
        {S : Finset ι // S ∈ I.1.powerset} × Fin (p - 1) × Bool
  let eSig : TIdx ≃ TSig :=
    { toFun := fun ⟨⟨d, I, S, j, b⟩, hI, hS⟩ =>
        ⟨d, ⟨I, Finset.mem_powersetCard.2 ⟨Finset.subset_univ I, hI⟩⟩,
          ⟨S, Finset.mem_powerset.2 hS⟩, j, b⟩
      invFun := fun ⟨d, ⟨I, hI⟩, ⟨S, hS⟩, j, b⟩ =>
        ⟨⟨d, I, S, j, b⟩, (Finset.mem_powersetCard.1 hI).2, Finset.mem_powerset.1 hS⟩
      left_inv := fun ⟨⟨_, _, _, _, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ => rfl }
  let eT : TIdx ≃ Fin (Fintype.card TIdx) := Fintype.equivFin TIdx
  let termOf : TIdx → ZpqTerm p q ι := fun ⟨⟨d, _, S, j, b⟩, _⟩ =>
    let baseCoeff := ((-1 : ZMod q) ^ (d.1 - 1)) * cFn d.1 S.card j
    { coeff := if b then baseCoeff else -baseCoeff
      weights := fun i => if i ∈ S then 1 else 0
      shift := if b then (j.val : ZMod p) + 1 else (j.val : ZMod p) }
  let e : ZpqExpr p q ι :=
    { numTerms := Fintype.card TIdx
      term := fun idx => termOf (eT.symm idx) }
  have hcard_le : e.numTerms ≤ q ^ ν * (Fintype.card ι) ^ (q ^ ν) * 2 ^ (q ^ ν) * (2 * p) := by
    change Fintype.card TIdx ≤ _
    rw [Fintype.card_congr eSig, Fintype.card_sigma]
    have h_each : ∀ d : DSet,
        Fintype.card (Σ I : {I : Finset ι // I ∈ (Finset.univ : Finset ι).powersetCard d.1},
          {S : Finset ι // S ∈ I.1.powerset} × Fin (p - 1) × Bool) ≤
          (Fintype.card ι) ^ (q ^ ν) * 2 ^ (q ^ ν) * (2 * p) := by
      intro ⟨d, hd⟩
      have hd_ico : 1 ≤ d ∧ d < D := Finset.mem_Ico.1 hd
      rw [Fintype.card_sigma]
      have hI_card : ∀ I : {I : Finset ι // I ∈ (Finset.univ : Finset ι).powersetCard d},
          Fintype.card ({S : Finset ι // S ∈ I.1.powerset} × Fin (p - 1) × Bool) ≤
            2 ^ (q ^ ν) * (2 * p) := by
        intro ⟨I, hI⟩
        have hI_card_eq : I.card = d := (Finset.mem_powersetCard.1 hI).2
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        have hS_card : Fintype.card {S : Finset ι // S ∈ I.powerset} = 2 ^ d := by
          rw [Fintype.card_coe, Finset.card_powerset, hI_card_eq]
        rw [hS_card]
        refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) ?_
        have hp_le : (p - 1) * 2 ≤ 2 * p := by omega
        exact hp_le
      have hnum_I :
          Fintype.card {I : Finset ι // I ∈ (Finset.univ : Finset ι).powersetCard d} =
            (Fintype.card ι).choose d := by
        rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
      have h_pow : (Fintype.card ι).choose d ≤ (Fintype.card ι) ^ (q ^ ν) := by
        have hdn : d ≤ Fintype.card ι := by omega
        by_cases hn0 : Fintype.card ι = 0
        · omega
        · calc (Fintype.card ι).choose d ≤ (Fintype.card ι) ^ d := choose_le_pow_self _ _
            _ ≤ (Fintype.card ι) ^ (q ^ ν) :=
              Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn0) (by omega)
      calc (∑ I : {I : Finset ι // I ∈ (Finset.univ : Finset ι).powersetCard d},
            Fintype.card ({S : Finset ι // S ∈ I.1.powerset} × Fin (p - 1) × Bool))
          ≤ ∑ _I : {I : Finset ι // I ∈ (Finset.univ : Finset ι).powersetCard d},
              2 ^ (q ^ ν) * (2 * p) :=
            Finset.sum_le_sum fun I _ => hI_card I
        _ = Fintype.card {I : Finset ι // I ∈ (Finset.univ : Finset ι).powersetCard d} *
              (2 ^ (q ^ ν) * (2 * p)) := by simp
        _ ≤ (Fintype.card ι) ^ (q ^ ν) * (2 ^ (q ^ ν) * (2 * p)) := by
            rw [hnum_I]; exact Nat.mul_le_mul_right _ h_pow
        _ = (Fintype.card ι) ^ (q ^ ν) * 2 ^ (q ^ ν) * (2 * p) := by ring
    have hD_card : Fintype.card DSet ≤ q ^ ν := by
      rw [Fintype.card_coe]
      simp only [DSet, Nat.card_Ico]
      omega
    calc (∑ d : DSet,
          Fintype.card (Σ I : {I : Finset ι // I ∈ (Finset.univ : Finset ι).powersetCard d.1},
            {S : Finset ι // S ∈ I.1.powerset} × Fin (p - 1) × Bool))
        ≤ ∑ _d : DSet, (Fintype.card ι) ^ (q ^ ν) * 2 ^ (q ^ ν) * (2 * p) :=
          Finset.sum_le_sum fun d _ => h_each d
      _ = Fintype.card DSet * ((Fintype.card ι) ^ (q ^ ν) * 2 ^ (q ^ ν) * (2 * p)) := by simp
      _ ≤ q ^ ν * ((Fintype.card ι) ^ (q ^ ν) * 2 ^ (q ^ ν) * (2 * p)) :=
          Nat.mul_le_mul_right _ hD_card
      _ = q ^ ν * (Fintype.card ι) ^ (q ^ ν) * 2 ^ (q ^ ν) * (2 * p) := by ring
  have heval : ∀ x, e.eval x = tModPow q ν x := by
    intro x
    have hw_le : zeroWeight x ≤ Fintype.card ι := by
      rw [zeroWeight_eq_card]
      exact Finset.card_filter_le _ _
    have h_bin := tModPow_binomial_expansion (n := Fintype.card ι) hq hν_pos hw_le
    change _ = if q ^ ν ∣ zeroWeight x then 0 else 1
    rw [h_bin]
    have h_subset_count : ∀ d : ℕ,
        ((zeroWeight x).choose d : ZMod q) =
          ∑ I ∈ (Finset.univ : Finset ι).powersetCard d,
            ∏ i ∈ I, (if x i then (0 : ZMod q) else 1) := by
      intro d
      let Z := Finset.univ.filter fun i : ι => !x i
      have hcardZ : Z.card = zeroWeight x := rfl
      rw [← hcardZ, ← Finset.card_powersetCard d Z]
      have h_ind : ∀ I ∈ (Finset.univ : Finset ι).powersetCard d,
          (∏ i ∈ I, (if x i then (0 : ZMod q) else 1)) =
            if I ∈ Z.powersetCard d then (1 : ZMod q) else 0 := by
        intro I hI
        rw [Finset.mem_powersetCard] at hI
        by_cases hIZ : I ⊆ Z
        · have hmem : I ∈ Z.powersetCard d := Finset.mem_powersetCard.2 ⟨hIZ, hI.2⟩
          simp only [hmem, ↓reduceIte]
          refine Finset.prod_eq_one fun i hi => ?_
          have hiZ : i ∈ Z := hIZ hi
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hiZ
          simp [hiZ]
        · have hnmem : I ∉ Z.powersetCard d := fun hm =>
            hIZ (Finset.mem_powersetCard.1 hm).1
          simp only [hnmem, ↓reduceIte]
          obtain ⟨i₀, hi₀I, hi₀Z⟩ := Finset.not_subset.1 hIZ
          have hx1 : x i₀ = true := by
            simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hi₀Z
            cases h : x i₀ <;> simp_all
          exact Finset.prod_eq_zero hi₀I (by simp [hx1])
      rw [Finset.sum_congr rfl h_ind, Finset.sum_boole]
      congr 2
      ext I
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨hIZ, hId⟩ => ⟨hId, ⟨hIZ, hId⟩⟩, fun h => h.2⟩
    have h_prod_eval : ∀ d (I : Finset ι), I.card = d →
        (∏ i ∈ I, (if x i then (0 : ZMod q) else 1)) =
          ∑ S ∈ I.powerset, ∑ j : Fin (p - 1),
            cFn d S.card j *
              (bMod p q ((∑ i ∈ S, if x i then (1 : ZMod p) else 0) + (j.val : ZMod p) + 1) -
               bMod p q ((∑ i ∈ S, if x i then (1 : ZMod p) else 0) + (j.val : ZMod p))) := by
      intro d I hdI
      have hL_prod : L (∏ i ∈ I, (if x i then (0 : R) else 1)) =
          ∏ i ∈ I, (if x i then (0 : ZMod q) else 1) := by
        by_cases hzero : ∃ i ∈ I, x i = true
        · obtain ⟨i₀, hi₀I, hi₀x⟩ := hzero
          have hl : (∏ i ∈ I, (if x i then (0 : R) else 1)) = 0 :=
            Finset.prod_eq_zero hi₀I (by simp [hi₀x])
          have hr : (∏ i ∈ I, (if x i then (0 : ZMod q) else 1)) = 0 :=
            Finset.prod_eq_zero hi₀I (by simp [hi₀x])
          simp [L, hl, hr]
        · push Not at hzero
          have hl : (∏ i ∈ I, (if x i then (0 : R) else 1)) = 1 :=
            Finset.prod_eq_one fun i hi => by simp [hzero i hi]
          have hr : (∏ i ∈ I, (if x i then (0 : ZMod q) else 1)) = 1 :=
            Finset.prod_eq_one fun i hi => by simp [hzero i hi]
          rw [hl, hr, hL_one]
      rw [← hL_prod]
      have hdvd1 : Φ ∣ (∏ i ∈ I, (if x i then (0 : R) else 1)) -
          (uPoly ^ d * ∏ i ∈ I, (Polynomial.X ^ (if x i then 1 else 0) - Polynomial.X)) := by
        rw [← hdI, ← Finset.prod_const uPoly, ← Finset.prod_mul_distrib]
        refine dvd_prod_sub_prod_of_dvd_sub I _ _ fun i _ => ?_
        cases hxi : x i
        · simp [hu_inv]
        · simp
      have hexp : uPoly ^ d * ∏ i ∈ I, (Polynomial.X ^ (if x i then 1 else 0) - Polynomial.X) =
          ∑ S ∈ I.powerset,
            (uPoly ^ d * (-Polynomial.X) ^ (d - S.card)) *
              Polynomial.X ^ (∑ i ∈ S, if x i then 1 else 0) := by
        have hprod_sub : (∏ i ∈ I, (Polynomial.X ^ (if x i then 1 else 0) + (-Polynomial.X : R))) =
            ∑ S ∈ I.powerset, (∏ i ∈ S, Polynomial.X ^ (if x i then 1 else 0)) *
              (∏ _i ∈ I \ S, (-Polynomial.X : R)) :=
          Finset.prod_add (fun i => Polynomial.X ^ (if x i then 1 else 0))
            (fun _ => -Polynomial.X) I
        simp_rw [sub_eq_add_neg, hprod_sub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.mem_powerset] at hS
        rw [Finset.prod_const, Finset.card_sdiff_of_subset hS, hdI, Finset.prod_pow_eq_pow_sum]
        ring
      have hdvd2 : Φ ∣
          (∑ S ∈ I.powerset,
            (uPoly ^ d * (-Polynomial.X) ^ (d - S.card)) *
              Polynomial.X ^ (∑ i ∈ S, if x i then 1 else 0)) -
          (∑ S ∈ I.powerset,
            (∑ j : Fin (p - 1), Polynomial.C (cFn d S.card j) * Polynomial.X ^ j.val) *
              Polynomial.X ^ (∑ i ∈ S, if x i then 1 else 0)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun S _ => ?_
        rw [← sub_mul]
        exact (hcoeff_mod d S.card).mul_right _
      have hdvd_total : Φ ∣ (∏ i ∈ I, (if x i then (0 : R) else 1)) -
          ∑ S ∈ I.powerset,
            (∑ j : Fin (p - 1), Polynomial.C (cFn d S.card j) * Polynomial.X ^ j.val) *
              Polynomial.X ^ (∑ i ∈ S, if x i then 1 else 0) := by
        have hsum := dvd_add hdvd1 (hexp ▸ hdvd2)
        simpa only [sub_add_sub_cancel] using hsum
      rw [hL_congr hdvd_total]
      change ((∑ S ∈ I.powerset,
        (∑ j : Fin (p - 1), Polynomial.C (cFn d S.card j) * Polynomial.X ^ j.val) *
          Polynomial.X ^ (∑ i ∈ S, if x i then 1 else 0)) %ₘ Φ).coeff 0 = _
      rw [modByMonic_coeff0_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_mul, modByMonic_coeff0_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change L (Polynomial.C (cFn d S.card j) * Polynomial.X ^ j.val *
        Polynomial.X ^ (∑ i ∈ S, if x i then 1 else 0)) = _
      rw [mul_assoc, hL_smul, ← pow_add, hL_X_pow]
      congr 1
      have hcast : ((j.val + ∑ i ∈ S, if x i then 1 else 0 : ℕ) : ZMod p) =
          (∑ i ∈ S, if x i then (1 : ZMod p) else 0) + (j.val : ZMod p) := by
        push_cast
        simp [add_comm]
      rw [hcast]
    have he_sum : e.eval x = ∑ idx : TSig, (termOf (eSig.symm idx)).eval x := by
      simp only [e, ZpqExpr.eval]
      rw [Fintype.sum_equiv eT.symm _ (fun t => (termOf t).eval x) (fun _ => rfl)]
      exact Fintype.sum_equiv eSig _ (fun idx => (termOf (eSig.symm idx)).eval x) (fun _ => rfl)
    rw [he_sum, Fintype.sum_sigma]
    have h_d_term : ∀ d : DSet,
        (∑ p1 : (Σ I : {I : Finset ι // I ∈ (Finset.univ : Finset ι).powersetCard d.1},
          {S : Finset ι // S ∈ I.1.powerset} × Fin (p - 1) × Bool),
          (termOf (eSig.symm ⟨d, p1.1, p1.2⟩)).eval x) =
        ((-1 : ZMod q) ^ (d.1 - 1)) * ((zeroWeight x).choose d.1 : ZMod q) := by
      intro d
      rw [Fintype.sum_sigma, h_subset_count d.1, Finset.mul_sum]
      rw [← Finset.sum_coe_sort ((Finset.univ : Finset ι).powersetCard d.1)
        (fun I => ((-1 : ZMod q) ^ (d.1 - 1)) * (∏ i ∈ I, if x i then (0 : ZMod q) else 1))]
      refine Finset.sum_congr rfl fun I _ => ?_
      have hdI : I.1.card = d.1 := (Finset.mem_powersetCard.1 I.2).2
      rw [h_prod_eval d.1 I.1 hdI, Finset.mul_sum, Fintype.sum_prod_type]
      rw [← Finset.sum_coe_sort I.1.powerset
        (fun S => ((-1 : ZMod q) ^ (d.1 - 1)) * ∑ j : Fin (p - 1),
          cFn d.1 S.card j *
            (bMod p q ((∑ i ∈ S, if x i then (1 : ZMod p) else 0) + (j.val : ZMod p) + 1) -
             bMod p q ((∑ i ∈ S, if x i then (1 : ZMod p) else 0) + (j.val : ZMod p))))]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool]
      have hsum_w : (∑ i : ι, (if i ∈ S.1 then (1 : ZMod p) else 0) *
          (if x i then 1 else 0)) = ∑ i ∈ S.1, if x i then (1 : ZMod p) else 0 := by
        have h1 : ∀ i : ι, (if i ∈ S.1 then (1 : ZMod p) else 0) * (if x i then 1 else 0) =
            if i ∈ S.1 then (if x i then (1 : ZMod p) else 0) else 0 := fun i => by
          split_ifs <;> simp
        simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
      have heSig_symm : ∀ b : Bool, eSig.symm ⟨d, I, S, j, b⟩ =
          ⟨⟨d, I.1, S.1, j, b⟩, (Finset.mem_powersetCard.1 I.2).2,
            Finset.mem_powerset.1 S.2⟩ := fun _ => rfl
      have htrue : (termOf (eSig.symm ⟨d, I, S, j, true⟩)).eval x =
          ((-1 : ZMod q) ^ (d.1 - 1)) * cFn d.1 S.1.card j *
            bMod p q ((∑ i ∈ S.1, if x i then (1 : ZMod p) else 0) + ((j.val : ZMod p) + 1)) := by
        rw [heSig_symm true]
        simp only [termOf, ZpqTerm.eval, ↓reduceIte]
        rw [hsum_w]
      have hfalse : (termOf (eSig.symm ⟨d, I, S, j, false⟩)).eval x =
          -((-1 : ZMod q) ^ (d.1 - 1)) * cFn d.1 S.1.card j *
            bMod p q ((∑ i ∈ S.1, if x i then (1 : ZMod p) else 0) + (j.val : ZMod p)) := by
        rw [heSig_symm false]
        simp only [termOf, ZpqTerm.eval, Bool.false_eq_true, ↓reduceIte]
        rw [hsum_w]
        ring
      rw [htrue, hfalse, ← add_assoc]
      ring
    simp_rw [h_d_term]
    exact Finset.sum_coe_sort DSet
      (fun d => ((-1 : ZMod q) ^ (d - 1)) * ((zeroWeight x).choose d : ZMod q))
  have hsym : e.IsSymmetric ⊤ := by
    let actT : (⊤ : Subgroup (Equiv.Perm ι)) → TIdx → TIdx :=
      fun π ⟨⟨d, I, S, j, b⟩, hI, hS⟩ =>
        ⟨⟨d, I.image π.1, S.image π.1, j, b⟩,
          by rw [Finset.card_image_of_injective _ π.1.injective, hI],
          Finset.image_subset_image hS⟩
    let actEquiv : (⊤ : Subgroup (Equiv.Perm ι)) → Equiv.Perm TIdx := fun π =>
      { toFun := actT π
        invFun := actT π⁻¹
        left_inv := fun ⟨⟨d, I, S, j, b⟩, hI, hS⟩ => by
          apply Subtype.ext
          simp [actT, Finset.image_image]
        right_inv := fun ⟨⟨d, I, S, j, b⟩, hI, hS⟩ => by
          apply Subtype.ext
          simp [actT, Finset.image_image] }
    let φ : (⊤ : Subgroup (Equiv.Perm ι)) →* Equiv.Perm (Fin e.numTerms) :=
      { toFun := fun π => eT.symm.trans ((actEquiv π).trans eT)
        map_one' := by
          apply Equiv.ext; intro idx
          simp only [Equiv.Perm.coe_one, id_eq, Equiv.trans_apply]
          have h1 : actEquiv 1 (eT.symm idx) = eT.symm idx := by
            rcases eT.symm idx with ⟨⟨d, I, S, j, b⟩, hI, hS⟩
            apply Subtype.ext
            simp [actEquiv, actT]
          rw [h1, eT.apply_symm_apply]
        map_mul' := fun π₁ π₂ => by
          apply Equiv.ext; intro idx
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.trans_apply,
            eT.symm_apply_apply]
          congr 1
          rcases eT.symm idx with ⟨⟨d, I, S, j, b⟩, hI, hS⟩
          apply Subtype.ext
          have hI' : ((I.image π₂.1).image π₁.1) = I.image (π₁ * π₂).1 := by
            rw [Finset.image_image]; rfl
          have hS' : ((S.image π₂.1).image π₁.1) = S.image (π₁ * π₂).1 := by
            rw [Finset.image_image]; rfl
          simp [actEquiv, actT, hI', hS'] }
    refine ⟨φ, fun π idx => ?_⟩
    have hact : eT.symm (φ π idx) = actEquiv π (eT.symm idx) := by
      simp [φ]
    change (termOf (eT.symm (φ π idx))).coeff = (termOf (eT.symm idx)).coeff ∧
      (termOf (eT.symm (φ π idx))).shift = (termOf (eT.symm idx)).shift ∧
      ∀ i, (termOf (eT.symm (φ π idx))).weights (π.1 i) = (termOf (eT.symm idx)).weights i
    rw [hact]
    rcases eT.symm idx with ⟨⟨d, I, S, j, b⟩, hI, hS⟩
    have hactEquiv : actEquiv π ⟨⟨d, I, S, j, b⟩, hI, hS⟩ =
        actT π ⟨⟨d, I, S, j, b⟩, hI, hS⟩ := rfl
    rw [hactEquiv]
    refine ⟨?_, ?_, fun i => ?_⟩
    · dsimp only [actT, termOf]
      rw [Finset.card_image_of_injective _ π.1.injective]
    · rfl
    · dsimp only [actT, termOf]
      simp only [π.1.injective.mem_finset_image]
  obtain ⟨C, hdep, hng, hnw, hceval, hout, hcsym⟩ :=
    lemma_22_zpqExpr_realisable hm hpm hq.pos e
  exact ⟨e, hcard_le, heval, hsym, C, hdep, hng, hnw, fun x => (hceval x).trans (heval x),
    hout, hcsym ⊤ hsym⟩

end ZpqExpressions

end

end Papers.lipics_icalp_2026_187



