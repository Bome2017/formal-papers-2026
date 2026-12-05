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

public import Papers.lipics_icalp_2026_187.UpperBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/-!
# Depth-2 Symmetric Upper Bound for `AND_n` (Section 5.1, Theorem 20)

Combines the depth-2 `Sym_n`-symmetric `MOD_m`-circuits of output type `p_j` from Lemma 23 for all
prime factors `p_1, ..., p_r` of `m` into a single depth-2 `Sym_n`-symmetric `MOD_m`-circuit
computing `AND_n`, matching the asymptotically optimal `2^{O(n^{1/r} log n)}` bound.
-/

namespace Papers.lipics_icalp_2026_187

open scoped BigOperators

public section

private lemma sum_nonInput_add_input {α M ι : Type*} [Fintype α] [Fintype ι] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (eIn : ι ≃ { a : α // p a }) (f : α → M) :
    (∑ a : α, f a) = (∑ i : ι, f (eIn i).1) + ∑ b : { a : α // ¬ p a }, f b.1 := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  congr 1
  exact (Fintype.sum_equiv eIn (fun i => f (eIn i).1) (fun a => f a.1) (fun _ => rfl)).symm

private lemma crt_zero_iff_all_zero {m r : ℕ} (hm : 0 < m)
    (p : Fin r → ℕ) (hp : ∀ j, (p j).Prime) (hdiv : ∀ j, p j ∣ m)
    (hinj : Function.Injective p)
    (c : Fin r → ℕ) (hc : ∀ j, c j ≤ 1) :
    m ∣ (∑ j : Fin r, (m / p j) * c j) ↔ ∀ j : Fin r, c j = 0 := by
  constructor
  · intro hdvd i
    by_contra hne
    have hci : c i = 1 := by have := hc i; omega
    let k := m.factorization (p i)
    let Q := (p i) ^ k
    have hQ_dvd : Q ∣ m := Nat.ordProj_dvd m (p i)
    have hQ_sum : Q ∣ ∑ j : Fin r, (m / p j) * c j := hQ_dvd.trans hdvd
    have hQ_other : Q ∣ ∑ j ∈ Finset.univ.erase i, (m / p j) * c j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      have hne_p : p i ≠ p j := fun heq => hji (hinj heq).symm
      have hcop : Nat.Coprime Q (p j) := ((Nat.coprime_primes (hp i) (hp j)).2 hne_p).pow_left k
      have hQ_pj : Q ∣ (m / p j) * p j := by
        rw [Nat.div_mul_cancel (hdiv j)]
        exact hQ_dvd
      have hQ_mp : Q ∣ m / p j := hcop.dvd_of_dvd_mul_right hQ_pj
      exact hQ_mp.mul_right _
    have hsplit : (∑ j : Fin r, (m / p j) * c j) =
        (m / p i) * c i + ∑ j ∈ Finset.univ.erase i, (m / p j) * c j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => (m / p j) * c j) (Finset.mem_univ i)]
    rw [hsplit, hci, mul_one] at hQ_sum
    have hQ_mi : Q ∣ m / p i := (Nat.dvd_add_left hQ_other).1 hQ_sum
    have hQ1 : (p i) ^ (k + 1) ∣ m := by
      rw [pow_succ, ← Nat.div_mul_cancel (hdiv i)]
      exact Nat.mul_dvd_mul_right hQ_mi (p i)
    have hle : k + 1 ≤ m.factorization (p i) :=
      ((hp i).pow_dvd_iff_le_factorization hm.ne').1 hQ1
    omega
  · intro hz
    simp [hz]

private lemma gateDepth_le_rank {m : ℕ} {ι : Type*} [Fintype ι] (C : ModCircuit m ι) :
    ∀ g : Fin C.numGates, C.gateDepth g ≤ C.rank g := by
  suffices h : ∀ (r : ℕ) (g : Fin C.numGates), C.rank g ≤ r → C.gateDepth g ≤ r from
    fun g => h (C.rank g) g le_rfl
  intro r
  induction r with
  | zero =>
    intro g hrg
    rw [C.gateDepth_eq_sup]
    exact Finset.sup_le fun u _ => by
      by_cases hw : 0 < C.wireMult u g
      · have hlt := C.rank_lt_of_wire u g hw; omega
      · simp [hw]
  | succ r ih =>
    intro g hrg
    rw [C.gateDepth_eq_sup]
    refine Finset.sup_le fun u _ => ?_
    by_cases hw : 0 < C.wireMult u g
    · simp only [hw, ↓reduceIte]
      have hlt := C.rank_lt_of_wire u g hw
      exact Nat.succ_le_succ (ih u (by omega))
    · simp [hw]

private theorem combine_modOutputCircuits {m r : ℕ} {ι : Type*} [Fintype ι]
    (hm : 0 < m) (p : Fin r → ℕ) (hp : ∀ j, (p j).Prime) (hdiv : ∀ j, p j ∣ m)
    (hinj : Function.Injective p)
    (C : ∀ j : Fin r, ModOutputCircuit m (p j) ι)
    (hdep : ∀ j, (C j).depth ≤ 2)
    (hsym : ∀ j, (C j).IsSymmetric ⊤)
    (hout_lt : ∀ j g, 0 < (C j).outWireMult g → (C j).outWireMult g < p j)
    (hbin : ∀ j x, ((C j).eval x).val ≤ 1) :
    ∃ Ctop : ModCircuit m ι,
      Ctop.depth ≤ 2 ∧
      Ctop.IsSymmetric ⊤ ∧
      Ctop.numGates ≤ Fintype.card ι + 1 + ∑ j : Fin r, (C j).circuit.numGates ∧
      Ctop.numWires ≤
        (∑ j : Fin r, (C j).circuit.numWires) +
        ∑ j : Fin r, (C j).circuit.numGates * m ∧
      (∀ i, Ctop.label Ctop.outputGate ≠ GateLabel.input i) ∧
      (∀ x, Ctop.eval x = true ↔ ∀ j, (C j).eval x = 0) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let IsIn (j : Fin r) (g : Fin (C j).circuit.numGates) : Prop :=
    ∃ i : ι, (C j).circuit.label g = GateLabel.input i
  let eIn (j : Fin r) : ι ≃ { g : Fin (C j).circuit.numGates // IsIn j g } :=
    { toFun := fun i => ⟨(C j).circuit.inputGate i, ⟨i, (C j).circuit.label_inputGate i⟩⟩
      invFun := fun ⟨g, hg⟩ => Classical.choose hg
      left_inv := fun i => by
        apply (C j).circuit.inputGate_injective
        exact ((C j).circuit.eq_inputGate_of_label
          (Classical.choose_spec (⟨i, (C j).circuit.label_inputGate i⟩ : IsIn j _))).symm
      right_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext
        exact ((C j).circuit.eq_inputGate_of_label (Classical.choose_spec hg)).symm }
  let NonIn (j : Fin r) := { g : Fin (C j).circuit.numGates // ¬ IsIn j g }
  let V := Option ι ⊕ (Σ j : Fin r, NonIn j)
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Rzero : Finset (ZMod m) := {0}
  let labelV : V → GateLabel m ι := fun v => match v with
    | Sum.inl (some i) => GateLabel.input i
    | Sum.inl none => GateLabel.mod Rzero
    | Sum.inr ⟨j, g⟩ => (C j).circuit.label g.1
  let wireMultV : V → V → ℕ := fun u v => match u, v with
    | Sum.inl (some i), Sum.inr ⟨j, g⟩ =>
        (C j).circuit.wireMult ((C j).circuit.inputGate i) g.1
    | Sum.inr ⟨j₁, u₁⟩, Sum.inr ⟨j₂, g₂⟩ =>
        if h : j₁ = j₂ then (C j₁).circuit.wireMult u₁.1 (h ▸ g₂.1) else 0
    | Sum.inl (some i), Sum.inl none =>
        ∑ j : Fin r, (m / p j) * (C j).outWireMult ((C j).circuit.inputGate i)
    | Sum.inr ⟨j, g⟩, Sum.inl none =>
        (m / p j) * (C j).outWireMult g.1
    | _, _ => 0
  let rankV : V → ℕ := fun v => match v with
    | Sum.inl (some _) => 0
    | Sum.inr ⟨j, g⟩ => (C j).circuit.gateDepth g.1
    | Sum.inl none => 2
  have hinput_depth0 : ∀ j i, (C j).circuit.gateDepth ((C j).circuit.inputGate i) = 0 := by
    intro j i
    rw [(C j).circuit.gateDepth_eq_sup]
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun u _ => ?_
    have h0 : (C j).circuit.wireMult u ((C j).circuit.inputGate i) = 0 :=
      (C j).circuit.input_no_wires u _ i ((C j).circuit.label_inputGate i)
    simp [h0]
  let Ctop : ModCircuit m ι :=
    { numGates := Fintype.card V
      label := fun g => labelV (eV.symm g)
      wireMult := fun g₁ g₂ => wireMultV (eV.symm g₁) (eV.symm g₂)
      rank := fun g => rankV (eV.symm g)
      outputGate := eV (Sum.inl none)
      rank_lt_of_wire := by
        intro g₁ g₂ hw
        change 0 < wireMultV (eV.symm g₁) (eV.symm g₂) at hw
        rcases h1 : eV.symm g₁ with opt₁ | ⟨j₁, u₁⟩ <;>
          rcases h2 : eV.symm g₂ with opt₂ | ⟨j₂, u₂⟩ <;>
          simp only [h1, h2] at hw ⊢
        · rcases opt₁ with _ | i₁ <;> rcases opt₂ with _ | i₂
          · simp [wireMultV] at hw
          · simp [wireMultV] at hw
          · simp [rankV]
          · simp [wireMultV] at hw
        · rcases opt₁ with _ | i₁
          · simp [wireMultV] at hw
          · simp only [wireMultV] at hw
            have hlt := (C j₂).circuit.gateDepth_lt_of_wire hw
            rw [hinput_depth0] at hlt
            exact hlt
        · rcases opt₂ with _ | i₂
          · simp only [wireMultV] at hw
            have hpos_m : 0 < m / p j₁ := Nat.div_pos (Nat.le_of_dvd hm (hdiv j₁)) (hp j₁).pos
            have hpos_out : 0 < (C j₁).outWireMult u₁.1 := by
              by_contra h0
              have : (C j₁).outWireMult u₁.1 = 0 := by omega
              simp [this] at hw
            have hgd := ModOutputCircuit.gateDepth_le_of_outWireMult_pos (C j₁) (hdep j₁) hpos_out
            dsimp only [rankV]
            omega
          · simp [wireMultV] at hw
        · simp only [wireMultV] at hw
          split_ifs at hw with hj
          · subst hj
            exact (C j₁).circuit.gateDepth_lt_of_wire hw
          · exact absurd hw (Nat.not_lt_zero _)
      input_no_wires := by
        intro g₁ g₂ i hlab
        change labelV (eV.symm g₂) = GateLabel.input i at hlab
        rcases h2 : eV.symm g₂ with opt₂ | ⟨j₂, u₂⟩
        · rcases opt₂ with _ | i₂
          · simp [h2, labelV] at hlab
          · rcases h1 : eV.symm g₁ with opt₁ | ⟨j₁, u₁⟩
            · rcases opt₁ with _ | i₁ <;> simp [wireMultV]
            · simp [wireMultV]
        · rw [h2] at hlab
          exact absurd ⟨i, hlab⟩ u₂.2
      input_unique := by
        intro i
        refine ⟨eV (Sum.inl (some i)), by simp [labelV], fun g hg => ?_⟩
        change labelV (eV.symm g) = GateLabel.input i at hg
        rcases h : eV.symm g with opt | ⟨j, u⟩
        · rcases opt with _ | i'
          · simp [h, labelV] at hg
          · simp only [h, labelV] at hg
            have hi' : i' = i := GateLabel.input.inj hg
            subst hi'
            exact (Equiv.symm_apply_eq eV).1 h
        · rw [h] at hg
          exact absurd ⟨i, hg⟩ u.2 }
  have heval_nonIn : ∀ x (j : Fin r) (u : NonIn j),
      Ctop.evalGate x (eV (Sum.inr ⟨j, u⟩)) = (C j).circuit.evalGate x u.1 := by
    intro x j u
    suffices h : ∀ (d : ℕ) (u : NonIn j), (C j).circuit.rank u.1 ≤ d →
        Ctop.evalGate x (eV (Sum.inr ⟨j, u⟩)) = (C j).circuit.evalGate x u.1 from
      h ((C j).circuit.rank u.1) u le_rfl
    intro d
    induction d with
    | zero =>
      intro u hu
      rcases hlab : (C j).circuit.label u.1 with i | R
      · exfalso; exact u.2 ⟨i, hlab⟩
      · rw [Ctop.evalGate_mod x (g := eV (Sum.inr ⟨j, u⟩)) (R := R) (by simp [Ctop, labelV, hlab])]
        rw [(C j).circuit.evalGate_mod x (g := u.1) (R := R) hlab]
        have hzero1 : ∀ v, Ctop.wireMult v (eV (Sum.inr ⟨j, u⟩)) = 0 := fun v => by
          change wireMultV (eV.symm v) (eV.symm (eV (Sum.inr ⟨j, u⟩))) = 0
          rw [eV.symm_apply_apply]
          rcases eV.symm v with opt₁ | ⟨j₁, u₁⟩
          · rcases opt₁ with _ | i₁
            · rfl
            · have hw0 : (C j).circuit.wireMult ((C j).circuit.inputGate i₁) u.1 = 0 := by
                by_contra hne
                have hlt := (C j).circuit.rank_lt_of_wire _ _ (Nat.pos_of_ne_zero hne)
                omega
              exact hw0
          · change (if h : j₁ = j then (C j₁).circuit.wireMult u₁.1 (h ▸ u.1) else 0) = 0
            split_ifs with hj
            · subst hj
              by_contra hne
              have hlt := (C j₁).circuit.gateDepth_lt_of_wire (Nat.pos_of_ne_zero hne)
              have hr := (C j₁).circuit.rank_lt_of_wire u₁.1 u.1 (Nat.pos_of_ne_zero hne)
              omega
            · rfl
        have hzero2 : ∀ w, (C j).circuit.wireMult w u.1 = 0 := fun w => by
          by_contra hne
          have hlt := (C j).circuit.rank_lt_of_wire w u.1 (Nat.pos_of_ne_zero hne)
          omega
        simp [hzero1, hzero2]
    | succ d ih =>
      intro u hu
      rcases hlab : (C j).circuit.label u.1 with i | R
      · exfalso; exact u.2 ⟨i, hlab⟩
      · rw [Ctop.evalGate_mod x (g := eV (Sum.inr ⟨j, u⟩)) (R := R) (by simp [Ctop, labelV, hlab])]
        rw [(C j).circuit.evalGate_mod x (g := u.1) (R := R) hlab]
        congr 2
        congr 1
        have h_eqV :
            (∑ v : Fin Ctop.numGates, Ctop.wireMult v (eV (Sum.inr ⟨j, u⟩)) *
              if Ctop.evalGate x v then 1 else 0) =
            ∑ v : V, wireMultV v (Sum.inr ⟨j, u⟩) *
              if Ctop.evalGate x (eV v) then 1 else 0 :=
          Fintype.sum_equiv eV.symm _ _ fun v => by
            change wireMultV (eV.symm v) (eV.symm (eV (Sum.inr ⟨j, u⟩))) *
              (if Ctop.evalGate x v then 1 else 0) = _
            rw [eV.symm_apply_apply, eV.apply_symm_apply]
        rw [h_eqV, Fintype.sum_sum_type, Fintype.sum_option]
        have h_none0 : wireMultV (Sum.inl none) (Sum.inr ⟨j, u⟩) = 0 := rfl
        simp only [h_none0, zero_mul, zero_add]
        rw [Fintype.sum_sigma]
        have h_other_j : ∀ j₁ : Fin r, j₁ ≠ j →
            (∑ u₁ : NonIn j₁, wireMultV (Sum.inr ⟨j₁, u₁⟩) (Sum.inr ⟨j, u⟩) *
              if Ctop.evalGate x (eV (Sum.inr ⟨j₁, u₁⟩)) then 1 else 0) = 0 := fun j₁ hj₁ =>
          Finset.sum_eq_zero fun u₁ _ => by simp [wireMultV, hj₁]
        rw [Finset.sum_eq_single j]
        · rw [sum_nonInput_add_input (IsIn j) (eIn j) (fun w =>
            (C j).circuit.wireMult w u.1 * if (C j).circuit.evalGate x w then 1 else 0)]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            have hinp_eval : Ctop.evalGate x (eV (Sum.inl (some i))) = x i :=
              Ctop.evalGate_input x (by simp [Ctop, labelV])
            have hinp_eval2 : (C j).circuit.evalGate x ((C j).circuit.inputGate i) = x i :=
              (C j).circuit.evalGate_inputGate x i
            simp only [hinp_eval, hinp_eval2, eIn, Equiv.coe_fn_mk, wireMultV]
          · refine Finset.sum_congr rfl fun w _ => ?_
            simp only [wireMultV, ↓reduceDIte]
            by_cases hw0 : (C j).circuit.wireMult w.1 u.1 = 0
            · simp [hw0]
            · have hlt := (C j).circuit.rank_lt_of_wire w.1 u.1 (Nat.pos_of_ne_zero hw0)
              rw [ih w (by omega)]
        · intro j₁ _ hj₁; exact h_other_j j₁ hj₁
        · intro hmem; exfalso; exact hmem (Finset.mem_univ j)
  have heval_out : ∀ x, Ctop.eval x = true ↔ ∀ j, (C j).eval x = 0 := by
    intro x
    change Ctop.evalGate x (eV (Sum.inl none)) = true ↔ _
    rw [Ctop.evalGate_mod x (g := eV (Sum.inl none)) (R := Rzero) (by simp [Ctop, labelV])]
    simp only [Rzero, decide_eq_true_eq, Finset.mem_singleton, ZMod.natCast_eq_zero_iff]
    have hsum_out :
        (∑ v : Fin Ctop.numGates, Ctop.wireMult v (eV (Sum.inl none)) *
          if Ctop.evalGate x v then 1 else 0) =
        ∑ j : Fin r, (m / p j) *
          (∑ u : Fin (C j).circuit.numGates,
            (C j).outWireMult u * if (C j).circuit.evalGate x u then 1 else 0) := by
      have h_eqV :
          (∑ v : Fin Ctop.numGates, Ctop.wireMult v (eV (Sum.inl none)) *
            if Ctop.evalGate x v then 1 else 0) =
          ∑ v : V, wireMultV v (Sum.inl none) *
            if Ctop.evalGate x (eV v) then 1 else 0 :=
        Fintype.sum_equiv eV.symm _ _ fun v => by
          change wireMultV (eV.symm v) (eV.symm (eV (Sum.inl none))) *
            (if Ctop.evalGate x v then 1 else 0) = _
          rw [eV.symm_apply_apply, eV.apply_symm_apply]
      rw [h_eqV, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_sigma]
      have hnone0 : wireMultV (Sum.inl none) (Sum.inl none) = 0 := rfl
      simp only [hnone0, zero_mul, zero_add]
      have hin_sum :
          (∑ i : ι, wireMultV (Sum.inl (some i)) (Sum.inl none) *
            if Ctop.evalGate x (eV (Sum.inl (some i))) then 1 else 0) =
          ∑ j : Fin r, (m / p j) * ∑ i : ι,
            (C j).outWireMult ((C j).circuit.inputGate i) *
              if (C j).circuit.evalGate x ((C j).circuit.inputGate i) then 1 else 0 := by
        have hstep : ∀ i : ι,
            wireMultV (Sum.inl (some i)) (Sum.inl none) *
              (if Ctop.evalGate x (eV (Sum.inl (some i))) then 1 else 0) =
            ∑ j : Fin r, (m / p j) *
              ((C j).outWireMult ((C j).circuit.inputGate i) *
                if (C j).circuit.evalGate x ((C j).circuit.inputGate i) then 1 else 0) := by
          intro i
          have he1 : Ctop.evalGate x (eV (Sum.inl (some i))) = x i :=
            Ctop.evalGate_input x (by simp [Ctop, labelV])
          have he2 : ∀ j, (C j).circuit.evalGate x ((C j).circuit.inputGate i) = x i := fun j =>
            (C j).circuit.evalGate_inputGate x i
          simp only [wireMultV, he1, he2, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
      have hnon_sum :
          (∑ j : Fin r, ∑ u : NonIn j,
            wireMultV (Sum.inr ⟨j, u⟩) (Sum.inl none) *
              if Ctop.evalGate x (eV (Sum.inr ⟨j, u⟩)) then 1 else 0) =
          ∑ j : Fin r, (m / p j) * ∑ u : NonIn j,
            (C j).outWireMult u.1 * if (C j).circuit.evalGate x u.1 then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [heval_nonIn x j u]
        change (m / p j) * (C j).outWireMult u.1 * _ = _
        rw [mul_assoc]
      rw [hin_sum, hnon_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_add]
      congr 1
      exact (sum_nonInput_add_input (IsIn j) (eIn j) (fun u =>
        (C j).outWireMult u * if (C j).circuit.evalGate x u then 1 else 0)).symm
    rw [hsum_out]
    let S (j : Fin r) : ℕ := ∑ u : Fin (C j).circuit.numGates,
      (C j).outWireMult u * if (C j).circuit.evalGate x u then 1 else 0
    let cVal (j : Fin r) : ℕ := ((C j).eval x).val
    have hmod_pj : ∀ j, S j ≡ cVal j [MOD p j] := by
      intro j
      have : NeZero (p j) := ⟨(hp j).ne_zero⟩
      have h_eq_eval : (S j : ZMod (p j)) = (C j).eval x := by
        change ((∑ u : Fin (C j).circuit.numGates,
          (C j).outWireMult u * if (C j).circuit.evalGate x u then 1 else 0 : ℕ) : ZMod (p j)) =
          ∑ u : Fin (C j).circuit.numGates,
            ((C j).outWireMult u : ZMod (p j)) * if (C j).circuit.evalGate x u then 1 else 0
        push_cast
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> simp
      rw [← ZMod.natCast_eq_natCast_iff]
      rw [h_eq_eval]
      simp [cVal]
    have hmul_modEq : ∀ j, (m / p j) * S j ≡ (m / p j) * cVal j [MOD m] := fun j => by
      have h1 : (p j : ℤ) ∣ (cVal j : ℤ) - (S j : ℤ) := Nat.modEq_iff_dvd.1 (hmod_pj j)
      have h2 : ((m / p j : ℕ) : ℤ) * (p j : ℤ) ∣
          ((m / p j : ℕ) : ℤ) * ((cVal j : ℤ) - (S j : ℤ)) := Int.mul_dvd_mul_left _ h1
      have hm_z : ((m / p j : ℕ) : ℤ) * (p j : ℤ) = (m : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel (hdiv j)
      rw [hm_z, mul_sub] at h2
      refine Nat.modEq_iff_dvd.2 ?_
      push_cast
      exact h2
    have h_zmod_eq : ((∑ j : Fin r, (m / p j) * S j : ℕ) : ZMod m) =
        ((∑ j : Fin r, (m / p j) * cVal j : ℕ) : ZMod m) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (((m / p j) * S j : ℕ) : ZMod m) = (((m / p j) * cVal j : ℕ) : ZMod m) :=
        (ZMod.natCast_eq_natCast_iff _ _ m).2 (hmul_modEq j)
      simpa using h1
    have hc_le1 : ∀ j, cVal j ≤ 1 := fun j => hbin j x
    calc m ∣ ∑ j : Fin r, (m / p j) * S j
        ↔ ((∑ j : Fin r, (m / p j) * S j : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).symm
      _ ↔ ((∑ j : Fin r, (m / p j) * cVal j : ℕ) : ZMod m) = 0 := by rw [h_zmod_eq]
      _ ↔ m ∣ ∑ j : Fin r, (m / p j) * cVal j := ZMod.natCast_eq_zero_iff _ _
      _ ↔ ∀ j, cVal j = 0 := crt_zero_iff_all_zero hm p hp hdiv hinj cVal hc_le1
      _ ↔ ∀ j, (C j).eval x = 0 := by
          refine forall_congr' fun j => ?_
          have : NeZero (p j) := ⟨(hp j).ne_zero⟩
          exact ZMod.val_eq_zero _
  have hdepth : Ctop.depth ≤ 2 := by
    change Ctop.gateDepth Ctop.outputGate ≤ 2
    calc Ctop.gateDepth Ctop.outputGate
        ≤ Ctop.rank Ctop.outputGate := gateDepth_le_rank Ctop Ctop.outputGate
      _ = 2 := by simp [Ctop, rankV]
  have hsym_top : Ctop.IsSymmetric ⊤ := by
    choose φ hφ_act hφ_out using hsym
    let actNonIn (j : Fin r) (π : (⊤ : Subgroup (Equiv.Perm ι))) (g : NonIn j) : NonIn j :=
      ⟨(φ j π).1 g.1, fun ⟨i, hi⟩ =>
        g.2 ((C j).circuit.mem_Aut.1 (φ j π).2 |>.2.2.2 g.1 |>.2 ⟨i, hi⟩)⟩
    let actNonInInv (j : Fin r) (π : (⊤ : Subgroup (Equiv.Perm ι))) (g : NonIn j) : NonIn j :=
      ⟨((φ j π)⁻¹).1 g.1, fun ⟨i, hi⟩ =>
        g.2 ((C j).circuit.mem_Aut.1 (φ j π)⁻¹.2 |>.2.2.2 g.1 |>.2 ⟨i, hi⟩)⟩
    let actV (π : (⊤ : Subgroup (Equiv.Perm ι))) : Equiv.Perm V :=
      { toFun := fun v => match v with
          | Sum.inl (some i) => Sum.inl (some (π.1 i))
          | Sum.inl none => Sum.inl none
          | Sum.inr ⟨j, g⟩ => Sum.inr ⟨j, actNonIn j π g⟩
        invFun := fun v => match v with
          | Sum.inl (some i) => Sum.inl (some (π.1⁻¹ i))
          | Sum.inl none => Sum.inl none
          | Sum.inr ⟨j, g⟩ => Sum.inr ⟨j, actNonInInv j π g⟩
        left_inv := fun v => by
          rcases v with opt | ⟨j, g⟩
          · rcases opt with _ | i <;> simp
          · simp only [actNonIn, actNonInInv]
            congr 1; congr 1
            apply Subtype.ext
            change ((φ j π)⁻¹).1 ((φ j π).1 g.1) = g.1
            simp
        right_inv := fun v => by
          rcases v with opt | ⟨j, g⟩
          · rcases opt with _ | i <;> simp
          · simp only [actNonIn, actNonInInv]
            congr 1; congr 1
            apply Subtype.ext
            change (φ j π).1 (((φ j π)⁻¹).1 g.1) = g.1
            simp }
    have hσ_aut : ∀ π : (⊤ : Subgroup (Equiv.Perm ι)),
        Ctop.IsAut (eV.symm.trans ((actV π).trans eV)) := by
      intro π
      let σ := eV.symm.trans ((actV π).trans eV)
      have hσ_apply : ∀ v, eV.symm (σ (eV v)) = actV π v := fun v => by simp [σ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change eV (actV π (eV.symm (eV (Sum.inl none)))) = eV (Sum.inl none)
        rw [eV.symm_apply_apply]
        rfl
      · intro u v
        change wireMultV (eV.symm (σ u)) (eV.symm (σ v)) = wireMultV (eV.symm u) (eV.symm v)
        have hsu : eV.symm (σ u) = actV π (eV.symm u) := by simp [σ]
        have hsv : eV.symm (σ v) = actV π (eV.symm v) := by simp [σ]
        rw [hsu, hsv]
        rcases eV.symm u with opt₁ | ⟨j₁, g₁⟩ <;> rcases eV.symm v with opt₂ | ⟨j₂, g₂⟩
        · rcases opt₁ with _ | i₁ <;> rcases opt₂ with _ | i₂
          · rfl
          · rfl
          · dsimp only [actV, Equiv.coe_fn_mk, wireMultV]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hin : (C j).circuit.inputGate (π.1 i₁) =
                (φ j π).1 ((C j).circuit.inputGate i₁) := by
              have h1 := (C j).circuit.actionHom_inputGate (φ j π) i₁
              rw [hφ_act j π] at h1
              exact h1.symm
            rw [hin, hφ_out j π]
          · rfl
        · rcases opt₁ with _ | i₁
          · rfl
          · dsimp only [actV, Equiv.coe_fn_mk, wireMultV, actNonIn]
            have hin : (C j₂).circuit.inputGate (π.1 i₁) =
                (φ j₂ π).1 ((C j₂).circuit.inputGate i₁) := by
              have h1 := (C j₂).circuit.actionHom_inputGate (φ j₂ π) i₁
              rw [hφ_act j₂ π] at h1
              exact h1.symm
            rw [hin]
            exact ((C j₂).circuit.mem_Aut.1 (φ j₂ π).2).2.1 _ _
        · rcases opt₂ with _ | i₂
          · dsimp only [actV, Equiv.coe_fn_mk, wireMultV, actNonIn]
            rw [hφ_out j₁ π]
          · rfl
        · dsimp only [actV, Equiv.coe_fn_mk, wireMultV, actNonIn]
          split_ifs with hj
          · subst hj
            exact ((C j₁).circuit.mem_Aut.1 (φ j₁ π).2).2.1 g₁.1 g₂.1
          · rfl
      · intro g R hg
        change labelV (eV.symm (σ g)) = GateLabel.mod R
        change labelV (eV.symm g) = GateLabel.mod R at hg
        have hsg : eV.symm (σ g) = actV π (eV.symm g) := by simp [σ]
        rw [hsg]
        rcases hg_eq : eV.symm g with opt | ⟨j, g'⟩
        · rw [hg_eq] at hg
          rcases opt with _ | i
          · exact hg
          · simp [labelV] at hg
        · rw [hg_eq] at hg
          dsimp only [labelV] at hg
          dsimp only [actV, Equiv.coe_fn_mk, labelV, actNonIn]
          exact ((C j).circuit.mem_Aut.1 (φ j π).2).2.2.1 g'.1 R hg
      · intro g
        change (∃ i, labelV (eV.symm g) = GateLabel.input i) ↔
          (∃ i, labelV (eV.symm (σ g)) = GateLabel.input i)
        have hsg : eV.symm (σ g) = actV π (eV.symm g) := by simp [σ]
        rw [hsg]
        rcases eV.symm g with opt | ⟨j, g'⟩
        · rcases opt with _ | i
          · simp [actV, labelV]
          · constructor
            · intro _; exact ⟨π.1 i, rfl⟩
            · intro _; exact ⟨i, rfl⟩
        · constructor
          · rintro ⟨i, hi⟩; exact absurd ⟨i, hi⟩ g'.2
          · rintro ⟨i, hi⟩
            exact absurd ⟨i, hi⟩ (actNonIn j π g').2
    intro π hπ
    let πSub : (⊤ : Subgroup (Equiv.Perm ι)) := ⟨π, hπ⟩
    refine ⟨⟨eV.symm.trans ((actV πSub).trans eV), hσ_aut πSub⟩, ?_⟩
    apply Equiv.Perm.ext; intro i
    apply Ctop.inputGate_injective
    rw [← Ctop.actionHom_inputGate]
    have hi1 : Ctop.inputGate i = eV (Sum.inl (some i)) :=
      (Ctop.eq_inputGate_of_label (g := eV (Sum.inl (some i))) (by simp [Ctop, labelV])).symm
    have hi2 : Ctop.inputGate (π i) = eV (Sum.inl (some (π i))) :=
      (Ctop.eq_inputGate_of_label (g := eV (Sum.inl (some (π i))))
        (by simp [Ctop, labelV])).symm
    rw [hi1, hi2]
    change eV (actV πSub (eV.symm (eV (Sum.inl (some i))))) = _
    rw [eV.symm_apply_apply]
    rfl
  have hng_top : Ctop.numGates ≤ Fintype.card ι + 1 + ∑ j : Fin r, (C j).circuit.numGates := by
    change Fintype.card V ≤ _
    simp only [V, Fintype.card_sum, Fintype.card_option, Fintype.card_sigma]
    have hle : ∑ j : Fin r, Fintype.card (NonIn j) ≤ ∑ j : Fin r, (C j).circuit.numGates := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp [NonIn]
    omega
  have hnw_top : Ctop.numWires ≤
      (∑ j : Fin r, (C j).circuit.numWires) + ∑ j : Fin r, (C j).circuit.numGates * m := by
    change (∑ u : Fin Ctop.numGates, ∑ v : Fin Ctop.numGates, Ctop.wireMult u v) ≤ _
    have h_eqV :
        (∑ u : Fin Ctop.numGates, ∑ v : Fin Ctop.numGates, Ctop.wireMult u v) =
        ∑ u : V, ∑ v : V, wireMultV u v := by
      rw [Fintype.sum_equiv eV.symm _ (fun u => ∑ v : Fin Ctop.numGates, wireMultV u (eV.symm v))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact Fintype.sum_equiv eV.symm _ (fun v => wireMultV u v) (fun _ => rfl)
    rw [h_eqV, Finset.sum_comm]
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_sigma]
    have h_in_0 : ∑ i : ι, ∑ u : V, wireMultV u (Sum.inl (some i)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun u _ => by
        rcases u with opt | ⟨j, g⟩
        · rcases opt with _ | i' <;> rfl
        · rfl
    rw [h_in_0, add_zero]
    have h_none_le : ∑ u : V, wireMultV u (Sum.inl none) ≤
      ∑ j : Fin r, (C j).circuit.numGates * m := by
      rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_sigma]
      have h0 : wireMultV (Sum.inl none) (Sum.inl none) = 0 := rfl
      rw [h0, zero_add]
      have hin_none :
          (∑ i : ι, wireMultV (Sum.inl (some i)) (Sum.inl none)) =
          ∑ j : Fin r, ∑ g : { g : Fin (C j).circuit.numGates // IsIn j g },
            (m / p j) * (C j).outWireMult g.1 := by
        calc (∑ i : ι, ∑ j : Fin r, (m / p j) * (C j).outWireMult ((C j).circuit.inputGate i))
            = ∑ j : Fin r, ∑ i : ι, (m / p j) * (C j).outWireMult ((C j).circuit.inputGate i) :=
              Finset.sum_comm
          _ = ∑ j : Fin r, ∑ g : { g : Fin (C j).circuit.numGates // IsIn j g },
                (m / p j) * (C j).outWireMult g.1 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              exact Fintype.sum_equiv (eIn j) _
                (fun g => (m / p j) * (C j).outWireMult g.1) (fun _ => rfl)
      rw [hin_none, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hjoin :
          (∑ g : { g : Fin (C j).circuit.numGates // IsIn j g },
            (m / p j) * (C j).outWireMult g.1) +
          (∑ g : NonIn j, (m / p j) * (C j).outWireMult g.1) =
          ∑ g : Fin (C j).circuit.numGates, (m / p j) * (C j).outWireMult g :=
        Fintype.sum_subtype_add_sum_subtype (IsIn j) (fun g => (m / p j) * (C j).outWireMult g)
      rw [hjoin]
      calc (∑ g : Fin (C j).circuit.numGates, (m / p j) * (C j).outWireMult g)
          ≤ ∑ _g : Fin (C j).circuit.numGates, m := by
            refine Finset.sum_le_sum fun g _ => ?_
            have hle_p : (C j).outWireMult g ≤ p j := by
              by_cases hw0 : 0 < (C j).outWireMult g
              · exact (hout_lt j g hw0).le
              · have : (C j).outWireMult g = 0 := by omega
                rw [this]; exact Nat.zero_le _
            calc (m / p j) * (C j).outWireMult g
                ≤ (m / p j) * p j := Nat.mul_le_mul_left _ hle_p
              _ = m := Nat.div_mul_cancel (hdiv j)
        _ = (C j).circuit.numGates * m := by simp
    have h_nonIn_le :
        (∑ j : Fin r, ∑ g : NonIn j, ∑ u : V, wireMultV u (Sum.inr ⟨j, g⟩)) ≤
        ∑ j : Fin r, (C j).circuit.numWires := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hterm : ∀ g : NonIn j,
          (∑ u : V, wireMultV u (Sum.inr ⟨j, g⟩)) =
          ∑ u : Fin (C j).circuit.numGates, (C j).circuit.wireMult u g.1 := by
        intro g
        rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_sigma]
        have h0 : wireMultV (Sum.inl none) (Sum.inr ⟨j, g⟩) = 0 := rfl
        rw [h0, zero_add]
        have h_other : ∀ j₁ : Fin r, j₁ ≠ j →
            (∑ u₁ : NonIn j₁, wireMultV (Sum.inr ⟨j₁, u₁⟩) (Sum.inr ⟨j, g⟩)) = 0 := fun j₁ hj₁ =>
          Finset.sum_eq_zero fun u₁ _ => by simp [wireMultV, hj₁]
        rw [Finset.sum_eq_single j]
        · have hin :
              (∑ i : ι, wireMultV (Sum.inl (some i)) (Sum.inr ⟨j, g⟩)) =
              ∑ u : { u : Fin (C j).circuit.numGates // IsIn j u },
                (C j).circuit.wireMult u.1 g.1 :=
            Fintype.sum_equiv (eIn j) _ (fun u => (C j).circuit.wireMult u.1 g.1) (fun _ => rfl)
          have hnon :
              (∑ u : NonIn j, wireMultV (Sum.inr ⟨j, u⟩) (Sum.inr ⟨j, g⟩)) =
              ∑ u : NonIn j, (C j).circuit.wireMult u.1 g.1 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [wireMultV]
          rw [hin, hnon]
          exact Fintype.sum_subtype_add_sum_subtype (IsIn j)
            (fun u => (C j).circuit.wireMult u g.1)
        · intro j₁ _ hj₁; exact h_other j₁ hj₁
        · intro hmem; exfalso; exact hmem (Finset.mem_univ j)
      simp_rw [hterm]
      rw [Finset.sum_comm]
      change (∑ u : Fin (C j).circuit.numGates, ∑ g : NonIn j, (C j).circuit.wireMult u g.1) ≤
        ∑ u : Fin (C j).circuit.numGates, ∑ v : Fin (C j).circuit.numGates,
          (C j).circuit.wireMult u v
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← Fintype.sum_subtype_add_sum_subtype (IsIn j) (fun v => (C j).circuit.wireMult u v)]
      exact Nat.le_add_left _ _
    rw [add_comm]
    exact Nat.add_le_add h_nonIn_le h_none_le
  have hout_nonin : ∀ i, Ctop.label Ctop.outputGate ≠ GateLabel.input i := by
    intro i h
    change labelV (eV.symm (eV (Sum.inl none))) = GateLabel.input i at h
    rw [eV.symm_apply_apply] at h
    cases h
  exact ⟨Ctop, hdepth, hsym_top, hng_top, hnw_top, hout_nonin, heval_out⟩

lemma exists_nat_pow_gt (n r : ℕ) (hr : 1 ≤ r) : ∃ k : ℕ, n < k ^ r :=
  ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by omega) (n + 1))⟩

/-- Smallest integer `K` satisfying `n < K ^ r` (for `r ≥ 1`). -/
noncomputable def minRootUpper (n r : ℕ) (hr : 1 ≤ r) : ℕ :=
  Nat.find (exists_nat_pow_gt n r hr)

theorem minRootUpper_pos {n r : ℕ} (hr : 1 ≤ r) : 0 < minRootUpper n r hr := by
  by_contra h0
  have hzero : minRootUpper n r hr = 0 := by omega
  have hspec := Nat.find_spec (exists_nat_pow_gt n r hr)
  change n < (minRootUpper n r hr) ^ r at hspec
  rw [hzero, zero_pow (by omega)] at hspec
  omega

theorem lt_pow_minRootUpper {n r : ℕ} (hr : 1 ≤ r) : n < (minRootUpper n r hr) ^ r :=
  Nat.find_spec (exists_nat_pow_gt n r hr)

theorem pred_minRootUpper_pow_le {n r : ℕ} (hr : 1 ≤ r) : (minRootUpper n r hr - 1) ^ r ≤ n := by
  have hpos := minRootUpper_pos (n := n) hr
  have hlt : minRootUpper n r hr - 1 < minRootUpper n r hr := by omega
  have hnot : ¬ (n < (minRootUpper n r hr - 1) ^ r) :=
    Nat.find_min (exists_nat_pow_gt n r hr) hlt
  omega

theorem minRootUpper_mono {n₁ n₂ r : ℕ} (hr : 1 ≤ r) (hle : n₁ ≤ n₂) :
    minRootUpper n₁ r hr ≤ minRootUpper n₂ r hr :=
  Nat.find_min' (exists_nat_pow_gt n₁ r hr) (lt_of_le_of_lt hle (lt_pow_minRootUpper hr))

private lemma coprime_finset_prod_of_forall {α : Type*} (s : Finset α)
    (a : α) (f : α → ℕ) (hcop : ∀ b ∈ s, Nat.Coprime (f a) (f b)) :
    Nat.Coprime (f a) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    rw [Finset.prod_cons]
    exact Nat.Coprime.mul_right (hcop b (Finset.mem_cons_self b s))
      (ih fun x hx => hcop x (Finset.mem_cons_of_mem hx))

private lemma coprime_finset_prod_dvd_iff {α : Type*} (s : Finset α)
    (f : α → ℕ) (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) (w : ℕ) :
    (∏ a ∈ s, f a) ∣ w ↔ ∀ a ∈ s, f a ∣ w := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have hcop_s : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      coprime_finset_prod_of_forall s a f fun b hb =>
        hcop a (Finset.mem_cons_self a s) b (Finset.mem_cons_of_mem hb)
          (fun heq => ha (heq ▸ hb))
    constructor
    · intro hdvd
      have ha_dvd : f a ∣ w := dvd_trans (dvd_mul_right _ _) hdvd
      have hs_dvd : (∏ b ∈ s, f b) ∣ w := dvd_trans (dvd_mul_left _ _) hdvd
      have hs_all := (ih fun x hx y hy hxy =>
        hcop x (Finset.mem_cons_of_mem hx) y (Finset.mem_cons_of_mem hy) hxy).1 hs_dvd
      intro x hx
      rcases Finset.mem_cons.1 hx with rfl | hx'
      · exact ha_dvd
      · exact hs_all x hx'
    · intro hall
      have ha_dvd : f a ∣ w := hall a (Finset.mem_cons_self a s)
      have hs_all : ∀ b ∈ s, f b ∣ w := fun b hb => hall b (Finset.mem_cons_of_mem hb)
      have hs_dvd : (∏ b ∈ s, f b) ∣ w :=
        (ih fun x hx y hy hxy =>
          hcop x (Finset.mem_cons_of_mem hx) y (Finset.mem_cons_of_mem hy) hxy).2 hs_all
      exact hcop_s.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-- Explicit combinatorial version of **Theorem 20** (`Sym_n`-symmetric depth-2 construction for
`AND` on any finite input type `ι`, with exact `ℕ` gate and size bounds). -/
theorem theorem_20_sym_depth2_upper_bound_explicit {m : ℕ} (hm : 0 < m)
    (hr : 2 ≤ m.primeFactors.card) (ι : Type*) [Fintype ι] :
    let n := Fintype.card ι
    let r := m.primeFactors.card
    let K := minRootUpper n r (by omega)
    let Q := m * K
    let T := Q * n ^ Q * 2 ^ Q * (2 * m)
    ∃ C : ModCircuit m ι,
      C.depth ≤ 2 ∧
      C.IsSymmetric ⊤ ∧
      C.Computes andFn ∧
      (∀ i, C.label C.outputGate ≠ GateLabel.input i) ∧
      C.numGates ≤ (n + 1) * (r + 1) * (T + 1) ∧
      C.size ≤ (n + 1) * (r + 1) * (2 * m + 1) * (T + 1) := by
  classical
  intro n r K Q T
  let eP : Fin r ≃ m.primeFactors := (Finset.equivFin m.primeFactors).symm
  let p : Fin r → ℕ := fun j => (eP j).1
  have hp : ∀ j, (p j).Prime := fun j => Nat.prime_of_mem_primeFactors (eP j).2
  have hdiv : ∀ j, p j ∣ m := fun j => Nat.dvd_of_mem_primeFactors (eP j).2
  have hinj : Function.Injective p := fun j₁ j₂ h => eP.injective (Subtype.ext h)
  let altIdx : Fin r → Fin r := fun j => if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have halt_ne : ∀ j, altIdx j ≠ j := fun j heq => by
    dsimp only [altIdx] at heq
    split_ifs at heq with h0
    · have := congrArg Fin.val heq; simp at this; omega
    · have := congrArg Fin.val heq; simp at this; exact h0 this.symm
  let qAlt : Fin r → ℕ := fun j => p (altIdx j)
  have hqAlt_prime : ∀ j, (qAlt j).Prime := fun j => hp (altIdx j)
  have hqAlt_div : ∀ j, qAlt j ∣ m := fun j => hdiv (altIdx j)
  have hqAlt_ne : ∀ j, qAlt j ≠ p j := fun j heq => halt_ne j (hinj heq)
  let ν : Fin r → ℕ := fun j => Nat.log (p j) K + 1
  have hK_pos : 0 < K := minRootUpper_pos (by omega)
  have hK_lt_pow : ∀ j, K < (p j) ^ (ν j) := fun j =>
    Nat.lt_pow_succ_log_self (hp j).one_lt K
  have hpow_le_Q : ∀ j, (p j) ^ (ν j) ≤ Q := fun j => by
    have hp_le : p j ≤ m := Nat.le_of_dvd hm (hdiv j)
    have hlog_le : (p j) ^ (Nat.log (p j) K) ≤ K := Nat.pow_log_le_self (p j) hK_pos.ne'
    calc (p j) ^ (ν j)
        = (p j) ^ (Nat.log (p j) K) * p j := pow_succ (p j) (Nat.log (p j) K)
      _ ≤ K * m := Nat.mul_le_mul hlog_le hp_le
      _ = Q := mul_comm K m
  have hex_j : ∀ j : Fin r, ∃ Cj : ModOutputCircuit m (p j) ι,
      Cj.depth ≤ 2 ∧
      Cj.circuit.numGates ≤ n + 1 + T ∧
      Cj.circuit.numWires ≤ (n + 1) * m * T ∧
      (∀ x, Cj.eval x = tModPow (p j) (ν j) x) ∧
      (∀ g, 0 < Cj.outWireMult g → Cj.outWireMult g < p j) ∧
      Cj.IsSymmetric ⊤ := by
    intro j
    obtain ⟨ej, hcard_e, _, _, Cj, hdep, hng, hnw, hev, hout, hsym⟩ :=
      lemma_23_mod_power_indicator (ι := ι) (ν := ν j)
        (hqAlt_prime j) (hp j) (hqAlt_ne j) hm (hqAlt_div j) (hdiv j)
    have hqAlt_le : qAlt j ≤ m := Nat.le_of_dvd hm (hqAlt_div j)
    have hn_pow_le : n ^ ((p j) ^ (ν j)) ≤ n ^ Q := by
      by_cases hn0 : n = 0
      · rw [hn0]
        have hpos1 : 0 < (p j) ^ (ν j) := pow_pos (hp j).pos _
        have hpos2 : 0 < Q := Nat.mul_pos hm hK_pos
        rw [Nat.zero_pow hpos1, Nat.zero_pow hpos2]
      · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn0) (hpow_le_Q j)
    have he_le_T : ej.numTerms ≤ T := by
      calc ej.numTerms
          ≤ (p j) ^ (ν j) * n ^ ((p j) ^ (ν j)) * 2 ^ ((p j) ^ (ν j)) * (2 * qAlt j) :=
            hcard_e
        _ ≤ Q * n ^ Q * 2 ^ Q * (2 * m) :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (hpow_le_Q j) hn_pow_le)
                (Nat.pow_le_pow_right (by omega) (hpow_le_Q j)))
              (Nat.mul_le_mul_left 2 hqAlt_le)
    refine ⟨Cj, hdep, ?_, ?_, hev, hout, hsym⟩
    · calc Cj.circuit.numGates = n + 1 + ej.numTerms := hng
        _ ≤ n + 1 + T := Nat.add_le_add_left he_le_T _
    · calc Cj.circuit.numWires ≤ (n + 1) * m * ej.numTerms := hnw
        _ ≤ (n + 1) * m * T := Nat.mul_le_mul_left _ he_le_T
  choose C hC_dep hC_ng hC_nw hC_eval hC_out hC_sym using hex_j
  have hbin : ∀ j x, ((C j).eval x).val ≤ 1 := by
    intro j x
    rw [hC_eval j x, tModPow_eq_ite]
    have : NeZero (p j) := ⟨(hp j).ne_zero⟩
    split_ifs
    · simp
    · rw [ZMod.val_one'' (hp j).ne_one]
  obtain ⟨Ctop, htop_dep, htop_sym, htop_ng, htop_nw, htop_out, htop_eval⟩ :=
    combine_modOutputCircuits hm p hp hdiv hinj C hC_dep hC_sym hC_out hbin
  have hcomp : Ctop.Computes andFn := by
    intro x
    have hiff : Ctop.eval x = true ↔ andFn x = true := by
      rw [htop_eval x, andFn_eq_true_iff, ← hammingWeight_add_zeroWeight x]
      have hz_iff : zeroWeight x = 0 ↔ hammingWeight x = hammingWeight x + zeroWeight x := by
        omega
      rw [← hz_iff]
      have hall_zero : (∀ j : Fin r, (C j).eval x = 0) ↔
          ∀ j : Fin r, (p j) ^ (ν j) ∣ zeroWeight x := by
        refine forall_congr' fun j => ?_
        rw [hC_eval j x, tModPow_eq_ite]
        have : NeZero (p j) := ⟨(hp j).ne_zero⟩
        have h1ne : (1 : ZMod (p j)) ≠ 0 := by
          intro h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_zero, ZMod.val_one'' (hp j).ne_one] at hv
          exact one_ne_zero hv
        split_ifs with hdvd
        · simp [hdvd]
        · simp [hdvd, h1ne]
      rw [hall_zero]
      constructor
      · intro hdvd
        have hcop : ∀ a ∈ (Finset.univ : Finset (Fin r)), ∀ b ∈ (Finset.univ : Finset (Fin r)),
            a ≠ b → Nat.Coprime ((p a) ^ (ν a)) ((p b) ^ (ν b)) := fun a _ b _ hab => by
          have hpab : p a ≠ p b := fun h => hab (hinj h)
          exact ((Nat.coprime_primes (hp a) (hp b)).2 hpab).pow (ν a) (ν b)
        have hprod_dvd : (∏ j : Fin r, (p j) ^ (ν j)) ∣ zeroWeight x :=
          (coprime_finset_prod_dvd_iff Finset.univ (fun j => (p j) ^ (ν j)) hcop _).2
            (fun j _ => hdvd j)
        have hz_le : zeroWeight x ≤ n := by
          have := hammingWeight_add_zeroWeight x
          omega
        have hK_lt_prod : K ^ r ≤ ∏ j : Fin r, (p j) ^ (ν j) := by
          calc K ^ r = ∏ _j : Fin r, K := by simp
            _ ≤ ∏ j : Fin r, (p j) ^ (ν j) :=
                Finset.prod_le_prod fun j _ => (hK_lt_pow j).le
        have hlt_prod : zeroWeight x < ∏ j : Fin r, (p j) ^ (ν j) :=
          lt_of_le_of_lt hz_le (lt_of_lt_of_le (lt_pow_minRootUpper (by omega)) hK_lt_prod)
        exact Nat.eq_zero_of_dvd_of_lt hprod_dvd hlt_prod
      · intro hz0 j
        rw [hz0]
        exact dvd_zero _
    exact Bool.eq_iff_iff.2 hiff
  have hng_bound : Ctop.numGates ≤ (n + 1) * (r + 1) * (T + 1) := by
    have h1 : Ctop.numGates ≤ (n + 1) + r * ((n + 1) + T) := by
      calc Ctop.numGates
          ≤ n + 1 + ∑ j : Fin r, (C j).circuit.numGates := htop_ng
        _ ≤ n + 1 + ∑ _j : Fin r, (n + 1 + T) :=
            Nat.add_le_add_left (Finset.sum_le_sum fun j _ => hC_ng j) _
        _ = (n + 1) + r * ((n + 1) + T) := by simp
    have hr_le : r ≤ (n + 1) * (r + 1) := by
      calc r ≤ r + 1 := Nat.le_succ r
        _ = 1 * (r + 1) := (one_mul _).symm
        _ ≤ (n + 1) * (r + 1) := Nat.mul_le_mul_right _ (Nat.le_add_left 1 n)
    have hrT : r * T ≤ (n + 1) * (r + 1) * T := Nat.mul_le_mul_right T hr_le
    calc Ctop.numGates
        ≤ (n + 1) + r * ((n + 1) + T) := h1
      _ = (n + 1) * (r + 1) + r * T := by ring
      _ ≤ (n + 1) * (r + 1) + (n + 1) * (r + 1) * T := Nat.add_le_add_left hrT _
      _ = (n + 1) * (r + 1) * (T + 1) := by ring
  have hsz_bound : Ctop.size ≤ (n + 1) * (r + 1) * (2 * m + 1) * (T + 1) := by
    change Ctop.numGates + Ctop.numWires ≤ _
    have hnw_bound : Ctop.numWires ≤
        r * ((n + 1) * m * T) + r * ((n + 1 + T) * m) := by
      calc Ctop.numWires
          ≤ (∑ j : Fin r, (C j).circuit.numWires) + ∑ j : Fin r, (C j).circuit.numGates * m :=
            htop_nw
        _ ≤ (∑ _j : Fin r, (n + 1) * m * T) + ∑ _j : Fin r, (n + 1 + T) * m :=
            Nat.add_le_add (Finset.sum_le_sum fun j _ => hC_nw j)
              (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right m (hC_ng j))
        _ = r * ((n + 1) * m * T) + r * ((n + 1 + T) * m) := by simp
    have hT_le : T ≤ T + 1 := Nat.le_succ T
    have hr_le : r ≤ r + 1 := Nat.le_succ r
    have hnt_le : n + 1 + T ≤ (n + 1) * (T + 1) := by
      have hT1 : T ≤ (n + 1) * T := Nat.le_mul_of_pos_left T (Nat.succ_pos n)
      calc n + 1 + T ≤ n + 1 + (n + 1) * T := Nat.add_le_add_left hT1 _
        _ = (n + 1) * (T + 1) := by ring
    have hw1 : r * ((n + 1) * m * T) ≤ (n + 1) * (r + 1) * m * (T + 1) := by
      calc r * ((n + 1) * m * T)
          ≤ (r + 1) * ((n + 1) * m * (T + 1)) :=
            Nat.mul_le_mul hr_le (Nat.mul_le_mul_left _ hT_le)
        _ = (n + 1) * (r + 1) * m * (T + 1) := by ring
    have hw2 : r * ((n + 1 + T) * m) ≤ (n + 1) * (r + 1) * m * (T + 1) := by
      calc r * ((n + 1 + T) * m)
          ≤ (r + 1) * ((n + 1) * (T + 1) * m) :=
            Nat.mul_le_mul hr_le (Nat.mul_le_mul_right m hnt_le)
        _ = (n + 1) * (r + 1) * m * (T + 1) := by ring
    calc Ctop.numGates + Ctop.numWires
        ≤ (n + 1) * (r + 1) * (T + 1) +
            (r * ((n + 1) * m * T) + r * ((n + 1 + T) * m)) :=
          Nat.add_le_add hng_bound hnw_bound
      _ ≤ (n + 1) * (r + 1) * (T + 1) +
            ((n + 1) * (r + 1) * m * (T + 1) + (n + 1) * (r + 1) * m * (T + 1)) :=
          Nat.add_le_add_left (Nat.add_le_add hw1 hw2) _
      _ = (n + 1) * (r + 1) * (2 * m + 1) * (T + 1) := by ring
  exact ⟨Ctop, htop_dep, htop_sym, hcomp, htop_out, hng_bound, hsz_bound⟩

private lemma real_nat_le_exp_of_ge_two {x : ℕ} (_hx : 2 ≤ x) :
    (x : ℝ) ≤ Real.exp (x : ℝ) := by
  have h := Real.add_one_le_exp (x : ℝ)
  linarith

/-- **Theorem 20** (Idziak–Kawałek–Krzaczkowski [24, Proposition 3.1]): For fixed `m` with
`r ≥ 2` distinct prime factors, every `n ≥ 2` admits a `Sym_n`-symmetric depth-2 `MOD_m`-circuit
computing `AND_n` of size (and gate count) at most `exp(c * n^{1/r} * log n)`
(`2^{O(n^{1/r} log n)}`), and for all `n` (including `n < 2`) such a depth-2 `Sym_n`-symmetric
circuit exists. -/
theorem theorem_20_sym_depth2_upper_bound {m : ℕ} (hm : 0 < m) (hr : 2 ≤ m.primeFactors.card) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), ∃ C : ModCircuit m (Fin n),
      C.depth ≤ 2 ∧
      C.IsSymmetric ⊤ ∧
      C.Computes andFn ∧
      (2 ≤ n →
        (C.numGates : ℝ) ≤
          Real.exp (c * (n : ℝ) ^ (1 / (m.primeFactors.card : ℝ)) * Real.log n) ∧
        (C.size : ℝ) ≤
          Real.exp (c * (n : ℝ) ^ (1 / (m.primeFactors.card : ℝ)) * Real.log n)) := by
  let r := m.primeFactors.card
  refine ⟨14 * (m : ℝ) * (r : ℝ), by positivity, fun n => ?_⟩
  obtain ⟨C, hdep, hsym, hcomp, _, hng, hsz⟩ :=
    theorem_20_sym_depth2_upper_bound_explicit hm hr (Fin n)
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [hcard] at hng hsz
  refine ⟨C, hdep, hsym, hcomp, fun hn2 => ?_⟩
  let K := minRootUpper n r (by omega)
  let Q := m * K
  let T := Q * n ^ Q * 2 ^ Q * (2 * m)
  have hr_pos : (0 : ℝ) < r := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hlogn_pos : 0 < Real.log n := lt_of_lt_of_le hlog2_pos hlog_ge
  have hn1r_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
  have hK_pred_le : (K - 1 : ℕ) ^ r ≤ n := pred_minRootUpper_pow_le (by omega)
  have hK_real_le : (K : ℝ) ≤ 2 * (n : ℝ) ^ (1 / (r : ℝ)) := by
    have hpow_r : ((K - 1 : ℕ) : ℝ) ^ (r : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hK_pred_le
    have hK1_le : ((K - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ)) := by
      calc ((K - 1 : ℕ) : ℝ)
          = (((K - 1 : ℕ) : ℝ) ^ (r : ℝ)) ^ (1 / (r : ℝ)) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ (1 / (r : ℝ)) := Real.rpow_le_rpow (by positivity) hpow_r (by positivity)
    have hK_pos : 1 ≤ K := minRootUpper_pos (by omega)
    have hK_cast : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
      have : K = (K - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    linarith
  have hQ_real_le : (Q : ℝ) ≤ 2 * (m : ℝ) * (n : ℝ) ^ (1 / (r : ℝ)) := by
    dsimp only [Q]
    push_cast
    calc (m : ℝ) * (K : ℝ)
        ≤ (m : ℝ) * (2 * (n : ℝ) ^ (1 / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hK_real_le (Nat.cast_nonneg _)
      _ = 2 * (m : ℝ) * (n : ℝ) ^ (1 / (r : ℝ)) := by ring
  have hnr_exp : (n : ℝ) ^ (Q : ℝ) = Real.exp ((Q : ℝ) * Real.log n) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have h2_exp : (2 : ℝ) ^ (Q : ℝ) ≤ Real.exp ((Q : ℝ) * Real.log n) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    calc Real.log 2 * (Q : ℝ) = (Q : ℝ) * Real.log 2 := by ring
      _ ≤ (Q : ℝ) * Real.log n := mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _)
  have hn_exp : (n : ℝ) ≤ Real.exp (Real.log n) := by rw [Real.exp_log hn_pos]
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m = 1 := by omega
    rw [hm1] at hr
    simp at hr
  have hm_le_exp : (m : ℝ) ≤ Real.exp (m : ℝ) := real_nat_le_exp_of_ge_two hm_ge2
  have hr_le_exp : (r : ℝ) ≤ Real.exp (r : ℝ) := real_nat_le_exp_of_ge_two hr
  have h_prod_bound : (C.size : ℝ) ≤
      Real.exp (14 * (m : ℝ) * (r : ℝ) * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n) := by
    have hsz_r : (C.size : ℝ) ≤
        ((n : ℝ) + 1) * ((r : ℝ) + 1) * (2 * (m : ℝ) + 1) * ((T : ℝ) + 1) := by
      exact_mod_cast hsz
    have h1_le_Q : 1 ≤ Q := Nat.mul_pos hm (minRootUpper_pos (by omega))
    have h1_le_T : 1 ≤ T := by
      dsimp only [T]
      have h1 : 1 ≤ n ^ Q := Nat.one_le_pow Q n (by omega)
      have h2 : 1 ≤ 2 ^ Q := Nat.one_le_pow Q 2 (by omega)
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1_le_Q h1) h2) (by omega)
    have hT1_le : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by
      have : (1 : ℝ) ≤ T := by exact_mod_cast h1_le_T
      linarith
    have hT_r : (T : ℝ) = (Q : ℝ) * (n : ℝ) ^ (Q : ℝ) * (2 : ℝ) ^ (Q : ℝ) * (2 * (m : ℝ)) := by
      dsimp only [T]
      push_cast
      rw [← Real.rpow_natCast (n : ℝ) Q, ← Real.rpow_natCast (2 : ℝ) Q]
    have h_Q_exp : (Q : ℝ) ≤ Real.exp ((Q : ℝ) * Real.log 2) := by
      calc (Q : ℝ) ≤ (2 : ℝ) ^ (Q : ℝ) := by
            have h2Q : Q ≤ 2 ^ Q := Nat.lt_two_pow_self.le
            exact_mod_cast h2Q
        _ = Real.exp (Real.log 2 * (Q : ℝ)) := Real.rpow_def_of_pos (by norm_num) _
        _ = Real.exp ((Q : ℝ) * Real.log 2) := by ring_nf
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hr1_le : (r : ℝ) + 1 ≤ 2 * (r : ℝ) := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hm2_le : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
      linarith
    have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3_le_exp : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ); linarith
    have hstep1 : ((n : ℝ) + 1) * ((r : ℝ) + 1) * (2 * (m : ℝ) + 1) * ((T : ℝ) + 1) ≤
        2 * (n : ℝ) * (2 * (r : ℝ)) * (3 * (m : ℝ)) *
          (2 * ((Q : ℝ) * (n : ℝ) ^ (Q : ℝ) * (2 : ℝ) ^ (Q : ℝ) * (2 * (m : ℝ)))) := by
      rw [← hT_r]
      gcongr
    have hstep2 :
        2 * (n : ℝ) * (2 * (r : ℝ)) * (3 * (m : ℝ)) *
          (2 * ((Q : ℝ) * (n : ℝ) ^ (Q : ℝ) * (2 : ℝ) ^ (Q : ℝ) * (2 * (m : ℝ)))) ≤
        Real.exp 1 * Real.exp (Real.log n) *
          (Real.exp 1 * Real.exp (r : ℝ)) * (Real.exp 2 * Real.exp (m : ℝ)) *
          (Real.exp 1 * (Real.exp ((Q : ℝ) * Real.log n) * Real.exp ((Q : ℝ) * Real.log n) *
            Real.exp ((Q : ℝ) * Real.log n) * (Real.exp 1 * Real.exp (m : ℝ)))) := by
      have hQ_le' : (Q : ℝ) ≤ Real.exp ((Q : ℝ) * Real.log n) :=
        h_Q_exp.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _)))
      rw [hnr_exp]
      gcongr
    have hsum_exp :
        Real.exp 1 * Real.exp (Real.log n) *
          (Real.exp 1 * Real.exp (r : ℝ)) * (Real.exp 2 * Real.exp (m : ℝ)) *
          (Real.exp 1 * (Real.exp ((Q : ℝ) * Real.log n) * Real.exp ((Q : ℝ) * Real.log n) *
            Real.exp ((Q : ℝ) * Real.log n) * (Real.exp 1 * Real.exp (m : ℝ)))) =
        Real.exp (6 + Real.log n + (r : ℝ) + 2 * (m : ℝ) + 3 * (Q : ℝ) * Real.log n) := by
      simp only [← Real.exp_add]
      ring_nf
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hexp_lt : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [hexp_sq]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlogn_half : (1 / 2 : ℝ) ≤ Real.log n := le_trans hlog2_half hlog_ge
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
    have hr_r : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hconst_le : 6 + Real.log n + (r : ℝ) + 2 * (m : ℝ) + 3 * (Q : ℝ) * Real.log n ≤
        14 * (m : ℝ) * (r : ℝ) * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n := by
      have h1 : (6 : ℝ) ≤ 12 * Real.log n := by linarith
      have h2 : (r : ℝ) ≤ 2 * (r : ℝ) * Real.log n := by
        calc (r : ℝ) = (r : ℝ) * (2 * (1 / 2)) := by ring
          _ ≤ (r : ℝ) * (2 * Real.log n) := by gcongr
          _ = 2 * (r : ℝ) * Real.log n := by ring
      have h3 : 2 * (m : ℝ) ≤ 4 * (m : ℝ) * Real.log n := by
        calc 2 * (m : ℝ) = (m : ℝ) * (4 * (1 / 2)) := by ring
          _ ≤ (m : ℝ) * (4 * Real.log n) := by gcongr
          _ = 4 * (m : ℝ) * Real.log n := by ring
      have h4a : (13 : ℝ) + 2 * (r : ℝ) + 4 * (m : ℝ) ≤ 8 * (m : ℝ) * (r : ℝ) := by
        have ha1 : (13 : ℝ) ≤ 4 * (m : ℝ) * (r : ℝ) := by
          calc (13 : ℝ) ≤ 4 * 2 * 2 := by norm_num
            _ ≤ 4 * (m : ℝ) * (r : ℝ) := by gcongr
        have ha2 : 2 * (r : ℝ) ≤ (m : ℝ) * (r : ℝ) := by gcongr
        have ha3 : 4 * (m : ℝ) ≤ 2 * (m : ℝ) * (r : ℝ) := by
          calc 4 * (m : ℝ) = 2 * (m : ℝ) * 2 := by ring
            _ ≤ 2 * (m : ℝ) * (r : ℝ) := by gcongr
        linarith
      have h4 : (13 + 2 * (r : ℝ) + 4 * (m : ℝ)) * Real.log n ≤
          8 * (m : ℝ) * (r : ℝ) * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n := by
        calc (13 + 2 * (r : ℝ) + 4 * (m : ℝ)) * Real.log n
            ≤ (8 * (m : ℝ) * (r : ℝ)) * Real.log n := by gcongr
          _ = 8 * (m : ℝ) * (r : ℝ) * 1 * Real.log n := by ring
          _ ≤ 8 * (m : ℝ) * (r : ℝ) * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n := by gcongr
      have h5 : 3 * (Q : ℝ) * Real.log n ≤
          6 * (m : ℝ) * (r : ℝ) * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n := by
        calc 3 * (Q : ℝ) * Real.log n
            ≤ 3 * (2 * (m : ℝ) * (n : ℝ) ^ (1 / (r : ℝ))) * Real.log n := by gcongr
          _ = 6 * (m : ℝ) * 1 * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n := by ring
          _ ≤ 6 * (m : ℝ) * (r : ℝ) * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log n := by
              have hr1 : (1 : ℝ) ≤ (r : ℝ) := by linarith
              gcongr
      linarith
    exact hsz_r.trans <| hstep1.trans <| hstep2.trans <| by
      rw [hsum_exp]
      exact Real.exp_le_exp.2 hconst_le
  have hng_le_sz : (C.numGates : ℝ) ≤ (C.size : ℝ) := by
    change (C.numGates : ℝ) ≤ ((C.numGates + C.numWires : ℕ) : ℝ)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) C.numWires]
  exact ⟨hng_le_sz.trans h_prod_bound, h_prod_bound⟩

end

end Papers.lipics_icalp_2026_187
