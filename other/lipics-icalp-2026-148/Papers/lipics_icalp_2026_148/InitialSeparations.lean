module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii and Morgan Prior,
   "Alternation Depth of Threshold Decision Lists", lipics-icalp-2026-148, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.148. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_148.ThresholdReductions
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial Separations and Communication Equivalents (Section 3, Propositions 24 & 26)

This module proves:

* **Proposition 24** (`rectDL_not_subset_eldl`, `rectDL_not_subset_ldl`): there exist Boolean
  functions computable by a size-1, depth-1 `Rect-DL` that require exponential size `2^Ω(n)` in
  both `ELDL` and `LDL`;
* **Proposition 26** (`rectDL_to_pnpProtocol`, `pnpProtocol_to_rectDL`): exact quantitative
  equivalence between `Rect-DL` of alternation depth `k` and `P^NP` communication protocols of
  depth `⌈log₂(k + 1)⌉`.
-/

public section

namespace Papers.lipics_icalp_2026_148

open Cslib Finset

/-! ### 1. Proposition 24 (`Rect-DL ⊄ ELDL` and `Rect-DL ⊄ LDL`) -/

section Prop24

/-- Every function `f (x, y) = g x` depending only on Alice's input is computable by a size-1,
depth-≤1, all-true-trigger `Rect-DL`. -/
theorem rectDL_computes_left_proj {X Y : Type*} (g : X → Bool) :
    ∃ L : DecisionList (X × Y),
      L.UsesClass IsRect ∧ L.AllTriggersTrue ∧ L.Computes (fun p => g p.1) ∧
      L.size = 1 ∧ L.altDepth ≤ 1 := by
  let L : DecisionList (X × Y) := ⟨[⟨fun p => g p.1, true, true⟩], false⟩
  refine ⟨L, ?_, ?_, ?_, rfl, ?_⟩
  · intro e he
    simp only [L, List.mem_singleton] at he
    subst he
    exact ⟨{x | g x = true}, Set.univ, fun p => by cases g p.1 <;> simp⟩
  · intro e he
    simp only [L, List.mem_singleton] at he
    subst he
    rfl
  · intro p
    cases h : g p.1 <;> simp [L, DecisionList.eval_eq_evalList, DecisionList.evalList_cons,
      DecisionList.evalList_nil, h]
  · simp [L, DecisionList.altDepth_eq, DecisionList.outputs_eq,
      DecisionList.countAlternations_cons_cons, DecisionList.countAlternations_singleton]

private def augRealV {ι : Type*} (x : ι → Bool) : Option ι → ℝ
  | none => 1
  | some i => (bitInt (x i) : ℝ)

/-- Upper bound on the number of `ELTF` functions on `ι → Bool`: every non-constant-`true`
`ELTF` is uniquely determined by a maximal linearly independent subset of its `true`-set in
`Option ι → ℝ`, which has size at most `Fintype.card ι`. -/
theorem card_isELTF_le {ι : Type*} [Fintype ι] :
    Nat.card {q : (ι → Bool) → Bool // IsELTF q} ≤
      1 + (2 ^ Fintype.card ι + 1) ^ Fintype.card ι := by
  classical
  let m : ℕ := Fintype.card ι
  -- Encode each `ELTF` function `q` into `Option (Fin m → Option (ι → Bool))`.
  have henc : ∀ q : {q : (ι → Bool) → Bool // IsELTF q},
      ∃ code : Option (Fin m → Option (ι → Bool)),
        (code = none ∧ ∀ x, q.1 x = true) ∨
        ∃ t : Fin m → Option (ι → Bool), code = some t ∧
          ∀ x, q.1 x = true ↔
            augRealV x ∈
              Submodule.span ℝ {y | ∃ i : Fin m, ∃ z, t i = some z ∧ y = augRealV z} := by
    rintro ⟨q, w₀, w, hqw⟩
    by_cases hall : ∀ x, q x = true
    · exact ⟨none, Or.inl ⟨rfl, hall⟩⟩
    · push Not at hall
      obtain ⟨x₀, hx₀⟩ := hall
      let S : Set (Option ι → ℝ) := {y | ∃ x : ι → Bool, q x = true ∧ y = augRealV x}
      let V : Submodule ℝ (Option ι → ℝ) := Submodule.span ℝ S
      let v : Option ι → ℝ := fun k => match k with | none => (w₀ : ℝ) | some i => (w i : ℝ)
      let φ : (Option ι → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun y => ∑ k : Option ι, v k * y k
          map_add' := fun y₁ y₂ => by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring }
      have hφ_aug : ∀ x : ι → Bool,
          φ (augRealV x) = ((w₀ + ∑ i : ι, w i * bitInt (x i) : ℤ) : ℝ) := by
        intro x
        change ∑ k : Option ι, v k * augRealV x k = _
        rw [Fintype.sum_option]
        simp [v, augRealV]
      have hφ_zero_on_V : ∀ y ∈ V, φ y = 0 := by
        intro y hy
        refine Submodule.span_induction ?_ (map_zero φ)
          (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
          (fun c _ _ h1 => by rw [map_smul, h1, smul_zero]) hy
        rintro _ ⟨x, hqx, rfl⟩
        rw [hφ_aug x]
        have h0 : w₀ + ∑ i : ι, w i * bitInt (x i) = 0 := by
          have := hqw x
          rw [hqx] at this
          simpa using this.symm
        rw [h0, Int.cast_zero]
      have hq_iff_V : ∀ x : ι → Bool, q x = true ↔ augRealV x ∈ V := by
        intro x
        constructor
        · intro hqx
          exact Submodule.subset_span ⟨x, hqx, rfl⟩
        · intro hmem
          have h0R := hφ_zero_on_V (augRealV x) hmem
          rw [hφ_aug x] at h0R
          have h0Z : w₀ + ∑ i : ι, w i * bitInt (x i) = 0 := by exact_mod_cast h0R
          rw [hqw x]
          simp [h0Z]
      have hV_lt : V < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        have hx₀_mem : augRealV x₀ ∈ V := htop.symm ▸ Submodule.mem_top
        exact hx₀ ((hq_iff_V x₀).mpr hx₀_mem)
      have hrank_le : Module.finrank ℝ V ≤ m := by
        have hlt : Module.finrank ℝ V < Module.finrank ℝ (⊤ : Submodule ℝ (Option ι → ℝ)) :=
          Submodule.finrank_lt_finrank_of_lt hV_lt
        rw [finrank_top, Module.finrank_pi, Fintype.card_option] at hlt
        omega
      obtain ⟨tSet, ht_sub, ht_span, ht_lin⟩ := exists_linearIndependent ℝ S
      have ht_fin : Finite tSet := by
        have hS_fin : S.Finite := (Set.finite_range augRealV).subset fun y ⟨x, _, hy⟩ =>
          ⟨x, hy.symm⟩
        exact (hS_fin.subset ht_sub).to_subtype
      let _ : Fintype tSet := Fintype.ofFinite tSet
      have hcard_t : Fintype.card tSet ≤ m := by
        have hlinV : LinearIndependent ℝ
            (fun y : tSet => (⟨y.1, Submodule.subset_span (ht_sub y.2)⟩ : V)) := by
          rw [linearIndependent_iff'] at ht_lin ⊢
          intro s c hc i hi
          apply ht_lin s c _ i hi
          have := congrArg Subtype.val hc
          simpa [Finsupp.linearCombination_apply] using this
        have hle := hlinV.fintype_card_le_finrank
        omega
      let eT : tSet ≃ Fin (Fintype.card tSet) := Fintype.equivFin tSet
      have hpick : ∀ y : tSet, ∃ x : ι → Bool, q x = true ∧ y.1 = augRealV x :=
        fun y => ht_sub y.2
      choose pickX hpickQ hpickEq using hpick
      let t : Fin m → Option (ι → Bool) := fun i =>
        if h : i.1 < Fintype.card tSet then some (pickX (eT.symm ⟨i.1, h⟩)) else none
      have hset_eq : {y | ∃ i : Fin m, ∃ z, t i = some z ∧ y = augRealV z} = tSet := by
        ext y
        constructor
        · rintro ⟨i, z, hti, rfl⟩
          dsimp only [t] at hti
          split_ifs at hti with hlt
          simp only [Option.some.injEq] at hti
          subst hti
          rw [← hpickEq (eT.symm ⟨i.1, hlt⟩)]
          exact (eT.symm ⟨i.1, hlt⟩).2
        · intro hy
          let j : Fin (Fintype.card tSet) := eT ⟨y, hy⟩
          refine ⟨⟨j.1, lt_of_lt_of_le j.2 hcard_t⟩, pickX ⟨y, hy⟩, ?_, ?_⟩
          · dsimp only [t]
            have hjj : j.1 < Fintype.card tSet := j.2
            simp only [hjj, ↓reduceDIte, Option.some.injEq]
            congr 1
            exact Equiv.symm_apply_apply eT ⟨y, hy⟩
          · exact hpickEq ⟨y, hy⟩
      refine ⟨some t, Or.inr ⟨t, rfl, fun x => ?_⟩⟩
      rw [hq_iff_V x, hset_eq]
      exact by simp only [V, ht_span]
  choose encode hencode using henc
  have hinj : Function.Injective encode := by
    intro q₁ q₂ heq
    apply Subtype.ext
    funext x
    rcases hencode q₁ with ⟨h1, hall1⟩ | ⟨t₁, h1, hiff1⟩
    · rcases hencode q₂ with ⟨_, hall2⟩ | ⟨t₂, h2, _⟩
      · rw [hall1 x, hall2 x]
      · rw [h1, h2] at heq; cases heq
    · rcases hencode q₂ with ⟨h2, _⟩ | ⟨t₂, h2, hiff2⟩
      · rw [h1, h2] at heq; cases heq
      · rw [h1, h2] at heq
        simp only [Option.some.injEq] at heq
        subst heq
        cases hq1 : q₁.1 x <;> cases hq2 : q₂.1 x
        · rfl
        · exact absurd ((hiff1 x).mpr ((hiff2 x).mp hq2)) (by rw [hq1]; decide)
        · exact absurd ((hiff2 x).mpr ((hiff1 x).mp hq1)) (by rw [hq2]; decide)
        · rfl
  rw [Nat.card_eq_fintype_card]
  have hcard := Fintype.card_le_of_injective encode hinj
  calc Fintype.card {q : (ι → Bool) → Bool // IsELTF q}
      ≤ Fintype.card (Option (Fin m → Option (ι → Bool))) := hcard
    _ = 1 + (2 ^ m + 1) ^ m := by
        simp [Fintype.card_option, Fintype.card_bool, add_comm, m]

/-- Number of Boolean functions on a finite domain `α` computable by a `C`-decision list of
size at most `s`. -/
theorem card_decisionList_computable_le {α : Type*} [Finite α]
    (C : (α → Bool) → Prop) (s : ℕ) :
    Nat.card {f : α → Bool //
        ∃ L : DecisionList α, L.UsesClass C ∧ L.Computes f ∧ L.size ≤ s} ≤
      2 * (4 * Nat.card {q : α → Bool // C q} + 1) ^ s := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let Q := {q : α → Bool // C q}
  let Code := Bool × (Fin s → Option (Q × Bool × Bool))
  let encode :
      {f : α → Bool // ∃ L : DecisionList α, L.UsesClass C ∧ L.Computes f ∧ L.size ≤ s} → Code :=
    fun f =>
      let L := f.2.choose
      have hC : L.UsesClass C := f.2.choose_spec.1
      (L.default, fun i : Fin s =>
        if h : i.1 < L.entries.length then
          let e := L.entries[i.1]
          some (⟨e.query, hC e (List.getElem_mem h)⟩, e.trigger, e.output)
        else none)
  have hinj : Function.Injective encode := by
    intro f₁ f₂ heq
    have hspec₁ := f₁.2.choose_spec
    have hspec₂ := f₂.2.choose_spec
    have hdef : f₁.2.choose.default = f₂.2.choose.default := congrArg Prod.fst heq
    have hfun := congrArg Prod.snd heq
    have hlen : f₁.2.choose.entries.length = f₂.2.choose.entries.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hlt_s : f₁.2.choose.entries.length < s := lt_of_lt_of_le hlt hspec₂.2.2
        have hi := congrFun hfun ⟨f₁.2.choose.entries.length, hlt_s⟩
        dsimp only [encode] at hi
        simp only [lt_irrefl, hlt, ↓reduceDIte] at hi
        cases hi
      · have hlt_s : f₂.2.choose.entries.length < s := lt_of_lt_of_le hlt hspec₁.2.2
        have hi := congrFun hfun ⟨f₂.2.choose.entries.length, hlt_s⟩
        dsimp only [encode] at hi
        simp only [hlt, lt_irrefl, ↓reduceDIte] at hi
        cases hi
    have hent : f₁.2.choose.entries = f₂.2.choose.entries := by
      refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
      have hi_s : i < s := lt_of_lt_of_le hi₁ hspec₁.2.2
      have hi := congrFun hfun ⟨i, hi_s⟩
      dsimp only [encode] at hi
      simp only [hi₁, hi₂, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hi
      rcases hi with ⟨hq_sub, ht, ho⟩
      have hq : f₁.2.choose.entries[i].query = f₂.2.choose.entries[i].query :=
        congrArg Subtype.val hq_sub
      cases h1 : f₁.2.choose.entries[i]
      cases h2 : f₂.2.choose.entries[i]
      simp only [h1, h2] at hq ht ho
      subst hq; subst ht; subst ho; rfl
    have hL : f₁.2.choose = f₂.2.choose := by
      cases hL1 : f₁.2.choose
      cases hL2 : f₂.2.choose
      rw [hL1, hL2] at hdef hent
      simp only at hdef hent
      rw [hent, hdef]
    apply Subtype.ext
    funext x
    rw [← hspec₁.2.1 x, ← hspec₂.2.1 x, hL]
  have hcard := Fintype.card_le_of_injective encode hinj
  calc Fintype.card {f : α → Bool //
          ∃ L : DecisionList α, L.UsesClass C ∧ L.Computes f ∧ L.size ≤ s}
      ≤ Fintype.card Code := hcard
    _ = 2 * (4 * Fintype.card Q + 1) ^ s := by
        simp only [Code, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
          Fintype.card_option, Fintype.card_fin]
        ring

/-- **Proposition 24 (`Rect-DL ⊄ ELDL`)**: For every `n ≥ 1` and every `s` with
`1 + s * (4 * n ^ 2 + 2 * n + 3) < 2 ^ n`, there exists a Boolean function on
`BitString n × BitString n` computable by a size-1, depth-≤1 `Rect-DL` that is not computable
by any `ELDL` of size at most `s`. -/
theorem rectDL_not_subset_eldl {n s : ℕ} (hn : 1 ≤ n)
    (hs : 1 + s * (4 * n ^ 2 + 2 * n + 3) < 2 ^ n) :
    ∃ f : BitString n × BitString n → Bool,
      (∃ Lr : DecisionList (BitString n × BitString n),
        Lr.UsesClass IsRect ∧ Lr.AllTriggersTrue ∧ Lr.Computes f ∧
        Lr.size = 1 ∧ Lr.altDepth ≤ 1) ∧
      ∀ L : DecisionList (BitString n × BitString n),
        L.UsesClass IsELTF₂ → L.Computes f → s < L.size := by
  classical
  -- Count `IsELTF₂` queries via equivalence with `IsELTF` on `Fin n ⊕ Fin n → Bool`.
  let toSum (p : BitString n × BitString n) : Fin n ⊕ Fin n → Bool := Sum.elim p.1 p.2
  let ofSum (z : Fin n ⊕ Fin n → Bool) : BitString n × BitString n := (z ∘ Sum.inl, z ∘ Sum.inr)
  have hcard_eltf2 :
      Fintype.card {q : BitString n × BitString n → Bool // IsELTF₂ q} ≤
        1 + (2 ^ (2 * n) + 1) ^ (2 * n) := by
    let φ : {q : BitString n × BitString n → Bool // IsELTF₂ q} →
        {q : (Fin n ⊕ Fin n → Bool) → Bool // IsELTF q} :=
      fun q => ⟨fun z => q.1 (ofSum z), (isELTF₂_iff_isELTF_sum q.1).mp q.2⟩
    have hinj : Function.Injective φ := by
      intro q₁ q₂ h
      apply Subtype.ext
      funext ⟨x, y⟩
      have := congrFun (congrArg Subtype.val h) (toSum (x, y))
      have hof : ofSum (toSum (x, y)) = (x, y) := by ext i <;> rfl
      simpa [φ, hof] using this
    have h1 := Fintype.card_le_of_injective φ hinj
    have h2 := card_isELTF_le (ι := Fin n ⊕ Fin n)
    rw [Nat.card_eq_fintype_card] at h2
    have hcard_sum : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
      simp [Fintype.card_sum]; omega
    rw [hcard_sum] at h2
    exact h1.trans h2
  -- Bound `2 * (4 * |ELTF₂| + 1) ^ s < 2 ^ (2 ^ n)`.
  have hpow_le : 1 + (2 ^ (2 * n) + 1) ^ (2 * n) ≤ 1 + 2 ^ (4 * n ^ 2 + 2 * n) := by
    have hbase : 2 ^ (2 * n) + 1 ≤ 2 ^ (2 * n + 1) := by
      rw [pow_succ]
      have h1 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
      omega
    have hpow := Nat.pow_le_pow_left hbase (2 * n)
    rw [← pow_mul] at hpow
    have hexp : (2 * n + 1) * (2 * n) = 4 * n ^ 2 + 2 * n := by ring
    rw [hexp] at hpow
    omega
  have h4_le : 4 * (1 + (2 ^ (2 * n) + 1) ^ (2 * n)) + 1 ≤ 2 ^ (4 * n ^ 2 + 2 * n + 3) := by
    have hge : 5 ≤ 4 * 2 ^ (4 * n ^ 2 + 2 * n) := by
      have h1 : 1 ≤ 2 ^ (4 * n ^ 2 + 2 * n) := Nat.one_le_two_pow
      have h2 : 2 ≤ 2 ^ (4 * n ^ 2 + 2 * n) := by
        have : 1 ≤ 4 * n ^ 2 + 2 * n := by nlinarith
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (4 * n ^ 2 + 2 * n) := Nat.pow_le_pow_right (by decide) this
      omega
    calc 4 * (1 + (2 ^ (2 * n) + 1) ^ (2 * n)) + 1
        ≤ 4 * (1 + 2 ^ (4 * n ^ 2 + 2 * n)) + 1 := by omega
      _ ≤ 8 * 2 ^ (4 * n ^ 2 + 2 * n) := by omega
      _ = 2 ^ (4 * n ^ 2 + 2 * n + 3) := by rw [pow_add]; ring
  have hlt_total :
      Fintype.card {f : BitString n × BitString n → Bool //
        ∃ L : DecisionList (BitString n × BitString n),
          L.UsesClass IsELTF₂ ∧ L.Computes f ∧ L.size ≤ s} <
      Fintype.card (BitString n → Bool) := by
    have h1 := card_decisionList_computable_le (α := BitString n × BitString n) IsELTF₂ s
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
    have h2 : 4 * Fintype.card {q : BitString n × BitString n → Bool // IsELTF₂ q} + 1 ≤
        2 ^ (4 * n ^ 2 + 2 * n + 3) := by
      calc 4 * Fintype.card {q : BitString n × BitString n → Bool // IsELTF₂ q} + 1
          ≤ 4 * (1 + (2 ^ (2 * n) + 1) ^ (2 * n)) + 1 := by omega
        _ ≤ 2 ^ (4 * n ^ 2 + 2 * n + 3) := h4_le
    have h3 : 2 * (4 * Fintype.card {q : BitString n × BitString n → Bool // IsELTF₂ q} + 1) ^ s ≤
        2 ^ (1 + s * (4 * n ^ 2 + 2 * n + 3)) := by
      calc 2 * (4 * Fintype.card {q : BitString n × BitString n → Bool // IsELTF₂ q} + 1) ^ s
          ≤ 2 * (2 ^ (4 * n ^ 2 + 2 * n + 3)) ^ s :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h2 s)
        _ = 2 ^ (1 + s * (4 * n ^ 2 + 2 * n + 3)) := by
            rw [← pow_mul, pow_add, pow_one, mul_comm (4 * n ^ 2 + 2 * n + 3) s]
    have h4 : 2 ^ (1 + s * (4 * n ^ 2 + 2 * n + 3)) < 2 ^ (2 ^ n) :=
      Nat.pow_lt_pow_right (by decide) hs
    have h5 : Fintype.card (BitString n → Bool) = 2 ^ (2 ^ n) := by
      simp [Fintype.card_bool]
    rw [h5]
    exact lt_of_le_of_lt (h1.trans h3) h4
  -- By pigeonhole, some `g : BitString n → Bool` has `fun p => g p.1` outside size-`s` `ELDL`.
  have hex : ∃ g : BitString n → Bool,
      ¬ ∃ L : DecisionList (BitString n × BitString n),
        L.UsesClass IsELTF₂ ∧ L.Computes (fun p => g p.1) ∧ L.size ≤ s := by
    by_contra hall
    push Not at hall
    let lift : (BitString n → Bool) →
        {f : BitString n × BitString n → Bool //
          ∃ L : DecisionList (BitString n × BitString n),
            L.UsesClass IsELTF₂ ∧ L.Computes f ∧ L.size ≤ s} :=
      fun g => ⟨fun p => g p.1, hall g⟩
    have hinj : Function.Injective lift := by
      intro g₁ g₂ h
      funext x
      exact congrFun (congrArg Subtype.val h) (x, fun _ => false)
    have hle := Fintype.card_le_of_injective lift hinj
    omega
  obtain ⟨g, hg⟩ := hex
  refine ⟨fun p => g p.1, rectDL_computes_left_proj g, ?_⟩
  intro L hL hcomp
  by_contra hle
  exact hg ⟨L, hL, hcomp, not_lt.mp hle⟩

/-- **Proposition 24 (`Rect-DL ⊄ LDL`)**: For every `n ≥ 1` and `s` with
`1 + ltfToEltfBound (2 * n) * s * (4 * n ^ 2 + 2 * n + 3) < 2 ^ n`, there exists a Boolean
function on `BitString n × BitString n` computable by a size-1, depth-≤1 `Rect-DL` that is not
computable by any `LDL` of size at most `s`. -/
theorem rectDL_not_subset_ldl {n s : ℕ} (hn : 1 ≤ n)
    (hs : 1 + ltfToEltfBound (2 * n) * s * (4 * n ^ 2 + 2 * n + 3) < 2 ^ n) :
    ∃ f : BitString n × BitString n → Bool,
      (∃ Lr : DecisionList (BitString n × BitString n),
        Lr.UsesClass IsRect ∧ Lr.AllTriggersTrue ∧ Lr.Computes f ∧
        Lr.size = 1 ∧ Lr.altDepth ≤ 1) ∧
      ∀ L : DecisionList (BitString n × BitString n),
        L.UsesClass IsLTF₂ → L.Computes f → s < L.size := by
  obtain ⟨f, hRect, hELDL⟩ := rectDL_not_subset_eldl hn hs
  refine ⟨f, hRect, fun L hL hcomp => ?_⟩
  obtain ⟨L', hL'C, _, hL'comp, hL'sz, _⟩ := ldl₂_subset_eldl₂ L hL
  have hcomp' : L'.Computes f := fun p => (hL'comp p).trans (hcomp p)
  have hgt := hELDL L' hL'C hcomp'
  have hcard : Fintype.card (Fin n) + Fintype.card (Fin n) = 2 * n := by simp; omega
  rw [hcard] at hL'sz
  by_contra hle
  have hle' : L.size ≤ s := not_lt.mp hle
  have : L'.size ≤ ltfToEltfBound (2 * n) * s := hL'sz.trans (Nat.mul_le_mul_left _ hle')
  omega

end Prop24

/-! ### 2. Proposition 26 (`Rect-DL_k` vs `P^NP` protocols of depth `⌈log₂(k + 1)⌉`) -/

section Prop26

/-- Helper: `countAlternations` on a concatenation of two lists increases by at most `1`. -/
private theorem countAlternations_append_le : ∀ (u v : List Bool),
    DecisionList.countAlternations (u ++ v) ≤
      DecisionList.countAlternations u + DecisionList.countAlternations v + 1
  | [], v => by simp [DecisionList.countAlternations_nil]
  | [a], [] => by simp [DecisionList.countAlternations_singleton]
  | [a], b :: bs => by
    simp only [List.singleton_append, DecisionList.countAlternations_cons_cons,
      DecisionList.countAlternations_singleton]
    split_ifs <;> omega
  | a :: b :: as, v => by
    have ih := countAlternations_append_le (b :: as) v
    simp only [List.cons_append, DecisionList.countAlternations_cons_cons] at ih ⊢
    split_ifs <;> omega

/-- Helper: prepending `n + 1` copies of `b` to any list `l` yields the same `countAlternations`
as prepending a single `b`. -/
private theorem countAlternations_replicate_append (b : Bool) (n : ℕ) (l : List Bool) :
    DecisionList.countAlternations (List.replicate (n + 1) b ++ l) =
      DecisionList.countAlternations (b :: l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : DecisionList.countAlternations (b :: (List.replicate (n + 1) b ++ l)) =
        DecisionList.countAlternations (List.replicate (n + 1) b ++ l) := by
      rw [List.replicate_succ, List.cons_append, DecisionList.countAlternations_cons_cons]
      simp
    rw [List.replicate_succ, List.cons_append, h1, ih]

/-- Helper: replacing each entry `e` of `L` by a nonempty list of entries with the same output
preserves `countAlternations` of `outputs` (even when followed by a tail `tail`). -/
private theorem countAlternations_flatMap_replicate {α : Type*}
    (es : List (DecisionListEntry α)) (tail : List Bool)
    (rep : DecisionListEntry α → List (DecisionListEntry α))
    (hne : ∀ e ∈ es, rep e ≠ [])
    (hout : ∀ e ∈ es, ∀ e' ∈ rep e, e'.output = e.output) :
    DecisionList.countAlternations ((es.flatMap rep).map (·.output) ++ tail) =
      DecisionList.countAlternations (es.map (·.output) ++ tail) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.flatMap_cons, List.map_append, List.append_assoc, List.map_cons,
      List.cons_append]
    have hmap : (rep e).map (·.output) = List.replicate (rep e).length e.output := by
      apply List.eq_replicate_iff.mpr
      refine ⟨List.length_map .., fun b hb => ?_⟩
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
      exact hout e List.mem_cons_self e' he'
    have hpos : 0 < (rep e).length := List.length_pos_of_ne_nil (hne e List.mem_cons_self)
    rw [hmap]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm, countAlternations_replicate_append]
    have ih' := ih (fun e' he' => hne e' (List.mem_cons_of_mem e he'))
      (fun e' he' => hout e' (List.mem_cons_of_mem e he'))
    cases h1 : (es.flatMap rep).map (·.output) ++ tail with
    | nil =>
      cases h2 : es.map (·.output) ++ tail with
      | nil => rfl
      | cons c cs =>
        exfalso
        cases es with
        | nil =>
          simp only [List.flatMap_nil, List.map_nil, List.nil_append] at h1 h2
          rw [h1] at h2; cases h2
        | cons e' es' =>
          simp only [List.flatMap_cons, List.map_append, List.append_assoc] at h1
          have := List.append_eq_nil_iff.mp h1
          have := List.map_eq_nil_iff.mp this.1
          exact hne e' (List.mem_cons_of_mem e List.mem_cons_self) this
    | cons a as =>
      cases h2 : es.map (·.output) ++ tail with
      | nil =>
        exfalso
        cases es with
        | nil =>
          simp only [List.flatMap_nil, List.map_nil, List.nil_append] at h1 h2
          rw [h2] at h1; cases h1
        | cons e' es' => simp at h2
      | cons c cs =>
        have hac : a = c := by
          cases es with
          | nil =>
            simp only [List.flatMap_nil, List.map_nil, List.nil_append] at h1 h2
            rw [h1] at h2
            exact (List.cons.inj h2).1
          | cons e' es' =>
            simp only [List.map_cons, List.cons_append] at h2
            have hc : c = e'.output := (List.cons.inj h2).1.symm
            have hne' : rep e' ≠ [] := hne e' (List.mem_cons_of_mem e List.mem_cons_self)
            cases hr : rep e' with
            | nil => exact absurd hr hne'
            | cons r0 rs =>
              simp only [List.flatMap_cons, hr, List.map_append, List.map_cons,
                List.cons_append] at h1
              have ha : a = r0.output := (List.cons.inj h1).1.symm
              rw [ha, hc]
              exact hout e' (List.mem_cons_of_mem e List.mem_cons_self) r0 (by rw [hr]; simp)
        subst hac
        rw [h1, h2] at ih'
        simp only [DecisionList.countAlternations_cons_cons, ih']

/-- **Proposition 26 (forward direction)**: Any `Rect-DL` of size `s` and alternation depth `k`
is simulated by a `P^NP` communication protocol of tree depth at most `⌈log₂(k + 1)⌉` and
complexity at most `(1 + ⌈log₂(2 * s)⌉) * ⌈log₂(k + 1)⌉`. -/
theorem rectDL_to_pnpProtocol {X Y : Type*}
    (L : DecisionList (X × Y)) (hRect : L.UsesClass IsRect) :
    ∃ P : PNPProtocol X Y,
      (∀ p, P.eval p = L.eval p) ∧
      P.depth ≤ Nat.clog 2 (L.altDepth + 1) ∧
      P.complexity ≤ (1 + Nat.clog 2 (2 * L.size)) * Nat.clog 2 (L.altDepth + 1) := by
  classical
  obtain ⟨L', hL'R, hL'tr, hL'comp, hL'sz, hL'depth, _⟩ := normalize_triggers_rect L hRect
  let k : ℕ := L'.layers.length
  have hk_eq : k = L.altDepth := L'.layers_length.trans hL'depth
  let m : ℕ := Nat.clog 2 (2 * L.size)
  -- For any `r ≤ k`, collect all entries in the first `r` layers of `L'`.
  let prefixEntries (r : ℕ) : List (DecisionListEntry (X × Y)) :=
    ((L'.layers.take r).map Prod.snd).flatten
  have hpref_len : ∀ r, (prefixEntries r).length ≤ 2 ^ m := by
    intro r
    have h1 : (prefixEntries r).length ≤ L'.trim.size := by
      have hsub : ((L'.layers.take r).map Prod.snd).flatten.length ≤
          ((DecisionList.groupLayers L'.trim.entries).map Prod.snd).flatten.length := by
        change ((L'.layers.take r).map Prod.snd).flatten.length ≤
          (L'.layers.map Prod.snd).flatten.length
        have happ : L'.layers = L'.layers.take r ++ L'.layers.drop r :=
          (List.take_append_drop r L'.layers).symm
        conv_rhs => rw [happ, List.map_append, List.flatten_append, List.length_append]
        omega
      rw [DecisionList.groupLayers_flatten] at hsub
      exact hsub
    have h2 : L'.trim.size ≤ 2 * L.size := L'.trim_size_le.trans hL'sz
    have h3 : 2 * L.size ≤ 2 ^ m := Nat.le_pow_clog (by decide) (2 * L.size)
    exact (h1.trans h2).trans h3
  have hpref_rect : ∀ r, ∀ e ∈ prefixEntries r, IsRect e.query ∧ e.trigger = true := by
    intro r e he
    simp only [prefixEntries, List.mem_flatten, List.mem_map] at he
    obtain ⟨l, ⟨pair, hpair, rfl⟩, he⟩ := he
    have hmem : pair ∈ L'.layers := List.mem_of_mem_take hpair
    exact ⟨L'.layers_mem_usesClass hL'R hmem e he, L'.layers_mem_allTriggersTrue hL'tr hmem e he⟩
  -- Build a `BitString m`-indexed rectangle family for `prefixEntries r`.
  let mkOracleSets (r : ℕ) : (BitString m → Set X) × (BitString m → Set Y) :=
    (fun w =>
      let idx := (BitString.equivFin m w).1
      if h : idx < (prefixEntries r).length then
        (hpref_rect r _ (List.getElem_mem h)).1.choose
      else ∅,
     fun w =>
      let idx := (BitString.equivFin m w).1
      if h : idx < (prefixEntries r).length then
        (hpref_rect r _ (List.getElem_mem h)).1.choose_spec.choose
      else ∅)
  have horacle_iff : ∀ r (p : X × Y),
      (∃ w : BitString m, p.1 ∈ (mkOracleSets r).1 w ∧ p.2 ∈ (mkOracleSets r).2 w) ↔
      ∃ i : Fin k, i.1 < r ∧ ∃ e ∈ (L'.layers.get i).2, e.query p = e.trigger := by
    intro r p
    have hlist_iff :
        (∃ w : BitString m, p.1 ∈ (mkOracleSets r).1 w ∧ p.2 ∈ (mkOracleSets r).2 w) ↔
        ∃ e ∈ prefixEntries r, e.query p = e.trigger := by
      constructor
      · rintro ⟨w, h1, h2⟩
        dsimp only [mkOracleSets] at h1 h2
        split_ifs at h1 h2 with hlt
        · refine ⟨(prefixEntries r)[(BitString.equivFin m w).1], List.getElem_mem hlt, ?_⟩
          have hspec := (hpref_rect r _ (List.getElem_mem hlt)).1.choose_spec.choose_spec p
          have htr := (hpref_rect r _ (List.getElem_mem hlt)).2
          rw [htr]
          exact hspec.mpr ⟨h1, h2⟩
        · exact False.elim h1
      · rintro ⟨e, he, hf⟩
        obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem he
        let w : BitString m := (BitString.equivFin m).symm ⟨idx, lt_of_lt_of_le hlt (hpref_len r)⟩
        refine ⟨w, ?_, ?_⟩
        · dsimp only [mkOracleSets]
          have hw : (BitString.equivFin m w).1 = idx := by
            simp [w]
          simp only [hw, hlt, ↓reduceDIte]
          have hspec := (hpref_rect r _ (List.getElem_mem hlt)).1.choose_spec.choose_spec p
          have htr := (hpref_rect r _ (List.getElem_mem hlt)).2
          rw [htr] at hf
          exact (hspec.mp hf).1
        · dsimp only [mkOracleSets]
          have hw : (BitString.equivFin m w).1 = idx := by
            simp [w]
          simp only [hw, hlt, ↓reduceDIte]
          have hspec := (hpref_rect r _ (List.getElem_mem hlt)).1.choose_spec.choose_spec p
          have htr := (hpref_rect r _ (List.getElem_mem hlt)).2
          rw [htr] at hf
          exact (hspec.mp hf).2
    rw [hlist_iff]
    constructor
    · rintro ⟨e, he, hf⟩
      simp only [prefixEntries, List.mem_flatten, List.mem_map] at he
      obtain ⟨l, ⟨pair, hpair, rfl⟩, he⟩ := he
      obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hpair
      have hlt_take : idx < min r k := by simpa [k] using hlt
      have hlt_r : idx < r := lt_of_lt_of_le hlt_take (Nat.min_le_left _ _)
      have hlt_k : idx < k := lt_of_lt_of_le hlt_take (Nat.min_le_right _ _)
      have hget' : L'.layers[idx] = pair := by
        rwa [List.getElem_take] at hget
      refine ⟨⟨idx, hlt_k⟩, hlt_r, e, ?_, hf⟩
      simpa [List.get_eq_getElem, hget'] using he
    · rintro ⟨i, hir, e, he, hf⟩
      refine ⟨e, ?_, hf⟩
      simp only [prefixEntries, List.mem_flatten, List.mem_map]
      refine ⟨(L'.layers.get i).2, ⟨L'.layers.get i, ?_, rfl⟩, he⟩
      rw [List.mem_iff_getElem]
      refine ⟨i.1, by rw [List.length_take]; exact lt_min hir i.2, ?_⟩
      simp [List.getElem_take]
  -- Evaluate `L'.eval p` in terms of the first firing layer index in `{0, …, k}`.
  let layerFires (i : Fin k) (p : X × Y) : Prop :=
    ∃ e ∈ (L'.layers.get i).2, e.query p = e.trigger
  have hlayer_eval : ∀ (p : X × Y),
      let idx := if h : ∃ j, ∃ hj : j < k, layerFires ⟨j, hj⟩ p then Nat.find h else k
      (idx ≤ k) ∧
      (∀ r, r ≤ k → ((∃ i : Fin k, i.1 < r ∧ layerFires i p) ↔ idx < r)) ∧
      (L'.eval p = if h : idx < k then (L'.layers.get ⟨idx, h⟩).1 else L'.default) := by
    intro p
    dsimp only
    -- Relate `L'.eval p` to `L'.layers.find?`.
    have heval_layers : ∀ (ls : List (Bool × List (DecisionListEntry (X × Y)))),
        (∀ pair ∈ ls, ∀ e ∈ pair.2, e.output = pair.1) →
        DecisionList.evalList (ls.map Prod.snd).flatten L'.default p =
        match ls.find? (fun pair => pair.2.any fun e => decide (e.query p = e.trigger)) with
        | none => L'.default
        | some pair => pair.1 := by
      intro ls hls
      induction ls with
      | nil => rfl
      | cons pair rest ih =>
        simp only [List.map_cons, List.flatten_cons, DecisionList.evalList_append, List.find?_cons]
        by_cases hf : ∃ e ∈ pair.2, e.query p = e.trigger
        · have hany : (pair.2.any fun e => decide (e.query p = e.trigger)) = true := by
            obtain ⟨e, he, hfe⟩ := hf
            exact List.any_eq_true.mpr ⟨e, he, decide_eq_true hfe⟩
          rw [hany]
          exact DecisionList.evalList_eq_of_const_output (hls pair List.mem_cons_self) hf
        · have hany : (pair.2.any fun e => decide (e.query p = e.trigger)) = false := by
            rw [List.any_eq_false]
            intro e he hdec
            exact hf ⟨e, he, of_decide_eq_true hdec⟩
          rw [hany, DecisionList.evalList_eq_default_of_not_firesAny]
          · exact ih fun q hq => hls q (List.mem_cons_of_mem pair hq)
          · intro e he hfe; exact hf ⟨e, he, hfe⟩
    have hL'eval : L'.eval p =
        match L'.layers.find? (fun pair => pair.2.any fun e => decide (e.query p = e.trigger)) with
        | none => L'.default
        | some pair => pair.1 := by
      rw [← L'.trim_eval p]
      change DecisionList.evalList L'.trim.entries L'.default p = _
      rw [← DecisionList.groupLayers_flatten L'.trim.entries]
      exact heval_layers L'.layers fun pair hpair =>
        (DecisionList.layers_mem_nonempty hpair).2
    by_cases hex : ∃ j, ∃ hj : j < k, layerFires ⟨j, hj⟩ p
    · simp only [hex, ↓reduceDIte]
      have hspec := Nat.find_spec hex
      obtain ⟨hlt, hfire⟩ := hspec
      refine ⟨le_of_lt hlt, fun r _ => ?_, ?_⟩
      · constructor
        · rintro ⟨i, hir, hi⟩
          have hle : Nat.find hex ≤ i.1 := Nat.find_min' hex ⟨i.2, hi⟩
          omega
        · intro hlt_r
          exact ⟨⟨Nat.find hex, hlt⟩, hlt_r, hfire⟩
      · simp only [hlt, ↓reduceDIte]
        rw [hL'eval]
        have hfind : L'.layers.find? (fun pair => pair.2.any fun e =>
            decide (e.query p = e.trigger)) = some (L'.layers.get ⟨Nat.find hex, hlt⟩) := by
          rw [List.find?_eq_some_iff_getElem]
          refine ⟨?_, Nat.find hex, hlt, by simp, fun j hj => ?_⟩
          · obtain ⟨e, he, hfe⟩ := hfire
            exact List.any_eq_true.mpr ⟨e, he, decide_eq_true hfe⟩
          · have hmin := Nat.find_min hex hj
            simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
            intro e he hfe
            exact hmin ⟨lt_trans hj hlt, e, by simpa [List.get_eq_getElem] using he, hfe⟩
        rw [hfind]
    · simp only [hex, ↓reduceDIte, le_refl, lt_irrefl, true_and]
      refine ⟨fun r hrk => ?_, ?_⟩
      · constructor
        · rintro ⟨i, _, hi⟩
          exact absurd ⟨i.1, i.2, hi⟩ hex
        · intro hlt_r
          omega
      · rw [hL'eval]
        have hfind : L'.layers.find? (fun pair => pair.2.any fun e =>
            decide (e.query p = e.trigger)) = none := by
          rw [List.find?_eq_none]
          intro pair hpair
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpair
          simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
          intro e he hfe
          exact hex ⟨j, hj, e, by simpa [List.get_eq_getElem] using he, hfe⟩
        rw [hfind]
  -- Binary search protocol over interval `[lo, lo + d] ⊆ [0, k]`.
  have hbin_spec : ∀ d : ℕ, ∀ lo : ℕ, lo + d ≤ k →
      ∃ P : PNPProtocol X Y,
        (∀ p,
          let idx := if h : ∃ j, ∃ hj : j < k, layerFires ⟨j, hj⟩ p then Nat.find h else k
          lo ≤ idx → idx ≤ lo + d → P.eval p = L'.eval p) ∧
        P.depth ≤ Nat.clog 2 (d + 1) ∧
        P.complexity ≤ (1 + m) * Nat.clog 2 (d + 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro lo hhi
      cases d with
      | zero =>
        refine ⟨.leaf (if h : lo < k then (L'.layers.get ⟨lo, h⟩).1 else L'.default),
          fun p hlo hup => ?_, by simp, by simp⟩
        have hidx_eq : (if h : ∃ j, ∃ hj : j < k, layerFires ⟨j, hj⟩ p then Nat.find h else k) =
            lo := by omega
        have hev := (hlayer_eval p).2.2
        rw [hidx_eq] at hev
        simp [hev]
      | succ d' =>
        let mid := lo + d' / 2
        have hlt1 : d' / 2 < d' + 1 := by omega
        have hlt2 : d' - d' / 2 < d' + 1 := by omega
        have h1 : lo + d' / 2 ≤ k := by omega
        have h2 : (mid + 1) + (d' - d' / 2) ≤ k := by omega
        have hmid_le : mid + 1 ≤ k := by omega
        obtain ⟨P1, heval1, hdep1, hcmp1⟩ := ih (d' / 2) hlt1 lo h1
        obtain ⟨P2, heval2, hdep2, hcmp2⟩ := ih (d' - d' / 2) hlt2 (mid + 1) h2
        let sets := mkOracleSets (mid + 1)
        have hclog : Nat.clog 2 (d' + 1 + 1) = Nat.clog 2 ((d' + 2 + 1) / 2) + 1 :=
          Nat.clog_of_one_lt (by decide) (by omega)
        have hsub1 : Nat.clog 2 (d' / 2 + 1) ≤ Nat.clog 2 ((d' + 2 + 1) / 2) :=
          Nat.clog_mono_right 2 (by omega)
        have hsub2 : Nat.clog 2 (d' - d' / 2 + 1) ≤ Nat.clog 2 ((d' + 2 + 1) / 2) :=
          Nat.clog_mono_right 2 (by omega)
        refine ⟨.oracle m sets.1 sets.2 P2 P1, fun p hlo hup => ?_, ?_, ?_⟩
        · simp only [PNPProtocol.eval_oracle, sets]
          split_ifs with hor
          · have hlt_mid :
                (if h : ∃ j, ∃ hj : j < k, layerFires ⟨j, hj⟩ p then Nat.find h else k) <
                mid + 1 := by
              rw [horacle_iff] at hor
              exact ((hlayer_eval p).2.1 (mid + 1) hmid_le).mp hor
            exact heval1 p hlo (by omega)
          · have hge_mid :
                ¬ ((if h : ∃ j, ∃ hj : j < k, layerFires ⟨j, hj⟩ p then Nat.find h else k) <
                mid + 1) := by
              intro hlt_m
              apply hor
              rw [horacle_iff]
              exact ((hlayer_eval p).2.1 (mid + 1) hmid_le).mpr hlt_m
            exact heval2 p (by omega) (by omega)
        · simp only [PNPProtocol.depth_oracle]
          omega
        · simp only [PNPProtocol.complexity_oracle]
          have hmax : max P2.complexity P1.complexity ≤
              (1 + m) * Nat.clog 2 ((d' + 2 + 1) / 2) := by
            apply max_le
            · exact hcmp2.trans (Nat.mul_le_mul_left _ hsub2)
            · exact hcmp1.trans (Nat.mul_le_mul_left _ hsub1)
          rw [hclog, mul_add, mul_one]
          omega
  obtain ⟨P, heval, hdep, hcmp⟩ := hbin_spec k 0 (by omega)
  refine ⟨P, fun p => ?_, by simpa [hk_eq] using hdep, by simpa [hk_eq, m] using hcmp⟩
  have hle := (hlayer_eval p).1
  exact (heval p (Nat.zero_le _) (by simpa using hle)).trans (hL'comp p)

/-- Helper: flattening and expanding all entries preserves alternations up to collapsing
contiguous constant-output segments. -/
private theorem countAlternations_replicate_mid (u v : List Bool) (b : Bool) (r : ℕ) :
    DecisionList.countAlternations (u ++ List.replicate (r + 1) b ++ v) =
      DecisionList.countAlternations (u ++ b :: v) := by
  induction u with
  | nil =>
    simpa using countAlternations_replicate_append b r v
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      cases r with
      | zero => simp
      | succ r' =>
        have htail' := countAlternations_replicate_append b (r' + 1) v
        have heq1 : (if a ≠ b then 1 else 0) +
            DecisionList.countAlternations (List.replicate (r' + 2) b ++ v) =
            (if a ≠ b then 1 else 0) + DecisionList.countAlternations (b :: v) := by
          rw [htail']
        simpa only [List.replicate_succ, List.cons_append,
          DecisionList.countAlternations_cons_cons] using heq1
    | cons a' as' =>
      simp only [List.cons_append, DecisionList.countAlternations_cons_cons] at ih ⊢
      congr 1

/-- **Proposition 26 (reverse direction)**: Any `P^NP` communication protocol of depth `d` and
complexity `c` is simulated by an all-true-trigger `Rect-DL` of size at most `2 ^ c - 1` and
alternation depth at most `2 ^ d - 1`. -/
theorem pnpProtocol_to_rectDL {X Y : Type*} (P : PNPProtocol X Y) :
    ∃ L : DecisionList (X × Y),
      L.UsesClass IsRect ∧ L.AllTriggersTrue ∧ L.Computes P.eval ∧
      L.size + 1 ≤ 2 ^ P.complexity ∧ L.altDepth + 1 ≤ 2 ^ P.depth := by
  classical
  induction P with
  | leaf out =>
    refine ⟨⟨[], out⟩, fun _ h => absurd h (List.not_mem_nil),
      fun _ h => absurd h (List.not_mem_nil), fun _ => rfl,
      by simp [DecisionList.size_eq_length],
      by simp [DecisionList.altDepth_eq, DecisionList.outputs_eq,
        DecisionList.countAlternations_singleton]⟩
  | alice g lo hi ihLo ihHi =>
    obtain ⟨Llo, hLoR, hLoT, hLoC, hLoSz, hLoD⟩ := ihLo
    obtain ⟨Lhi, hHiR, hHiT, hHiC, hHiSz, hHiD⟩ := ihHi
    let restrictEntry (e : DecisionListEntry (X × Y)) : DecisionListEntry (X × Y) :=
      ⟨fun p => g p.1 && e.query p, true, e.output⟩
    let catchAll : DecisionListEntry (X × Y) := ⟨fun p => g p.1, true, Lhi.default⟩
    let L : DecisionList (X × Y) :=
      ⟨Lhi.entries.map restrictEntry ++ [catchAll] ++ Llo.entries, Llo.default⟩
    refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [L, List.mem_append, List.mem_map, List.mem_singleton] at he
      rcases he with (⟨e₀, he₀, rfl⟩ | rfl) | he
      · obtain ⟨A, B, hAB⟩ := hHiR e₀ he₀
        refine ⟨A ∩ {x | g x = true}, B, fun p => ?_⟩
        simp only [restrictEntry, Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true, hAB p]
        tauto
      · exact ⟨{x | g x = true}, Set.univ, fun p => by simp [catchAll]⟩
      · exact hLoR e he
    · intro e he
      simp only [L, List.mem_append, List.mem_map, List.mem_singleton] at he
      rcases he with (⟨_, _, rfl⟩ | rfl) | he
      · rfl
      · rfl
      · exact hLoT e he
    · intro p
      simp only [L, DecisionList.eval_eq_evalList, List.append_assoc, DecisionList.evalList_append,
        PNPProtocol.eval_alice]
      cases hg : g p.1
      · have hnone1 : ∀ e ∈ Lhi.entries.map restrictEntry, e.query p ≠ e.trigger := by
          intro e he
          obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
          simp [restrictEntry, hg]
        rw [DecisionList.evalList_eq_default_of_not_firesAny hnone1]
        simp only [catchAll, hg, DecisionList.evalList_cons, DecisionList.evalList_nil,
          Bool.false_eq_true, ↓reduceIte]
        exact hLoC p
      · have hcatch : DecisionList.evalList [catchAll]
            (DecisionList.evalList Llo.entries Llo.default p) p = Lhi.default := by
          simp [catchAll, hg, DecisionList.evalList_cons]
        rw [hcatch]
        have hhi_eq : ∀ es : List (DecisionListEntry (X × Y)),
            (∀ e ∈ es, e.trigger = true) →
            DecisionList.evalList (es.map restrictEntry) Lhi.default p =
            DecisionList.evalList es Lhi.default p := by
          intro es hes
          induction es with
          | nil => rfl
          | cons e es ih =>
            simp only [List.map_cons, DecisionList.evalList_cons, restrictEntry, hg, Bool.true_and,
              hes e List.mem_cons_self]
            split_ifs
            · rfl
            · exact ih fun e' he' => hes e' (List.mem_cons_of_mem e he')
        rw [hhi_eq Lhi.entries hHiT]
        exact hHiC p
    · have hsz : L.size + 1 = (Lhi.size + 1) + (Llo.size + 1) := by
        simp [L, DecisionList.size_eq_length]; omega
      rw [hsz, PNPProtocol.complexity_alice, pow_add, pow_one]
      have h1 : Lhi.size + 1 ≤ 2 ^ max lo.complexity hi.complexity :=
        hHiSz.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      have h2 : Llo.size + 1 ≤ 2 ^ max lo.complexity hi.complexity :=
        hLoSz.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      omega
    · have hout : L.outputs = Lhi.outputs ++ Llo.outputs := by
        simp [L, DecisionList.outputs_eq, restrictEntry, catchAll, List.map_map, Function.comp_def,
          List.append_assoc]
      have hd : L.altDepth ≤ Lhi.altDepth + Llo.altDepth + 1 := by
        rw [DecisionList.altDepth_eq, hout]
        exact countAlternations_append_le Lhi.outputs Llo.outputs
      rw [PNPProtocol.depth_alice, pow_add, pow_one]
      have h1 : Lhi.altDepth + 1 ≤ 2 ^ max lo.depth hi.depth :=
        hHiD.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      have h2 : Llo.altDepth + 1 ≤ 2 ^ max lo.depth hi.depth :=
        hLoD.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      omega
  | bob g lo hi ihLo ihHi =>
    obtain ⟨Llo, hLoR, hLoT, hLoC, hLoSz, hLoD⟩ := ihLo
    obtain ⟨Lhi, hHiR, hHiT, hHiC, hHiSz, hHiD⟩ := ihHi
    let restrictEntry (e : DecisionListEntry (X × Y)) : DecisionListEntry (X × Y) :=
      ⟨fun p => g p.2 && e.query p, true, e.output⟩
    let catchAll : DecisionListEntry (X × Y) := ⟨fun p => g p.2, true, Lhi.default⟩
    let L : DecisionList (X × Y) :=
      ⟨Lhi.entries.map restrictEntry ++ [catchAll] ++ Llo.entries, Llo.default⟩
    refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [L, List.mem_append, List.mem_map, List.mem_singleton] at he
      rcases he with (⟨e₀, he₀, rfl⟩ | rfl) | he
      · obtain ⟨A, B, hAB⟩ := hHiR e₀ he₀
        refine ⟨A, B ∩ {y | g y = true}, fun p => ?_⟩
        simp only [restrictEntry, Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true, hAB p]
        tauto
      · exact ⟨Set.univ, {y | g y = true}, fun p => by simp [catchAll]⟩
      · exact hLoR e he
    · intro e he
      simp only [L, List.mem_append, List.mem_map, List.mem_singleton] at he
      rcases he with (⟨_, _, rfl⟩ | rfl) | he
      · rfl
      · rfl
      · exact hLoT e he
    · intro p
      simp only [L, DecisionList.eval_eq_evalList, List.append_assoc, DecisionList.evalList_append,
        PNPProtocol.eval_bob]
      cases hg : g p.2
      · have hnone1 : ∀ e ∈ Lhi.entries.map restrictEntry, e.query p ≠ e.trigger := by
          intro e he
          obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
          simp [restrictEntry, hg]
        rw [DecisionList.evalList_eq_default_of_not_firesAny hnone1]
        simp only [catchAll, hg, DecisionList.evalList_cons, DecisionList.evalList_nil,
          Bool.false_eq_true, ↓reduceIte]
        exact hLoC p
      · have hcatch : DecisionList.evalList [catchAll]
            (DecisionList.evalList Llo.entries Llo.default p) p = Lhi.default := by
          simp [catchAll, hg, DecisionList.evalList_cons]
        rw [hcatch]
        have hhi_eq : ∀ es : List (DecisionListEntry (X × Y)),
            (∀ e ∈ es, e.trigger = true) →
            DecisionList.evalList (es.map restrictEntry) Lhi.default p =
            DecisionList.evalList es Lhi.default p := by
          intro es hes
          induction es with
          | nil => rfl
          | cons e es ih =>
            simp only [List.map_cons, DecisionList.evalList_cons, restrictEntry, hg, Bool.true_and,
              hes e List.mem_cons_self]
            split_ifs
            · rfl
            · exact ih fun e' he' => hes e' (List.mem_cons_of_mem e he')
        rw [hhi_eq Lhi.entries hHiT]
        exact hHiC p
    · have hsz : L.size + 1 = (Lhi.size + 1) + (Llo.size + 1) := by
        simp [L, DecisionList.size_eq_length]; omega
      rw [hsz, PNPProtocol.complexity_bob, pow_add, pow_one]
      have h1 : Lhi.size + 1 ≤ 2 ^ max lo.complexity hi.complexity :=
        hHiSz.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      have h2 : Llo.size + 1 ≤ 2 ^ max lo.complexity hi.complexity :=
        hLoSz.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      omega
    · have hout : L.outputs = Lhi.outputs ++ Llo.outputs := by
        simp [L, DecisionList.outputs_eq, restrictEntry, catchAll, List.map_map, Function.comp_def,
          List.append_assoc]
      have hd : L.altDepth ≤ Lhi.altDepth + Llo.altDepth + 1 := by
        rw [DecisionList.altDepth_eq, hout]
        exact countAlternations_append_le Lhi.outputs Llo.outputs
      rw [PNPProtocol.depth_bob, pow_add, pow_one]
      have h1 : Lhi.altDepth + 1 ≤ 2 ^ max lo.depth hi.depth :=
        hHiD.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      have h2 : Llo.altDepth + 1 ≤ 2 ^ max lo.depth hi.depth :=
        hLoD.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      omega
  | oracle k rectA rectB lo hi ihLo ihHi =>
    obtain ⟨Llo, hLoR, hLoT, hLoC, hLoSz, hLoD⟩ := ihLo
    obtain ⟨Lhi, hHiR, hHiT, hHiC, hHiSz, hHiD⟩ := ihHi
    let allW : List (BitString k) := (List.finRange (2 ^ k)).map (BitString.equivFin k).symm
    have hallW_len : allW.length = 2 ^ k := by simp [allW]
    have hallW_mem : ∀ w : BitString k, w ∈ allW := fun w => by
      simp only [allW, List.mem_map]
      exact ⟨BitString.equivFin k w, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩
    have hallW_ne : allW ≠ [] := List.ne_nil_of_length_pos (by rw [hallW_len]; positivity)
    let expandEntry (e : DecisionListEntry (X × Y)) : List (DecisionListEntry (X × Y)) :=
      allW.map fun w =>
        ⟨fun p => decide (p.1 ∈ rectA w ∧ p.2 ∈ rectB w) && e.query p, true, e.output⟩
    let catchAllList : List (DecisionListEntry (X × Y)) :=
      allW.map fun w => ⟨fun p => decide (p.1 ∈ rectA w ∧ p.2 ∈ rectB w), true, Lhi.default⟩
    let L : DecisionList (X × Y) :=
      ⟨Lhi.entries.flatMap expandEntry ++ catchAllList ++ Llo.entries, Llo.default⟩
    refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [L, List.mem_append, List.mem_flatMap] at he
      rcases he with (⟨e₀, he₀, hmem⟩ | hmem) | he
      · simp only [expandEntry, List.mem_map] at hmem
        obtain ⟨w, _, heq⟩ := hmem
        rw [← heq]
        obtain ⟨A, B, hAB⟩ := hHiR e₀ he₀
        refine ⟨rectA w ∩ A, rectB w ∩ B, fun p => ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, Set.mem_inter_iff, hAB p]
        tauto
      · simp only [catchAllList, List.mem_map] at hmem
        obtain ⟨w, _, heq⟩ := hmem
        rw [← heq]
        exact ⟨rectA w, rectB w, fun _ => by simp⟩
      · exact hLoR e he
    · intro e he
      simp only [L, List.mem_append, List.mem_flatMap] at he
      rcases he with (⟨e₀, _, hmem⟩ | hmem) | he
      · simp only [expandEntry, List.mem_map] at hmem
        obtain ⟨w, _, heq⟩ := hmem
        rw [← heq]
      · simp only [catchAllList, List.mem_map] at hmem
        obtain ⟨w, _, heq⟩ := hmem
        rw [← heq]
      · exact hLoT e he
    · intro p
      simp only [L, DecisionList.eval_eq_evalList, List.append_assoc, DecisionList.evalList_append,
        PNPProtocol.eval_oracle]
      by_cases hor : ∃ w : BitString k, p.1 ∈ rectA w ∧ p.2 ∈ rectB w
      · simp only [hor, ↓reduceIte]
        obtain ⟨w₀, hw₀A, hw₀B⟩ := hor
        have hcatch : DecisionList.evalList catchAllList
            (DecisionList.evalList Llo.entries Llo.default p) p = Lhi.default := by
          apply DecisionList.evalList_eq_of_const_output
          · intro e he
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
            rfl
          · refine ⟨⟨fun q => decide (q.1 ∈ rectA w₀ ∧ q.2 ∈ rectB w₀), true, Lhi.default⟩,
              List.mem_map.mpr ⟨w₀, hallW_mem w₀, rfl⟩, by simp [hw₀A, hw₀B]⟩
        rw [hcatch]
        have hhi_eq : ∀ es : List (DecisionListEntry (X × Y)),
            (∀ e ∈ es, e.trigger = true) →
            DecisionList.evalList (es.flatMap expandEntry) Lhi.default p =
            DecisionList.evalList es Lhi.default p := by
          intro es hes
          induction es with
          | nil => rfl
          | cons e es ih =>
            simp only [List.flatMap_cons, DecisionList.evalList_append, DecisionList.evalList_cons,
              hes e List.mem_cons_self]
            by_cases hqe : e.query p = true
            · simp only [hqe]
              apply DecisionList.evalList_eq_of_const_output
              · intro e' he'
                obtain ⟨_, _, rfl⟩ := List.mem_map.mp he'
                rfl
              · refine ⟨⟨fun q => decide (q.1 ∈ rectA w₀ ∧ q.2 ∈ rectB w₀) && e.query q,
                  true, e.output⟩,
                  List.mem_map.mpr ⟨w₀, hallW_mem w₀, rfl⟩, by simp [hw₀A, hw₀B, hqe]⟩
            · simp only [hqe]
              rw [DecisionList.evalList_eq_default_of_not_firesAny]
              · exact ih fun e' he' => hes e' (List.mem_cons_of_mem e he')
              · intro e' he'
                obtain ⟨w, _, rfl⟩ := List.mem_map.mp he'
                have hqf : e.query p = false := Bool.eq_false_iff.mpr hqe
                simp [hqf]
        have hres := hhi_eq Lhi.entries hHiT
        have heval_hi : DecisionList.evalList (Lhi.entries.flatMap expandEntry) Lhi.default p =
            hi.eval p := by
          rw [hres]
          exact hHiC p
        exact heval_hi
      · simp only [hor, ↓reduceIte]
        have hnone1 : ∀ e ∈ Lhi.entries.flatMap expandEntry, e.query p ≠ e.trigger := by
          intro e he
          obtain ⟨e₀, _, hmem⟩ := List.mem_flatMap.mp he
          obtain ⟨w, _, heq⟩ := List.mem_map.mp hmem
          rw [← heq]
          have hnot : ¬ (p.1 ∈ rectA w ∧ p.2 ∈ rectB w) := fun h => hor ⟨w, h⟩
          simp [hnot]
        have hnone2 : ∀ e ∈ catchAllList, e.query p ≠ e.trigger := by
          intro e he
          obtain ⟨w, _, heq⟩ := List.mem_map.mp he
          rw [← heq]
          have hnot : ¬ (p.1 ∈ rectA w ∧ p.2 ∈ rectB w) := fun h => hor ⟨w, h⟩
          simp [hnot]
        rw [DecisionList.evalList_eq_default_of_not_firesAny hnone1,
          DecisionList.evalList_eq_default_of_not_firesAny hnone2]
        exact hLoC p
    · have hflat_len : (Lhi.entries.flatMap expandEntry).length = 2 ^ k * Lhi.size := by
        simp [List.length_flatMap, expandEntry, hallW_len, List.map_const', List.sum_replicate,
          DecisionList.size_eq_length, mul_comm]
      have hsz : L.size + 1 = 2 ^ k * (Lhi.size + 1) + (Llo.size + 1) := by
        simp only [L, DecisionList.size_eq_length, List.length_append, hflat_len, catchAllList,
          List.length_map, hallW_len]
        ring
      rw [hsz, PNPProtocol.complexity_oracle]
      have h1 : Lhi.size + 1 ≤ 2 ^ max lo.complexity hi.complexity :=
        hHiSz.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      have h2 : Llo.size + 1 ≤ 2 ^ max lo.complexity hi.complexity :=
        hLoSz.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hllo_pos : 0 < 2 ^ k := by positivity
      calc 2 ^ k * (Lhi.size + 1) + (Llo.size + 1)
          ≤ 2 ^ k * 2 ^ max lo.complexity hi.complexity +
              2 ^ k * 2 ^ max lo.complexity hi.complexity := by
            have := Nat.mul_le_mul_left (2 ^ k) h1
            have := Nat.le_mul_of_pos_left (Llo.size + 1) hllo_pos
            nlinarith
        _ = 2 ^ (1 + k + max lo.complexity hi.complexity) := by
            rw [pow_add, pow_add, pow_one]; ring
    · have hout_catch :
          catchAllList.map (·.output) = List.replicate (2 ^ k) Lhi.default := by
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp [catchAllList, hallW_len], fun b hb => ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        rfl
      have hout_eq :
          L.altDepth = DecisionList.countAlternations (Lhi.outputs ++ Llo.outputs) := by
        rw [DecisionList.altDepth_eq]
        have h1 : L.outputs =
            (Lhi.entries.flatMap expandEntry).map (·.output) ++
              (catchAllList.map (·.output) ++ Llo.outputs) := by
          simp [L, DecisionList.outputs_eq, List.append_assoc]
        rw [h1]
        rw [countAlternations_flatMap_replicate Lhi.entries _ expandEntry
          (fun e _ => by simp [expandEntry, hallW_ne])
          (fun e _ e' he' => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he'; rfl)]
        rw [hout_catch]
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 ^ k ≠ 0 by positivity)
        rw [hr]
        simpa [DecisionList.outputs_eq, List.append_assoc] using
          countAlternations_replicate_mid (Lhi.entries.map (·.output)) Llo.outputs Lhi.default r
      have hd : L.altDepth ≤ Lhi.altDepth + Llo.altDepth + 1 := by
        rw [hout_eq]
        exact countAlternations_append_le Lhi.outputs Llo.outputs
      rw [PNPProtocol.depth_oracle, pow_add, pow_one]
      have h1 : Lhi.altDepth + 1 ≤ 2 ^ max lo.depth hi.depth :=
        hHiD.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      have h2 : Llo.altDepth + 1 ≤ 2 ^ max lo.depth hi.depth :=
        hLoD.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      omega

end Prop26

end Papers.lipics_icalp_2026_148
