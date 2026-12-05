module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingying Zhu, Serge Richard, "Elementary
   cellular automata: spectral properties of Koopman operator for finite periodic realizations",
   arXiv:2610.10967, https://arxiv.org/abs/2610.10967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2610_10967.Basic
public import Papers.arxiv_2610_10967.TransitionNetwork
public import Papers.arxiv_2610_10967.KoopmanOperator
public import Papers.arxiv_2610_10967.KoopmanSpectrum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Family IV_3 Elementary Cellular Automata: Rules 18, 122, 126, and 146

Formalizes the spectral interconnection within Category `IV_3` (Rules `18, 122, 126, 146`) from
Section 4.3 (`ECA.tex:977-982`) of Zhu and Richard (`arXiv:2610.10967`) for all system sizes
`n ≥ 4`:
1. Exact cycle length spectrum identities: `Γ_{126_n} = Γ_{18_n}`, `Γ_{146_n} = {1} ∪ Γ_{18_n}`,
   `Γ_{122_n} = Γ_{18_n}` for odd `n`, and `Γ_{122_n} = {2} ∪ Γ_{18_n}` for even `n`.
2. Exact Koopman characteristic polynomial relations linking `K_{126_n}`, `K_{146_n}`,
   `K_{122_n}`, and `K_{18_n}`.
3. Equality of all nonzero algebraic multiplicities outside `{±1}`
   (`familyIV3_rootMultiplicity_eq_of_ne`) and exact spectrum equality outside `{-1}` (and full
   equality for `126`, `146`, and odd `122`).

## Main declarations

- `Papers.«arxiv-2610.10967».cycleLengthSpectrum_comp_comm`: Commutation invariance of the cycle
  length spectrum for `f ∘ g` and `g ∘ f`.
- `Papers.«arxiv-2610.10967».cycleLengthSpectrum_option_map`,
  `Papers.«arxiv-2610.10967».cycleLengthSpectrum_sum_bool_not`,
  `Papers.«arxiv-2610.10967».cycleLengthSpectrum_eq_one_cons_of_periodicPts`,
  `Papers.«arxiv-2610.10967».cycleLengthSpectrum_eq_two_cons_of_periodicPts`: Cycle length
  spectrum augmentation by a single fixed point or 2-cycle.
- `Papers.«arxiv-2610.10967».cycleLengthSpectrum_rule126_eq_rule18`,
  `Papers.«arxiv-2610.10967».cycleLengthSpectrum_rule146_eq_rule18`,
  `Papers.«arxiv-2610.10967».cycleLengthSpectrum_rule122_eq_rule18`: Exact all-`n ≥ 4` cycle
  length spectrum relations for Family `IV_3`.
- `Papers.«arxiv-2610.10967».charpoly_familyIV3_relations`,
  `Papers.«arxiv-2610.10967».familyIV3_rootMultiplicity_eq_of_ne`,
  `Papers.«arxiv-2610.10967».spectrum_familyIV3_relations`: Exact characteristic polynomial,
  algebraic multiplicity, and Koopman spectrum relations for Family `IV_3`.

## Source correspondence

- `ECA.tex`, Section 4.3 (`ECA.tex:977-982`).
-/

public section

namespace Papers.arxiv_2610_10967

open Function Dynamics

/-! ### General Transition-Network Helpers -/

private lemma iterate_comp_apply {α β : Type*} (f : β → α) (g : α → β) (k : ℕ) (x : β) :
    f (((g ∘ f)^[k]) x) = ((f ∘ g)^[k]) (f x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', comp_apply, comp_apply, ih]

/-- Commutation invariance of the cycle length spectrum: for finite `α` and `β`,
`f ∘ g` and `g ∘ f` have identical cycle length spectra. -/
theorem cycleLengthSpectrum_comp_comm {α β : Type*} [Finite α] [Finite β]
    (f : β → α) (g : α → β) :
    cycleLengthSpectrum (f ∘ g) = cycleLengthSpectrum (g ∘ f) := by
  let φ : {x : β // x ∈ periodicPts (g ∘ f)} → {y : α // y ∈ periodicPts (f ∘ g)} :=
    fun x ↦ ⟨f x.1, by
      obtain ⟨m, hm, hper⟩ := x.2
      exact ⟨m, hm, by rw [IsPeriodicPt, IsFixedPt, ← iterate_comp_apply, hper]⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
    · have hfx : f x₁.1 = f x₂.1 := congrArg Subtype.val hx
      obtain ⟨m₁, hm₁, hper₁⟩ := x₁.2
      obtain ⟨m₂, hm₂, hper₂⟩ := x₂.2
      have hM1 : ((g ∘ f)^[m₁ * m₂]) x₁.1 = x₁.1 := hper₁.mul_const m₂
      have hM2 : ((g ∘ f)^[m₁ * m₂]) x₂.1 = x₂.1 := hper₂.const_mul m₁
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos hm₁ hm₂))
      rw [hk, Function.iterate_succ_apply, comp_apply, hfx] at hM1
      rw [hk, Function.iterate_succ_apply, comp_apply] at hM2
      exact Subtype.ext (hM1.symm.trans hM2)
    · obtain ⟨m, hm, hper⟩ := y.2
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      refine ⟨⟨g (((f ∘ g)^[k]) y.1), ⟨m, hm, ?_⟩⟩, Subtype.ext ?_⟩
      · rw [IsPeriodicPt, IsFixedPt, ← iterate_comp_apply g f m]
        have hcomm : ((f ∘ g)^[m]) (((f ∘ g)^[k]) y.1) = ((f ∘ g)^[k]) (((f ∘ g)^[m]) y.1) := by
          rw [← Function.iterate_add_apply (f ∘ g), ← Function.iterate_add_apply (f ∘ g),
            add_comm]
        rw [hcomm, hper]
      · change (f ∘ g) (((f ∘ g)^[k]) y.1) = y.1
        rw [← Function.iterate_succ_apply' (f ∘ g) k y.1, ← hk]
        exact hper
  exact cycleLengthSpectrum_eq_of_periodicPts_equiv (g ∘ f) (f ∘ g)
    (Equiv.ofBijective φ hbij) fun _ ↦ rfl

private lemma option_map_iterate_none {α : Type*} (T : α → α) (k : ℕ) :
    ((Option.map T)^[k]) none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Option.map_none]

private lemma option_map_iterate_some {α : Type*} (T : α → α) (k : ℕ) (x : α) :
    ((Option.map T)^[k]) (some x) = some ((T^[k]) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Option.map_some]

private lemma sum_bool_not_iterate_inl {α : Type*} (T : α → α) (k : ℕ) (b : Bool) :
    ((Sum.map (fun x : Bool ↦ !x) T)^[k]) (Sum.inl b) =
      Sum.inl (((fun x : Bool ↦ !x)^[k]) b) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Sum.map_inl]

private lemma sum_bool_not_iterate_inr {α : Type*} (T : α → α) (k : ℕ) (x : α) :
    ((Sum.map (fun x : Bool ↦ !x) T)^[k]) (Sum.inr x) = Sum.inr ((T^[k]) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Sum.map_inr]

private lemma cycleLengthSpectrum_option_equiv {α β : Type*} [Finite α] [Finite β]
    (T : α → α) (T' : β → β)
    (e : Option (Quotient (funcGraphSetoid T)) ≃ Quotient (funcGraphSetoid T'))
    {c : ℕ} (hnone : componentCycleLength T' (e none) = c)
    (hsome : ∀ q : Quotient (funcGraphSetoid T),
      componentCycleLength T' (e (some q)) = componentCycleLength T q) :
    cycleLengthSpectrum T' = c ::ₘ cycleLengthSpectrum T := by
  classical
  let Q := Quotient (funcGraphSetoid T)
  let Q' := Quotient (funcGraphSetoid T')
  let _ : Fintype Q := Fintype.ofFinite _
  let _ : Fintype Q' := Fintype.ofFinite _
  have huniv_opt : (Finset.univ : Finset (Option Q)) =
      insert none ((Finset.univ : Finset Q).map ⟨some, Option.some_injective Q⟩) := by
    ext z; rcases z with _ | q <;> simp
  have huniv' : (Finset.univ : Finset Q') =
      (Finset.univ : Finset (Option Q)).map ⟨e, e.injective⟩ := by
    ext q'; simp
  rw [cycleLengthSpectrum_def, cycleLengthSpectrum_def, huniv', Finset.map_val, Multiset.map_map]
  change (Finset.univ : Finset (Option Q)).val.map (fun z ↦ componentCycleLength T' (e z)) =
    c ::ₘ (Finset.univ : Finset Q).val.map (componentCycleLength T)
  have hnotmem : (none : Option Q) ∉
      (Finset.univ : Finset Q).map ⟨some, Option.some_injective Q⟩ := by simp
  rw [huniv_opt, Finset.insert_val_of_notMem hnotmem, Multiset.map_cons, hnone, Finset.map_val,
    Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun q _ ↦ hsome q

/-- Appending an isolated fixed point `none` via `Option.map` adds a `1`-cycle to the cycle
length spectrum. -/
theorem cycleLengthSpectrum_option_map {α : Type*} [Finite α] (T : α → α) :
    cycleLengthSpectrum (Option.map T) = 1 ::ₘ cycleLengthSpectrum T := by
  have hrel_ns : ∀ x : α, ¬ FuncGraphRel (Option.map T) none (some x) := by
    intro x ⟨m, n, hmn⟩
    rw [option_map_iterate_none, option_map_iterate_some] at hmn
    cases hmn
  have hrel_ss : ∀ x y : α,
      FuncGraphRel (Option.map T) (some x) (some y) ↔ FuncGraphRel T x y := by
    intro x y
    simp only [funcGraphRel_iff, option_map_iterate_some, Option.some.injEq]
  let e : Option (Quotient (funcGraphSetoid T)) ≃ Quotient (funcGraphSetoid (Option.map T)) :=
    { toFun := fun
        | none => Quotient.mk _ none
        | some q => Quotient.lift (fun x ↦ Quotient.mk _ (some x))
            (fun _ _ h ↦ Quotient.sound ((hrel_ss _ _).mpr h)) q
      invFun := Quotient.lift
        (fun z : Option α ↦ match z with
          | none => none
          | some x => some (Quotient.mk _ x))
        (fun a b h ↦ by
          rcases a with _ | x <;> rcases b with _ | y
          · rfl
          · exact absurd h (hrel_ns y)
          · exact absurd ((equivalence_funcGraphRel _).symm h) (hrel_ns x)
          · exact congrArg some (Quotient.sound ((hrel_ss x y).mp h)))
      left_inv := fun z ↦ by
        rcases z with _ | q
        · rfl
        · exact Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q' ↦ by
        refine Quotient.inductionOn q' fun z ↦ ?_
        rcases z with _ | x <;> rfl }
  refine cycleLengthSpectrum_option_equiv T (Option.map T) e ?_ fun q ↦ ?_
  · have hper : (none : Option α) ∈ periodicPts (Option.map T) :=
      mk_mem_periodicPts zero_lt_one rfl
    change componentCycleLength (Option.map T) (Quotient.mk _ none) = 1
    rw [componentCycleLength_eq_minimalPeriod _ hper, minimalPeriod_eq_one_iff_isFixedPt]
    rfl
  · obtain ⟨u, rfl, hu⟩ := exists_mem_periodicPts_in_comp T q
    have hsu : (some u : Option α) ∈ periodicPts (Option.map T) := by
      obtain ⟨m, hm, hper⟩ := hu
      exact ⟨m, hm, by rw [IsPeriodicPt, IsFixedPt, option_map_iterate_some, hper]⟩
    change componentCycleLength (Option.map T) (Quotient.mk _ (some u)) =
      componentCycleLength T (Quotient.mk _ u)
    rw [componentCycleLength_eq_minimalPeriod _ hsu, componentCycleLength_eq_minimalPeriod T hu,
      minimalPeriod_eq_minimalPeriod_iff]
    intro k
    simp only [IsPeriodicPt, IsFixedPt, option_map_iterate_some, Option.some.injEq]

/-- Appending an isolated `2`-cycle on `Bool` via `Sum.map (fun b : Bool ↦ !b)` adds `2` to the
cycle length spectrum. -/
theorem cycleLengthSpectrum_sum_bool_not {α : Type*} [Finite α] (T : α → α) :
    cycleLengthSpectrum (Sum.map (fun b : Bool ↦ !b) T) = 2 ::ₘ cycleLengthSpectrum T := by
  have hrel_lr : ∀ (b : Bool) (x : α),
      ¬ FuncGraphRel (Sum.map (fun b : Bool ↦ !b) T) (Sum.inl b) (Sum.inr x) := by
    intro b x ⟨m, n, hmn⟩
    rw [sum_bool_not_iterate_inl, sum_bool_not_iterate_inr] at hmn
    cases hmn
  have hrel_rr : ∀ x y : α,
      FuncGraphRel (Sum.map (fun b : Bool ↦ !b) T) (Sum.inr x) (Sum.inr y) ↔
        FuncGraphRel T x y := by
    intro x y
    simp only [funcGraphRel_iff, sum_bool_not_iterate_inr, Sum.inr.injEq]
  have hrel_ll : ∀ b₁ b₂ : Bool,
      FuncGraphRel (Sum.map (fun b : Bool ↦ !b) T) (Sum.inl b₁) (Sum.inl b₂) := by
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · exact ⟨0, 0, rfl⟩
    · exact ⟨1, 0, rfl⟩
    · exact ⟨1, 0, rfl⟩
    · exact ⟨0, 0, rfl⟩
  let e : Option (Quotient (funcGraphSetoid T)) ≃
      Quotient (funcGraphSetoid (Sum.map (fun b : Bool ↦ !b) T)) :=
    { toFun := fun
        | none => Quotient.mk _ (Sum.inl false)
        | some q => Quotient.lift (fun x ↦ Quotient.mk _ (Sum.inr x))
            (fun _ _ h ↦ Quotient.sound ((hrel_rr _ _).mpr h)) q
      invFun := Quotient.lift
        (fun z : Bool ⊕ α ↦ match z with
          | Sum.inl _ => none
          | Sum.inr x => some (Quotient.mk _ x))
        (fun a b h ↦ by
          rcases a with b₁ | x <;> rcases b with b₂ | y
          · rfl
          · exact absurd h (hrel_lr b₁ y)
          · exact absurd ((equivalence_funcGraphRel _).symm h) (hrel_lr b₂ x)
          · exact congrArg some (Quotient.sound ((hrel_rr x y).mp h)))
      left_inv := fun z ↦ by
        rcases z with _ | q
        · rfl
        · exact Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q' ↦ by
        refine Quotient.inductionOn q' fun z ↦ ?_
        rcases z with b | x
        · exact Quotient.sound (hrel_ll false b)
        · rfl }
  refine cycleLengthSpectrum_option_equiv T (Sum.map (fun b : Bool ↦ !b) T) e ?_ fun q ↦ ?_
  · have hper2 : IsPeriodicPt (Sum.map (fun b : Bool ↦ !b) T) 2 (Sum.inl false) := rfl
    have hmem : (Sum.inl false : Bool ⊕ α) ∈ periodicPts (Sum.map (fun b : Bool ↦ !b) T) :=
      mk_mem_periodicPts (by omega) hper2
    have hmin : minimalPeriod (Sum.map (fun b : Bool ↦ !b) T) (Sum.inl false) = 2 := by
      apply le_antisymm (hper2.minimalPeriod_le (by omega))
      have hpos := minimalPeriod_pos_of_mem_periodicPts hmem
      have hne1 : minimalPeriod (Sum.map (fun b : Bool ↦ !b) T) (Sum.inl false) ≠ 1 := by
        rw [ne_eq, minimalPeriod_eq_one_iff_isFixedPt]
        intro hfix
        cases hfix
      omega
    change componentCycleLength (Sum.map (fun b : Bool ↦ !b) T)
      (Quotient.mk _ (Sum.inl false)) = 2
    rw [componentCycleLength_eq_minimalPeriod _ hmem, hmin]
  · obtain ⟨u, rfl, hu⟩ := exists_mem_periodicPts_in_comp T q
    have hsu : (Sum.inr u : Bool ⊕ α) ∈ periodicPts (Sum.map (fun b : Bool ↦ !b) T) := by
      obtain ⟨m, hm, hper⟩ := hu
      exact ⟨m, hm, by rw [IsPeriodicPt, IsFixedPt, sum_bool_not_iterate_inr, hper]⟩
    change componentCycleLength (Sum.map (fun b : Bool ↦ !b) T) (Quotient.mk _ (Sum.inr u)) =
      componentCycleLength T (Quotient.mk _ u)
    rw [componentCycleLength_eq_minimalPeriod _ hsu, componentCycleLength_eq_minimalPeriod T hu,
      minimalPeriod_eq_minimalPeriod_iff]
    intro k
    simp only [IsPeriodicPt, IsFixedPt, sum_bool_not_iterate_inr, Sum.inr.injEq]

/-- If `T₁` and `T₂` agree on `periodicPts T₂` and `periodicPts T₁` consists of `periodicPts T₂`
together with one additional fixed point `u₀` of `T₁`, then
`cycleLengthSpectrum T₁ = 1 ::ₘ cycleLengthSpectrum T₂`. -/
theorem cycleLengthSpectrum_eq_one_cons_of_periodicPts {α : Type*} [Finite α]
    (T₁ T₂ : α → α) (u₀ : α) (hfix : T₁ u₀ = u₀) (hu₀_not : u₀ ∉ periodicPts T₂)
    (hper_iff : ∀ u : α, u ∈ periodicPts T₁ ∧ u ≠ u₀ ↔ u ∈ periodicPts T₂)
    (heq : ∀ u : α, u ∈ periodicPts T₂ → T₁ u = T₂ u) :
    cycleLengthSpectrum T₁ = 1 ::ₘ cycleLengthSpectrum T₂ := by
  classical
  have hnone_mem : (none : Option α) ∈ periodicPts (Option.map T₂) :=
    mk_mem_periodicPts zero_lt_one rfl
  have hsome_mem : ∀ u : α,
      (some u : Option α) ∈ periodicPts (Option.map T₂) ↔ u ∈ periodicPts T₂ := by
    intro u
    simp only [mem_periodicPts, IsPeriodicPt, IsFixedPt,
      option_map_iterate_some, Option.some.injEq]
  let e : {z : Option α // z ∈ periodicPts (Option.map T₂)} ≃ {x : α // x ∈ periodicPts T₁} :=
    { toFun := fun
        | ⟨none, _⟩ => ⟨u₀, mk_mem_periodicPts zero_lt_one hfix⟩
        | ⟨some u, hu⟩ => ⟨u, ((hper_iff u).mpr ((hsome_mem u).mp hu)).1⟩
      invFun := fun x ↦
        if hx : x.1 = u₀ then ⟨none, hnone_mem⟩
        else ⟨some x.1, (hsome_mem x.1).mpr ((hper_iff x.1).mp ⟨x.2, hx⟩)⟩
      left_inv := fun z ↦ by
        rcases z with ⟨_ | u, hu⟩
        · simp
        · have hne : u ≠ u₀ := fun h ↦ hu₀_not (h ▸ (hsome_mem u).mp hu)
          simp [hne]
      right_inv := fun x ↦ by
        by_cases hx : x.1 = u₀
        · subst hx; simp
        · simp [hx] }
  have hconj : ∀ z, (e (periodicRestrict (Option.map T₂) z)).1 = T₁ (e z).1 := by
    rintro ⟨_ | u, hu⟩
    · exact hfix.symm
    · exact (heq u ((hsome_mem u).mp hu)).symm
  rw [cycleLengthSpectrum_eq_of_periodicPts_equiv (Option.map T₂) T₁ e hconj,
    cycleLengthSpectrum_option_map]

/-- If `T₁` and `T₂` agree on `periodicPts T₂` and `periodicPts T₁` consists of `periodicPts T₂`
together with one additional `2`-cycle `{a₀, a₁}` of `T₁`, then
`cycleLengthSpectrum T₁ = 2 ::ₘ cycleLengthSpectrum T₂`. -/
theorem cycleLengthSpectrum_eq_two_cons_of_periodicPts {α : Type*} [Finite α]
    (T₁ T₂ : α → α) (a₀ a₁ : α) (hne : a₀ ≠ a₁) (h01 : T₁ a₀ = a₁) (h10 : T₁ a₁ = a₀)
    (ha₀_not : a₀ ∉ periodicPts T₂) (ha₁_not : a₁ ∉ periodicPts T₂)
    (hper_iff : ∀ u : α, u ∈ periodicPts T₁ ∧ u ≠ a₀ ∧ u ≠ a₁ ↔ u ∈ periodicPts T₂)
    (heq : ∀ u : α, u ∈ periodicPts T₂ → T₁ u = T₂ u) :
    cycleLengthSpectrum T₁ = 2 ::ₘ cycleLengthSpectrum T₂ := by
  classical
  have hinl_mem : ∀ b : Bool,
      (Sum.inl b : Bool ⊕ α) ∈ periodicPts (Sum.map (fun b : Bool ↦ !b) T₂) := fun b ↦
    ⟨2, by omega, by cases b <;> rfl⟩
  have hinr_mem : ∀ u : α,
      (Sum.inr u : Bool ⊕ α) ∈ periodicPts (Sum.map (fun b : Bool ↦ !b) T₂) ↔
        u ∈ periodicPts T₂ := by
    intro u
    simp only [mem_periodicPts, IsPeriodicPt, IsFixedPt, sum_bool_not_iterate_inr, Sum.inr.injEq]
  have ha₀_mem : a₀ ∈ periodicPts T₁ :=
    mk_mem_periodicPts (by omega : 0 < 2) (by
      rw [IsPeriodicPt, IsFixedPt, Function.iterate_succ_apply', Function.iterate_one, h01, h10])
  have ha₁_mem : a₁ ∈ periodicPts T₁ :=
    mk_mem_periodicPts (by omega : 0 < 2) (by
      rw [IsPeriodicPt, IsFixedPt, Function.iterate_succ_apply', Function.iterate_one, h10, h01])
  let e : {z : Bool ⊕ α // z ∈ periodicPts (Sum.map (fun b : Bool ↦ !b) T₂)} ≃
      {x : α // x ∈ periodicPts T₁} :=
    { toFun := fun
        | ⟨Sum.inl false, _⟩ => ⟨a₀, ha₀_mem⟩
        | ⟨Sum.inl true, _⟩ => ⟨a₁, ha₁_mem⟩
        | ⟨Sum.inr u, hu⟩ => ⟨u, ((hper_iff u).mpr ((hinr_mem u).mp hu)).1⟩
      invFun := fun x ↦
        if h0 : x.1 = a₀ then ⟨Sum.inl false, hinl_mem false⟩
        else if h1 : x.1 = a₁ then ⟨Sum.inl true, hinl_mem true⟩
        else ⟨Sum.inr x.1, (hinr_mem x.1).mpr ((hper_iff x.1).mp ⟨x.2, h0, h1⟩)⟩
      left_inv := fun z ↦ by
        rcases z with ⟨b | u, hu⟩
        · cases b
          · simp
          · simp [hne.symm]
        · have hne0 : u ≠ a₀ := fun h ↦ ha₀_not (h ▸ (hinr_mem u).mp hu)
          have hne1 : u ≠ a₁ := fun h ↦ ha₁_not (h ▸ (hinr_mem u).mp hu)
          simp [hne0, hne1]
      right_inv := fun x ↦ by
        by_cases h0 : x.1 = a₀
        · subst h0; simp
        · by_cases h1 : x.1 = a₁
          · subst h1; simp [h0]
          · simp [h0, h1] }
  have hconj : ∀ z,
      (e (periodicRestrict (Sum.map (fun b : Bool ↦ !b) T₂) z)).1 = T₁ (e z).1 := by
    rintro ⟨b | u, hu⟩
    · cases b
      · exact h01.symm
      · exact h10.symm
    · exact (heq u ((hinr_mem u).mp hu)).symm
  rw [cycleLengthSpectrum_eq_of_periodicPts_equiv (Sum.map (fun b : Bool ↦ !b) T₂) T₁ e hconj,
    cycleLengthSpectrum_sum_bool_not]

/-! ### Shared Periodic-Lattice and Wolfram-Table Helpers -/

private def constState (n : ℕ) (b : Bool) : State n := fun _ ↦ b

private lemma wolframRule_18_eq (a b c : Bool) :
    wolframRule 18 (a, b, c) = (!b && (a != c)) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma wolframRule_122_eq (a b c : Bool) :
    wolframRule 122 (a, b, c) = ((a != c) || (a && !b && c)) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma wolframRule_126_eq (a b c : Bool) :
    wolframRule 126 (a, b, c) = ((a != b) || (b != c)) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma wolframRule_146_eq (a b c : Bool) :
    wolframRule 146 (a, b, c) = ((!b && (a != c)) || (a && b && c)) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma bool_18_not_111 (a0 a1 a2 a3 a4 : Bool)
    (h0 : wolframRule 18 (a0, a1, a2) = true) (h1 : wolframRule 18 (a1, a2, a3) = true)
    (h2 : wolframRule 18 (a2, a3, a4) = true) : False := by
  revert a0 a1 a2 a3 a4 h0 h1 h2; decide

private lemma bool_146_five_ones (a0 a1 a2 a3 a4 : Bool)
    (h0 : wolframRule 146 (a0, a1, a2) = true) (h1 : wolframRule 146 (a1, a2, a3) = true)
    (h2 : wolframRule 146 (a2, a3, a4) = true) :
    a0 = true ∧ a1 = true ∧ a2 = true ∧ a3 = true ∧ a4 = true := by
  revert a0 a1 a2 a3 a4 h0 h1 h2; decide

private lemma bool_126_not_010 (a0 a1 a2 a3 a4 : Bool)
    (h0 : wolframRule 126 (a0, a1, a2) = false) (h1 : wolframRule 126 (a1, a2, a3) = true)
    (h2 : wolframRule 126 (a2, a3, a4) = false) : False := by
  revert a0 a1 a2 a3 a4 h0 h1 h2; decide

private lemma bool_122_010_window (a0 a1 a2 a3 a4 : Bool)
    (h0 : wolframRule 122 (a0, a1, a2) = false) (h1 : wolframRule 122 (a1, a2, a3) = true)
    (h2 : wolframRule 122 (a2, a3, a4) = false) :
    a2 = false ∧ (a1 = true ∨ a3 = true) := by
  revert a0 a1 a2 a3 a4 h0 h1 h2; decide

private lemma rightNeighbor_iterate_val {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    ((rightNeighbor^[k]) j).val = (j.val + k) % n := by
  induction k generalizing j with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, rightNeighbor_def]
    simp only [Nat.mod_add_mod]; congr 1; omega

private lemma rightNeighbor_iterate_diff {n : ℕ} [NeZero n] (j i : Fin n) :
    (rightNeighbor^[(i.val + n - j.val) % n]) j = i := by
  ext
  rw [rightNeighbor_iterate_val]
  simp only [Nat.add_mod_mod]
  have h1 : j.val + (i.val + n - j.val) = i.val + n := by have := j.isLt; omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma leftNeighbor_rightNeighbor_comm {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    leftNeighbor ((rightNeighbor^[k]) j) = (rightNeighbor^[k]) (leftNeighbor j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' rightNeighbor k j, leftNeighbor_rightNeighbor,
      Function.iterate_succ_apply rightNeighbor k (leftNeighbor j), rightNeighbor_leftNeighbor]

private lemma rightNeighbor_injective {n : ℕ} [NeZero n] :
    Function.Injective (rightNeighbor (n := n)) :=
  Function.LeftInverse.injective leftNeighbor_rightNeighbor

/-! ### Rule 126 = Rule 18 (`cycleLengthSpectrum_rule126_eq_rule18`) -/

private def diffState {n : ℕ} [NeZero n] (u : State n) : State n :=
  fun j ↦ u j ^^ u (rightNeighbor j)

private def joinState {n : ℕ} [NeZero n] (v : State n) : State n :=
  fun j ↦ v (leftNeighbor j) || v j

private lemma globalRule_126_eq_comp {n : ℕ} [NeZero n] :
    globalRule (wolframRule 126) (n := n) = joinState ∘ diffState := by
  ext u j
  simp only [globalRule_apply, comp_apply, joinState, diffState, rightNeighbor_leftNeighbor,
    wolframRule_126_eq]

private lemma globalRule_18_eq_comp {n : ℕ} [NeZero n] :
    globalRule (wolframRule 18) (n := n) = diffState ∘ joinState := by
  ext v j
  simp only [globalRule_apply, comp_apply, diffState, joinState, leftNeighbor_rightNeighbor,
    wolframRule_18_eq]
  cases v (leftNeighbor j) <;> cases v j <;> cases v (rightNeighbor j) <;> decide

private lemma cycleLengthSpectrum_rule126_eq_rule18_aux {n : ℕ} [NeZero n] :
    cycleLengthSpectrum (globalRule (wolframRule 126) (n := n)) =
      cycleLengthSpectrum (globalRule (wolframRule 18) (n := n)) := by
  rw [globalRule_126_eq_comp, globalRule_18_eq_comp]
  exact cycleLengthSpectrum_comp_comm joinState diffState

/-- Exact cycle length spectrum relation between Rule `126` and Rule `18`:
`Γ_{126_n} = Γ_{18_n}` for all `n ≥ 4`. -/
theorem cycleLengthSpectrum_rule126_eq_rule18 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    cycleLengthSpectrum (globalRule (wolframRule 126) (n := n)) =
      cycleLengthSpectrum (globalRule (wolframRule 18) (n := n)) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  exact cycleLengthSpectrum_rule126_eq_rule18_aux

/-! ### Rule 146 = `1 ::ₘ` Rule 18 (`cycleLengthSpectrum_rule146_eq_rule18`) -/

private def has111 {n : ℕ} [NeZero n] (u : State n) : Prop :=
  ∃ j : Fin n,
    u j = true ∧ u (rightNeighbor j) = true ∧ u (rightNeighbor (rightNeighbor j)) = true

private def HasOnesBlock {n : ℕ} [NeZero n] (w : State n) (s : ℕ) (a : Fin n) : Prop :=
  ∀ r : ℕ, r ≤ s → w ((rightNeighbor^[r]) a) = true

private lemma not_has111_globalRule_18 {n : ℕ} [NeZero n] (w : State n) :
    ¬ has111 (globalRule (wolframRule 18) (n := n) w) := by
  rintro ⟨j, h0, h1, h2⟩
  simp only [globalRule_apply, leftNeighbor_rightNeighbor] at h0 h1 h2
  exact bool_18_not_111 _ _ _ _ _ h0 h1 h2

private lemma globalRule_146_eq_18_of_not_has111 {n : ℕ} [NeZero n] {w : State n}
    (hw : ¬ has111 w) :
    globalRule (wolframRule 146) (n := n) w = globalRule (wolframRule 18) (n := n) w := by
  ext j
  simp only [globalRule_apply, wolframRule_146_eq, wolframRule_18_eq]
  by_cases htri : w (leftNeighbor j) = true ∧ w j = true ∧ w (rightNeighbor j) = true
  · exfalso
    apply hw
    refine ⟨leftNeighbor j, htri.1, ?_, ?_⟩ <;> simp [rightNeighbor_leftNeighbor, htri]
  · cases h1 : w (leftNeighbor j) <;> cases h2 : w j <;> cases h3 : w (rightNeighbor j) <;>
      simp_all

private lemma globalRule_146_five_ones_of_three {n : ℕ} [NeZero n] (w : State n) (y : Fin n)
    (h0 : globalRule (wolframRule 146) (n := n) w y = true)
    (h1 : globalRule (wolframRule 146) (n := n) w (rightNeighbor y) = true)
    (h2 : globalRule (wolframRule 146) (n := n) w (rightNeighbor (rightNeighbor y)) = true) :
    w (leftNeighbor y) = true ∧ w y = true ∧ w (rightNeighbor y) = true ∧
      w (rightNeighbor (rightNeighbor y)) = true ∧
      w (rightNeighbor (rightNeighbor (rightNeighbor y))) = true := by
  simp only [globalRule_apply, leftNeighbor_rightNeighbor] at h0 h1 h2
  exact bool_146_five_ones _ _ _ _ _ h0 h1 h2

private lemma hasOnesBlock_backward_step {n : ℕ} [NeZero n] (w : State n) {s : ℕ} {a : Fin n}
    (hs : 2 ≤ s) (hblk : HasOnesBlock (globalRule (wolframRule 146) (n := n) w) s a) :
    HasOnesBlock w (s + 2) (leftNeighbor a) := by
  intro r hr
  by_cases hr4 : r ≤ 4
  · have h5 := globalRule_146_five_ones_of_three w a
      (hblk 0 (by omega)) (hblk 1 (by omega)) (hblk 2 (by omega))
    interval_cases r
    · exact h5.1
    · simpa [Function.iterate_one] using h5.2.1
    · simpa [Function.iterate_succ_apply' rightNeighbor 1] using h5.2.2.1
    · simpa [Function.iterate_succ_apply' rightNeighbor 2] using h5.2.2.2.1
    · simpa [Function.iterate_succ_apply' rightNeighbor 3] using h5.2.2.2.2
  · have hr1 := hblk (r - 4) (by omega)
    have hr2 := hblk (r - 3) (by omega)
    have hr3 := hblk (r - 2) (by omega)
    rw [show r - 3 = 1 + (r - 4) by omega,
      Function.iterate_add_apply, Function.iterate_one] at hr2
    rw [show r - 2 = 2 + (r - 4) by omega, Function.iterate_add_apply] at hr3
    have h5 := globalRule_146_five_ones_of_three w ((rightNeighbor^[r - 4]) a) hr1 hr2 hr3
    have hidx : (rightNeighbor^[r]) (leftNeighbor a) =
        rightNeighbor (rightNeighbor (rightNeighbor ((rightNeighbor^[r - 4]) a))) := by
      calc (rightNeighbor^[r]) (leftNeighbor a)
          = (rightNeighbor^[(r - 1) + 1]) (leftNeighbor a) := by congr 2; omega
        _ = (rightNeighbor^[r - 1]) a := by
            rw [Function.iterate_add_apply, Function.iterate_one, rightNeighbor_leftNeighbor]
        _ = (rightNeighbor^[3 + (r - 4)]) a := by congr 2; omega
        _ = rightNeighbor (rightNeighbor (rightNeighbor ((rightNeighbor^[r - 4]) a))) := by
            rw [Function.iterate_add_apply]; rfl
    rw [hidx]
    exact h5.2.2.2.2

private lemma hasOnesBlock_backward_iterate {n : ℕ} [NeZero n] (t : ℕ) (w : State n)
    {s : ℕ} {a : Fin n} (hs : 2 ≤ s)
    (hblk : HasOnesBlock ((globalRule (wolframRule 146) (n := n)^[t]) w) s a) :
    HasOnesBlock w (s + 2 * t) ((leftNeighbor^[t]) a) := by
  induction t generalizing s a with
  | zero => simpa using hblk
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at hblk
    have h1 := hasOnesBlock_backward_step ((globalRule (wolframRule 146) (n := n)^[t]) w)
      hs hblk
    have h2 := ih (by omega) h1
    rw [show s + 2 + 2 * t = s + 2 * (t + 1) by ring,
      ← Function.iterate_succ_apply leftNeighbor t a] at h2
    exact h2

private lemma eq_constState_true_of_hasOnesBlock {n : ℕ} [NeZero n] {u : State n}
    {m : ℕ} {a : Fin n} (hm : n ≤ m) (hblk : HasOnesBlock u m a) :
    u = constState n true := by
  ext j
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let r := (j.val + n - a.val) % n
  have hr : r ≤ m := le_trans (le_of_lt (Nat.mod_lt _ hpos)) hm
  rw [← rightNeighbor_iterate_diff a j]
  exact hblk r hr

private lemma cycleLengthSpectrum_rule146_eq_rule18_aux {n : ℕ} [NeZero n] :
    cycleLengthSpectrum (globalRule (wolframRule 146) (n := n)) =
      1 ::ₘ cycleLengthSpectrum (globalRule (wolframRule 18) (n := n)) := by
  let T146 := globalRule (wolframRule 146) (n := n)
  let T18 := globalRule (wolframRule 18) (n := n)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hfix1 : T146 (constState n true) = constState n true := by
    ext j; simp [T146, globalRule_apply, constState]
  have h111_const : has111 (constState n true) := ⟨⟨0, hn_pos⟩, rfl, rfl, rfl⟩
  have hnot_const : constState n true ∉ periodicPts T18 := by
    rintro ⟨m, hm, hper⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have hstep : T18 ((T18^[k]) (constState n true)) = constState n true := by
      rw [← Function.iterate_succ_apply' T18 k (constState n true), ← hk]; exact hper
    rw [← hstep] at h111_const
    exact not_has111_globalRule_18 _ h111_const
  have hiter_eq : ∀ {w : State n}, ¬ has111 w → ∀ k : ℕ, (T146^[k]) w = (T18^[k]) w := by
    intro w hw k
    induction k generalizing w with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply T146, Function.iterate_succ_apply T18]
      dsimp only [T146, T18]
      rw [globalRule_146_eq_18_of_not_has111 hw]
      exact ih (not_has111_globalRule_18 w)
  have h18_no111 : ∀ {u : State n}, u ∈ periodicPts T18 → ¬ has111 u := by
    rintro u ⟨m, hm, hper⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have hstep : T18 ((T18^[k]) u) = u := by
      rw [← Function.iterate_succ_apply' T18, ← hk]; exact hper
    exact hstep ▸ not_has111_globalRule_18 ((T18^[k]) u)
  have hper_iff : ∀ u : State n,
      u ∈ periodicPts T146 ∧ u ≠ constState n true ↔ u ∈ periodicPts T18 := by
    intro u
    constructor
    · rintro ⟨⟨p, hp, hper⟩, hne⟩
      have hno111 : ¬ has111 u := by
        rintro ⟨a, ha0, ha1, ha2⟩
        have hblk : HasOnesBlock u 2 a := by
          intro r hr
          interval_cases r
          · exact ha0
          · simpa [Function.iterate_one] using ha1
          · simpa using ha2
        have hpn : (T146^[p * n]) u = u := hper.mul_const n
        rw [← hpn] at hblk
        have hblk2 := hasOnesBlock_backward_iterate (p * n) u (le_refl 2) hblk
        have hle : n ≤ 2 + 2 * (p * n) := by
          have : 1 ≤ p * n := Nat.mul_pos hp hn_pos
          nlinarith
        exact hne (eq_constState_true_of_hasOnesBlock hle hblk2)
      exact ⟨p, hp, by rw [IsPeriodicPt, IsFixedPt, ← hiter_eq hno111 p]; exact hper⟩
    · intro hu18
      have hno111 := h18_no111 hu18
      obtain ⟨m, hm, hper⟩ := hu18
      refine ⟨⟨m, hm, ?_⟩, fun h ↦ hno111 (h ▸ h111_const)⟩
      rw [IsPeriodicPt, IsFixedPt, hiter_eq hno111 m]
      exact hper
  exact cycleLengthSpectrum_eq_one_cons_of_periodicPts T146 T18 (constState n true)
    hfix1 hnot_const hper_iff fun u hu ↦ globalRule_146_eq_18_of_not_has111 (h18_no111 hu)

/-- Exact cycle length spectrum relation between Rule `146` and Rule `18`:
`Γ_{146_n} = {1} ∪ Γ_{18_n}` for all `n ≥ 4`. -/
theorem cycleLengthSpectrum_rule146_eq_rule18 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    cycleLengthSpectrum (globalRule (wolframRule 146) (n := n)) =
      1 ::ₘ cycleLengthSpectrum (globalRule (wolframRule 18) (n := n)) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  exact cycleLengthSpectrum_rule146_eq_rule18_aux

/-! ### Rule 122 vs. Rule 18 (`cycleLengthSpectrum_rule122_eq_rule18`) -/

private def has010 {n : ℕ} [NeZero n] (u : State n) : Prop :=
  ∃ j : Fin n,
    u j = false ∧ u (rightNeighbor j) = true ∧ u (rightNeighbor (rightNeighbor j)) = false

private def AltZeroSpan {n : ℕ} [NeZero n] (w : State n) (s : ℕ) (a : Fin n) : Prop :=
  (∀ r : ℕ, r ≤ s → w ((rightNeighbor^[2 * r]) a) = false) ∧
  (∃ r : ℕ, r < s ∧ w ((rightNeighbor^[2 * r + 1]) a) = true)

private def altState0 (n : ℕ) : State n := fun j ↦ decide (j.val % 2 = 1)

private def altState1 (n : ℕ) : State n := fun j ↦ decide (j.val % 2 = 0)

private def ParityZero {n : ℕ} (w : State n) (q : ℕ) : Prop :=
  ∀ j : Fin n, j.val % 2 = q → w j = false

private noncomputable def trueCount {n : ℕ} (w : State n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ w j = true).card

private lemma not_has010_globalRule_126 {n : ℕ} [NeZero n] (w : State n) :
    ¬ has010 (globalRule (wolframRule 126) (n := n) w) := by
  rintro ⟨j, h0, h1, h2⟩
  simp only [globalRule_apply, leftNeighbor_rightNeighbor] at h0 h1 h2
  exact bool_126_not_010 _ _ _ _ _ h0 h1 h2

private lemma globalRule_122_eq_126_of_not_has010 {n : ℕ} [NeZero n] {w : State n}
    (hw : ¬ has010 w) :
    globalRule (wolframRule 122) (n := n) w = globalRule (wolframRule 126) (n := n) w := by
  ext j
  simp only [globalRule_apply, wolframRule_122_eq, wolframRule_126_eq]
  by_cases htri : w (leftNeighbor j) = false ∧ w j = true ∧ w (rightNeighbor j) = false
  · exfalso
    apply hw
    refine ⟨leftNeighbor j, htri.1, ?_, ?_⟩ <;> simp [rightNeighbor_leftNeighbor, htri]
  · cases h1 : w (leftNeighbor j) <;> cases h2 : w j <;> cases h3 : w (rightNeighbor j) <;>
      simp_all

private lemma globalRule_122_false_eq_neighbors {n : ℕ} [NeZero n] {w : State n} {y : Fin n}
    (hy : globalRule (wolframRule 122) (n := n) w y = false) :
    w (leftNeighbor y) = w (rightNeighbor y) := by
  simp only [globalRule_apply, wolframRule_122_eq] at hy
  cases h0 : w (leftNeighbor y) <;> cases h1 : w y <;> cases h2 : w (rightNeighbor y) <;>
    simp_all

private lemma globalRule_122_010_window {n : ℕ} [NeZero n] {w : State n} {x : Fin n}
    (h0 : globalRule (wolframRule 122) (n := n) w x = false)
    (h1 : globalRule (wolframRule 122) (n := n) w (rightNeighbor x) = true)
    (h2 : globalRule (wolframRule 122) (n := n) w (rightNeighbor (rightNeighbor x)) = false) :
    w (rightNeighbor x) = false ∧ (w x = true ∨ w (rightNeighbor (rightNeighbor x)) = true) := by
  simp only [globalRule_apply, leftNeighbor_rightNeighbor] at h0 h1 h2
  exact bool_122_010_window _ _ _ _ _ h0 h1 h2

private lemma altZeroSpan_backward_step {n : ℕ} [NeZero n] (w : State n) {s : ℕ} {a : Fin n}
    (hspan : AltZeroSpan (globalRule (wolframRule 122) (n := n) w) s a) :
    AltZeroSpan w (s + 1) (leftNeighbor a) := by
  rcases hspan with ⟨hzero, r₀, hr₀, htrue⟩
  let x := (rightNeighbor^[2 * r₀]) a
  have hx0 : globalRule (wolframRule 122) (n := n) w x = false := hzero r₀ (le_of_lt hr₀)
  have hx1 : globalRule (wolframRule 122) (n := n) w (rightNeighbor x) = true := by
    dsimp [x]; rw [← Function.iterate_succ_apply' rightNeighbor (2 * r₀) a]; exact htrue
  have hx2 :
      globalRule (wolframRule 122) (n := n) w (rightNeighbor (rightNeighbor x)) = false := by
    dsimp [x]
    have hz := hzero (r₀ + 1) hr₀
    rw [show 2 * (r₀ + 1) = 2 + 2 * r₀ by ring, Function.iterate_add_apply] at hz
    exact hz
  have hwin := globalRule_122_010_window hx0 hx1 hx2
  have heq_step : ∀ q : ℕ, q ≤ s →
      w ((rightNeighbor^[2 * q]) (leftNeighbor a)) =
        w ((rightNeighbor^[2 * (q + 1)]) (leftNeighbor a)) := by
    intro q hq
    have hcon := globalRule_122_false_eq_neighbors (hzero q hq)
    have hl : leftNeighbor ((rightNeighbor^[2 * q]) a) =
        (rightNeighbor^[2 * q]) (leftNeighbor a) := leftNeighbor_rightNeighbor_comm (2 * q) a
    have hr : rightNeighbor ((rightNeighbor^[2 * q]) a) =
        (rightNeighbor^[2 * (q + 1)]) (leftNeighbor a) := by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by ring, Function.iterate_add_apply,
        Function.iterate_one, rightNeighbor_leftNeighbor]
      exact (Function.iterate_succ_apply' rightNeighbor (2 * q) a).symm
    rw [← hl, ← hr]
    exact hcon
  have hconst : ∀ q : ℕ, q ≤ s + 1 →
      w ((rightNeighbor^[2 * q]) (leftNeighbor a)) =
        w ((rightNeighbor^[0]) (leftNeighbor a)) := by
    intro q hq
    induction q with
    | zero => rfl
    | succ q ih => rw [← heq_step q (by omega)]; exact ih (by omega)
  have hbase_idx : (rightNeighbor^[2 * (r₀ + 1)]) (leftNeighbor a) = rightNeighbor x := by
    dsimp [x]
    rw [show 2 * (r₀ + 1) = (2 * r₀ + 1) + 1 by ring, Function.iterate_add_apply,
      Function.iterate_one, rightNeighbor_leftNeighbor,
      Function.iterate_succ_apply' rightNeighbor (2 * r₀) a]
  have hzero0 : w ((rightNeighbor^[0]) (leftNeighbor a)) = false := by
    rw [← hconst (r₀ + 1) (by omega), hbase_idx]
    exact hwin.1
  refine ⟨fun r hr ↦ (hconst r hr).trans hzero0, ?_⟩
  rcases hwin.2 with hx_true | hx2_true
  · refine ⟨r₀, by omega, ?_⟩
    rw [Function.iterate_succ_apply, rightNeighbor_leftNeighbor]
    exact hx_true
  · refine ⟨r₀ + 1, by omega, ?_⟩
    rw [show 2 * (r₀ + 1) + 1 = (2 * r₀ + 2) + 1 by ring, Function.iterate_succ_apply,
      rightNeighbor_leftNeighbor]
    simpa [x, Function.iterate_succ_apply'] using hx2_true

private lemma altZeroSpan_backward_iterate {n : ℕ} [NeZero n] (t : ℕ) (w : State n)
    {s : ℕ} {a : Fin n}
    (hspan : AltZeroSpan ((globalRule (wolframRule 122) (n := n)^[t]) w) s a) :
    AltZeroSpan w (s + t) ((leftNeighbor^[t]) a) := by
  induction t generalizing s a with
  | zero => simpa using hspan
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at hspan
    have h1 := altZeroSpan_backward_step ((globalRule (wolframRule 122) (n := n)^[t]) w) hspan
    have h2 := ih h1
    rw [show s + 1 + t = s + (t + 1) by ring,
      ← Function.iterate_succ_apply leftNeighbor t a] at h2
    exact h2

private lemma rightNeighbor_two_mul_iterate_odd {n : ℕ} [NeZero n] (hn_odd : Odd n)
    (a j : Fin n) :
    ∃ k : ℕ, k < n ∧ (rightNeighbor^[2 * k]) a = j := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let d := (j.val + n - a.val) % n
  have hd_lt : d < n := Nat.mod_lt _ hpos
  by_cases hd_even : d % 2 = 0
  · refine ⟨d / 2, by omega, ?_⟩
    rw [show 2 * (d / 2) = d by omega]
    exact rightNeighbor_iterate_diff a j
  · have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hn_odd
    refine ⟨(d + n) / 2, by omega, ?_⟩
    have h2k : 2 * ((d + n) / 2) = d + n := by omega
    ext
    rw [rightNeighbor_iterate_val, h2k, ← Nat.add_assoc, Nat.add_mod_right]
    have hr := congrArg Fin.val (rightNeighbor_iterate_diff a j)
    rw [rightNeighbor_iterate_val] at hr
    exact hr

private lemma rightNeighbor_two_mul_iterate_even {n : ℕ} [NeZero n] (hn_even : Even n)
    (a j : Fin n) (hpar : j.val % 2 = a.val % 2) :
    ∃ k : ℕ, k < n ∧ (rightNeighbor^[2 * k]) a = j := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨m, hm⟩ := hn_even
  let d := (j.val + n - a.val) % n
  have hd_lt : d < n := Nat.mod_lt _ hpos
  have hmod2 : d % 2 = (j.val + n - a.val) % 2 := Nat.mod_mod_of_dvd _ ⟨m, by omega⟩
  have ha := a.isLt
  have hd_even : d % 2 = 0 := hmod2.trans (by omega)
  refine ⟨d / 2, by omega, ?_⟩
  rw [show 2 * (d / 2) = d by omega]
  exact rightNeighbor_iterate_diff a j

private lemma mod_two_rightNeighbor_of_even {n : ℕ} [NeZero n] (hn_even : Even n) (j : Fin n) :
    (rightNeighbor j).val % 2 = (j.val + 1) % 2 := by
  obtain ⟨m, hm⟩ := hn_even
  rw [rightNeighbor_def]
  exact Nat.mod_mod_of_dvd (j.val + 1) ⟨m, by omega⟩

private lemma mod_two_leftNeighbor_of_even {n : ℕ} [NeZero n] (hn_even : Even n) (j : Fin n) :
    (leftNeighbor j).val % 2 = (j.val + 1) % 2 := by
  obtain ⟨m, hm⟩ := hn_even
  rw [leftNeighbor_def, Nat.mod_mod_of_dvd _ ⟨m, by omega⟩]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  omega

private lemma parityZero_step_of_even {n : ℕ} [NeZero n] (hn_even : Even n) {w : State n} {q : ℕ}
    (hq : q < 2) (hpz : ParityZero w q) :
    ParityZero (globalRule (wolframRule 122) (n := n) w) (1 - q) := by
  intro j hj
  have hl := mod_two_leftNeighbor_of_even hn_even j
  have hr := mod_two_rightNeighbor_of_even hn_even j
  rw [globalRule_apply, hpz (leftNeighbor j) (by omega), hpz (rightNeighbor j) (by omega),
    wolframRule_122_eq]
  cases w j <;> decide

private lemma trueCount_le_step_of_parityZero {n : ℕ} [NeZero n] (hn_even : Even n) {w : State n}
    {q : ℕ} (hq : q < 2) (hpz : ParityZero w q) :
    trueCount w ≤ trueCount (globalRule (wolframRule 122) (n := n) w) := by
  let S := Finset.univ.filter fun j : Fin n ↦ w j = true
  let S' := Finset.univ.filter fun j : Fin n ↦ globalRule (wolframRule 122) (n := n) w j = true
  have hsub : S.image rightNeighbor ⊆ S' := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hi_q : i.val % 2 ≠ q := fun h ↦ Bool.noConfusion (hi.2.symm.trans (hpz i h))
    have hr := mod_two_rightNeighbor_of_even hn_even i
    have hri_f : w (rightNeighbor i) = false := hpz (rightNeighbor i) (by omega)
    rw [globalRule_apply, leftNeighbor_rightNeighbor, hi.2, hri_f, wolframRule_122_eq]
    cases w (rightNeighbor (rightNeighbor i)) <;> decide
  calc trueCount w = S.card := rfl
    _ = (S.image rightNeighbor).card :=
        (Finset.card_image_of_injective S rightNeighbor_injective).symm
    _ ≤ S'.card := Finset.card_le_card hsub

private lemma trueCount_le_iterate_of_parityZero {n : ℕ} [NeZero n] (hn_even : Even n)
    {w : State n} {q : ℕ} (hq : q < 2) (hpz : ParityZero w q) (k : ℕ) :
    (∃ qk < 2, ParityZero ((globalRule (wolframRule 122) (n := n)^[k]) w) qk) ∧
    (k ≥ 1 →
      trueCount (globalRule (wolframRule 122) (n := n) w) ≤
        trueCount ((globalRule (wolframRule 122) (n := n)^[k]) w)) := by
  induction k with
  | zero => exact ⟨⟨q, hq, hpz⟩, fun hk ↦ by omega⟩
  | succ k ih =>
    obtain ⟨⟨qk, hqk, hpzk⟩, hle⟩ := ih
    refine ⟨⟨1 - qk, by omega, ?_⟩, fun _ ↦ ?_⟩
    · rw [Function.iterate_succ_apply']
      exact parityZero_step_of_even hn_even hqk hpzk
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [Function.iterate_succ_apply']
        exact le_trans (hle (Nat.one_le_iff_ne_zero.mpr hk0))
          (trueCount_le_step_of_parityZero hn_even hqk hpzk)

private lemma eq_true_left_of_trueCount_le {n : ℕ} [NeZero n] (hn_even : Even n)
    {u : State n} {q : ℕ} (hq : q < 2) (hpz : ParityZero u q)
    (hle : trueCount (globalRule (wolframRule 122) (n := n) u) ≤ trueCount u) :
    ∀ x : Fin n, u (rightNeighbor (rightNeighbor x)) = true → u x = true := by
  let S := Finset.univ.filter fun j : Fin n ↦ u j = true
  let S' := Finset.univ.filter fun j : Fin n ↦ globalRule (wolframRule 122) (n := n) u j = true
  have hsub : S.image rightNeighbor ⊆ S' := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hi_q : i.val % 2 ≠ q := fun h ↦ Bool.noConfusion (hi.2.symm.trans (hpz i h))
    have hr := mod_two_rightNeighbor_of_even hn_even i
    have hri_f : u (rightNeighbor i) = false := hpz (rightNeighbor i) (by omega)
    rw [globalRule_apply, leftNeighbor_rightNeighbor, hi.2, hri_f, wolframRule_122_eq]
    cases u (rightNeighbor (rightNeighbor i)) <;> decide
  have hcard_le : S'.card ≤ (S.image rightNeighbor).card := by
    rw [Finset.card_image_of_injective S rightNeighbor_injective]; exact hle
  have himg_eq : S.image rightNeighbor = S' := Finset.eq_of_subset_of_card_le hsub hcard_le
  intro x hx2
  have hx2_q : (rightNeighbor (rightNeighbor x)).val % 2 ≠ q := fun h ↦
    Bool.noConfusion (hx2.symm.trans (hpz _ h))
  have h1 := mod_two_rightNeighbor_of_even hn_even (rightNeighbor x)
  have h2 := mod_two_rightNeighbor_of_even hn_even x
  have hrx_f : u (rightNeighbor x) = false := hpz (rightNeighbor x) (by omega)
  have hmemS' : rightNeighbor x ∈ S' := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [globalRule_apply, leftNeighbor_rightNeighbor, hrx_f, hx2, wolframRule_122_eq]
    cases u x <;> decide
  rw [← himg_eq, Finset.mem_image] at hmemS'
  obtain ⟨i, hi, hei⟩ := hmemS'
  rw [← rightNeighbor_injective hei]
  exact (Finset.mem_filter.mp hi).2

private lemma eq_altState_of_mem_periodicPts_122_and_has010_of_even {n : ℕ} [NeZero n]
    (hn_even : Even n) {u : State n}
    (hu : u ∈ periodicPts (globalRule (wolframRule 122) (n := n))) (h010 : has010 u) :
    u = altState0 n ∨ u = altState1 n := by
  let T122 := globalRule (wolframRule 122) (n := n)
  obtain ⟨p, hp, hper⟩ := hu
  obtain ⟨a, ha0, ha1, ha2⟩ := h010
  have hspan1 : AltZeroSpan u 1 a := by
    refine ⟨fun r hr ↦ ?_, ⟨0, Nat.zero_lt_one, by simpa [Function.iterate_one] using ha1⟩⟩
    interval_cases r
    · exact ha0
    · simpa using ha2
  have hpn : (T122^[p * n]) u = u := hper.mul_const n
  rw [← hpn] at hspan1
  obtain ⟨hzero, r₀, _, htrue⟩ := altZeroSpan_backward_iterate (p * n) u hspan1
  let a₀ := (leftNeighbor^[p * n]) a
  let q₀ := a₀.val % 2
  have hq₀ : q₀ < 2 := Nat.mod_lt _ (by omega)
  have hpz : ParityZero u q₀ := by
    intro j hj
    obtain ⟨k, hk, hidx⟩ := rightNeighbor_two_mul_iterate_even hn_even a₀ j hj
    have hle : k ≤ 1 + p * n := by have : n ≤ p * n := Nat.le_mul_of_pos_left n hp; omega
    rw [← hidx]
    exact hzero k hle
  have hcount_le : trueCount (T122 u) ≤ trueCount u := by
    have hiter := (trueCount_le_iterate_of_parityZero hn_even hq₀ hpz (p * n)).2
      (Nat.mul_pos hp (Nat.pos_of_ne_zero (NeZero.ne n)))
    rw [hpn] at hiter
    exact hiter
  have hback1 := eq_true_left_of_trueCount_le hn_even hq₀ hpz hcount_le
  have hback_iter : ∀ (k : ℕ) (x : Fin n), u ((rightNeighbor^[2 * k]) x) = true → u x = true := by
    intro k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih =>
      intro x hx
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply] at hx
      exact hback1 x (ih (rightNeighbor (rightNeighbor x)) hx)
  let j₁ := (rightNeighbor^[2 * r₀ + 1]) a₀
  have hj₁ : u j₁ = true := htrue
  have hj₁_par : j₁.val % 2 ≠ q₀ := fun h ↦ Bool.noConfusion (hj₁.symm.trans (hpz j₁ h))
  have hones : ∀ j : Fin n, j.val % 2 ≠ q₀ → u j = true := by
    intro j hj
    obtain ⟨k, _, hidx⟩ := rightNeighbor_two_mul_iterate_even hn_even j j₁ (by omega)
    exact hback_iter k j (hidx.symm ▸ hj₁)
  by_cases hq_zero : q₀ = 0
  · left
    ext j
    have hm2 := Nat.mod_two_eq_zero_or_one j.val
    by_cases hj0 : j.val % 2 = 0
    · simp [altState0, hpz j (hq_zero ▸ hj0), hj0]
    · simp [altState0, hones j (hq_zero ▸ hj0), show j.val % 2 = 1 by omega]
  · have hq_one : q₀ = 1 := by omega
    right
    ext j
    have hm2 := Nat.mod_two_eq_zero_or_one j.val
    by_cases hj1 : j.val % 2 = 1
    · simp [altState1, hpz j (hq_one ▸ hj1), hj1]
    · simp [altState1, hones j (hq_one ▸ hj1), show j.val % 2 = 0 by omega]

private lemma cycleLengthSpectrum_rule122_eq_rule18_aux {n : ℕ} (hn : 4 ≤ n) [NeZero n] :
    cycleLengthSpectrum (globalRule (wolframRule 122) (n := n)) =
      if Even n then 2 ::ₘ cycleLengthSpectrum (globalRule (wolframRule 18) (n := n))
      else cycleLengthSpectrum (globalRule (wolframRule 18) (n := n)) := by
  rw [← cycleLengthSpectrum_rule126_eq_rule18_aux]
  let T122 := globalRule (wolframRule 122) (n := n)
  let T126 := globalRule (wolframRule 126) (n := n)
  have hiter_eq : ∀ {w : State n}, ¬ has010 w → ∀ k : ℕ, (T122^[k]) w = (T126^[k]) w := by
    intro w hw k
    induction k generalizing w with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply T122, Function.iterate_succ_apply T126]
      dsimp only [T122, T126]
      rw [globalRule_122_eq_126_of_not_has010 hw]
      exact ih (not_has010_globalRule_126 w)
  have h126_not010 : ∀ u : State n, u ∈ periodicPts T126 → ¬ has010 u := by
    rintro u ⟨m, hm, hper⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have hstep : T126 ((T126^[k]) u) = u := by
      rw [← Function.iterate_succ_apply' T126, ← hk]; exact hper
    exact hstep ▸ not_has010_globalRule_126 _
  have h126_to_122 : ∀ u : State n,
      u ∈ periodicPts T126 → u ∈ periodicPts T122 ∧ T122 u = T126 u := by
    intro u hu
    have hno := h126_not010 u hu
    obtain ⟨m, hm, hper⟩ := hu
    exact ⟨⟨m, hm, by rw [IsPeriodicPt, IsFixedPt, hiter_eq hno m]; exact hper⟩,
      globalRule_122_eq_126_of_not_has010 hno⟩
  by_cases hn_even : Even n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn_even h)]
    have hne : altState0 n ≠ altState1 n := fun h ↦ by
      have h0 := congrFun h ⟨0, by omega⟩; simp [altState0, altState1] at h0
    have h01 : T122 (altState0 n) = altState1 n := by
      ext j
      simp only [T122, globalRule_apply, altState0, altState1, wolframRule_122_eq]
      have hl := mod_two_leftNeighbor_of_even hn_even j
      have hr := mod_two_rightNeighbor_of_even hn_even j
      rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj <;>
        simp [hj, show (leftNeighbor j).val % 2 = 1 - j.val % 2 by omega,
          show (rightNeighbor j).val % 2 = 1 - j.val % 2 by omega]
    have h10 : T122 (altState1 n) = altState0 n := by
      ext j
      simp only [T122, globalRule_apply, altState0, altState1, wolframRule_122_eq]
      have hl := mod_two_leftNeighbor_of_even hn_even j
      have hr := mod_two_rightNeighbor_of_even hn_even j
      rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj <;>
        simp [hj, show (leftNeighbor j).val % 2 = 1 - j.val % 2 by omega,
          show (rightNeighbor j).val % 2 = 1 - j.val % 2 by omega]
    have hr0 : rightNeighbor (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
      ext; simp [rightNeighbor_def, Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hr1 : rightNeighbor (⟨1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := by
      ext; simp [rightNeighbor_def, Nat.mod_eq_of_lt (by omega : 2 < n)]
    have hr2 : rightNeighbor (⟨2, by omega⟩ : Fin n) = ⟨3, by omega⟩ := by
      ext; simp [rightNeighbor_def, Nat.mod_eq_of_lt (by omega : 3 < n)]
    have hhas0 : has010 (altState0 n) :=
      ⟨⟨0, by omega⟩, by simp [altState0], by rw [hr0]; simp [altState0],
        by rw [hr0, hr1]; simp [altState0]⟩
    have hhas1 : has010 (altState1 n) :=
      ⟨⟨1, by omega⟩, by simp [altState1], by rw [hr1]; simp [altState1],
        by rw [hr1, hr2]; simp [altState1]⟩
    have hnot0 : altState0 n ∉ periodicPts T126 := fun h ↦ h126_not010 _ h hhas0
    have hnot1 : altState1 n ∉ periodicPts T126 := fun h ↦ h126_not010 _ h hhas1
    have hper_iff : ∀ u : State n,
        u ∈ periodicPts T122 ∧ u ≠ altState0 n ∧ u ≠ altState1 n ↔ u ∈ periodicPts T126 := by
      intro u
      constructor
      · rintro ⟨hu122, hne0, hne1⟩
        have hno010 : ¬ has010 u := fun h010 ↦ by
          rcases eq_altState_of_mem_periodicPts_122_and_has010_of_even hn_even hu122 h010
            with rfl | rfl
          · exact hne0 rfl
          · exact hne1 rfl
        obtain ⟨m, hm, hper⟩ := hu122
        exact ⟨m, hm, by rw [IsPeriodicPt, IsFixedPt, ← hiter_eq hno010 m]; exact hper⟩
      · intro hu126
        exact ⟨(h126_to_122 u hu126).1, fun h ↦ hnot0 (h ▸ hu126), fun h ↦ hnot1 (h ▸ hu126)⟩
    exact cycleLengthSpectrum_eq_two_cons_of_periodicPts T122 T126 (altState0 n) (altState1 n)
      hne h01 h10 hnot0 hnot1 hper_iff fun u hu ↦ (h126_to_122 u hu).2
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn_even)]
    have hn_odd : Odd n := Nat.not_even_iff_odd.mp hn_even
    have hper_iff : ∀ u : State n, u ∈ periodicPts T122 ↔ u ∈ periodicPts T126 := by
      intro u
      constructor
      · intro hu122
        have hno010 : ¬ has010 u := fun h010 ↦ by
          obtain ⟨p, hp, hper⟩ := hu122
          obtain ⟨a, ha0, ha1, ha2⟩ := h010
          have hspan1 : AltZeroSpan u 1 a := by
            refine ⟨fun r hr ↦ ?_,
              ⟨0, Nat.zero_lt_one, by simpa [Function.iterate_one] using ha1⟩⟩
            interval_cases r
            · exact ha0
            · simpa using ha2
          have hpn : (T122^[p * n]) u = u := hper.mul_const n
          rw [← hpn] at hspan1
          obtain ⟨hzero, r₀, _, htrue⟩ := altZeroSpan_backward_iterate (p * n) u hspan1
          let a₀ := (leftNeighbor^[p * n]) a
          let j := (rightNeighbor^[2 * r₀ + 1]) a₀
          obtain ⟨k, hk, hidx⟩ := rightNeighbor_two_mul_iterate_odd hn_odd a₀ j
          have hle : k ≤ 1 + p * n := by have : n ≤ p * n := Nat.le_mul_of_pos_left n hp; omega
          exact Bool.noConfusion ((hidx ▸ hzero k hle).symm.trans htrue)
        obtain ⟨m, hm, hper⟩ := hu122
        exact ⟨m, hm, by rw [IsPeriodicPt, IsFixedPt, ← hiter_eq hno010 m]; exact hper⟩
      · exact fun hu126 ↦ (h126_to_122 u hu126).1
    exact cycleLengthSpectrum_eq_of_periodicPts_equiv T126 T122
      (Equiv.subtypeEquivRight fun u ↦ (hper_iff u).symm)
      fun u ↦ (h126_to_122 u.1 u.2).2.symm

/-- Exact cycle length spectrum relation between Rule `122` and Rule `18`:
`Γ_{122_n} = {2} ∪ Γ_{18_n}` for even `n ≥ 4`, and `Γ_{122_n} = Γ_{18_n}` for odd `n ≥ 4`. -/
theorem cycleLengthSpectrum_rule122_eq_rule18 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    cycleLengthSpectrum (globalRule (wolframRule 122) (n := n)) =
      if Even n then 2 ::ₘ cycleLengthSpectrum (globalRule (wolframRule 18) (n := n))
      else cycleLengthSpectrum (globalRule (wolframRule 18) (n := n)) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  exact cycleLengthSpectrum_rule122_eq_rule18_aux hn

/-! ### Exact Spectral Corollaries (`ECA.tex:977-982`) -/

private lemma card_not_periodicPts_eq_two_pow_sub {n : ℕ} (T : State n → State n) :
    (@Finset.filter _ (fun u : State n ↦ u ∉ periodicPts T)
      (Classical.decPred _) Finset.univ).card =
    2 ^ n - (cycleLengthSpectrum T).sum := by
  classical
  have hsum := sum_cycleLengthSpectrum T
  simp only [Fintype.card_subtype] at hsum
  have hcompl :
      (@Finset.filter _ (fun u : State n ↦ u ∉ periodicPts T)
        (Classical.decPred _) Finset.univ) =
      (Finset.univ.filter fun u : State n ↦ u ∈ periodicPts T)ᶜ := by
    ext u; simp
  rw [hcompl, Finset.card_compl, card_state, hsum]

private lemma sum_cycleLengthSpectrum_le {n : ℕ} (T : State n → State n) :
    (cycleLengthSpectrum T).sum ≤ 2 ^ n := by
  classical
  rw [sum_cycleLengthSpectrum, ← card_state n]
  exact Fintype.card_subtype_le _

/-- Exact Koopman characteristic polynomial relations for Family `IV_3` (`18, 122, 126, 146`)
for every system size `n ≥ 4`. -/
theorem charpoly_familyIV3_relations {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    (koopmanRealization (wolframRule 126) (n := n)).toLinearMap.charpoly =
      (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly ∧
    Polynomial.X * (koopmanRealization (wolframRule 146) (n := n)).toLinearMap.charpoly =
      (Polynomial.X - 1) * (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly ∧
    (Odd n →
      (koopmanRealization (wolframRule 122) (n := n)).toLinearMap.charpoly =
        (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly) ∧
    (Even n →
      Polynomial.X ^ 2 * (koopmanRealization (wolframRule 122) (n := n)).toLinearMap.charpoly =
        (Polynomial.X ^ 2 - 1) *
          (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  let T18 := globalRule (wolframRule 18) (n := n)
  let T122 := globalRule (wolframRule 122) (n := n)
  let T126 := globalRule (wolframRule 126) (n := n)
  let T146 := globalRule (wolframRule 146) (n := n)
  have h126 : (koopmanRealization (wolframRule 126) (n := n)).toLinearMap.charpoly =
      (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly := by
    simp only [koopmanRealization_def, toLinearMap_koopmanCLM, charpoly_koopmanOp,
      card_not_periodicPts_eq_two_pow_sub]
    rw [cycleLengthSpectrum_rule126_eq_rule18_aux]
  have h146 :
      Polynomial.X * (koopmanRealization (wolframRule 146) (n := n)).toLinearMap.charpoly =
        (Polynomial.X - 1) *
          (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly := by
    simp only [koopmanRealization_def, toLinearMap_koopmanCLM, charpoly_koopmanOp,
      card_not_periodicPts_eq_two_pow_sub]
    have hspec : cycleLengthSpectrum T146 = 1 ::ₘ cycleLengthSpectrum T18 :=
      cycleLengthSpectrum_rule146_eq_rule18_aux
    have hsum_le : (cycleLengthSpectrum T146).sum ≤ 2 ^ n := sum_cycleLengthSpectrum_le T146
    have hsum146 : (cycleLengthSpectrum T146).sum = 1 + (cycleLengthSpectrum T18).sum := by
      rw [hspec, Multiset.sum_cons]
    have hexp : 2 ^ n - (cycleLengthSpectrum T18).sum =
        1 + (2 ^ n - (cycleLengthSpectrum T146).sum) := by omega
    rw [hspec, Multiset.map_cons, Multiset.prod_cons, pow_one, hexp, pow_add, pow_one, ← hspec]
    ring
  have h122_odd : Odd n →
      (koopmanRealization (wolframRule 122) (n := n)).toLinearMap.charpoly =
        (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly := by
    intro hodd
    have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    simp only [koopmanRealization_def, toLinearMap_koopmanCLM, charpoly_koopmanOp,
      card_not_periodicPts_eq_two_pow_sub]
    rw [cycleLengthSpectrum_rule122_eq_rule18_aux hn, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  have h122_even : Even n →
      Polynomial.X ^ 2 * (koopmanRealization (wolframRule 122) (n := n)).toLinearMap.charpoly =
        (Polynomial.X ^ 2 - 1) *
          (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly := by
    intro hev
    simp only [koopmanRealization_def, toLinearMap_koopmanCLM, charpoly_koopmanOp,
      card_not_periodicPts_eq_two_pow_sub]
    have hspec : cycleLengthSpectrum T122 = 2 ::ₘ cycleLengthSpectrum T18 := by
      rw [cycleLengthSpectrum_rule122_eq_rule18_aux hn,
        ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
    have hsum_le : (cycleLengthSpectrum T122).sum ≤ 2 ^ n := sum_cycleLengthSpectrum_le T122
    have hsum122 : (cycleLengthSpectrum T122).sum = 2 + (cycleLengthSpectrum T18).sum := by
      rw [hspec, Multiset.sum_cons]
    have hexp : 2 ^ n - (cycleLengthSpectrum T18).sum =
        2 + (2 ^ n - (cycleLengthSpectrum T122).sum) := by omega
    rw [hspec, Multiset.map_cons, Multiset.prod_cons, hexp, pow_add, ← hspec]
    ring
  exact ⟨h126, h146, h122_odd, h122_even⟩

private lemma charpoly_koopmanRealization_ne_zero {n : ℕ} [NeZero n] (R : LocalRule) :
    (koopmanRealization R (n := n)).toLinearMap.charpoly ≠ 0 :=
  (LinearMap.charpoly_monic _).ne_zero

/-- Outside `{0, 1, -1}`, all four Family `IV_3` rules `{18, 122, 126, 146}` have identical
algebraic eigenvalue multiplicities for every `n ≥ 4`. -/
theorem familyIV3_rootMultiplicity_eq_of_ne {n : ℕ} (hn : 4 ≤ n) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm1 : z ≠ -1) :
    have : NeZero n := ⟨by omega⟩
    (koopmanRealization (wolframRule 126) (n := n)).toLinearMap.charpoly.rootMultiplicity z =
      (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly.rootMultiplicity z ∧
    (koopmanRealization (wolframRule 146) (n := n)).toLinearMap.charpoly.rootMultiplicity z =
      (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly.rootMultiplicity z ∧
    (koopmanRealization (wolframRule 122) (n := n)).toLinearMap.charpoly.rootMultiplicity z =
      (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly.rootMultiplicity z := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have hc := charpoly_familyIV3_relations hn
  dsimp only at hc
  obtain ⟨h126, h146, h122_odd, h122_even⟩ := hc
  have hm126 :
      (koopmanRealization (wolframRule 126) (n := n)).toLinearMap.charpoly.rootMultiplicity z =
        (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly.rootMultiplicity
          z := by
    rw [h126]
  have hm146 :
      (koopmanRealization (wolframRule 146) (n := n)).toLinearMap.charpoly.rootMultiplicity z =
        (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly.rootMultiplicity
          z := by
    have hrm := congrArg (Polynomial.rootMultiplicity z) h146
    have hne1 : Polynomial.X *
        (koopmanRealization (wolframRule 146) (n := n)).toLinearMap.charpoly ≠ 0 :=
      mul_ne_zero Polynomial.X_ne_zero (charpoly_koopmanRealization_ne_zero _)
    have hne2 : (Polynomial.X - 1) *
        (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (charpoly_koopmanRealization_ne_zero _)
    have hX0 : (Polynomial.X : Polynomial ℂ).rootMultiplicity z = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp [hz0])
    have hX1 : (Polynomial.X - 1 : Polynomial ℂ).rootMultiplicity z = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp [sub_eq_zero, hz1])
    rw [Polynomial.rootMultiplicity_mul hne1, Polynomial.rootMultiplicity_mul hne2, hX0, hX1,
      zero_add, zero_add] at hrm
    exact hrm
  have hm122 :
      (koopmanRealization (wolframRule 122) (n := n)).toLinearMap.charpoly.rootMultiplicity z =
        (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly.rootMultiplicity
          z := by
    by_cases hev : Even n
    · have hrm := congrArg (Polynomial.rootMultiplicity z) (h122_even hev)
      have hX21_ne : (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg (Polynomial.eval (0 : ℂ)) h0; simp at this
      have hne1 : Polynomial.X ^ 2 *
          (koopmanRealization (wolframRule 122) (n := n)).toLinearMap.charpoly ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) (charpoly_koopmanRealization_ne_zero _)
      have hne2 : (Polynomial.X ^ 2 - 1) *
          (koopmanRealization (wolframRule 18) (n := n)).toLinearMap.charpoly ≠ 0 :=
        mul_ne_zero hX21_ne (charpoly_koopmanRealization_ne_zero _)
      have hsq_ne1 : z ^ 2 - 1 ≠ 0 := by
        rw [sub_ne_zero]
        intro hsq
        exact (sq_eq_one_iff.mp hsq).elim (fun h ↦ hz1 h) (fun h ↦ hzm1 h)
      have hX2 : (Polynomial.X ^ 2 : Polynomial ℂ).rootMultiplicity z = 0 :=
        Polynomial.rootMultiplicity_eq_zero (by simp [hz0])
      have hX21 : (Polynomial.X ^ 2 - 1 : Polynomial ℂ).rootMultiplicity z = 0 :=
        Polynomial.rootMultiplicity_eq_zero (by simpa using hsq_ne1)
      rw [Polynomial.rootMultiplicity_mul hne1, Polynomial.rootMultiplicity_mul hne2, hX2, hX21,
        zero_add, zero_add] at hrm
      exact hrm
    · rw [h122_odd (Nat.not_even_iff_odd.mp hev)]
  exact ⟨hm126, hm146, hm122⟩

private lemma mem_spectrum_koopmanRealization_iff {n : ℕ} [NeZero n] (R : LocalRule) (z : ℂ) :
    z ∈ spectrum ℂ (koopmanRealization R (n := n)) ↔
      (koopmanRealization R (n := n)).toLinearMap.charpoly.eval z = 0 := by
  rw [koopmanRealization_def, mem_spectrum_koopmanCLM_iff_isRoot_charpoly, Polynomial.IsRoot]
  rfl

private lemma eval_eq_zero_iff_of_mul_eq {p q f g : Polynomial ℂ} {z : ℂ}
    (h : p * f = q * g) (hp : p.eval z ≠ 0) (hq : q.eval z ≠ 0) :
    f.eval z = 0 ↔ g.eval z = 0 := by
  have hev := congrArg (Polynomial.eval z) h
  simp only [Polynomial.eval_mul] at hev
  constructor
  · intro hf; rw [hf, mul_zero] at hev; exact (mul_eq_zero.mp hev.symm).resolve_left hq
  · intro hg; rw [hg, mul_zero] at hev; exact (mul_eq_zero.mp hev).resolve_left hp

/-- Exact Koopman spectrum identities for Family `IV_3` (`ECA.tex:977-982`) for all `n ≥ 4`:
`σ(K_{126_n}) = σ(K_{18_n})`, `σ(K_{146_n}) = σ(K_{18_n})`, `σ(K_{122_n}) = σ(K_{18_n})` for odd
`n`, and `σ(K_{122_n}) \ {-1} = σ(K_{18_n}) \ {-1}` for all `n ≥ 4`. -/
theorem spectrum_familyIV3_relations {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    spectrum ℂ (koopmanRealization (wolframRule 126) (n := n)) =
      spectrum ℂ (koopmanRealization (wolframRule 18) (n := n)) ∧
    spectrum ℂ (koopmanRealization (wolframRule 146) (n := n)) =
      spectrum ℂ (koopmanRealization (wolframRule 18) (n := n)) ∧
    (Odd n →
      spectrum ℂ (koopmanRealization (wolframRule 122) (n := n)) =
        spectrum ℂ (koopmanRealization (wolframRule 18) (n := n))) ∧
    spectrum ℂ (koopmanRealization (wolframRule 122) (n := n)) \ {-1} =
      spectrum ℂ (koopmanRealization (wolframRule 18) (n := n)) \ {-1} := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have hc := charpoly_familyIV3_relations hn
  dsimp only at hc
  obtain ⟨h126, h146, h122_odd, h122_even⟩ := hc
  have hzero_in : ∀ (R : LocalRule) (u : State n),
      u ∉ periodicPts (globalRule (n := n) R) →
      (0 : ℂ) ∈ spectrum ℂ (koopmanRealization R (n := n)) := by
    intro R u hu
    rw [koopmanRealization_def]
    exact (hasEigenvalue_zero_of_gardenOfEden_or_transient (globalRule (n := n) R)
      ((notMem_periodicPts_iff_gardenOfEden_or_transient _ u).mp hu)).2
  have hone_in : ∀ (R : LocalRule),
      globalRule (n := n) R (constState n false) = constState n false →
      (1 : ℂ) ∈ spectrum ℂ (koopmanRealization R (n := n)) := by
    intro R hfix
    rw [koopmanRealization_def, mem_spectrum_koopmanCLM_iff_isRoot_charpoly,
      Polynomial.IsRoot, charpoly_koopmanOp]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero]
    right
    have hmem : 1 ∈ cycleLengthSpectrum (globalRule (n := n) R) := by
      let T := globalRule (n := n) R
      have hu : constState n false ∈ periodicPts T := mk_mem_periodicPts zero_lt_one hfix
      have hm1 : minimalPeriod T (constState n false) = 1 :=
        minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
      let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
      have hq : componentCycleLength T
          (Quotient.mk (funcGraphSetoid T) (constState n false)) ∈ cycleLengthSpectrum T :=
        Multiset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
      rwa [componentCycleLength_eq_minimalPeriod T hu, hm1] at hq
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
    rw [hs, Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul]
    simp
  have hfix18 : globalRule (n := n) (wolframRule 18) (constState n false) =
      constState n false := by ext j; simp [globalRule_apply, constState]
  have hfix146 : globalRule (n := n) (wolframRule 146) (constState n false) =
      constState n false := by ext j; simp [globalRule_apply, constState]
  have hfix122 : globalRule (n := n) (wolframRule 122) (constState n false) =
      constState n false := by ext j; simp [globalRule_apply, constState]
  have hr0 : rightNeighbor (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
    ext; simp [rightNeighbor_def, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hr1 : rightNeighbor (⟨1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := by
    ext; simp [rightNeighbor_def, Nat.mod_eq_of_lt (by omega : 2 < n)]
  let u1110 : State n := fun j ↦ decide (j.val < 3)
  have h111_u1110 : has111 u1110 :=
    ⟨⟨0, by omega⟩, by simp [u1110], by rw [hr0]; simp [u1110], by rw [hr0, hr1]; simp [u1110]⟩
  have hu1110_not18 : u1110 ∉ periodicPts (globalRule (n := n) (wolframRule 18)) := by
    rintro ⟨m, hm, hper⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have hstep : globalRule (n := n) (wolframRule 18)
        ((globalRule (n := n) (wolframRule 18))^[k] u1110) = u1110 := by
      rw [← Function.iterate_succ_apply' (globalRule (n := n) (wolframRule 18)) k u1110, ← hk]
      exact hper
    rw [← hstep] at h111_u1110
    exact not_has111_globalRule_18 _ h111_u1110
  have hu1110_not146 : u1110 ∉ periodicPts (globalRule (n := n) (wolframRule 146)) := by
    rintro ⟨p, hp, hper⟩
    obtain ⟨a, ha0, ha1, ha2⟩ := h111_u1110
    have hblk : HasOnesBlock u1110 2 a := by
      intro r hr
      interval_cases r
      · exact ha0
      · simpa [Function.iterate_one] using ha1
      · simpa using ha2
    have hpn : ((globalRule (n := n) (wolframRule 146))^[p * n]) u1110 = u1110 :=
      hper.mul_const n
    rw [← hpn] at hblk
    have hblk2 := hasOnesBlock_backward_iterate (p * n) u1110 (le_refl 2) hblk
    have hle : n ≤ 2 + 2 * (p * n) := by have : 1 ≤ p * n := Nat.mul_pos hp (by omega); nlinarith
    have heq := eq_constState_true_of_hasOnesBlock hle hblk2
    have h3 := congrFun heq ⟨3, by omega⟩
    simp [u1110, constState] at h3
  have hspec126 : spectrum ℂ (koopmanRealization (wolframRule 126) (n := n)) =
      spectrum ℂ (koopmanRealization (wolframRule 18) (n := n)) := by
    ext z
    simp only [mem_spectrum_koopmanRealization_iff, h126]
  have hspec146 : spectrum ℂ (koopmanRealization (wolframRule 146) (n := n)) =
      spectrum ℂ (koopmanRealization (wolframRule 18) (n := n)) := by
    ext z
    by_cases hz0 : z = 0
    · subst hz0
      simp only [hzero_in (wolframRule 146) u1110 hu1110_not146,
        hzero_in (wolframRule 18) u1110 hu1110_not18]
    · by_cases hz1 : z = 1
      · subst hz1
        simp only [hone_in (wolframRule 146) hfix146, hone_in (wolframRule 18) hfix18]
      · simp only [mem_spectrum_koopmanRealization_iff]
        exact eval_eq_zero_iff_of_mul_eq h146 (by simp [hz0]) (by simp [sub_eq_zero, hz1])
  have hspec122_odd : Odd n →
      spectrum ℂ (koopmanRealization (wolframRule 122) (n := n)) =
        spectrum ℂ (koopmanRealization (wolframRule 18) (n := n)) := by
    intro hodd
    ext z
    simp only [mem_spectrum_koopmanRealization_iff, h122_odd hodd]
  have hspec122_diff :
      spectrum ℂ (koopmanRealization (wolframRule 122) (n := n)) \ {-1} =
        spectrum ℂ (koopmanRealization (wolframRule 18) (n := n)) \ {-1} := by
    by_cases hev : Even n
    · let u0100 : State n := fun j ↦ decide (j.val = 1)
      have hu0100_has : has010 u0100 :=
        ⟨⟨0, by omega⟩, by simp [u0100], by rw [hr0]; simp [u0100],
          by rw [hr0, hr1]; simp [u0100]⟩
      have hu0100_not122 : u0100 ∉ periodicPts (globalRule (n := n) (wolframRule 122)) := by
        intro hu122
        rcases eq_altState_of_mem_periodicPts_122_and_has010_of_even hev hu122 hu0100_has
          with h0 | h1
        · have h3 := congrFun h0 ⟨3, by omega⟩; simp [u0100, altState0] at h3
        · have h0 := congrFun h1 ⟨0, by omega⟩; simp [u0100, altState1] at h0
      ext z
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hzm1 : z = -1
      · subst hzm1; simp
      · simp only [hzm1, not_false_eq_true, and_true]
        by_cases hz0 : z = 0
        · subst hz0
          simp only [hzero_in (wolframRule 122) u0100 hu0100_not122,
            hzero_in (wolframRule 18) u1110 hu1110_not18]
        · by_cases hz1 : z = 1
          · subst hz1
            simp only [hone_in (wolframRule 122) hfix122, hone_in (wolframRule 18) hfix18]
          · simp only [mem_spectrum_koopmanRealization_iff]
            have hz2_1_ne : z ^ 2 - 1 ≠ 0 := by
              rw [sub_ne_zero]
              intro hsq
              exact (sq_eq_one_iff.mp hsq).elim (fun h ↦ hz1 h) (fun h ↦ hzm1 h)
            exact eval_eq_zero_iff_of_mul_eq (h122_even hev) (by simp [hz0])
              (by simpa using hz2_1_ne)
    · rw [hspec122_odd (Nat.not_even_iff_odd.mp hev)]
  exact ⟨hspec126, hspec146, hspec122_odd, hspec122_diff⟩

end Papers.arxiv_2610_10967
