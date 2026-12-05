module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan P. Aguilera, Nick Bezhanishvili, Tenyo
   Takahashi, "The Cardinalities of Intervals of Equational Theories and Logics",
   arXiv:2603.27203v2, https://arxiv.org/abs/2603.27203v2, DOI:
   https://doi.org/10.1017/s1755020326101269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis
public import PaperLib.ModelTheory.UniversalAlgebra.EquationalTheoryLattice
public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Papers.arxiv_2603_27203.DescriptiveCoding

import Mathlib.Logic.Encodable.Basic

/-!
# Syntactic Equational Closure and Gödel Coding of Terms and Equations

Formalizes Section 2.2 (Definition 2.2, Theorem 2.3) and Gödel coding machinery for Section 3 of
Aguilera, Bezhanishvili, and Takahashi (*The Cardinalities of Intervals of Equational Theories and
Logics*, `arXiv:2603.27203v2`):

- **Definition 2.2**: `IsReplacementInstance` and
  `IsSubstitutionInstance` for first-order terms and equations.
- **Theorem 2.3**: `EqThClosure`, `eqThClosure_eq_derives`,
  `eqThClosure_eq_coe_closure`, and `eqThClosure_eq_finEquationalTheory_modelsFinEquations`,
  bridging the 5-rule syntactic closure `Th(Φ)` with `FirstOrder.Language.EqTheory.closure` and
  semantic model classes.
- **Theory/Variety intervals & Gödel coding**: `eqTheoryOfClass`, `VarietyInterval`, `encodeTerm`,
  `encodeFinEq`, `encodeEqSet`, `encodeEqTheory`, `codedEqInterval`, `codedEqSetInterval`, and
  primitive-recursive syntactic operations and validity predicates (`ValidTermCode`, `ValidEqCode`).
-/

public section

open FirstOrder FirstOrder.Language Cardinal CategoryTheory

namespace Papers.arxiv_2603_27203

universe u v w

/-! ### Definition 2.2 & Theorem 2.3: Replacement, Substitution, and Equational Closure -/

section EquationalClosure

variable {L : FirstOrder.Language.{u, v}}

/-- **Definition 2.2 (1)**:
`IsReplacementInstance s s' t t'` holds when `t'` is obtained from `t` by replacing a single
subterm occurrence of `s` with `s'`. -/
inductive IsReplacementInstance {α : Type*} (s s' : L.Term α) : L.Term α → L.Term α → Prop
  | here : IsReplacementInstance s s' s s'
  | arg {n : ℕ} (f : L.Functions n) (ts ts' : Fin n → L.Term α) (i₀ : Fin n)
      (hi : IsReplacementInstance s s' (ts i₀) (ts' i₀))
      (hother : ∀ j, j ≠ i₀ → ts' j = ts j) :
      IsReplacementInstance s s' (Term.func f ts) (Term.func f ts')

/-- **Definition 2.2 (2)**:
`IsSubstitutionInstance e e'` holds when `e'` is obtained from `e = ⟨n, s, s'⟩` by simultaneously
substituting a tuple of terms `σ : Fin n → L.Term (Fin m)` for all variables. -/
@[expose] def IsSubstitutionInstance (e e' : L.FinEquation) : Prop :=
  ∃ σ : Fin e.1 → L.Term (Fin e'.1), e'.2.1 = e.2.1.subst σ ∧ e'.2.2 = e.2.2.subst σ

/-- Replacement preserves Birkhoff equational derivability `Derives`. -/
theorem IsReplacementInstance.derives {E : Set L.FinEquation} {α : Type*}
    {s s' t t' : L.Term α} (hs : Derives E s s') (hrep : IsReplacementInstance s s' t t') :
    Derives E t t' := by
  induction hrep with
  | here => exact hs
  | arg f ts ts' i₀ _ hother ih =>
    refine Derives.func f fun j ↦ ?_
    by_cases hj : j = i₀
    · subst hj; exact ih
    · rw [hother j hj]; exact Derives.refl _

/-- **Theorem 2.3**: inductive syntactic closure `Th(Φ)` of a
set of finitary equations `Φ` under reflexivity, symmetry, transitivity, replacement, and
substitution. -/
inductive EqThClosure (Φ : Set L.FinEquation) : L.FinEquation → Prop
  | of_mem {e : L.FinEquation} (he : e ∈ Φ) : EqThClosure Φ e
  | refl (n : ℕ) (s : L.Term (Fin n)) : EqThClosure Φ ⟨n, s, s⟩
  | symm {n : ℕ} {s t : L.Term (Fin n)} :
      EqThClosure Φ ⟨n, s, t⟩ → EqThClosure Φ ⟨n, t, s⟩
  | trans {n : ℕ} {s t u : L.Term (Fin n)} :
      EqThClosure Φ ⟨n, s, t⟩ → EqThClosure Φ ⟨n, t, u⟩ → EqThClosure Φ ⟨n, s, u⟩
  | replace {n : ℕ} {s s' t t' : L.Term (Fin n)} :
      EqThClosure Φ ⟨n, s, s'⟩ → IsReplacementInstance s s' t t' → EqThClosure Φ ⟨n, t, t'⟩
  | subst {e e' : L.FinEquation} :
      EqThClosure Φ e → IsSubstitutionInstance e e' → EqThClosure Φ e'

/-- A single function-symbol congruence step decomposes into `n` single-argument replacement steps.
-/
theorem EqThClosure.func_congr {Φ : Set L.FinEquation} {m n : ℕ} (f : L.Functions n)
    {ts₁ ts₂ : Fin n → L.Term (Fin m)}
    (ih : ∀ i : Fin n, EqThClosure Φ ⟨m, ts₁ i, ts₂ i⟩) :
    EqThClosure Φ ⟨m, Term.func f ts₁, Term.func f ts₂⟩ := by
  have hprefix : ∀ k : ℕ, (hk : k ≤ n) →
      EqThClosure Φ ⟨m, Term.func f ts₁,
        Term.func f (fun j ↦ if j.1 < k then ts₂ j else ts₁ j)⟩ := by
    intro k hk
    induction k with
    | zero =>
      have heq : (fun j : Fin n ↦ if j.1 < 0 then ts₂ j else ts₁ j) = ts₁ := by
        funext j; simp
      rw [heq]
      exact EqThClosure.refl m (Term.func f ts₁)
    | succ k ihk =>
      have hklt : k < n := Nat.lt_of_succ_le hk
      let idx : Fin n := ⟨k, hklt⟩
      let mid₁ : Fin n → L.Term (Fin m) := fun j ↦ if j.1 < k then ts₂ j else ts₁ j
      let mid₂ : Fin n → L.Term (Fin m) := fun j ↦ if j.1 < k + 1 then ts₂ j else ts₁ j
      have hrep : IsReplacementInstance (ts₁ idx) (ts₂ idx)
          (Term.func f mid₁) (Term.func f mid₂) := by
        refine IsReplacementInstance.arg f mid₁ mid₂ idx ?_ ?_
        · have h1 : mid₁ idx = ts₁ idx := by simp [mid₁, idx]
          have h2 : mid₂ idx = ts₂ idx := by simp [mid₂, idx]
          rw [h1, h2]
          exact IsReplacementInstance.here
        · intro j hj
          have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
          by_cases hlt : j.1 < k
          · have hlt' : j.1 < k + 1 := Nat.lt_succ_of_lt hlt
            simp only [mid₁, mid₂, hlt, hlt', ↓reduceIte]
          · have hlt' : ¬ j.1 < k + 1 := by omega
            simp only [mid₁, mid₂, hlt, hlt', ↓reduceIte]
      exact (ihk (Nat.le_of_lt hklt)).trans (EqThClosure.replace (ih idx) hrep)
  have hfull := hprefix n le_rfl
  have heq : (fun j : Fin n ↦ if j.1 < n then ts₂ j else ts₁ j) = ts₂ := by
    funext j; simp [j.2]
  rwa [heq] at hfull

/-- **Theorem 2.3 (syntactic equivalence)**: `EqThClosure Φ` coincides with Birkhoff equational
derivability `Derives Φ`. -/
theorem eqThClosure_eq_derives (Φ : Set L.FinEquation) :
    {e : L.FinEquation | EqThClosure Φ e} = {e : L.FinEquation | Derives Φ e.2.1 e.2.2} := by
  ext e
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | of_mem he => exact Derives.of_mem_self he
    | refl _ u => exact Derives.refl u
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | replace _ hrep ih => exact hrep.derives ih
    | subst _ hsub ih =>
      obtain ⟨σ, hs₁, hs₂⟩ := hsub
      rw [hs₁, hs₂]
      exact ih.subst σ
  · rcases e with ⟨n, s, t⟩
    dsimp only at h
    induction h with
    | of_mem he σ =>
      exact EqThClosure.subst (EqThClosure.of_mem he) ⟨σ, rfl, rfl⟩
    | refl u => exact EqThClosure.refl _ u
    | symm _ ih => exact EqThClosure.symm ih
    | trans _ _ ih₁ ih₂ => exact EqThClosure.trans ih₁ ih₂
    | func f _ ih => exact EqThClosure.func_congr f ih

/-- **Theorem 2.3 (lattice closure bridge)**: `EqThClosure Φ` coincides with the canonical
`EqTheory.closure Φ`. -/
theorem eqThClosure_eq_coe_closure (Φ : Set L.FinEquation) :
    {e : L.FinEquation | EqThClosure Φ e} = (EqTheory.closure Φ : Set L.FinEquation) := by
  rw [eqThClosure_eq_derives]
  exact (EqTheory.closure_def Φ).symm

/-- Membership characterization bridging `EqThClosure Φ` and `EqTheory.closure Φ`. -/
theorem eqThClosure_iff_mem_closure (Φ : Set L.FinEquation) (e : L.FinEquation) :
    EqThClosure Φ e ↔ e ∈ EqTheory.closure Φ :=
  Set.ext_iff.mp (eqThClosure_eq_coe_closure Φ) e

/-- **Theorem 2.3 (semantic characterization)**: `EqThClosure Φ` equals the equational theory of
the variety `modelsFinEquations Φ` generated by `Φ`. -/
theorem eqThClosure_eq_finEquationalTheory_modelsFinEquations (Φ : Set L.FinEquation) :
    {e : L.FinEquation | EqThClosure Φ e} =
      finEquationalTheory (modelsFinEquations.{u, v, max u w} Φ) := by
  rw [eqThClosure_eq_derives, finEquationalTheory_modelsFinEquations_eq_derives.{u, v, w}]

/-- The equational theory of a class of `L`-structures `K`, bundled as a canonical `EqTheory L`.
-/
def eqTheoryOfClass (K : Set (Bundled.{w} L.Structure)) : EqTheory L where
  carrier := finEquationalTheory K
  closed' _ h := mem_finEquationalTheory_of_derives Set.Subset.rfl h

@[simp]
theorem coe_eqTheoryOfClass (K : Set (Bundled.{w} L.Structure)) :
    (eqTheoryOfClass K : Set L.FinEquation) = finEquationalTheory K := by
  rfl

@[simp]
theorem mem_eqTheoryOfClass {K : Set (Bundled.{w} L.Structure)} {e : L.FinEquation} :
    e ∈ eqTheoryOfClass K ↔ e ∈ finEquationalTheory K :=
  Iff.rfl

theorem eqTheoryOfClass_anti {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    eqTheoryOfClass K₂ ≤ eqTheoryOfClass K₁ :=
  finEquationalTheory_anti h

theorem closure_eq_eqTheoryOfClass_modelsFinEquations (Φ : Set L.FinEquation) :
    EqTheory.closure Φ = eqTheoryOfClass (modelsFinEquations.{u, v, max u w} Φ) :=
  EqTheory.ext fun _ ↦ by
    simp [EqTheory.mem_closure_iff, finEquationalTheory_modelsFinEquations_eq_derives.{u, v, w}]

theorem modelsFinEquations_eqTheoryOfClass {K : Set (Bundled.{w} L.Structure)}
    (hK : IsEquationalVariety K) :
    modelsFinEquations (eqTheoryOfClass K : Set L.FinEquation) = K :=
  (isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp hK).symm

theorem eqTheoryOfClass_modelsFinEquations (T : EqTheory L) :
    eqTheoryOfClass (modelsFinEquations.{u, v, max u w} (T : Set L.FinEquation)) = T := by
  rw [← closure_eq_eqTheoryOfClass_modelsFinEquations.{u, v, w}, EqTheory.closure_coe]

theorem subset_modelsFinEquations_iff_le_eqTheoryOfClass {K : Set (Bundled.{w} L.Structure)}
    {T : EqTheory L} :
    K ⊆ modelsFinEquations (T : Set L.FinEquation) ↔ T ≤ eqTheoryOfClass K :=
  subset_modelsFinEquations_iff_subset_finEquationalTheory

/-- The interval `[𝒱₀, 𝒱₁]` of varieties between `𝒱₀` and `𝒱₁`. -/
@[expose] def VarietyInterval (𝒱₀ 𝒱₁ : Set (Bundled.{w} L.Structure)) :
    Set (Set (Bundled.{w} L.Structure)) :=
  {𝒱 : Set (Bundled.{w} L.Structure) | IsEquationalVariety 𝒱 ∧ 𝒱₀ ⊆ 𝒱 ∧ 𝒱 ⊆ 𝒱₁}

/-- Definitional equality for `VarietyInterval`. -/
theorem VarietyInterval_def (𝒱₀ 𝒱₁ : Set (Bundled.{w} L.Structure)) :
    VarietyInterval 𝒱₀ 𝒱₁ =
      {𝒱 : Set (Bundled.{w} L.Structure) | IsEquationalVariety 𝒱 ∧ 𝒱₀ ⊆ 𝒱 ∧ 𝒱 ⊆ 𝒱₁} :=
  rfl

end EquationalClosure

/-! ### Effective Gödel Coding of Terms, Equations, Replacement, and Substitution -/

section GodelCoding

variable {L : FirstOrder.Language.{u, v}}

private lemma le_pair_left (a b : ℕ) : a ≤ Nat.pair a b := by
  simp only [Nat.pair]
  split <;> nlinarith

private lemma le_pair_right (a b : ℕ) : b ≤ Nat.pair a b := by
  simp only [Nat.pair]
  split <;> nlinarith

private lemma lt_pair_one_right (b : ℕ) : b < Nat.pair 1 b := by
  simp only [Nat.pair]
  split <;> nlinarith

private lemma mem_le_encode_list {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ Encodable.encode l := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    change x ≤ Nat.succ (Nat.pair (Encodable.encode a) (Encodable.encode l))
    rcases List.mem_cons.mp hx with rfl | hxl
    · exact Nat.le_succ_of_le (le_pair_left x _)
    · exact Nat.le_succ_of_le ((ih hxl).trans (le_pair_right a _))

/-- Recursive Gödel code of a first-order term `t : L.Term (Fin n)` relative to an encoding
`eSig : Encodable (Σ k, L.Functions k)`. -/
@[expose] def encodeTerm (eSig : Encodable (Σ k, L.Functions k)) {n : ℕ} : L.Term (Fin n) → ℕ
  | .var i => Nat.pair 0 i.1
  | @Term.func _ _ k f ts =>
    Nat.pair 1 (Nat.pair (@Encodable.encode _ eSig ⟨k, f⟩)
      (Encodable.encode (List.ofFn fun i : Fin k ↦ encodeTerm eSig (ts i))))

theorem encodeTerm_var (eSig : Encodable (Σ k, L.Functions k)) {n : ℕ} (i : Fin n) :
    encodeTerm eSig (Term.var i) = Nat.pair 0 i.1 :=
  rfl

theorem encodeTerm_func (eSig : Encodable (Σ k, L.Functions k)) {n k : ℕ}
    (f : L.Functions k) (ts : Fin k → L.Term (Fin n)) :
    encodeTerm eSig (Term.func f ts) =
      Nat.pair 1 (Nat.pair (@Encodable.encode _ eSig ⟨k, f⟩)
        (Encodable.encode (List.ofFn fun i : Fin k ↦ encodeTerm eSig (ts i)))) :=
  rfl

theorem encodeTerm_def (eSig : Encodable (Σ k, L.Functions k)) {n : ℕ} :
    ∀ t : L.Term (Fin n), encodeTerm eSig t = match t with
      | .var i => Nat.pair 0 i.1
      | @Term.func _ _ k f ts =>
        Nat.pair 1 (Nat.pair (@Encodable.encode _ eSig ⟨k, f⟩)
          (Encodable.encode (List.ofFn fun i : Fin k ↦ encodeTerm eSig (ts i)))) := by
  intro t
  cases t <;> rfl

theorem encodeTerm_injective (eSig : Encodable (Σ k, L.Functions k)) {n : ℕ} :
    Function.Injective (encodeTerm (L := L) eSig (n := n)) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | var i₁ =>
    cases t₂ with
    | var i₂ =>
      simp only [encodeTerm, Nat.pair_eq_pair, true_and] at h
      exact congrArg Term.var (Fin.ext h)
    | func f₂ ts₂ =>
      simp only [encodeTerm, Nat.pair_eq_pair] at h
      omega
  | @func k₁ f₁ ts₁ ih =>
    cases t₂ with
    | var i₂ =>
      simp only [encodeTerm, Nat.pair_eq_pair] at h
      omega
    | @func k₂ f₂ ts₂ =>
      simp only [encodeTerm, Nat.pair_eq_pair, true_and, @Encodable.encode_inj _ eSig,
        Sigma.mk.injEq, Encodable.encode_inj] at h
      obtain ⟨⟨hk, hf⟩, hts⟩ := h
      subst hk
      simp only [heq_eq_eq] at hf hts
      subst hf
      congr 1
      funext i
      exact ih i (congrFun (List.ofFn_inj.mp hts) i)

/-- Gödel code of a finitary equation `e = ⟨n, s, t⟩ : L.FinEquation`. -/
@[expose] def encodeFinEq (eSig : Encodable (Σ k, L.Functions k)) (e : L.FinEquation) : ℕ :=
  Nat.pair e.1 (Nat.pair (encodeTerm eSig e.2.1) (encodeTerm eSig e.2.2))

theorem encodeFinEq_def (eSig : Encodable (Σ k, L.Functions k)) (e : L.FinEquation) :
    encodeFinEq eSig e = Nat.pair e.1 (Nat.pair (encodeTerm eSig e.2.1) (encodeTerm eSig e.2.2)) :=
  rfl

theorem encodeFinEq_injective (eSig : Encodable (Σ k, L.Functions k)) :
    Function.Injective (encodeFinEq (L := L) eSig) := by
  intro ⟨n₁, s₁, t₁⟩ ⟨n₂, s₂, t₂⟩ h
  simp only [encodeFinEq, Nat.pair_eq_pair] at h
  obtain ⟨rfl, hs, ht⟩ := h
  rw [encodeTerm_injective eSig hs, encodeTerm_injective eSig ht]

/-- Characteristic real `x ∈ 2^ω` coding a set of finitary equations `Φ : Set L.FinEquation`. -/
noncomputable def encodeEqSet (eSig : Encodable (Σ k, L.Functions k)) (Φ : Set L.FinEquation) :
    ℕ → Bool :=
  fun k ↦ by classical exact decide (∃ e ∈ Φ, encodeFinEq eSig e = k)

theorem encodeEqSet_def (eSig : Encodable (Σ k, L.Functions k)) (Φ : Set L.FinEquation) :
    encodeEqSet eSig Φ = fun k ↦ by classical exact decide (∃ e ∈ Φ, encodeFinEq eSig e = k) := by
  rfl

theorem encodeEqSet_injective (eSig : Encodable (Σ k, L.Functions k)) :
    Function.Injective (encodeEqSet (L := L) eSig) := by
  intro Φ₁ Φ₂ h
  ext e
  have hk := congrFun h (encodeFinEq eSig e)
  simp only [encodeEqSet, decide_eq_decide] at hk
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · obtain ⟨e', he', heq⟩ := hk.mp ⟨e, he, rfl⟩
    rwa [← encodeFinEq_injective eSig heq]
  · obtain ⟨e', he', heq⟩ := hk.mpr ⟨e, he, rfl⟩
    rwa [← encodeFinEq_injective eSig heq]

@[simp] theorem encodeEqSet_apply_encodeFinEq (eSig : Encodable (Σ k, L.Functions k))
    (Φ : Set L.FinEquation) (e : L.FinEquation) :
    encodeEqSet eSig Φ (encodeFinEq eSig e) = true ↔ e ∈ Φ := by
  simp only [encodeEqSet, decide_eq_true_eq]
  exact ⟨fun ⟨e', he', heq⟩ ↦ encodeFinEq_injective eSig heq ▸ he', fun he ↦ ⟨e, he, rfl⟩⟩

theorem encodeEqSet_eq_true_iff (eSig : Encodable (Σ k, L.Functions k))
    (Φ : Set L.FinEquation) (k : ℕ) :
    encodeEqSet eSig Φ k = true ↔ ∃ e ∈ Φ, encodeFinEq eSig e = k := by
  simp [encodeEqSet]

theorem encodeEqSet_eq_false_iff (eSig : Encodable (Σ k, L.Functions k))
    (Φ : Set L.FinEquation) (k : ℕ) :
    encodeEqSet eSig Φ k = false ↔ ∀ e ∈ Φ, encodeFinEq eSig e ≠ k := by
  rw [Bool.eq_false_iff, ne_eq, encodeEqSet_eq_true_iff]
  push Not
  rfl

/-- Characteristic real `x ∈ 2^ω` coding an equational theory `T : EqTheory L`. -/
@[expose]
noncomputable def encodeEqTheory (eSig : Encodable (Σ k, L.Functions k)) (T : EqTheory L) :
    ℕ → Bool :=
  encodeEqSet eSig (T : Set L.FinEquation)

theorem encodeEqTheory_def (eSig : Encodable (Σ k, L.Functions k)) (T : EqTheory L) :
    encodeEqTheory eSig T = encodeEqSet eSig (T : Set L.FinEquation) :=
  rfl

theorem encodeEqTheory_injective (eSig : Encodable (Σ k, L.Functions k)) :
    Function.Injective (encodeEqTheory (L := L) eSig) :=
  fun _ _ h ↦ SetLike.coe_injective (encodeEqSet_injective eSig h)

@[simp] theorem encodeEqTheory_apply_encodeFinEq (eSig : Encodable (Σ k, L.Functions k))
    (T : EqTheory L) (e : L.FinEquation) :
    encodeEqTheory eSig T (encodeFinEq eSig e) = true ↔ e ∈ T :=
  encodeEqSet_apply_encodeFinEq eSig (T : Set L.FinEquation) e

/-- Image in Cantor space `ℕ → Bool` of the equational-theory interval between equation sets
`Φ₀` and `Φ₁`. -/
@[expose] noncomputable def codedEqSetInterval (eSig : Encodable (Σ k, L.Functions k))
    (Φ₀ Φ₁ : Set L.FinEquation) : Set (ℕ → Bool) :=
  encodeEqTheory eSig ''
    {T : EqTheory L | Φ₀ ⊆ (T : Set L.FinEquation) ∧ (T : Set L.FinEquation) ⊆ Φ₁}

/-- Image in Cantor space `ℕ → Bool` of the equational-theory interval `Set.Icc T₀ T₁`. -/
@[expose] noncomputable def codedEqInterval (eSig : Encodable (Σ k, L.Functions k))
    (T₀ T₁ : EqTheory L) : Set (ℕ → Bool) :=
  encodeEqTheory eSig '' Set.Icc T₀ T₁

theorem codedEqInterval_eq_codedEqSetInterval (eSig : Encodable (Σ k, L.Functions k))
    (T₀ T₁ : EqTheory L) :
    codedEqInterval eSig T₀ T₁ =
      codedEqSetInterval eSig (T₀ : Set L.FinEquation) (T₁ : Set L.FinEquation) := by
  ext x
  simp only [codedEqInterval, codedEqSetInterval, Set.mem_image, Set.mem_Icc,
    SetLike.coe_subset_coe, Set.mem_ofPred_eq]

/-- Purely arithmetic symmetry operation on equation codes `Nat.pair n (Nat.pair s t)`. -/
@[expose] def symmEqCode (k : ℕ) : ℕ :=
  Nat.pair k.unpair.1 (Nat.pair k.unpair.2.unpair.2 k.unpair.2.unpair.1)

theorem primrec_symmEqCode : Primrec symmEqCode :=
  Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec₂.natPair.comp
      (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
      (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair))

@[simp] theorem symmEqCode_encodeFinEq (eSig : Encodable (Σ k, L.Functions k))
    (n : ℕ) (s t : L.Term (Fin n)) :
    symmEqCode (encodeFinEq eSig ⟨n, s, t⟩) = encodeFinEq eSig ⟨n, t, s⟩ := by
  simp [symmEqCode, encodeFinEq]

/-- Purely arithmetic reflexivity operation mapping `(n, t)` to `Nat.pair n (Nat.pair t t)`. -/
@[expose] def reflEqCode (k : ℕ) : ℕ :=
  Nat.pair k.unpair.1 (Nat.pair k.unpair.2 k.unpair.2)

theorem primrec_reflEqCode : Primrec reflEqCode :=
  Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))

@[simp] theorem reflEqCode_encodeTerm (eSig : Encodable (Σ k, L.Functions k))
    (n : ℕ) (s : L.Term (Fin n)) :
    reflEqCode (Nat.pair n (encodeTerm eSig s)) = encodeFinEq eSig ⟨n, s, s⟩ := by
  simp [reflEqCode, encodeFinEq]

/-- Purely arithmetic transitivity-matching predicate on pairs of equation codes. -/
@[expose] def transMatchCode (p : ℕ) : Prop :=
  p.unpair.1.unpair.1 = p.unpair.2.unpair.1 ∧
    p.unpair.1.unpair.2.unpair.2 = p.unpair.2.unpair.2.unpair.1

theorem transMatchCode_def (p : ℕ) :
    transMatchCode p =
      (p.unpair.1.unpair.1 = p.unpair.2.unpair.1 ∧
        p.unpair.1.unpair.2.unpair.2 = p.unpair.2.unpair.2.unpair.1) :=
  rfl

theorem primrecPred_transMatchCode : PrimrecPred transMatchCode :=
  (Primrec.eq.comp
    (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
    (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)).and
  (Primrec.eq.comp
    (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
      Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
    (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
      Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair))

/-- Purely arithmetic transitivity combination on pairs of equation codes. -/
@[expose] def transEqCode (p : ℕ) : ℕ :=
  Nat.pair p.unpair.1.unpair.1
    (Nat.pair p.unpair.1.unpair.2.unpair.1 p.unpair.2.unpair.2.unpair.2)

theorem primrec_transEqCode : Primrec transEqCode :=
  Primrec₂.natPair.comp
    (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
    (Primrec₂.natPair.comp
      (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
        Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
        Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair))

@[simp] theorem transEqCode_encodeFinEq (eSig : Encodable (Σ k, L.Functions k))
    (n : ℕ) (s t u : L.Term (Fin n)) :
    transEqCode (Nat.pair (encodeFinEq eSig ⟨n, s, t⟩) (encodeFinEq eSig ⟨n, t, u⟩)) =
      encodeFinEq eSig ⟨n, s, u⟩ := by
  simp [transEqCode, encodeFinEq]

/-- Fuel-bounded arithmetic single-step subterm replacement on coded terms `(sC, s'C, tC, t'C)`. -/
def isRepTermBound (sC s'C : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, tC, t'C =>
    if tC == sC && t'C == s'C then true
    else if tC.unpair.1 == 1 && t'C.unpair.1 == 1 &&
        tC.unpair.2.unpair.1 == t'C.unpair.2.unpair.1 then
      let args := (Encodable.decode (α := List ℕ) tC.unpair.2.unpair.2).getD []
      let args' := (Encodable.decode (α := List ℕ) t'C.unpair.2.unpair.2).getD []
      if args.length == args'.length then
        (List.range args.length).any fun i₀ ↦
          isRepTermBound sC s'C fuel (args.getD i₀ 0) (args'.getD i₀ 0) &&
            (List.range args.length).all fun j ↦
              if j == i₀ then true else args'.getD j 0 == args.getD j 0
      else false
    else false

theorem isRepTermBound_zero (sC s'C tC t'C : ℕ) :
    isRepTermBound sC s'C 0 tC t'C = false := by
  rfl

theorem isRepTermBound_succ (sC s'C fuel tC t'C : ℕ) :
    isRepTermBound sC s'C (fuel + 1) tC t'C =
      if tC == sC && t'C == s'C then true
      else if tC.unpair.1 == 1 && t'C.unpair.1 == 1 &&
          tC.unpair.2.unpair.1 == t'C.unpair.2.unpair.1 then
        let args := (Encodable.decode (α := List ℕ) tC.unpair.2.unpair.2).getD []
        let args' := (Encodable.decode (α := List ℕ) t'C.unpair.2.unpair.2).getD []
        if args.length == args'.length then
          (List.range args.length).any fun i₀ ↦
            isRepTermBound sC s'C fuel (args.getD i₀ 0) (args'.getD i₀ 0) &&
              (List.range args.length).all fun j ↦
                if j == i₀ then true else args'.getD j 0 == args.getD j 0
        else false
      else false := by
  rfl

theorem isRepTermBound_def (sC s'C : ℕ) :
    isRepTermBound sC s'C = fun fuel tC t'C ↦ match fuel with
      | 0 => false
      | fuel + 1 =>
        if tC == sC && t'C == s'C then true
        else if tC.unpair.1 == 1 && t'C.unpair.1 == 1 &&
            tC.unpair.2.unpair.1 == t'C.unpair.2.unpair.1 then
          let args := (Encodable.decode (α := List ℕ) tC.unpair.2.unpair.2).getD []
          let args' := (Encodable.decode (α := List ℕ) t'C.unpair.2.unpair.2).getD []
          if args.length == args'.length then
            (List.range args.length).any fun i₀ ↦
              isRepTermBound sC s'C fuel (args.getD i₀ 0) (args'.getD i₀ 0) &&
                (List.range args.length).all fun j ↦
                  if j == i₀ then true else args'.getD j 0 == args.getD j 0
          else false
        else false := by
  funext fuel tC t'C
  cases fuel <;> rfl

/-- Arithmetic single-step subterm replacement on coded terms `(sC, s'C, tC, t'C)`. -/
def isRepTermCode (sC s'C tC t'C : ℕ) : Bool :=
  isRepTermBound sC s'C (tC + 1) tC t'C

theorem isRepTermCode_def (sC s'C tC t'C : ℕ) :
    isRepTermCode sC s'C tC t'C = isRepTermBound sC s'C (tC + 1) tC t'C := by
  rfl

theorem isRepTermBound_mono {sC s'C fuel₁ fuel₂ tC t'C : ℕ} (hfuel : fuel₁ ≤ fuel₂)
    (h : isRepTermBound sC s'C fuel₁ tC t'C = true) :
    isRepTermBound sC s'C fuel₂ tC t'C = true := by
  induction fuel₁ generalizing fuel₂ tC t'C with
  | zero => simp [isRepTermBound] at h
  | succ fuel₁ ih =>
    obtain ⟨fuel₂, rfl⟩ := Nat.exists_eq_add_of_le hfuel
    rw [Nat.add_right_comm]
    simp only [isRepTermBound] at h ⊢
    split_ifs at h ⊢ with hbase hhead hlen
    · rfl
    · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at h ⊢
      obtain ⟨i₀, hi₀, hrec, hrest⟩ := h
      exact ⟨i₀, hi₀, ih (Nat.le_add_right _ _) hrec, hrest⟩

theorem isRepTermCode_of_isReplacementInstance (eSig : Encodable (Σ k, L.Functions k))
    {n : ℕ} {s s' t t' : L.Term (Fin n)} (hrep : IsReplacementInstance s s' t t') :
    isRepTermCode (encodeTerm eSig s) (encodeTerm eSig s')
      (encodeTerm eSig t) (encodeTerm eSig t') = true := by
  suffices h : ∀ fuel, encodeTerm eSig t < fuel →
      isRepTermBound (encodeTerm eSig s) (encodeTerm eSig s') fuel
        (encodeTerm eSig t) (encodeTerm eSig t') = true from
    h _ (Nat.lt_succ_self _)
  induction hrep with
  | here =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel => simp [isRepTermBound]
  | @arg k f ts ts' i₀ hsub hother ih =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [isRepTermBound, encodeTerm, Nat.unpair_pair, beq_self_eq_true, Bool.true_and,
        Encodable.encodek, Option.getD_some, List.length_ofFn, ↓reduceIte]
      split_ifs with hbase
      · rfl
      · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
          beq_iff_eq]
        refine ⟨i₀.1, i₀.2, ?_, ?_⟩
        · have hlt_child : encodeTerm eSig (ts i₀) < fuel := by
            simp only [encodeTerm] at hfuel
            have hmem : encodeTerm eSig (ts i₀) ∈
                List.ofFn (fun i : Fin k ↦ encodeTerm eSig (ts i)) :=
              List.mem_ofFn.mpr ⟨i₀, rfl⟩
            have hle1 := mem_le_encode_list hmem
            have hle2 := le_pair_right (@Encodable.encode _ eSig ⟨k, f⟩)
              (Encodable.encode (List.ofFn fun i : Fin k ↦ encodeTerm eSig (ts i)))
            have hlt3 := lt_pair_one_right
              (Nat.pair (@Encodable.encode _ eSig ⟨k, f⟩)
                (Encodable.encode (List.ofFn fun i : Fin k ↦ encodeTerm eSig (ts i))))
            omega
          simpa [List.getD, i₀.2] using ih fuel hlt_child
        · intro j hj
          split_ifs with hji
          · trivial
          · have hne : (⟨j, hj⟩ : Fin k) ≠ i₀ := fun h ↦ hji (congrArg Fin.val h)
            simp [List.getD, hj, hother ⟨j, hj⟩ hne]

/-- Fuel-bounded bottom-up term substitution table on coded terms. -/
def substTermBound (sigmaEnc : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, tC =>
    if tC.unpair.1 == 0 then
      ((Encodable.decode (α := List ℕ) sigmaEnc).getD []).getD tC.unpair.2 0
    else
      let sym := tC.unpair.2.unpair.1
      let args := (Encodable.decode (α := List ℕ) tC.unpair.2.unpair.2).getD []
      Nat.pair 1 (Nat.pair sym (Encodable.encode (args.map (substTermBound sigmaEnc fuel))))

/-- Simultaneous substitution on coded terms `tC` along an encoded list `sigmaEnc` of `m`-term
codes. -/
def substTermCode (sigmaEnc tC : ℕ) : ℕ :=
  substTermBound sigmaEnc (tC + 1) tC

theorem substTermCode_encodeTerm (eSig : Encodable (Σ k, L.Functions k))
    {n m : ℕ} (σ : Fin n → L.Term (Fin m)) (t : L.Term (Fin n)) :
    substTermCode (Encodable.encode (List.ofFn fun i : Fin n ↦ encodeTerm eSig (σ i)))
      (encodeTerm eSig t) = encodeTerm eSig (t.subst σ) := by
  let sigmaEnc := Encodable.encode (List.ofFn fun i : Fin n ↦ encodeTerm eSig (σ i))
  suffices h : ∀ fuel, encodeTerm eSig t < fuel →
      substTermBound sigmaEnc fuel (encodeTerm eSig t) = encodeTerm eSig (t.subst σ) from
    h _ (Nat.lt_succ_self _)
  induction t with
  | var i =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp [substTermBound, encodeTerm, sigmaEnc, List.getD, i.2]
  | @func k f ts ih =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [substTermBound, encodeTerm, Nat.unpair_pair, beq_iff_eq, one_ne_zero,
        ↓reduceIte, Encodable.encodek, Option.getD_some, Term.subst, Nat.pair_eq_pair,
        true_and, Encodable.encode_inj, List.map_ofFn, Function.comp_def]
      congr 1
      funext i
      apply ih i
      simp only [encodeTerm] at hfuel
      have hmem : encodeTerm eSig (ts i) ∈
          List.ofFn (fun j : Fin k ↦ encodeTerm eSig (ts j)) :=
        List.mem_ofFn.mpr ⟨i, rfl⟩
      have hle1 := mem_le_encode_list hmem
      have hle2 := le_pair_right (@Encodable.encode _ eSig ⟨k, f⟩)
        (Encodable.encode (List.ofFn fun j : Fin k ↦ encodeTerm eSig (ts j)))
      have hlt3 := lt_pair_one_right
        (Nat.pair (@Encodable.encode _ eSig ⟨k, f⟩)
          (Encodable.encode (List.ofFn fun j : Fin k ↦ encodeTerm eSig (ts j))))
      omega

private def decodeNatList (e : ℕ) : List ℕ :=
  (Encodable.decode (α := List ℕ) e).getD []

private theorem primrec_decodeNatList : Primrec decodeNatList :=
  Primrec.option_getD.comp (Primrec.decode (α := List ℕ)) (Primrec.const [])

private theorem encode_decodeNatList (e : ℕ) : Encodable.encode (decodeNatList e) = e := by
  simp [decodeNatList, Denumerable.encode_ofNat]

private lemma primrec_decide_of_primrecPred {α : Type*} [Primcodable α] {P : α → Prop}
    (h : PrimrecPred P) (inst : ∀ a, Decidable (P a)) :
    Primrec fun a ↦ @decide (P a) (inst a) := by
  rcases h with ⟨inst₀, h₀⟩
  exact h₀.of_eq fun a ↦ by simp [decide_eq_decide]

private def repStepPred (q : (ℕ × List ℕ) × (List ℕ × List ℕ)) : Prop :=
  ∃ i₀ < q.2.1.length,
    q.2.1.getD i₀ 0 < q.1.1 ∧ q.2.2.getD i₀ 0 < q.1.1 ∧
      q.1.2.getD (q.2.1.getD i₀ 0 * q.1.1 + q.2.2.getD i₀ 0) 0 = 1 ∧
      ∀ j < q.2.1.length, j ≠ i₀ → q.2.2.getD j 0 = q.2.1.getD j 0

@[instance_reducible] private def decRepStepPred : DecidablePred repStepPred := fun q ↦
  inferInstanceAs (Decidable (∃ i₀ < q.2.1.length,
    q.2.1.getD i₀ 0 < q.1.1 ∧ q.2.2.getD i₀ 0 < q.1.1 ∧
      q.1.2.getD (q.2.1.getD i₀ 0 * q.1.1 + q.2.2.getD i₀ 0) 0 = 1 ∧
      ∀ j < q.2.1.length, j ≠ i₀ → q.2.2.getD j 0 = q.2.1.getD j 0))

private theorem primrecPred_repStepPred : PrimrecPred repStepPred := by
  have hi₀ : Primrec fun z : ℕ × ((ℕ × List ℕ) × (List ℕ × List ℕ)) ↦ z.1 := Primrec.fst
  have hB : Primrec fun z : ℕ × ((ℕ × List ℕ) × (List ℕ × List ℕ)) ↦ z.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have htbl : Primrec fun z : ℕ × ((ℕ × List ℕ) × (List ℕ × List ℕ)) ↦ z.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have ha : Primrec fun z : ℕ × ((ℕ × List ℕ) × (List ℕ × List ℕ)) ↦ z.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ha' : Primrec fun z : ℕ × ((ℕ × List ℕ) × (List ℕ × List ℕ)) ↦ z.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hc : Primrec fun z : ℕ × ((ℕ × List ℕ) × (List ℕ × List ℕ)) ↦
      z.2.2.1.getD z.1 0 := (Primrec.list_getD 0).comp ha hi₀
  have hc' : Primrec fun z : ℕ × ((ℕ × List ℕ) × (List ℕ × List ℕ)) ↦
      z.2.2.2.getD z.1 0 := (Primrec.list_getD 0).comp ha' hi₀
  have hleft : PrimrecPred fun z : ℕ × ((ℕ × List ℕ) × (List ℕ × List ℕ)) ↦
      z.2.2.1.getD z.1 0 < z.2.1.1 ∧ z.2.2.2.getD z.1 0 < z.2.1.1 ∧
        z.2.1.2.getD (z.2.2.1.getD z.1 0 * z.2.1.1 + z.2.2.2.getD z.1 0) 0 = 1 :=
    (Primrec.nat_lt.comp hc hB).and
      ((Primrec.nat_lt.comp hc' hB).and
        (Primrec.eq.comp
          ((Primrec.list_getD 0).comp htbl
            (Primrec.nat_add.comp (Primrec.nat_mul.comp hc hB) hc'))
          (Primrec.const 1)))
  have hallRel : PrimrecRel fun (j : ℕ) (z : ℕ × ((ℕ × List ℕ) × (List ℕ × List ℕ))) ↦
      j ≠ z.1 → z.2.2.2.getD j 0 = z.2.2.1.getD j 0 := by
    have hdisj : PrimrecRel fun (j : ℕ) (z : ℕ × ((ℕ × List ℕ) × (List ℕ × List ℕ))) ↦
        j = z.1 ∨ z.2.2.2.getD j 0 = z.2.2.1.getD j 0 :=
      (Primrec.eq.comp Primrec.fst (hi₀.comp Primrec.snd)).or
        (Primrec.eq.comp
          ((Primrec.list_getD 0).comp (ha'.comp Primrec.snd) Primrec.fst)
          ((Primrec.list_getD 0).comp (ha.comp Primrec.snd) Primrec.fst))
    exact hdisj.of_eq fun j z ↦ by simp [ne_eq, imp_iff_not_or]
  have hright : PrimrecPred fun z : ℕ × ((ℕ × List ℕ) × (List ℕ × List ℕ)) ↦
      ∀ j < z.2.2.1.length, j ≠ z.1 → z.2.2.2.getD j 0 = z.2.2.1.getD j 0 := by
    let β := ℕ × ((ℕ × List ℕ) × (List ℕ × List ℕ))
    have hallNot : PrimrecRel fun (j : ℕ) (z : β) ↦
        ¬(j ≠ z.1 → z.2.2.2.getD j 0 = z.2.2.1.getD j 0) := hallRel.not
    have hallNat : PrimrecRel fun (j y : ℕ) ↦
        ¬(j ≠ (Denumerable.ofNat β y).1 →
          (Denumerable.ofNat β y).2.2.2.getD j 0 = (Denumerable.ofNat β y).2.2.1.getD j 0) :=
      hallNot.comp Primrec.fst ((Primrec.ofNat β).comp Primrec.snd)
    have hexNat : PrimrecPred fun z : β ↦
        ∃ j < z.2.2.1.length,
          ¬(j ≠ (Denumerable.ofNat β (Encodable.encode z)).1 →
            (Denumerable.ofNat β (Encodable.encode z)).2.2.2.getD j 0 =
              (Denumerable.ofNat β (Encodable.encode z)).2.2.1.getD j 0) :=
      (PrimrecRel.exists_lt hallNat).comp (Primrec.list_length.comp ha) Primrec.encode
    exact hexNat.not.of_eq fun z ↦ by
      rw [Denumerable.ofNat_encode]
      simp
  let γ := (ℕ × List ℕ) × (List ℕ × List ℕ)
  have hanyRel : PrimrecRel fun (i₀ : ℕ) (q : γ) ↦
      q.2.1.getD i₀ 0 < q.1.1 ∧ q.2.2.getD i₀ 0 < q.1.1 ∧
        q.1.2.getD (q.2.1.getD i₀ 0 * q.1.1 + q.2.2.getD i₀ 0) 0 = 1 ∧
        ∀ j < q.2.1.length, j ≠ i₀ → q.2.2.getD j 0 = q.2.1.getD j 0 :=
    (hleft.and hright).of_eq fun p ↦ by simp [and_assoc]
  have hanyNat : PrimrecRel fun (i₀ y : ℕ) ↦
      (Denumerable.ofNat γ y).2.1.getD i₀ 0 < (Denumerable.ofNat γ y).1.1 ∧
        (Denumerable.ofNat γ y).2.2.getD i₀ 0 < (Denumerable.ofNat γ y).1.1 ∧
        (Denumerable.ofNat γ y).1.2.getD
          ((Denumerable.ofNat γ y).2.1.getD i₀ 0 * (Denumerable.ofNat γ y).1.1 +
            (Denumerable.ofNat γ y).2.2.getD i₀ 0) 0 = 1 ∧
        ∀ j < (Denumerable.ofNat γ y).2.1.length, j ≠ i₀ →
          (Denumerable.ofNat γ y).2.2.getD j 0 = (Denumerable.ofNat γ y).2.1.getD j 0 :=
    hanyRel.comp Primrec.fst ((Primrec.ofNat γ).comp Primrec.snd)
  have hexMain : PrimrecPred fun q : γ ↦
      ∃ i₀ < q.2.1.length,
        (Denumerable.ofNat γ (Encodable.encode q)).2.1.getD i₀ 0 <
            (Denumerable.ofNat γ (Encodable.encode q)).1.1 ∧
          (Denumerable.ofNat γ (Encodable.encode q)).2.2.getD i₀ 0 <
            (Denumerable.ofNat γ (Encodable.encode q)).1.1 ∧
          (Denumerable.ofNat γ (Encodable.encode q)).1.2.getD
            ((Denumerable.ofNat γ (Encodable.encode q)).2.1.getD i₀ 0 *
              (Denumerable.ofNat γ (Encodable.encode q)).1.1 +
              (Denumerable.ofNat γ (Encodable.encode q)).2.2.getD i₀ 0) 0 = 1 ∧
          ∀ j < (Denumerable.ofNat γ (Encodable.encode q)).2.1.length, j ≠ i₀ →
            (Denumerable.ofNat γ (Encodable.encode q)).2.2.getD j 0 =
              (Denumerable.ofNat γ (Encodable.encode q)).2.1.getD j 0 :=
    (PrimrecRel.exists_lt hanyNat).comp
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)) Primrec.encode
  exact hexMain.of_eq fun q ↦ by
    rw [Denumerable.ofNat_encode]
    rfl

private def repStepTable (q : (ℕ × ℕ) × ℕ) (acc : ℕ × List ℕ) : List ℕ :=
  let sC := q.1.1
  let s'C := q.1.2
  let B := q.2
  let prevTbl := acc.2
  (List.range (B * B)).map fun idx ↦
    let tC := idx / B
    let t'C := idx % B
    bif tC == sC && t'C == s'C then 1
    else bif tC.unpair.1 == 1 && t'C.unpair.1 == 1 &&
        tC.unpair.2.unpair.1 == t'C.unpair.2.unpair.1 then
      let args := decodeNatList tC.unpair.2.unpair.2
      let args' := decodeNatList t'C.unpair.2.unpair.2
      bif args.length == args'.length then
        bif @decide (repStepPred ((B, prevTbl), (args, args'))) (decRepStepPred _) then 1 else 0
      else 0
    else 0

private theorem primrec_repStepTable : Primrec₂ repStepTable := by
  have hidx : Primrec fun p : ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ) ↦
      List.range (p.1.2 * p.1.2) :=
    Primrec.list_range.comp
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
  refine Primrec.list_map hidx ?_
  have hq : Primrec fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hacc : Primrec fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hB : Primrec fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.1.1.2 :=
    Primrec.snd.comp hq
  have htC : Primrec fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.2 / r.1.1.2 :=
    Primrec.nat_div.comp Primrec.snd hB
  have ht'C : Primrec fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.2 % r.1.1.2 :=
    Primrec.nat_mod.comp Primrec.snd hB
  have hsC : Primrec fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp hq)
  have hs'C : Primrec fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp hq)
  have hbase : Primrec fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      (r.2 / r.1.1.2 == r.1.1.1.1 && r.2 % r.1.1.2 == r.1.1.1.2) :=
    Primrec.and.comp (Primrec.beq.comp htC hsC) (Primrec.beq.comp ht'C hs'C)
  have hhead : Primrec fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      ((r.2 / r.1.1.2).unpair.1 == 1 && (r.2 % r.1.1.2).unpair.1 == 1 &&
        (r.2 / r.1.1.2).unpair.2.unpair.1 == (r.2 % r.1.1.2).unpair.2.unpair.1) :=
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.beq.comp (Primrec.fst.comp <| Primrec.unpair.comp htC) (Primrec.const 1))
        (Primrec.beq.comp (Primrec.fst.comp <| Primrec.unpair.comp ht'C) (Primrec.const 1)))
      (Primrec.beq.comp
        (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <| Primrec.unpair.comp htC)
        (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <| Primrec.unpair.comp ht'C))
  have hargs : Primrec fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      decodeNatList (r.2 / r.1.1.2).unpair.2.unpair.2 :=
    primrec_decodeNatList.comp <| Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
      Primrec.unpair.comp htC
  have hargs' : Primrec fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      decodeNatList (r.2 % r.1.1.2).unpair.2.unpair.2 :=
    primrec_decodeNatList.comp <| Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
      Primrec.unpair.comp ht'C
  have hlen : Primrec fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      (decodeNatList (r.2 / r.1.1.2).unpair.2.unpair.2).length ==
        (decodeNatList (r.2 % r.1.1.2).unpair.2.unpair.2).length :=
    Primrec.beq.comp (Primrec.list_length.comp hargs) (Primrec.list_length.comp hargs')
  have hany : PrimrecPred fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      repStepPred ((r.1.1.2, r.1.2.2),
        (decodeNatList (r.2 / r.1.1.2).unpair.2.unpair.2,
         decodeNatList (r.2 % r.1.1.2).unpair.2.unpair.2)) :=
    PrimrecPred.comp (p := repStepPred) primrecPred_repStepPred
      ((hB.pair hacc).pair (hargs.pair hargs'))
  exact Primrec.cond hbase (Primrec.const 1)
    (Primrec.cond hhead
      (Primrec.cond hlen
        (Primrec.cond (primrec_decide_of_primrecPred hany fun _ ↦ decRepStepPred _)
          (Primrec.const 1) (Primrec.const 0))
        (Primrec.const 0))
      (Primrec.const 0))

private def repBuildTable (q : (ℕ × ℕ) × ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => repStepTable q (k, repBuildTable q k)

private theorem primrec_repBuildTable : Primrec₂ repBuildTable :=
  Primrec₂.of_eq (Primrec.nat_rec (Primrec.const []) primrec_repStepTable) fun q k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => simp [repBuildTable, ih]

private theorem repBuildTable_getD (sC s'C B fuel tC t'C : ℕ) (htC : tC < B) (ht'C : t'C < B) :
    (repBuildTable ((sC, s'C), B) fuel).getD (tC * B + t'C) 0 =
      if isRepTermBound sC s'C fuel tC t'C then 1 else 0 := by
  induction fuel generalizing tC t'C with
  | zero =>
    simp [repBuildTable, isRepTermBound]
  | succ fuel ih =>
    simp only [List.getD] at ih
    have hBpos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) htC
    have hidx_lt : tC * B + t'C < B * B := by nlinarith
    have hdiv : (tC * B + t'C) / B = tC := by
      rw [Nat.mul_comm tC B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt ht'C, Nat.add_zero]
    have hmod : (tC * B + t'C) % B = t'C := by
      rw [Nat.mul_comm tC B, Nat.mul_add_mod, Nat.mod_eq_of_lt ht'C]
    simp only [repBuildTable, repStepTable, repStepPred, List.getD, List.getElem?_map,
      List.getElem?_range hidx_lt, Option.map_some, Option.getD_some, hdiv, hmod,
      isRepTermBound, decodeNatList]
    by_cases hbase : (tC == sC && t'C == s'C) = true
    · simp [hbase]
    · simp only [hbase, Bool.cond_false]
      by_cases hhead : (tC.unpair.1 == 1 && t'C.unpair.1 == 1 &&
          tC.unpair.2.unpair.1 == t'C.unpair.2.unpair.1) = true
      · simp only [hhead, Bool.cond_true, ↓reduceIte]
        set args := (Encodable.decode (α := List ℕ) tC.unpair.2.unpair.2).getD []
        set args' := (Encodable.decode (α := List ℕ) t'C.unpair.2.unpair.2).getD []
        by_cases hlen : (args.length == args'.length) = true
        · simp only [hlen, Bool.cond_true, ↓reduceIte]
          have h_iff : (∃ i₀ < args.length,
              let c := args[i₀]?.getD 0
              let c' := args'[i₀]?.getD 0
              c < B ∧ c' < B ∧ (repBuildTable ((sC, s'C), B) fuel)[c * B + c']?.getD 0 = 1 ∧
                ∀ j < args.length, j ≠ i₀ → args'[j]?.getD 0 = args[j]?.getD 0) ↔
              ((List.range args.length).any fun i₀ ↦
                isRepTermBound sC s'C fuel (args[i₀]?.getD 0) (args'[i₀]?.getD 0) &&
                  (List.range args.length).all fun j ↦
                    if j == i₀ then true else args'[j]?.getD 0 == args[j]?.getD 0) = true := by
            simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
              beq_iff_eq]
            constructor
            · rintro ⟨i₀, hi₀, hcB, hc'B, htbl1, hall⟩
              have hih := ih _ _ hcB hc'B
              rw [hih] at htbl1
              have hrec :
                  isRepTermBound sC s'C fuel (args[i₀]?.getD 0) (args'[i₀]?.getD 0) = true := by
                by_cases hr :
                    isRepTermBound sC s'C fuel (args[i₀]?.getD 0) (args'[i₀]?.getD 0) = true
                · exact hr
                · simp [hr] at htbl1
              refine ⟨i₀, hi₀, hrec, fun j hj ↦ ?_⟩
              by_cases hji : j = i₀
              · simp [hji]
              · simp [hji, hall j hj hji]
            · rintro ⟨i₀, hi₀, hrec, hall⟩
              have hc_lt : args[i₀]?.getD 0 < B := by
                have hmem : args[i₀]?.getD 0 ∈ args := by
                  simp only [List.getElem?_eq_getElem hi₀, Option.getD_some]
                  exact List.getElem_mem hi₀
                have hle1 := mem_le_encode_list hmem
                have hdec_eq : Encodable.encode args = tC.unpair.2.unpair.2 :=
                  encode_decodeNatList tC.unpair.2.unpair.2
                have hle2 := Nat.unpair_right_le tC.unpair.2
                have hle3 := Nat.unpair_right_le tC
                omega
              have hc'_lt : args'[i₀]?.getD 0 < B := by
                have hi₀' : i₀ < args'.length := by
                  have hlen_eq : args.length = args'.length := beq_iff_eq.mp hlen
                  omega
                have hmem : args'[i₀]?.getD 0 ∈ args' := by
                  simp only [List.getElem?_eq_getElem hi₀', Option.getD_some]
                  exact List.getElem_mem hi₀'
                have hle1 := mem_le_encode_list hmem
                have hdec_eq : Encodable.encode args' = t'C.unpair.2.unpair.2 :=
                  encode_decodeNatList t'C.unpair.2.unpair.2
                have hle2 := Nat.unpair_right_le t'C.unpair.2
                have hle3 := Nat.unpair_right_le t'C
                omega
              have hih := ih _ _ hc_lt hc'_lt
              refine ⟨i₀, hi₀, hc_lt, hc'_lt, ?_, fun j hj hji ↦ ?_⟩
              · rw [hih, hrec]
                rfl
              · have hja := hall j hj
                simp only [hji, ↓reduceIte] at hja
                exact beq_iff_eq.mp hja
          simp only [Bool.cond_eq_ite, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : ∃ i₀ < args.length,
              args[i₀]?.getD 0 < B ∧ args'[i₀]?.getD 0 < B ∧
                (repBuildTable ((sC, s'C), B) fuel)[
                  args[i₀]?.getD 0 * B + args'[i₀]?.getD 0]?.getD 0 = 1 ∧
                ∀ j < args.length, j ≠ i₀ → args'[j]?.getD 0 = args[j]?.getD 0
          · have h2 : ((List.range args.length).any fun i₀ ↦
                isRepTermBound sC s'C fuel (args[i₀]?.getD 0) (args'[i₀]?.getD 0) &&
                  (List.range args.length).all fun j ↦
                    if (j == i₀) = true then true else args'[j]?.getD 0 == args[j]?.getD 0) =
                true := h_iff.mp h1
            simp only [h1, h2, ↓reduceIte]
          · have h2 : ¬(((List.range args.length).any fun i₀ ↦
                isRepTermBound sC s'C fuel (args[i₀]?.getD 0) (args'[i₀]?.getD 0) &&
                  (List.range args.length).all fun j ↦
                    if (j == i₀) = true then true else args'[j]?.getD 0 == args[j]?.getD 0) =
                true) := mt h_iff.mpr h1
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        · simp [hlen]
      · simp [hhead, Bool.false_eq_true]

/-- Primitive recursiveness of `isRepTermCode`. -/
theorem primrec_isRepTermCode :
    Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ isRepTermCode p.1.1 p.1.2 p.2.1 p.2.2 := by
  let evalFn : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun p ↦
    let B := max p.2.1 p.2.2 + 1
    (repBuildTable ((p.1.1, p.1.2), B) (p.2.1 + 1)).getD (p.2.1 * B + p.2.2) 0
  have hevalFn : Primrec evalFn := by
    have hB : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ max p.2.1 p.2.2 + 1 :=
      Primrec.succ.comp (Primrec.nat_max.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    have hq : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ (p.1, max p.2.1 p.2.2 + 1) :=
      Primrec.fst.pair hB
    have hfuel : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.2.1 + 1 :=
      Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
    have hidx : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
        p.2.1 * (max p.2.1 p.2.2 + 1) + p.2.2 :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) hB)
        (Primrec.snd.comp Primrec.snd)
    exact (Primrec.list_getD 0).comp (primrec_repBuildTable.comp hq hfuel) hidx
  have heq : (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ isRepTermCode p.1.1 p.1.2 p.2.1 p.2.2) =
      (fun p ↦ evalFn p == 1) := by
    funext p
    dsimp only [evalFn, isRepTermCode]
    rw [repBuildTable_getD p.1.1 p.1.2 (max p.2.1 p.2.2 + 1) (p.2.1 + 1) p.2.1 p.2.2
      (Nat.lt_succ_of_le (le_max_left _ _)) (Nat.lt_succ_of_le (le_max_right _ _))]
    cases isRepTermBound p.1.1 p.1.2 (p.2.1 + 1) p.2.1 p.2.2 <;> simp
  rw [heq]
  exact Primrec.beq.comp hevalFn (Primrec.const 1)

private def substStepTable (q : ℕ × ℕ) (acc : ℕ × List ℕ) : List ℕ :=
  let sigmaList := decodeNatList q.1
  let B := q.2
  let prevTbl := acc.2
  (List.range B).map fun tC ↦
    bif tC.unpair.1 == 0 then
      sigmaList.getD tC.unpair.2 0
    else
      let sym := tC.unpair.2.unpair.1
      let args := decodeNatList tC.unpair.2.unpair.2
      Nat.pair 1 (Nat.pair sym (Encodable.encode (args.map fun c ↦ prevTbl.getD c 0)))

private theorem primrec_substStepTable : Primrec₂ substStepTable := by
  have hrng : Primrec fun p : (ℕ × ℕ) × (ℕ × List ℕ) ↦ List.range p.1.2 :=
    Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)
  refine Primrec.list_map hrng ?_
  have hsigma : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦ decodeNatList r.1.1.1 :=
    primrec_decodeNatList.comp (Primrec.fst.comp <| Primrec.fst.comp Primrec.fst)
  have htbl : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have htC : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.2 := Primrec.snd
  have hvar : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.2.unpair.1 == 0 :=
    Primrec.beq.comp (Primrec.fst.comp <| Primrec.unpair.comp htC) (Primrec.const 0)
  have hvarVal : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      (decodeNatList r.1.1.1).getD r.2.unpair.2 0 :=
    (Primrec.list_getD 0).comp hsigma (Primrec.snd.comp <| Primrec.unpair.comp htC)
  have hsym : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.2.unpair.2.unpair.1 :=
    Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <| Primrec.unpair.comp htC
  have hargs : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      decodeNatList r.2.unpair.2.unpair.2 :=
    primrec_decodeNatList.comp <| Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
      Primrec.unpair.comp htC
  have hmapped : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      (decodeNatList r.2.unpair.2.unpair.2).map fun c ↦ r.1.2.2.getD c 0 :=
    Primrec.list_map hargs ((Primrec.list_getD 0).comp (htbl.comp Primrec.fst) Primrec.snd)
  have hfuncVal : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      Nat.pair 1 (Nat.pair r.2.unpair.2.unpair.1
        (Encodable.encode ((decodeNatList r.2.unpair.2.unpair.2).map fun c ↦ r.1.2.2.getD c 0))) :=
    Primrec₂.natPair.comp (Primrec.const 1)
      (Primrec₂.natPair.comp hsym (Primrec.encode.comp hmapped))
  exact Primrec.cond hvar hvarVal hfuncVal

private def substBuildTable (q : ℕ × ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => substStepTable q (k, substBuildTable q k)

private theorem primrec_substBuildTable : Primrec₂ substBuildTable :=
  Primrec₂.of_eq (Primrec.nat_rec (Primrec.const []) primrec_substStepTable) fun q k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => simp [substBuildTable, ih]

private theorem substBuildTable_getD (sigmaEnc B fuel tC : ℕ) (htC : tC < B) :
    (substBuildTable (sigmaEnc, B) fuel).getD tC 0 = substTermBound sigmaEnc fuel tC := by
  induction fuel generalizing tC with
  | zero =>
    simp [substBuildTable, substTermBound]
  | succ fuel ih =>
    simp only [substBuildTable, substStepTable, List.getD, List.getElem?_map,
      List.getElem?_range htC, Option.map_some, Option.getD_some, substTermBound, decodeNatList]
    by_cases hvar : (tC.unpair.1 == 0) = true
    · simp [hvar]
    · simp only [hvar, Bool.cond_false]
      congr 3
      refine List.map_congr_left fun c hc ↦ ?_
      have hcB : c < B := by
        have hle1 := mem_le_encode_list hc
        have hdec_eq :
            Encodable.encode ((Encodable.decode (α := List ℕ) tC.unpair.2.unpair.2).getD []) =
            tC.unpair.2.unpair.2 := encode_decodeNatList tC.unpair.2.unpair.2
        have hle2 := Nat.unpair_right_le tC.unpair.2
        have hle3 := Nat.unpair_right_le tC
        omega
      simpa [List.getD] using ih c hcB

/-- Primitive recursiveness of `substTermCode`. -/
theorem primrec_substTermCode : Primrec₂ substTermCode := by
  have hq : Primrec fun p : ℕ × ℕ ↦ (p.1, p.2 + 1) :=
    Primrec.fst.pair (Primrec.succ.comp Primrec.snd)
  have hfuel : Primrec fun p : ℕ × ℕ ↦ p.2 + 1 :=
    Primrec.succ.comp Primrec.snd
  refine ((Primrec.list_getD 0).comp
    (primrec_substBuildTable.comp hq hfuel) Primrec.snd).of_eq fun p ↦ ?_
  dsimp only [substTermCode]
  exact substBuildTable_getD p.1 (p.2 + 1) (p.2 + 1) p.2 (Nat.lt_succ_self p.2)

/-! ### Validity of Term and Equation Codes -/

/-- Bottom-up bounded validity check for coded terms `(n, tC)` relative to an encoded arity
function `arityCode : ℕ → ℕ` (where `0` means invalid symbol and `k + 1` means valid symbol of
arity `k`). -/
@[expose] def isTermCodeBound (arityCode : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, tC =>
    if tC.unpair.1 == 0 then
      tC.unpair.2 < n
    else if tC.unpair.1 == 1 then
      let sym := tC.unpair.2.unpair.1
      let argsEnc := tC.unpair.2.unpair.2
      match Encodable.decode (α := List ℕ) argsEnc, arityCode sym with
      | some args, k + 1 =>
        Encodable.encode args == argsEnc &&
          args.length == k &&
          args.all fun c ↦ isTermCodeBound arityCode fuel n c
      | _, _ => false
    else false

theorem isTermCodeBound_zero (arityCode : ℕ → ℕ) (n tC : ℕ) :
    isTermCodeBound arityCode 0 n tC = false :=
  rfl

theorem isTermCodeBound_succ (arityCode : ℕ → ℕ) (fuel n tC : ℕ) :
    isTermCodeBound arityCode (fuel + 1) n tC =
      if tC.unpair.1 == 0 then
        decide (tC.unpair.2 < n)
      else if tC.unpair.1 == 1 then
        let sym := tC.unpair.2.unpair.1
        let argsEnc := tC.unpair.2.unpair.2
        match Encodable.decode (α := List ℕ) argsEnc, arityCode sym with
        | some args, k + 1 =>
          Encodable.encode args == argsEnc &&
            args.length == k &&
            args.all fun c ↦ isTermCodeBound arityCode fuel n c
        | _, _ => false
      else false :=
  rfl

theorem isTermCodeBound_def (arityCode : ℕ → ℕ) :
    isTermCodeBound arityCode = fun fuel n tC ↦ match fuel with
      | 0 => false
      | fuel + 1 =>
        if tC.unpair.1 == 0 then
          decide (tC.unpair.2 < n)
        else if tC.unpair.1 == 1 then
          let sym := tC.unpair.2.unpair.1
          let argsEnc := tC.unpair.2.unpair.2
          match Encodable.decode (α := List ℕ) argsEnc, arityCode sym with
          | some args, k + 1 =>
            Encodable.encode args == argsEnc &&
              args.length == k &&
              args.all fun c ↦ isTermCodeBound arityCode fuel n c
          | _, _ => false
        else false := by
  funext fuel n tC
  cases fuel <;> rfl

/-- `ValidTermCode eSig k` holds iff `k = Nat.pair n (encodeTerm eSig t)` for some `n : ℕ` and
`t : L.Term (Fin n)`. -/
@[expose] def ValidTermCode (eSig : Encodable (Σ k, L.Functions k)) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (t : L.Term (Fin n)), Nat.pair n (encodeTerm eSig t) = k

/-- `ValidEqCode eSig k` holds iff `k = encodeFinEq eSig e` for some `e : L.FinEquation`. -/
@[expose] def ValidEqCode (eSig : Encodable (Σ k, L.Functions k)) (k : ℕ) : Prop :=
  ∃ e : L.FinEquation, encodeFinEq eSig e = k

/-- Encoded arity function `s ↦ 0` if `s` does not decode to a symbol, or `k + 1` if `s` decodes
to `⟨k, f⟩`. -/
@[expose] def sigArityCode (eSig : Encodable (Σ k, L.Functions k)) (s : ℕ) : ℕ :=
  ((@Encodable.decode₂ _ eSig s).map (fun sf ↦ sf.1 + 1)).getD 0

theorem validTermCode_iff_isTermCodeBound (eSig : Encodable (Σ k, L.Functions k)) (k : ℕ) :
    ValidTermCode eSig k ↔
      isTermCodeBound (sigArityCode eSig) (k.unpair.2 + 1) k.unpair.1 k.unpair.2 = true := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, t, rfl⟩
    simp only [Nat.unpair_pair]
    suffices h : ∀ fuel, encodeTerm eSig t < fuel →
        isTermCodeBound (sigArityCode eSig) fuel n (encodeTerm eSig t) = true from
      h _ (Nat.lt_succ_self _)
    induction t with
    | var i =>
      intro fuel hfuel
      cases fuel with
      | zero => omega
      | succ fuel => simp [isTermCodeBound, encodeTerm, i.2]
    | @func m f ts ih =>
      intro fuel hfuel
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [isTermCodeBound, encodeTerm, Nat.unpair_pair, beq_iff_eq, beq_self_eq_true,
          one_ne_zero, ↓reduceIte, Encodable.encodek, sigArityCode,
          @Encodable.decode₂_encode _ eSig, Option.map_some, Option.getD_some, List.length_ofFn,
          Bool.true_and, List.all_eq_true]
        intro c hc
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        apply ih i
        simp only [encodeTerm] at hfuel
        have hle1 := mem_le_encode_list hc
        have hle2 := le_pair_right (@Encodable.encode _ eSig ⟨m, f⟩)
          (Encodable.encode (List.ofFn fun j : Fin m ↦ encodeTerm eSig (ts j)))
        have hlt3 := lt_pair_one_right
          (Nat.pair (@Encodable.encode _ eSig ⟨m, f⟩)
            (Encodable.encode (List.ofFn fun j : Fin m ↦ encodeTerm eSig (ts j))))
        omega
  · intro h
    rw [← Nat.pair_unpair k]
    generalize k.unpair.1 = n at h ⊢
    generalize k.unpair.2 + 1 = fuel at h
    generalize k.unpair.2 = tC at h ⊢
    induction fuel generalizing tC with
    | zero => simp [isTermCodeBound] at h
    | succ fuel ih =>
      obtain ⟨tag, payload, rfl⟩ : ∃ tag payload, tC = Nat.pair tag payload :=
        ⟨tC.unpair.1, tC.unpair.2, (Nat.pair_unpair tC).symm⟩
      simp only [isTermCodeBound, Nat.unpair_pair, Denumerable.decode_eq_ofNat] at h
      split_ifs at h with h0 h1
      · simp only [decide_eq_true_eq] at h
        simp only [beq_iff_eq] at h0
        subst h0
        exact ⟨n, Term.var ⟨payload, h⟩, rfl⟩
      · set args := Denumerable.ofNat (List ℕ) payload.unpair.2
        dsimp only [sigArityCode] at h
        cases hsym : @Encodable.decode₂ _ eSig payload.unpair.1 with
        | none => simp [hsym] at h
        | some sf =>
          obtain ⟨m, f⟩ := sf
          simp only [hsym, Option.map_some, Option.getD_some, Bool.and_eq_true,
            beq_iff_eq, List.all_eq_true] at h
          obtain ⟨⟨_, hlen⟩, hall⟩ := h
          subst hlen
          have hchildren : ∀ i : Fin args.length,
              ∃ tm : L.Term (Fin n), encodeTerm eSig tm = args[i.1] := by
            intro i
            have hi_mem : args[i.1] ∈ args := List.getElem_mem i.2
            obtain ⟨n', tm, htm⟩ := ih (args[i.1]) (hall _ hi_mem)
            simp only [Nat.pair_eq_pair] at htm
            obtain ⟨rfl, htm2⟩ := htm
            exact ⟨tm, htm2⟩
          choose ts hts using hchildren
          refine ⟨n, Term.func f ts, ?_⟩
          congr 1
          have hsymEnc : @Encodable.encode _ eSig ⟨args.length, f⟩ = payload.unpair.1 :=
            (@Encodable.decode₂_eq_some _ eSig _ _).mp hsym
          have hofFn : (List.ofFn fun i : Fin args.length ↦ encodeTerm eSig (ts i)) = args := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp [hts ⟨i, hi2⟩]
          have hencArgs : Encodable.encode args = payload.unpair.2 :=
            Denumerable.encode_ofNat _
          simp only [encodeTerm, hsymEnc, hofFn, hencArgs, beq_iff_eq.mp h1, Nat.pair_unpair]

theorem validEqCode_iff (eSig : Encodable (Σ k, L.Functions k)) (k : ℕ) :
    ValidEqCode eSig k ↔
      ValidTermCode eSig (Nat.pair k.unpair.1 k.unpair.2.unpair.1) ∧
      ValidTermCode eSig (Nat.pair k.unpair.1 k.unpair.2.unpair.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨n, s, t⟩, rfl⟩
    simp only [encodeFinEq, Nat.unpair_pair]
    exact ⟨⟨n, s, rfl⟩, ⟨n, t, rfl⟩⟩
  · rintro ⟨⟨n₁, s, hs⟩, ⟨n₂, t, ht⟩⟩
    simp only [Nat.pair_eq_pair] at hs ht
    obtain ⟨hn₁, hs⟩ := hs
    obtain ⟨hn₂, ht⟩ := ht
    subst hn₁
    have hn : n₂ = k.unpair.1 := hn₂
    subst hn
    refine ⟨⟨k.unpair.1, s, t⟩, ?_⟩
    simp only [encodeFinEq, hs, ht, Nat.pair_unpair]

private def validStepTable (arityCode : ℕ → ℕ) (q : ℕ × ℕ) (acc : ℕ × List ℕ) : List ℕ :=
  let n := q.1
  let B := q.2
  let prevTbl := acc.2
  (List.range B).map fun tC ↦
    bif tC.unpair.1 == 0 then
      bif decide (tC.unpair.2 < n) then 1 else 0
    else bif tC.unpair.1 == 1 then
      let sym := tC.unpair.2.unpair.1
      let argsEnc := tC.unpair.2.unpair.2
      let args := decodeNatList argsEnc
      let aCode := arityCode sym
      bif aCode != 0 && Encodable.encode args == argsEnc && args.length == aCode - 1 &&
          decide (∀ c ∈ args, prevTbl.getD c 0 = 1) then 1 else 0
    else 0

private theorem primrec_validStepTable {arityCode : ℕ → ℕ} (harity : Primrec arityCode) :
    Primrec₂ (validStepTable arityCode) := by
  have hrng : Primrec fun p : (ℕ × ℕ) × (ℕ × List ℕ) ↦ List.range p.1.2 :=
    Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)
  refine Primrec.list_map hrng ?_
  have hn : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have htbl : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have htC : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.2 := Primrec.snd
  have h0 : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.2.unpair.1 == 0 :=
    Primrec.beq.comp (Primrec.fst.comp <| Primrec.unpair.comp htC) (Primrec.const 0)
  have h0pred : PrimrecPred fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.2.unpair.2 < r.1.1.1 :=
    Primrec.nat_lt.comp (Primrec.snd.comp <| Primrec.unpair.comp htC) hn
  have h0val : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      bif decide (r.2.unpair.2 < r.1.1.1) then (1 : ℕ) else 0 :=
    Primrec.cond (primrec_decide_of_primrecPred h0pred _) (Primrec.const 1) (Primrec.const 0)
  have h1 : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.2.unpair.1 == 1 :=
    Primrec.beq.comp (Primrec.fst.comp <| Primrec.unpair.comp htC) (Primrec.const 1)
  have hsym : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.2.unpair.2.unpair.1 :=
    Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <| Primrec.unpair.comp htC
  have hargsEnc : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦ r.2.unpair.2.unpair.2 :=
    Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp <| Primrec.unpair.comp htC
  have hargs : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      decodeNatList r.2.unpair.2.unpair.2 := primrec_decodeNatList.comp hargsEnc
  have haCode : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      arityCode r.2.unpair.2.unpair.1 := harity.comp hsym
  have hallRel : PrimrecRel fun (c : ℕ) (r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ) ↦
      r.1.2.2.getD c 0 = 1 :=
    Primrec.eq.comp ((Primrec.list_getD 0).comp (htbl.comp Primrec.snd) Primrec.fst)
      (Primrec.const 1)
  have hall : PrimrecPred fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      ∀ c ∈ decodeNatList r.2.unpair.2.unpair.2, r.1.2.2.getD c 0 = 1 :=
    (PrimrecRel.forall_mem_list hallRel).comp hargs Primrec.id
  have hcond1 : Primrec fun r : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ ↦
      let args := decodeNatList r.2.unpair.2.unpair.2
      let aCode := arityCode r.2.unpair.2.unpair.1
      aCode != 0 && Encodable.encode args == r.2.unpair.2.unpair.2 &&
        args.length == aCode - 1 && decide (∀ c ∈ args, r.1.2.2.getD c 0 = 1) :=
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.not.comp (Primrec.beq.comp haCode (Primrec.const 0)))
          (Primrec.beq.comp (Primrec.encode.comp hargs) hargsEnc))
        (Primrec.beq.comp (Primrec.list_length.comp hargs)
          (Primrec.nat_sub.comp haCode (Primrec.const 1))))
      (primrec_decide_of_primrecPred hall _)
  exact Primrec.cond h0 h0val
    (Primrec.cond h1 (Primrec.cond hcond1 (Primrec.const 1) (Primrec.const 0)) (Primrec.const 0))

private def validBuildTable (arityCode : ℕ → ℕ) (q : ℕ × ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => validStepTable arityCode q (k, validBuildTable arityCode q k)

private theorem primrec_validBuildTable {arityCode : ℕ → ℕ} (harity : Primrec arityCode) :
    Primrec₂ (validBuildTable arityCode) :=
  Primrec₂.of_eq (Primrec.nat_rec (Primrec.const []) (primrec_validStepTable harity)) fun q k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => simp [validBuildTable, ih]

private theorem validBuildTable_getD (arityCode : ℕ → ℕ) (n B fuel tC : ℕ) (htC : tC < B) :
    (validBuildTable arityCode (n, B) fuel).getD tC 0 =
      if isTermCodeBound arityCode fuel n tC then 1 else 0 := by
  induction fuel generalizing tC with
  | zero =>
    simp [validBuildTable, isTermCodeBound]
  | succ fuel ih =>
    simp only [List.getD] at ih
    dsimp only [validBuildTable, validStepTable]
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
    simp only [List.getD, List.getElem?_map, List.getElem?_range htC, Option.map_some,
      Option.getD_some, isTermCodeBound]
    by_cases h0 : (tC.unpair.1 == 0) = true
    · simp only [h0, ↓reduceIte]
      by_cases hlt : tC.unpair.2 < n <;> simp [hlt]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (tC.unpair.1 == 1) = true
      · simp only [h1, ↓reduceIte]
        generalize arityCode tC.unpair.2.unpair.1 = ac
        cases ac with
        | zero => simp
        | succ m =>
          have h_ne0 : (m + 1 != 0) = true := by simp
          simp only [h_ne0, Nat.add_sub_cancel]
          set args := Denumerable.ofNat (List ℕ) tC.unpair.2.unpair.2
          have hdec_list : decodeNatList tC.unpair.2.unpair.2 = args := by
            simp [decodeNatList, args]
          have hdec_opt : Encodable.decode (α := List ℕ) tC.unpair.2.unpair.2 = some args := by
            simp [args]
          have henc : Encodable.encode args = tC.unpair.2.unpair.2 :=
            Denumerable.encode_ofNat _
          rw [hdec_list, hdec_opt]
          simp only [henc, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, true_and,
            beq_iff_eq, List.all_eq_true]
          have hall_iff : (∀ c ∈ args,
              ((validBuildTable arityCode (n, B) fuel)[c]?.getD 0 = 1)) ↔
              (∀ c ∈ args, isTermCodeBound arityCode fuel n c = true) := by
            refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
            · have hcB : c < B := by
                have hle1 := mem_le_encode_list hc
                have hle2 := Nat.unpair_right_le tC.unpair.2
                have hle3 := Nat.unpair_right_le tC
                omega
              have hih := ih c hcB
              have hc1 := h c hc
              rw [hih] at hc1
              by_cases hb : isTermCodeBound arityCode fuel n c = true
              · exact hb
              · simp [hb] at hc1
            · have hcB : c < B := by
                have hle1 := mem_le_encode_list hc
                have hle2 := Nat.unpair_right_le tC.unpair.2
                have hle3 := Nat.unpair_right_le tC
                omega
              have hih := ih c hcB
              rw [hih, h c hc]
              simp
          have hcond_iff : (args.length = m ∧ ∀ c ∈ args,
              (validBuildTable arityCode (n, B) fuel)[c]?.getD 0 = 1) ↔
              (args.length = m ∧ ∀ c ∈ args, isTermCodeBound arityCode fuel n c = true) :=
            and_congr_right fun _ ↦ hall_iff
          by_cases hcond : args.length = m ∧ ∀ c ∈ args,
              (validBuildTable arityCode (n, B) fuel)[c]?.getD 0 = 1
          · have hcond' : args.length = m ∧ ∀ c ∈ args,
                isTermCodeBound arityCode fuel n c = true := hcond_iff.mp hcond
            have h1t : (args.length = m ∧ ∀ c ∈ args,
                (validBuildTable arityCode (n, B) fuel)[c]?.getD 0 = 1) = True := eq_true hcond
            have h2t : (args.length = m ∧ ∀ c ∈ args,
                isTermCodeBound arityCode fuel n c = true) = True := eq_true hcond'
            simp only [h1t, h2t, ↓reduceIte]
          · have hcond' : ¬(args.length = m ∧ ∀ c ∈ args,
                isTermCodeBound arityCode fuel n c = true) := mt hcond_iff.mpr hcond
            have h1f : (args.length = m ∧ ∀ c ∈ args,
                (validBuildTable arityCode (n, B) fuel)[c]?.getD 0 = 1) = False :=
              eq_false hcond
            have h2f : (args.length = m ∧ ∀ c ∈ args,
                isTermCodeBound arityCode fuel n c = true) = False := eq_false hcond'
            simp only [h1f, h2f, ↓reduceIte]
      · simp [h1, Bool.false_eq_true]

/-- Bottom-up table evaluation of `isTermCodeBound` for any primitive-recursive `arityCode`. -/
theorem primrec_isTermCodeBound_eval {arityCode : ℕ → ℕ} (harity : Primrec arityCode) :
    Primrec fun k : ℕ ↦ isTermCodeBound arityCode (k.unpair.2 + 1) k.unpair.1 k.unpair.2 := by
  let evalValid : ℕ → ℕ := fun k ↦
    (validBuildTable arityCode (k.unpair.1, k.unpair.2 + 1) (k.unpair.2 + 1)).getD k.unpair.2 0
  have hevalValid : Primrec evalValid :=
    (Primrec.list_getD 0).comp
      ((primrec_validBuildTable harity).comp
        ((Primrec.fst.comp Primrec.unpair).pair
          (Primrec.succ.comp (Primrec.snd.comp Primrec.unpair)))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.unpair)))
      (Primrec.snd.comp Primrec.unpair)
  have heq : (fun k : ℕ ↦ isTermCodeBound arityCode (k.unpair.2 + 1) k.unpair.1 k.unpair.2) =
      (fun k ↦ evalValid k == 1) := by
    funext k
    dsimp only [evalValid]
    rw [validBuildTable_getD arityCode k.unpair.1 (k.unpair.2 + 1) (k.unpair.2 + 1) k.unpair.2
      (Nat.lt_succ_self _)]
    cases isTermCodeBound arityCode (k.unpair.2 + 1) k.unpair.1 k.unpair.2 <;> simp
  rw [heq]
  exact Primrec.beq.comp hevalValid (Primrec.const 1)

/-- When `[Primcodable (Σ k, L.Functions k)]` and `Sigma.fst` is primitive recursive (an effective
signature presentation), `ValidTermCode` is primitive recursive. -/
theorem primrecPred_validTermCode (L : FirstOrder.Language.{u, v})
    [Primcodable (Σ k, L.Functions k)]
    (hfst : Primrec (Sigma.fst : (Σ k, L.Functions k) → ℕ)) :
    PrimrecPred (ValidTermCode (L := L) inferInstance) := by
  have harity : Primrec (sigArityCode (L := L) inferInstance) :=
    Primrec.option_getD.comp
      (Primrec.option_map (Primrec.decode₂ (α := Σ k, L.Functions k))
        (Primrec.succ.comp (hfst.comp Primrec.snd)))
      (Primrec.const 0)
  have hev := primrec_isTermCodeBound_eval harity
  have hbool : PrimrecPred fun k : ℕ ↦
      isTermCodeBound (sigArityCode (L := L) inferInstance) (k.unpair.2 + 1) k.unpair.1 k.unpair.2 =
        true :=
    Primrec.eq.comp hev (Primrec.const true)
  exact hbool.of_eq fun k ↦ (validTermCode_iff_isTermCodeBound _ k).symm

/-- When `[Primcodable (Σ k, L.Functions k)]` and `Sigma.fst` is primitive recursive (an effective
signature presentation), `ValidEqCode` is primitive recursive. -/
theorem primrecPred_validEqCode (L : FirstOrder.Language.{u, v})
    [Primcodable (Σ k, L.Functions k)]
    (hfst : Primrec (Sigma.fst : (Σ k, L.Functions k) → ℕ)) :
    PrimrecPred (ValidEqCode (L := L) inferInstance) := by
  have h1 : PrimrecPred fun k : ℕ ↦
      ValidTermCode (L := L) inferInstance (Nat.pair k.unpair.1 k.unpair.2.unpair.1) :=
    (primrecPred_validTermCode L hfst).comp
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair))
  have h2 : PrimrecPred fun k : ℕ ↦
      ValidTermCode (L := L) inferInstance (Nat.pair k.unpair.1 k.unpair.2.unpair.2) :=
    (primrecPred_validTermCode L hfst).comp
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair))
  refine (h1.and h2).of_eq fun k ↦ ?_
  simp [validEqCode_iff]

end GodelCoding

end Papers.arxiv_2603_27203
