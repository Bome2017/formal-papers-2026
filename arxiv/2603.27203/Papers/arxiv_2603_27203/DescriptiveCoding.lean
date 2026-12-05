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

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.Computability.TuringDegree.SingleOracle.Use.Compactness
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Computability.Join

import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.Computability.SingleOracle.Universal
import TauCeti.SetTheory.Descriptive.PerfectSet
import TauCeti.Topology.Instances.CantorSpace

/-!
# Descriptive Set Theory on Cantor Space and Perfect-Set Cardinality Dichotomy

This module develops the descriptive-set-theoretic coding framework used throughout
`arXiv:2603.27203v2`:

1. **Real-set identification and parity join**: identification of elements `x : ℕ → Bool` of
   Cantor space with subsets `realSet x : Set ℕ`, together with the parity join `realJoin a b`
   corresponding to $A \oplus B = \{2n : n \in A\} \cup \{2n + 1 : n \in B\}$.
2. **Relativized arithmetical hierarchy on Cantor space**: recursive-in-real indexed families
   `IsRecFam a R` defined via `TauCeti.Oracle.Single.Code` relative to `realJoin x a`, closure
   under primitive-recursive reindexing, Boolean connectives, bounded quantifiers, and oracle
   parameter joins, and the inductive lightface pointclasses `IsSigma0Code`, `IsPi0Code`,
   `IsSigma0In`, and `IsPi0In`.
3. **Borel bridge and perfect-set dichotomy (`Fact 2.1`)**: exact equivalence between the
   parameterized arithmetical pointclasses $\Sigma^0_n(a)$ / $\Pi^0_n(a)$ and the finite boldface
   Borel hierarchy `Descriptive.IsBoldfaceSigma0` / `Descriptive.IsBoldfacePi0` on Cantor space
   (`n ≥ 1`), and Souslin's perfect-set cardinality dichotomy (`fact_borel_card_dichotomy`):
   every Borel set in Cantor space (and in any Hausdorff Polish Borel space) has cardinality
   `≤ ℵ₀` or `2 ^ ℵ₀`.

## Main declarations

- `realSet`, `realOfSet`, `realEquivSet`, `realJoin`, `oracleOfReal`: Cantor-space coding of
  subsets of `ℕ` and parity joins.
- `IsRecFam`, `IsSigma0Code`, `IsPi0Code`, `IsSigma0In`, `IsPi0In`: relativized recursive
  families and lightface $\Sigma^0_n(a)$ / $\Pi^0_n(a)$ subsets of `ℕ → Bool`.
- `isSigma0In_imp_isBoldfaceSigma0`, `isPi0In_imp_isBoldfacePi0`,
  `isBoldfaceSigma0_iff_exists_isSigma0In`, `isBoldfacePi0_iff_exists_isPi0In`: equivalence
  between boldface Borel levels and relativized arithmetical levels on `ℕ → Bool`.
- `fact_borel_card_dichotomy`, `fact_borel_card_dichotomy_space`: cardinality dichotomy
  `#s ≤ ℵ₀ ∨ #s = 2 ^ ℵ₀` for Borel sets (`Fact 2.1`).

## Source correspondence

- `main.tex` (Section 2.1, lines 283–292, and Section 3, lines
  335–338):
  - `\label{fact Borel}`: `fact_borel_card_dichotomy`, `fact_borel_card_dichotomy_space`.
-/

public section

open Set Function Filter Topology Cardinal PaperLib
open scoped Computability

namespace Papers.arxiv_2603_27203

/-! ### Cantor-space coding of subsets of `ℕ` and parity join -/

section CantorCoding

/-- The subset `{n : ℕ | x n = true}` of `ℕ` coded by an element `x : ℕ → Bool` of Cantor
space. -/
def realSet (x : ℕ → Bool) : Set ℕ := {n : ℕ | x n = true}

/-- Definitional unfolding of `realSet`. -/
lemma realSet_def (x : ℕ → Bool) : realSet x = {n : ℕ | x n = true} := by rfl

/-- Membership in `realSet x` is equivalent to `x n = true`. -/
@[simp, grind =]
lemma mem_realSet_iff {x : ℕ → Bool} {n : ℕ} : n ∈ realSet x ↔ x n = true := Iff.rfl

/-- `realSet` is injective on Cantor space `ℕ → Bool`. -/
theorem realSet_injective : Function.Injective realSet := by
  intro x y h
  funext n
  have hn : n ∈ realSet x ↔ n ∈ realSet y := by rw [h]
  simp only [mem_realSet_iff] at hn
  cases hx : x n <;> cases hy : y n <;> simp_all

/-- The characteristic sequence `ℕ → Bool` of a subset `A : Set ℕ`. -/
noncomputable def realOfSet (A : Set ℕ) : ℕ → Bool := by
  classical
  exact fun n ↦ decide (n ∈ A)

/-- Definitional unfolding of `realOfSet`. -/
lemma realOfSet_def (A : Set ℕ) :
    realOfSet A = @fun n ↦ @decide (n ∈ A) (Classical.propDecidable (n ∈ A)) := by rfl

/-- Evaluating `realOfSet A` at `n` yields `true` iff `n ∈ A`. -/
@[simp, grind =]
lemma realOfSet_apply_eq_true (A : Set ℕ) (n : ℕ) : realOfSet A n = true ↔ n ∈ A := by
  classical
  simp [realOfSet]

/-- Evaluating `realOfSet A` at `n` yields `false` iff `n ∉ A`. -/
@[simp, grind =]
lemma realOfSet_apply_eq_false (A : Set ℕ) (n : ℕ) : realOfSet A n = false ↔ n ∉ A := by
  classical
  simp [realOfSet]

/-- `realSet (realOfSet A) = A` for every `A : Set ℕ`. -/
@[simp]
theorem realSet_realOfSet (A : Set ℕ) : realSet (realOfSet A) = A := by
  ext n; simp

/-- `realOfSet (realSet x) = x` for every `x : ℕ → Bool`. -/
@[simp]
theorem realOfSet_realSet (x : ℕ → Bool) : realOfSet (realSet x) = x := by
  ext n
  cases hx : x n <;> simp [hx]

/-- Canonical bijection between Cantor space `ℕ → Bool` and `Set ℕ`. -/
noncomputable def realEquivSet : (ℕ → Bool) ≃ Set ℕ where
  toFun := realSet
  invFun := realOfSet
  left_inv := realOfSet_realSet
  right_inv := realSet_realOfSet

@[simp]
lemma realEquivSet_apply (x : ℕ → Bool) : realEquivSet x = realSet x := by rfl

@[simp]
lemma realEquivSet_symm_apply (A : Set ℕ) : realEquivSet.symm A = realOfSet A := by rfl

/-- The parity join `a ⊕ b` in Cantor space `ℕ → Bool`: `a` occupies even coordinates and `b`
occupies odd coordinates. -/
def realJoin (a b : ℕ → Bool) : ℕ → Bool :=
  fun k ↦ if k % 2 = 0 then a (k / 2) else b (k / 2)

/-- Definitional unfolding of `realJoin`. -/
lemma realJoin_def (a b : ℕ → Bool) :
    realJoin a b = fun k ↦ if k % 2 = 0 then a (k / 2) else b (k / 2) := by rfl

/-- On even indices `2 * n`, `realJoin a b` returns `a n`. -/
@[simp, grind =]
lemma realJoin_two_mul (a b : ℕ → Bool) (n : ℕ) : realJoin a b (2 * n) = a n := by
  simp [realJoin]

/-- On odd indices `2 * n + 1`, `realJoin a b` returns `b n`. -/
@[simp, grind =]
lemma realJoin_two_mul_add_one (a b : ℕ → Bool) (n : ℕ) : realJoin a b (2 * n + 1) = b n := by
  simp [realJoin, Nat.mul_add_div]

/-- `realJoin` corresponds under `realSet` to `Set.join`. -/
theorem realSet_realJoin (a b : ℕ → Bool) :
    realSet (realJoin a b) = (realSet a).join (realSet b) := by
  ext k
  simp only [mem_realSet_iff, realJoin, Set.mem_join]
  split_ifs with hk
  · exact ⟨fun h ↦ Or.inl ⟨hk, h⟩, by rintro (⟨_, h⟩ | ⟨hk', _⟩); exacts [h, by omega]⟩
  · have hk1 : k % 2 = 1 := by omega
    exact ⟨fun h ↦ Or.inr ⟨hk1, h⟩, by rintro (⟨hk', _⟩ | ⟨_, h⟩); exacts [by omega, h]⟩

/-- `realJoin` is jointly continuous on `(ℕ → Bool) × (ℕ → Bool)`. -/
theorem continuous_realJoin :
    Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ realJoin p.1 p.2) := by
  refine continuous_pi fun k ↦ ?_
  dsimp only [realJoin]
  split_ifs
  · exact (continuous_apply (k / 2)).comp continuous_fst
  · exact (continuous_apply (k / 2)).comp continuous_snd

/-- Continuous section `x ↦ realJoin x a` on Cantor space for a fixed parameter `a`. -/
theorem continuous_realJoin_left (a : ℕ → Bool) :
    Continuous (fun x : ℕ → Bool ↦ realJoin x a) :=
  continuous_realJoin.comp (continuous_id.prodMk continuous_const)

/-- Embedding of Cantor space `ℕ → Bool` into Baire space `ℕ → ℕ` via `false ↦ 0, true ↦ 1`. -/
def oracleOfReal (y : ℕ → Bool) : ℕ → ℕ :=
  fun k ↦ if y k then 1 else 0

/-- Definitional unfolding of `oracleOfReal`. -/
lemma oracleOfReal_def (y : ℕ → Bool) :
    oracleOfReal y = fun k ↦ if y k then 1 else 0 := by rfl

@[simp, grind =]
lemma oracleOfReal_apply_true {y : ℕ → Bool} {k : ℕ} (h : y k = true) :
    oracleOfReal y k = 1 := by
  simp [oracleOfReal, h]

@[simp, grind =]
lemma oracleOfReal_apply_false {y : ℕ → Bool} {k : ℕ} (h : y k = false) :
    oracleOfReal y k = 0 := by
  simp [oracleOfReal, h]

/-- `oracleOfReal : (ℕ → Bool) → (ℕ → ℕ)` is continuous. -/
theorem continuous_oracleOfReal : Continuous oracleOfReal :=
  continuous_pi fun k ↦ by
    have hfun : (fun y : ℕ → Bool ↦ oracleOfReal y k) =
        (fun b : Bool ↦ if b then (1 : ℕ) else 0) ∘ (fun y : ℕ → Bool ↦ y k) := rfl
    rw [hfun]
    exact continuous_of_discreteTopology.comp (continuous_apply k)

end CantorCoding

/-! ### Recursive-in-real families and relativized arithmetical hierarchy -/

section RelativizedHierarchy

open TauCeti.Oracle.Single

/-- A `ℕ`-indexed family `R : ℕ → Set (ℕ → Bool)` is recursive in parameter `a : ℕ → Bool` if a
single oracle program `c : TauCeti.Oracle.Single.Code` decides `x ∈ R m` uniformly for all
`x : ℕ → Bool` and `m : ℕ` using the joined oracle `oracleOfReal (realJoin x a)`. -/
def IsRecFam (a : ℕ → Bool) (R : ℕ → Set (ℕ → Bool)) : Prop :=
  ∃ c : Code, ∀ (x : ℕ → Bool) (m : ℕ),
    (∃ b : Bool, (if b then 1 else 0) ∈ Code.eval (oracleOfReal (realJoin x a) : ℕ →. ℕ) c m) ∧
    (x ∈ R m ↔ 1 ∈ Code.eval (oracleOfReal (realJoin x a) : ℕ →. ℕ) c m)

/-- Definitional unfolding of `IsRecFam`. -/
lemma isRecFam_def (a : ℕ → Bool) (R : ℕ → Set (ℕ → Bool)) :
    IsRecFam a R =
      ∃ c : Code, ∀ (x : ℕ → Bool) (m : ℕ),
        (∃ b : Bool, (if b then 1 else 0) ∈
          Code.eval (oracleOfReal (realJoin x a) : ℕ →. ℕ) c m) ∧
        (x ∈ R m ↔ 1 ∈ Code.eval (oracleOfReal (realJoin x a) : ℕ →. ℕ) c m) := by rfl

private lemma eval_total_code_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ c : Code, ∀ (O : ℕ → ℕ) (n : ℕ), Code.eval (O : ℕ →. ℕ) c n = Part.some (f n) := by
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec hf.to_comp.partrec
  exact ⟨c, fun O n ↦ by simp [hc]⟩

private lemma eval_comp_some {O : ℕ → ℕ} {c₁ c₂ : Code} {n v : ℕ}
    (h₂ : Code.eval (O : ℕ →. ℕ) c₂ n = Part.some v) :
    Code.eval (O : ℕ →. ℕ) (Code.comp c₁ c₂) n = Code.eval (O : ℕ →. ℕ) c₁ v := by
  rw [Code.eval_comp, h₂]
  exact Part.bind_some v (Code.eval (O : ℕ →. ℕ) c₁)

private lemma eval_pair_some {O : ℕ → ℕ} {c₁ c₂ : Code} {n v₁ v₂ : ℕ}
    (h₁ : Code.eval (O : ℕ →. ℕ) c₁ n = Part.some v₁)
    (h₂ : Code.eval (O : ℕ →. ℕ) c₂ n = Part.some v₂) :
    Code.eval (O : ℕ →. ℕ) (Code.pair c₁ c₂) n = Part.some (Nat.pair v₁ v₂) := by
  rw [Code.eval_pair, h₁, h₂]
  simp [Seq.seq]

private lemma eval_oracle_nat (O : ℕ → ℕ) (k : ℕ) :
    Code.eval (O : ℕ →. ℕ) Code.oracle k = Part.some (O k) := by
  rw [Code.eval_oracle]
  rfl

private lemma not_mem_iff_zero_mem_of_bool_eval {O : ℕ →. ℕ} {c : Code} {m : ℕ}
    (htot : ∃ b : Bool, (if b then 1 else 0) ∈ Code.eval O c m) :
    1 ∉ Code.eval O c m ↔ 0 ∈ Code.eval O c m := by
  obtain ⟨b, hb⟩ := htot
  cases b with
  | true =>
    simp only [↓reduceIte] at hb
    refine ⟨fun h1 ↦ (h1 hb).elim, fun h0 ↦ ?_⟩
    have heq := Part.mem_unique h0 hb
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    refine ⟨fun _ ↦ hb, fun _ h1 ↦ ?_⟩
    have heq := Part.mem_unique hb h1
    omega

/-- Every member of a recursive-in-`a` family `R` is clopen in Cantor space `ℕ → Bool`. -/
theorem IsRecFam.isClopen {a : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)} (hR : IsRecFam a R) (m : ℕ) :
    IsClopen (R m) := by
  obtain ⟨c, hc⟩ := hR
  let embed : (ℕ → Bool) → (ℕ → ℕ) := fun x ↦ oracleOfReal (realJoin x a)
  have hembed : Continuous embed := continuous_oracleOfReal.comp (continuous_realJoin_left a)
  have h1 : R m = embed ⁻¹' {O : ℕ → ℕ | 1 ∈ Code.eval (O : ℕ →. ℕ) c m} := by
    ext x; exact (hc x m).2
  have h0 : (R m)ᶜ = embed ⁻¹' {O : ℕ → ℕ | 0 ∈ Code.eval (O : ℕ →. ℕ) c m} := by
    ext x
    simp only [mem_compl_iff, (hc x m).2, mem_preimage, Set.mem_ofPred_eq]
    exact not_mem_iff_zero_mem_of_bool_eval (hc x m).1
  refine ⟨isOpen_compl_iff.mp ?_, ?_⟩
  · rw [h0]; exact (PaperLib.Oracle.Single.Code.isOpen_mem_eval c m 0).preimage hembed
  · rw [h1]; exact (PaperLib.Oracle.Single.Code.isOpen_mem_eval c m 1).preimage hembed

/-- Any primitive-recursive predicate on `ℕ` defines a recursive-in-`a` constant family. -/
theorem isRecFam_of_primrecPred (a : ℕ → Bool) {Q : ℕ → Prop} (hQ : PrimrecPred Q) :
    IsRecFam a (fun m ↦ Set.ofPred fun _ : ℕ → Bool ↦ Q m) := by
  obtain ⟨inst, hf⟩ := hQ
  let : DecidablePred Q := inst
  obtain ⟨c, hc⟩ := eval_total_code_of_primrec (Primrec.cond hf (Primrec.const 1) (Primrec.const 0))
  refine ⟨c, fun _ m ↦ ⟨⟨decide (Q m), ?_⟩, ?_⟩⟩
  · rw [hc]; cases decide (Q m) <;> simp
  · rw [hc]
    simp only [Set.mem_ofPred_eq]
    by_cases hQm : Q m <;> simp [hQm]

/-- Precomposing the index of a recursive-in-`a` family with a primitive-recursive map preserves
recursiveness in `a`. -/
theorem IsRecFam.comp_primrec {a : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)} (hR : IsRecFam a R)
    {g : ℕ → ℕ} (hg : Primrec g) : IsRecFam a (fun m ↦ R (g m)) := by
  obtain ⟨c, hc⟩ := hR
  obtain ⟨cg, hcg⟩ := eval_total_code_of_primrec hg
  refine ⟨Code.comp c cg, fun x m ↦ ?_⟩
  rw [eval_comp_some (hcg _ m)]
  exact hc x (g m)

/-- Querying coordinate `g m` of the input real `x` is recursive in `a` for primitive-recursive `g`.
-/
theorem isRecFam_query_left (a : ℕ → Bool) {g : ℕ → ℕ} (hg : Primrec g) :
    IsRecFam a (fun m ↦ {x : ℕ → Bool | x (g m) = true}) := by
  obtain ⟨cg, hcg⟩ := eval_total_code_of_primrec (Primrec.nat_mul.comp (Primrec.const 2) hg)
  refine ⟨Code.comp Code.oracle cg, fun x m ↦ ?_⟩
  rw [eval_comp_some (hcg _ m), eval_oracle_nat]
  simp only [oracleOfReal, realJoin_two_mul, Set.mem_ofPred_eq]
  refine ⟨⟨x (g m), ?_⟩, ?_⟩
  · cases x (g m) <;> simp
  · cases x (g m) <;> simp

/-- Querying coordinate `g m` of the parameter real `a` is recursive in `a` for primitive-recursive
`g`. -/
theorem isRecFam_query_right (a : ℕ → Bool) {g : ℕ → ℕ} (hg : Primrec g) :
    IsRecFam a (fun m ↦ Set.ofPred fun _ : ℕ → Bool ↦ a (g m) = true) := by
  obtain ⟨cg, hcg⟩ := eval_total_code_of_primrec
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hg))
  refine ⟨Code.comp Code.oracle cg, fun _ m ↦ ?_⟩
  rw [eval_comp_some (hcg _ m), eval_oracle_nat]
  simp only [Nat.succ_eq_add_one, oracleOfReal, realJoin_two_mul_add_one, Set.mem_ofPred_eq]
  refine ⟨⟨a (g m), ?_⟩, ?_⟩
  · cases a (g m) <;> simp
  · cases a (g m) <;> simp

/-- Pointwise complementation preserves `IsRecFam a`. -/
theorem IsRecFam.compl {a : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)} (hR : IsRecFam a R) :
    IsRecFam a (fun m ↦ (R m)ᶜ) := by
  obtain ⟨c, hc⟩ := hR
  obtain ⟨cnot, hcnot⟩ := eval_total_code_of_primrec (Primrec.nat_sub.comp (Primrec.const 1) .id)
  refine ⟨Code.comp cnot c, fun x m ↦ ?_⟩
  obtain ⟨⟨b, hb⟩, hiff⟩ := hc x m
  have hcb : Code.eval (oracleOfReal (realJoin x a) : ℕ →. ℕ) c m =
      Part.some (if b then 1 else 0) := Part.eq_some_iff.mpr hb
  rw [eval_comp_some hcb, hcnot, mem_compl_iff, hiff, hcb]
  refine ⟨⟨!b, by cases b <;> simp⟩, ?_⟩
  cases b <;> simp

/-- Pointwise intersection preserves `IsRecFam a`. -/
theorem IsRecFam.inter {a : ℕ → Bool} {R₁ R₂ : ℕ → Set (ℕ → Bool)}
    (h₁ : IsRecFam a R₁) (h₂ : IsRecFam a R₂) :
    IsRecFam a (fun m ↦ R₁ m ∩ R₂ m) := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  obtain ⟨cmul, hcmul⟩ := eval_total_code_of_primrec
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
  refine ⟨Code.comp cmul (Code.pair c₁ c₂), fun x m ↦ ?_⟩
  obtain ⟨⟨b₁, hb₁⟩, hiff₁⟩ := hc₁ x m
  obtain ⟨⟨b₂, hb₂⟩, hiff₂⟩ := hc₂ x m
  have hc1b : Code.eval (oracleOfReal (realJoin x a) : ℕ →. ℕ) c₁ m =
      Part.some (if b₁ then 1 else 0) := Part.eq_some_iff.mpr hb₁
  have hc2b : Code.eval (oracleOfReal (realJoin x a) : ℕ →. ℕ) c₂ m =
      Part.some (if b₂ then 1 else 0) := Part.eq_some_iff.mpr hb₂
  rw [eval_comp_some (eval_pair_some hc1b hc2b), hcmul, mem_inter_iff, hiff₁, hiff₂, hc1b, hc2b]
  simp only [Nat.unpair_pair]
  refine ⟨⟨b₁ && b₂, by cases b₁ <;> cases b₂ <;> simp⟩, ?_⟩
  cases b₁ <;> cases b₂ <;> simp

/-- Pointwise union preserves `IsRecFam a`. -/
theorem IsRecFam.union {a : ℕ → Bool} {R₁ R₂ : ℕ → Set (ℕ → Bool)}
    (h₁ : IsRecFam a R₁) (h₂ : IsRecFam a R₂) :
    IsRecFam a (fun m ↦ R₁ m ∪ R₂ m) := by
  have heq : (fun m ↦ R₁ m ∪ R₂ m) = (fun m ↦ ((R₁ m)ᶜ ∩ (R₂ m)ᶜ)ᶜ) := by
    funext m; ext x; simp [or_iff_not_and_not]
  rw [heq]
  exact (h₁.compl.inter h₂.compl).compl

/-- Pointwise implication `(R₁ m)ᶜ ∪ R₂ m` preserves `IsRecFam a`. -/
theorem IsRecFam.himp {a : ℕ → Bool} {R₁ R₂ : ℕ → Set (ℕ → Bool)}
    (h₁ : IsRecFam a R₁) (h₂ : IsRecFam a R₂) :
    IsRecFam a (fun m ↦ (R₁ m)ᶜ ∪ R₂ m) :=
  h₁.compl.union h₂

/-- Bounded universal quantification `⋂ j < b m, R (Nat.pair m j)` preserves `IsRecFam a` when
`b : ℕ → ℕ` is primitive recursive. -/
theorem IsRecFam.ball_lt {a : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)} (hR : IsRecFam a R)
    {b : ℕ → ℕ} (hb : Primrec b) :
    IsRecFam a (fun m ↦ ⋂ j < b m, R (Nat.pair m j)) := by
  obtain ⟨c, hc⟩ := hR
  obtain ⟨cf, hcf⟩ := eval_total_code_of_primrec (Primrec.const 1)
  have hfst_snd : Primrec fun n : ℕ ↦ n.unpair.2.unpair.1 :=
    Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair
  have hsnd_snd : Primrec fun n : ℕ ↦ n.unpair.2.unpair.2 :=
    Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair
  obtain ⟨cmj, hcmj⟩ := eval_total_code_of_primrec
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair) hfst_snd)
  obtain ⟨cacc, hcacc⟩ := eval_total_code_of_primrec hsnd_snd
  obtain ⟨cmul, hcmul⟩ := eval_total_code_of_primrec
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
  obtain ⟨cmb, hcmb⟩ := eval_total_code_of_primrec (Primrec₂.natPair.comp .id hb)
  let cg : Code := Code.comp cmul (Code.pair (Code.comp c cmj) cacc)
  let cprec : Code := Code.prec cf cg
  refine ⟨Code.comp cprec cmb, fun x m ↦ ?_⟩
  let O0 : ℕ → ℕ := oracleOfReal (realJoin x a)
  have hstep : ∀ k : ℕ, ∃ bk : Bool,
      ((if bk then 1 else 0) ∈ Code.eval (O0 : ℕ →. ℕ) cprec (Nat.pair m k)) ∧
      ((∀ j < k, x ∈ R (Nat.pair m j)) ↔ 1 ∈ Code.eval (O0 : ℕ →. ℕ) cprec (Nat.pair m k)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨true, ?_, ?_⟩
      · simp [cprec, Code.eval_prec_zero, hcf]
      · simp [cprec, Code.eval_prec_zero, hcf]
    | succ k ih =>
      obtain ⟨bk, hbk, hiffk⟩ := ih
      obtain ⟨⟨bj, hbj⟩, hiffj⟩ := hc x (Nat.pair m k)
      have hcbk : Code.eval (O0 : ℕ →. ℕ) cprec (Nat.pair m k) =
          Part.some (if bk then 1 else 0) := Part.eq_some_iff.mpr hbk
      have hcbj : Code.eval (O0 : ℕ →. ℕ) c (Nat.pair m k) =
          Part.some (if bj then 1 else 0) := Part.eq_some_iff.mpr hbj
      have hcg : Code.eval (O0 : ℕ →. ℕ) cg (Nat.pair m (Nat.pair k (if bk then 1 else 0))) =
          Part.some ((if bj then 1 else 0) * (if bk then 1 else 0)) := by
        dsimp only [cg]
        have h1 : Code.eval (O0 : ℕ →. ℕ) (Code.comp c cmj)
            (Nat.pair m (Nat.pair k (if bk then 1 else 0))) =
            Part.some (if bj then 1 else 0) := by
          rw [eval_comp_some (hcmj O0 _)]
          simpa using hcbj
        rw [eval_comp_some (eval_pair_some h1 (hcacc O0 _)), hcmul]
        simp
      have heval_succ : Code.eval (O0 : ℕ →. ℕ) cprec (Nat.pair m (k + 1)) =
          Part.some ((if bj then 1 else 0) * (if bk then 1 else 0)) := by
        simp only [cprec, Code.eval_prec_succ, hcbk]
        exact (Part.bind_some (if bk then 1 else 0)
          (fun i ↦ Code.eval (O0 : ℕ →. ℕ) cg (Nat.pair m (Nat.pair k i)))).trans hcg
      rw [heval_succ]
      refine ⟨bj && bk, by cases bj <;> cases bk <;> simp, ?_⟩
      have hforall : (∀ j < k + 1, x ∈ R (Nat.pair m j)) ↔
          (∀ j < k, x ∈ R (Nat.pair m j)) ∧ x ∈ R (Nat.pair m k) := by
        refine ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩,
          fun ⟨hk, hlast⟩ j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hk j hlt
        · exact hlast
      rw [hforall, hiffk, hiffj, hcbk, hcbj]
      cases bj <;> cases bk <;> simp
  rw [eval_comp_some (hcmb O0 m)]
  simp only [id_eq]
  obtain ⟨bm, hbm, hiffm⟩ := hstep (b m)
  refine ⟨⟨bm, hbm⟩, ?_⟩
  simpa only [mem_iInter] using hiffm

/-- Bounded existential quantification `⋃ j < b m, R (Nat.pair m j)` preserves `IsRecFam a` when
`b : ℕ → ℕ` is primitive recursive. -/
theorem IsRecFam.bex_lt {a : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)} (hR : IsRecFam a R)
    {b : ℕ → ℕ} (hb : Primrec b) :
    IsRecFam a (fun m ↦ ⋃ j < b m, R (Nat.pair m j)) := by
  have heq : (fun m ↦ ⋃ j < b m, R (Nat.pair m j)) =
      (fun m ↦ (⋂ j < b m, (R (Nat.pair m j))ᶜ)ᶜ) := by
    funext m; ext x; simp
  rw [heq]
  exact (hR.compl.ball_lt hb).compl

private def remapOracle (cIdx : Code) : Code → Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => .comp .oracle cIdx
  | .pair cf cg => .pair (remapOracle cIdx cf) (remapOracle cIdx cg)
  | .comp cf cg => .comp (remapOracle cIdx cf) (remapOracle cIdx cg)
  | .prec cf cg => .prec (remapOracle cIdx cf) (remapOracle cIdx cg)
  | .rfind' cf => .rfind' (remapOracle cIdx cf)

private theorem eval_remapOracle {idx : ℕ → ℕ} {cIdx : Code}
    (hcIdx : ∀ (O : ℕ → ℕ) (k : ℕ), Code.eval (O : ℕ →. ℕ) cIdx k = Part.some (idx k))
    {O₁ O₂ : ℕ → ℕ} (hO : ∀ k, O₂ (idx k) = O₁ k) (c : Code) :
    Code.eval (O₂ : ℕ →. ℕ) (remapOracle cIdx c) = Code.eval (O₁ : ℕ →. ℕ) c := by
  induction c with
  | zero =>
    funext k
    simp [remapOracle, Code.eval_zero]
  | succ =>
    funext k
    simp [remapOracle, Code.eval_succ]
  | left =>
    funext k
    simp [remapOracle, Code.eval_left]
  | right =>
    funext k
    simp [remapOracle, Code.eval_right]
  | oracle =>
    funext k
    rw [remapOracle, eval_comp_some (hcIdx O₂ k), eval_oracle_nat, eval_oracle_nat, hO k]
  | pair cf cg ihf ihg =>
    funext k
    simp only [remapOracle, Code.eval_pair, ihf, ihg]
  | comp cf cg ihf ihg =>
    funext k
    simp only [remapOracle, Code.eval_comp, ihf, ihg]
  | prec cf cg ihf ihg =>
    funext k
    have hpair : ∀ p : ℕ,
        Code.eval (O₂ : ℕ →. ℕ) (remapOracle cIdx (Code.prec cf cg)) p =
        Code.eval (O₁ : ℕ →. ℕ) (Code.prec cf cg) p := by
      intro p
      rw [← Nat.pair_unpair p]
      generalize p.unpair.1 = a
      generalize p.unpair.2 = n
      induction n with
      | zero =>
        simp only [remapOracle, Code.eval_prec_zero, ihf]
      | succ n ihn =>
        simp only [remapOracle] at ihn ⊢
        simp only [Code.eval_prec_succ]
        rw [ihn, ihg]
    exact hpair k
  | rfind' cf ihf =>
    funext k
    have hpair : ∀ p : ℕ,
        Code.eval (O₂ : ℕ →. ℕ) (remapOracle cIdx (Code.rfind' cf)) p =
        Code.eval (O₁ : ℕ →. ℕ) (Code.rfind' cf) p := by
      intro p
      rw [← Nat.pair_unpair p]
      simp only [remapOracle, Code.eval_rfind', ihf]
    exact hpair k

/-- Reindexing the oracle parameter `a` along a primitive-recursive address map `idx : ℕ → ℕ`
preserves `IsRecFam`. -/
theorem IsRecFam.reparam_oracle {a₁ a₂ : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)} (hR : IsRecFam a₁ R)
    {idx : ℕ → ℕ} (hidx : Primrec idx)
    (hagree : ∀ (x : ℕ → Bool) (k : ℕ), realJoin x a₂ (idx k) = realJoin x a₁ k) :
    IsRecFam a₂ R := by
  obtain ⟨c, hc⟩ := hR
  obtain ⟨cIdx, hcIdx⟩ := eval_total_code_of_primrec hidx
  refine ⟨remapOracle cIdx c, fun x m ↦ ?_⟩
  rw [eval_remapOracle (O₁ := oracleOfReal (realJoin x a₁)) (O₂ := oracleOfReal (realJoin x a₂))
    hcIdx (fun k ↦ by simp [oracleOfReal, hagree x k]) c]
  exact hc x m

/-- Weakening parameter `a` to `realJoin a b` preserves `IsRecFam`. -/
theorem IsRecFam.join_left {a b : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)} (hR : IsRecFam a R) :
    IsRecFam (realJoin a b) R := by
  let idx : ℕ → ℕ := fun k ↦ if k % 2 = 0 then k else 2 * (2 * (k / 2)) + 1
  have hidx : Primrec idx :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (Primrec.const 2)) (Primrec.const 0))
      .id
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_div.comp .id (Primrec.const 2)))))
  refine hR.reparam_oracle hidx fun x k ↦ ?_
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · simp [idx]
  · simp [idx, Nat.mul_add_div]

/-- Weakening parameter `b` to `realJoin a b` preserves `IsRecFam`. -/
theorem IsRecFam.join_right {a b : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)} (hR : IsRecFam b R) :
    IsRecFam (realJoin a b) R := by
  let idx : ℕ → ℕ := fun k ↦ if k % 2 = 0 then k else 2 * (2 * (k / 2) + 1) + 1
  have hidx : Primrec idx :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (Primrec.const 2)) (Primrec.const 0))
      .id
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_div.comp .id (Primrec.const 2))))))
  refine hR.reparam_oracle hidx fun x k ↦ ?_
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · simp [idx]
  · simp [idx, Nat.mul_add_div]

/-- Course-of-values oracle recursion: if membership `x ∈ R m` is computed by a primitive-recursive
step function from `m`, the list of `0/1` truth values for `j < m`, one bit of `x`, and one bit
of `a` at primitive-recursive addresses, then `IsRecFam a R`. -/
theorem isRecFam_course_of_values (a : ℕ → Bool) (R : ℕ → Set (ℕ → Bool))
    {qAddrX qAddrA : ℕ → List ℕ → ℕ}
    (hqX : Primrec₂ qAddrX) (hqA : Primrec₂ qAddrA)
    {step : ℕ → List ℕ → Bool → Bool → Bool}
    (hstep : Primrec fun p : ((ℕ × List ℕ) × Bool) × Bool ↦
      step p.1.1.1 p.1.1.2 p.1.2 p.2)
    (hrec : ∀ (x : ℕ → Bool) (m : ℕ),
      let prev := (List.range m).map fun j ↦ by
        classical
        exact if x ∈ R j then (1 : ℕ) else 0
      x ∈ R m ↔ step m prev (x (qAddrX m prev)) (a (qAddrA m prev)) = true) :
    IsRecFam a R := by
  classical
  let decList : ℕ → List ℕ := fun e ↦ (Encodable.decode (α := List ℕ) e).getD []
  have hdec : Primrec decList :=
    (Primrec.option_getD).comp (Primrec.decode (α := List ℕ)) (Primrec.const [])
  have hqk : Primrec fun q : ℕ ↦ q.unpair.2.unpair.1 :=
    Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair
  have hqprev : Primrec fun q : ℕ ↦ decList q.unpair.2.unpair.2 :=
    hdec.comp <| Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair
  obtain ⟨cid, hcid⟩ := eval_total_code_of_primrec Primrec.id
  obtain ⟨cf, hcf⟩ := eval_total_code_of_primrec
    (Primrec.const (Encodable.encode ([] : List ℕ)))
  obtain ⟨cx, hcx⟩ := eval_total_code_of_primrec
    (Primrec.nat_mul.comp (Primrec.const 2) (hqX.comp hqk hqprev))
  obtain ⟨ca, hca⟩ := eval_total_code_of_primrec
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (hqA.comp hqk hqprev)))
  let combFn : ℕ → ℕ := fun p ↦
    let q := p.unpair.1
    let xAns := p.unpair.2.unpair.1
    let aAns := p.unpair.2.unpair.2
    let k := q.unpair.2.unpair.1
    let prev := decList q.unpair.2.unpair.2
    let b := step k prev (xAns == 1) (aAns == 1)
    Encodable.encode (prev ++ [if b then (1 : ℕ) else 0])
  have hcombFn : Primrec combFn := by
    have hxAns : Primrec fun p : ℕ ↦ (p.unpair.2.unpair.1 == 1) :=
      Primrec.beq.comp
        (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
        (Primrec.const 1)
    have haAns : Primrec fun p : ℕ ↦ (p.unpair.2.unpair.2 == 1) :=
      Primrec.beq.comp
        (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
        (Primrec.const 1)
    have hb : Primrec fun p : ℕ ↦
        step p.unpair.1.unpair.2.unpair.1 (decList p.unpair.1.unpair.2.unpair.2)
          (p.unpair.2.unpair.1 == 1) (p.unpair.2.unpair.2 == 1) :=
      hstep.comp (((hqk.comp (Primrec.fst.comp Primrec.unpair)).pair
        (hqprev.comp (Primrec.fst.comp Primrec.unpair))).pair hxAns |>.pair haAns)
    have hbit : Primrec fun p : ℕ ↦
        if step p.unpair.1.unpair.2.unpair.1 (decList p.unpair.1.unpair.2.unpair.2)
          (p.unpair.2.unpair.1 == 1) (p.unpair.2.unpair.2 == 1) then (1 : ℕ) else 0 :=
      (Primrec.cond hb (Primrec.const 1) (Primrec.const 0)).of_eq fun p ↦ by simp
    exact Primrec.encode.comp (Primrec.list_concat.comp
      (hqprev.comp (Primrec.fst.comp Primrec.unpair)) hbit)
  obtain ⟨ccomb, hccomb⟩ := eval_total_code_of_primrec hcombFn
  let cg : Code := Code.comp ccomb
    (Code.pair cid (Code.pair (Code.comp Code.oracle cx) (Code.comp Code.oracle ca)))
  let cprec : Code := Code.prec cf cg
  obtain ⟨c0m, hc0m⟩ := eval_total_code_of_primrec
    (Primrec₂.natPair.comp (Primrec.const 0) (Primrec.succ.comp .id))
  obtain ⟨cget, hcget⟩ := eval_total_code_of_primrec
    ((Primrec.list_getD (0 : ℕ)).comp (hdec.comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.fst.comp Primrec.unpair))
  refine ⟨Code.comp cget (Code.pair cid (Code.comp cprec c0m)), fun x m ↦ ?_⟩
  let O0 : ℕ → ℕ := oracleOfReal (realJoin x a)
  let prefixList : ℕ → List ℕ := fun k ↦ (List.range k).map fun j ↦ if x ∈ R j then 1 else 0
  have htbl : ∀ k : ℕ, Code.eval (O0 : ℕ →. ℕ) cprec (Nat.pair 0 k) =
      Part.some (Encodable.encode (prefixList k)) := by
    intro k
    induction k with
    | zero =>
      simp [cprec, Code.eval_prec_zero, hcf, prefixList]
    | succ k ih =>
      have hdec_eq : decList (Encodable.encode (prefixList k)) = prefixList k := by
        simp [decList]
      have hx_eval : Code.eval (O0 : ℕ →. ℕ) (Code.comp Code.oracle cx)
          (Nat.pair 0 (Nat.pair k (Encodable.encode (prefixList k)))) =
          Part.some (if x (qAddrX k (prefixList k)) then 1 else 0) := by
        rw [eval_comp_some (hcx O0 _), eval_oracle_nat]
        simp [Nat.unpair_pair, hdec_eq, O0, oracleOfReal]
      have ha_eval : Code.eval (O0 : ℕ →. ℕ) (Code.comp Code.oracle ca)
          (Nat.pair 0 (Nat.pair k (Encodable.encode (prefixList k)))) =
          Part.some (if a (qAddrA k (prefixList k)) then 1 else 0) := by
        rw [eval_comp_some (hca O0 _), eval_oracle_nat]
        simp [Nat.unpair_pair, hdec_eq, O0, oracleOfReal]
      have hpair_eval : Code.eval (O0 : ℕ →. ℕ)
          (Code.pair cid (Code.pair (Code.comp Code.oracle cx) (Code.comp Code.oracle ca)))
          (Nat.pair 0 (Nat.pair k (Encodable.encode (prefixList k)))) =
          Part.some (Nat.pair (Nat.pair 0 (Nat.pair k (Encodable.encode (prefixList k))))
            (Nat.pair (if x (qAddrX k (prefixList k)) then 1 else 0)
              (if a (qAddrA k (prefixList k)) then 1 else 0))) :=
        eval_pair_some (hcid O0 _) (eval_pair_some hx_eval ha_eval)
      have hcg_eval : Code.eval (O0 : ℕ →. ℕ) cg
          (Nat.pair 0 (Nat.pair k (Encodable.encode (prefixList k)))) =
          Part.some (combFn (Nat.pair (Nat.pair 0 (Nat.pair k (Encodable.encode (prefixList k))))
            (Nat.pair (if x (qAddrX k (prefixList k)) then 1 else 0)
              (if a (qAddrA k (prefixList k)) then 1 else 0)))) := by
        dsimp only [cg]
        rw [eval_comp_some hpair_eval, hccomb]
      simp only [cprec, Code.eval_prec_succ, ih]
      refine (Part.bind_some (Encodable.encode (prefixList k))
        (fun i ↦ Code.eval (O0 : ℕ →. ℕ) cg (Nat.pair 0 (Nat.pair k i)))).trans ?_
      rw [hcg_eval]
      dsimp only [combFn]
      simp only [Nat.unpair_pair, hdec_eq]
      have hxbool : ((if x (qAddrX k (prefixList k)) then (1 : ℕ) else 0) == 1) =
          x (qAddrX k (prefixList k)) := by
        cases x (qAddrX k (prefixList k)) <;> simp
      have habool : ((if a (qAddrA k (prefixList k)) then (1 : ℕ) else 0) == 1) =
          a (qAddrA k (prefixList k)) := by
        cases a (qAddrA k (prefixList k)) <;> simp
      rw [hxbool, habool]
      have hstep_eq : (if step k (prefixList k) (x (qAddrX k (prefixList k)))
          (a (qAddrA k (prefixList k))) then (1 : ℕ) else 0) =
          if x ∈ R k then 1 else 0 := by
        by_cases hRk : x ∈ R k
        · have hs := (hrec x k).mp hRk
          simp [prefixList, hRk, hs]
        · have hs : step k (prefixList k) (x (qAddrX k (prefixList k)))
              (a (qAddrA k (prefixList k))) ≠ true := by
            intro hst
            exact hRk ((hrec x k).mpr hst)
          have hsf : step k (prefixList k) (x (qAddrX k (prefixList k)))
              (a (qAddrA k (prefixList k))) = false := by
            cases hval : step k (prefixList k) (x (qAddrX k (prefixList k)))
                (a (qAddrA k (prefixList k)))
            · rfl
            · exact (hs hval).elim
          simp [prefixList, hRk, hsf]
      rw [hstep_eq]
      simp [prefixList, List.range_succ]
  have heval_m : Code.eval (O0 : ℕ →. ℕ) (Code.comp cget (Code.pair cid (Code.comp cprec c0m))) m =
      Part.some (if x ∈ R m then 1 else 0) := by
    have h1 : Code.eval (O0 : ℕ →. ℕ) (Code.comp cprec c0m) m =
        Part.some (Encodable.encode (prefixList (m + 1))) := by
      rw [eval_comp_some (hc0m O0 m)]
      simpa using htbl (m + 1)
    rw [eval_comp_some (eval_pair_some (hcid O0 m) h1), hcget]
    simp [decList, prefixList]
  rw [heval_m]
  refine ⟨⟨decide (x ∈ R m), ?_⟩, ?_⟩
  · by_cases hRm : x ∈ R m <;> simp [hRm]
  · by_cases hRm : x ∈ R m <;> simp [hRm]

mutual
  /-- Relativized $\Sigma^0_n(a)$ family `ℕ → Set (ℕ → Bool)`. -/
  def IsSigma0Code : ℕ → (ℕ → Bool) → (ℕ → Set (ℕ → Bool)) → Prop
    | 0, a, R => IsRecFam a R
    | n + 1, a, R => ∃ Q : ℕ → Set (ℕ → Bool), IsPi0Code n a Q ∧ ∀ m, R m = ⋃ j, Q (Nat.pair m j)

  /-- Relativized $\Pi^0_n(a)$ family `ℕ → Set (ℕ → Bool)`. -/
  def IsPi0Code : ℕ → (ℕ → Bool) → (ℕ → Set (ℕ → Bool)) → Prop
    | 0, a, R => IsRecFam a R
    | n + 1, a, R => ∃ Q : ℕ → Set (ℕ → Bool), IsSigma0Code n a Q ∧ ∀ m, R m = ⋂ j, Q (Nat.pair m j)
end

/-- A subset `A : Set (ℕ → Bool)` belongs to $\Sigma^0_n(a)$ (`IsSigma0In n a A`). -/
def IsSigma0In (n : ℕ) (a : ℕ → Bool) (A : Set (ℕ → Bool)) : Prop :=
  IsSigma0Code n a (fun _ ↦ A)

/-- A subset `A : Set (ℕ → Bool)` belongs to $\Pi^0_n(a)$ (`IsPi0In n a A`). -/
def IsPi0In (n : ℕ) (a : ℕ → Bool) (A : Set (ℕ → Bool)) : Prop :=
  IsPi0Code n a (fun _ ↦ A)

lemma isSigma0In_def (n : ℕ) (a : ℕ → Bool) (A : Set (ℕ → Bool)) :
    IsSigma0In n a A = IsSigma0Code n a (fun _ ↦ A) := by rfl

lemma isPi0In_def (n : ℕ) (a : ℕ → Bool) (A : Set (ℕ → Bool)) :
    IsPi0In n a A = IsPi0Code n a (fun _ ↦ A) := by rfl

/-- Characterization of $\Sigma^0_1(a)$ sets as countable unions of recursive-in-`a` sets. -/
theorem isSigma0In_one_iff {a : ℕ → Bool} {A : Set (ℕ → Bool)} :
    IsSigma0In 1 a A ↔ ∃ Q : ℕ → Set (ℕ → Bool), IsRecFam a Q ∧ A = ⋃ j, Q j := by
  refine ⟨fun ⟨Q, hQ, hA⟩ ↦ ?_, fun ⟨Q, hQ, hA⟩ ↦ ?_⟩
  · exact ⟨fun j ↦ Q (Nat.pair 0 j), hQ.comp_primrec (Primrec₂.natPair.comp (Primrec.const 0) .id),
      hA 0⟩
  · refine ⟨fun p ↦ Q p.unpair.2, hQ.comp_primrec (Primrec.snd.comp Primrec.unpair), fun m ↦ ?_⟩
    simp [hA]

/-- Characterization of $\Pi^0_1(a)$ sets as countable intersections of recursive-in-`a` sets. -/
theorem isPi0In_one_iff {a : ℕ → Bool} {A : Set (ℕ → Bool)} :
    IsPi0In 1 a A ↔ ∃ Q : ℕ → Set (ℕ → Bool), IsRecFam a Q ∧ A = ⋂ j, Q j := by
  refine ⟨fun ⟨Q, hQ, hA⟩ ↦ ?_, fun ⟨Q, hQ, hA⟩ ↦ ?_⟩
  · exact ⟨fun j ↦ Q (Nat.pair 0 j), hQ.comp_primrec (Primrec₂.natPair.comp (Primrec.const 0) .id),
      hA 0⟩
  · refine ⟨fun p ↦ Q p.unpair.2, hQ.comp_primrec (Primrec.snd.comp Primrec.unpair), fun m ↦ ?_⟩
    simp [hA]

/-- Characterization of $\Pi^0_2(a)$ sets in $\forall m_1 \exists m_2 R(x, a, m_1, m_2)$ form. -/
theorem isPi0In_two_iff {a : ℕ → Bool} {A : Set (ℕ → Bool)} :
    IsPi0In 2 a A ↔
      ∃ Q : ℕ → Set (ℕ → Bool), IsRecFam a Q ∧ A = ⋂ m₁, ⋃ m₂, Q (Nat.pair m₁ m₂) := by
  refine ⟨fun ⟨S, ⟨Q, hQ, hS⟩, hA⟩ ↦ ?_, fun ⟨Q, hQ, hA⟩ ↦ ?_⟩
  · refine ⟨fun p ↦ Q (Nat.pair (Nat.pair 0 p.unpair.1) p.unpair.2),
      hQ.comp_primrec (Primrec₂.natPair.comp
        (Primrec₂.natPair.comp (Primrec.const 0) (Primrec.fst.comp Primrec.unpair))
        (Primrec.snd.comp Primrec.unpair)), ?_⟩
    have hA0 : A = ⋂ j, S (Nat.pair 0 j) := hA 0
    rw [hA0]
    refine iInter_congr fun m₁ ↦ ?_
    rw [hS (Nat.pair 0 m₁)]
    refine iUnion_congr fun m₂ ↦ ?_
    simp
  · refine ⟨fun p ↦ ⋃ m₂, Q (Nat.pair p.unpair.2 m₂),
      ⟨fun q ↦ Q (Nat.pair q.unpair.1.unpair.2 q.unpair.2),
        hQ.comp_primrec (Primrec₂.natPair.comp
          (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
          (Primrec.snd.comp Primrec.unpair)), fun p ↦ ?_⟩, fun _ ↦ ?_⟩
    · refine iUnion_congr fun m₂ ↦ ?_
      simp
    · rw [hA]
      refine iInter_congr fun m₁ ↦ ?_
      simp

private theorem isSigma0AndPi0Code_join_left (n : ℕ) :
    (∀ {a b : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)},
      IsSigma0Code n a R → IsSigma0Code n (realJoin a b) R) ∧
    (∀ {a b : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)},
      IsPi0Code n a R → IsPi0Code n (realJoin a b) R) := by
  induction n with
  | zero => exact ⟨fun h ↦ h.join_left, fun h ↦ h.join_left⟩
  | succ n ih =>
    exact ⟨fun ⟨Q, hQ, hR⟩ ↦ ⟨Q, ih.2 hQ, hR⟩, fun ⟨Q, hQ, hR⟩ ↦ ⟨Q, ih.1 hQ, hR⟩⟩

/-- Weakening oracle parameters on `IsSigma0Code`. -/
theorem isSigma0Code_join_left {n : ℕ} {a b : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)}
    (h : IsSigma0Code n a R) : IsSigma0Code n (realJoin a b) R :=
  (isSigma0AndPi0Code_join_left n).1 h

/-- Weakening oracle parameters on `IsPi0Code`. -/
theorem isPi0Code_join_left {n : ℕ} {a b : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)}
    (h : IsPi0Code n a R) : IsPi0Code n (realJoin a b) R :=
  (isSigma0AndPi0Code_join_left n).2 h

private theorem isSigma0AndPi0Code_join_right (n : ℕ) :
    (∀ {a b : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)},
      IsSigma0Code n b R → IsSigma0Code n (realJoin a b) R) ∧
    (∀ {a b : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)},
      IsPi0Code n b R → IsPi0Code n (realJoin a b) R) := by
  induction n with
  | zero => exact ⟨fun h ↦ h.join_right, fun h ↦ h.join_right⟩
  | succ n ih =>
    exact ⟨fun ⟨Q, hQ, hR⟩ ↦ ⟨Q, ih.2 hQ, hR⟩, fun ⟨Q, hQ, hR⟩ ↦ ⟨Q, ih.1 hQ, hR⟩⟩

/-- Weakening parameter `b` to `realJoin a b` on `IsSigma0Code`. -/
theorem isSigma0Code_join_right {n : ℕ} {a b : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)}
    (h : IsSigma0Code n b R) : IsSigma0Code n (realJoin a b) R :=
  (isSigma0AndPi0Code_join_right n).1 h

/-- Weakening parameter `b` to `realJoin a b` on `IsPi0Code`. -/
theorem isPi0Code_join_right {n : ℕ} {a b : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)}
    (h : IsPi0Code n b R) : IsPi0Code n (realJoin a b) R :=
  (isSigma0AndPi0Code_join_right n).2 h

/-- Weakening parameter `a` to `realJoin a b` on `IsPi0In`. -/
theorem IsPi0In.join_left {n : ℕ} {a b : ℕ → Bool} {A : Set (ℕ → Bool)} (h : IsPi0In n a A) :
    IsPi0In n (realJoin a b) A :=
  isPi0Code_join_left h

/-- Weakening parameter `b` to `realJoin a b` on `IsPi0In`. -/
theorem IsPi0In.join_right {n : ℕ} {a b : ℕ → Bool} {A : Set (ℕ → Bool)} (h : IsPi0In n b A) :
    IsPi0In n (realJoin a b) A :=
  isPi0Code_join_right h

/-- Finite intersection of two $\Pi^0_1(a)$ sets is $\Pi^0_1(a)$. -/
theorem IsPi0In.inter_one {a : ℕ → Bool} {A B : Set (ℕ → Bool)}
    (hA : IsPi0In 1 a A) (hB : IsPi0In 1 a B) : IsPi0In 1 a (A ∩ B) := by
  rw [isPi0In_one_iff] at hA hB ⊢
  obtain ⟨QA, hQA, rfl⟩ := hA
  obtain ⟨QB, hQB, rfl⟩ := hB
  refine ⟨fun j ↦ QA j ∩ QB j, hQA.inter hQB, ?_⟩
  ext x; simp [forall_and]

/-- Every $\Pi^0_1(a)$ set is $\Pi^0_2(a)$. -/
theorem IsPi0In.one_to_two {a : ℕ → Bool} {A : Set (ℕ → Bool)} (hA : IsPi0In 1 a A) :
    IsPi0In 2 a A := by
  rw [isPi0In_one_iff] at hA
  rw [isPi0In_two_iff]
  obtain ⟨Q, hQ, rfl⟩ := hA
  refine ⟨fun p ↦ Q p.unpair.1, hQ.comp_primrec (Primrec.fst.comp Primrec.unpair), ?_⟩
  ext x; simp

/-- Finite intersection of two $\Pi^0_2(a)$ sets is $\Pi^0_2(a)$. -/
theorem IsPi0In.inter_two {a : ℕ → Bool} {A B : Set (ℕ → Bool)}
    (hA : IsPi0In 2 a A) (hB : IsPi0In 2 a B) : IsPi0In 2 a (A ∩ B) := by
  rw [isPi0In_two_iff] at hA hB ⊢
  obtain ⟨QA, hQA, rfl⟩ := hA
  obtain ⟨QB, hQB, rfl⟩ := hB
  have hproj : Primrec fun p : ℕ ↦ Nat.pair (p.unpair.1 / 2) p.unpair.2 :=
    Primrec₂.natPair.comp
      (Primrec.nat_div.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
      (Primrec.snd.comp Primrec.unpair)
  have hEven : IsRecFam a (fun p : ℕ ↦ {x : ℕ → Bool | p.unpair.1 % 2 = 0}) :=
    isRecFam_of_primrecPred a
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
        (Primrec.const 0))
  refine ⟨fun p ↦ ({x : ℕ → Bool | p.unpair.1 % 2 = 0} ∩
      QA (Nat.pair (p.unpair.1 / 2) p.unpair.2)) ∪
    ({x : ℕ → Bool | p.unpair.1 % 2 = 0}ᶜ ∩
      QB (Nat.pair (p.unpair.1 / 2) p.unpair.2)),
    (hEven.inter (hQA.comp_primrec hproj)).union
      (hEven.compl.inter (hQB.comp_primrec hproj)), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_union, mem_compl_iff,
    Set.mem_ofPred_eq, Nat.unpair_pair]
  constructor
  · rintro ⟨h1, h2⟩ m
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · obtain ⟨j, hj⟩ := h1 k
      exact ⟨j, Or.inl ⟨by omega, by simpa using hj⟩⟩
    · obtain ⟨j, hj⟩ := h2 k
      exact ⟨j, Or.inr ⟨by omega, by simpa [Nat.mul_add_div] using hj⟩⟩
  · intro h
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨j, ⟨_, hj⟩ | ⟨hne, _⟩⟩ := h (2 * k)
      · exact ⟨j, by simpa using hj⟩
      · omega
    · obtain ⟨j, ⟨heq, _⟩ | ⟨_, hj⟩⟩ := h (2 * k + 1)
      · omega
      · exact ⟨j, by simpa [Nat.mul_add_div] using hj⟩

private theorem isSigma0AndPi0Code_comp_primrec (d : ℕ) :
    (∀ {a : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)} {g : ℕ → ℕ},
      IsSigma0Code d a R → Primrec g → IsSigma0Code d a (fun m ↦ R (g m))) ∧
    (∀ {a : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)} {g : ℕ → ℕ},
      IsPi0Code d a R → Primrec g → IsPi0Code d a (fun m ↦ R (g m))) := by
  induction d with
  | zero =>
    exact ⟨fun hR hg ↦ hR.comp_primrec hg, fun hR hg ↦ hR.comp_primrec hg⟩
  | succ d ih =>
    refine ⟨?_, ?_⟩
    · intro a R g ⟨Q, hQ, hR⟩ hg
      have hg' : Primrec (fun p : ℕ ↦ Nat.pair (g p.unpair.1) p.unpair.2) :=
        Primrec₂.natPair.comp (hg.comp (Primrec.fst.comp Primrec.unpair))
          (Primrec.snd.comp Primrec.unpair)
      refine ⟨fun p ↦ Q (Nat.pair (g p.unpair.1) p.unpair.2), ih.2 hQ hg', fun m ↦ ?_⟩
      dsimp only
      rw [hR (g m)]
      refine iUnion_congr fun j ↦ ?_
      simp
    · intro a R g ⟨Q, hQ, hR⟩ hg
      have hg' : Primrec (fun p : ℕ ↦ Nat.pair (g p.unpair.1) p.unpair.2) :=
        Primrec₂.natPair.comp (hg.comp (Primrec.fst.comp Primrec.unpair))
          (Primrec.snd.comp Primrec.unpair)
      refine ⟨fun p ↦ Q (Nat.pair (g p.unpair.1) p.unpair.2), ih.1 hQ hg', fun m ↦ ?_⟩
      dsimp only
      rw [hR (g m)]
      refine iInter_congr fun j ↦ ?_
      simp

/-- Precomposing the index of a $\Sigma^0_d(a)$ family with a primitive-recursive map preserves
`IsSigma0Code d a`. -/
theorem isSigma0Code_comp_primrec {d : ℕ} {a : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)}
    (hR : IsSigma0Code d a R) {g : ℕ → ℕ} (hg : Primrec g) :
    IsSigma0Code d a (fun m ↦ R (g m)) :=
  (isSigma0AndPi0Code_comp_primrec d).1 hR hg

/-- Precomposing the index of a $\Pi^0_d(a)$ family with a primitive-recursive map preserves
`IsPi0Code d a`. -/
theorem isPi0Code_comp_primrec {d : ℕ} {a : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)}
    (hR : IsPi0Code d a R) {g : ℕ → ℕ} (hg : Primrec g) :
    IsPi0Code d a (fun m ↦ R (g m)) :=
  (isSigma0AndPi0Code_comp_primrec d).2 hR hg

private theorem isRecFam_uniform {R : ℕ → ℕ → Set (ℕ → Bool)}
    (hR : ∀ j : ℕ, ∃ a : ℕ → Bool, IsRecFam a (R j)) :
    ∃ (a : ℕ → Bool) (Q : ℕ → Set (ℕ → Bool)), IsRecFam a Q ∧ ∀ j m, R j m = Q (Nat.pair j m) := by
  choose aSeq cSeq hcSeq using hR
  let idx : ℕ → ℕ → ℕ := fun j u ↦
    if u % 2 = 0 then 2 * (u / 2) else 2 * Nat.pair (2 * j) (u / 2) + 1
  have hidx : ∀ j : ℕ, Primrec (idx j) := fun j ↦
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (Primrec.const 2)) (Primrec.const 0))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_div.comp .id (Primrec.const 2)))
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec₂.natPair.comp (Primrec.const (2 * j))
          (Primrec.nat_div.comp .id (Primrec.const 2)))))
  choose cIdx hcIdx using fun j ↦ eval_total_code_of_primrec (hidx j)
  let cRemap : ℕ → Code := fun j ↦ remapOracle (cIdx j) (cSeq j)
  let a : ℕ → Bool := fun p ↦
    let u := p.unpair.1
    let k := p.unpair.2
    if u % 2 = 0 then aSeq (u / 2) k
    else decide (Encodable.encode (cRemap (u / 2)) = k)
  have ha_even : ∀ j k : ℕ, a (Nat.pair (2 * j) k) = aSeq j k := fun j k ↦ by
    simp [a, Nat.unpair_pair]
  have ha_odd : ∀ j k : ℕ,
      a (Nat.pair (2 * j + 1) k) = decide (Encodable.encode (cRemap j) = k) := fun j k ↦ by
    simp [a, Nat.unpair_pair, Nat.mul_add_div]
  have hagree : ∀ (x : ℕ → Bool) (j u : ℕ),
      oracleOfReal (realJoin x a) (idx j u) = oracleOfReal (realJoin x (aSeq j)) u := by
    intro x j u
    rcases Nat.even_or_odd' u with ⟨k, rfl | rfl⟩
    · simp [idx, oracleOfReal]
    · simp [idx, Nat.mul_add_div, ha_even, oracleOfReal]
  have hremap_eval : ∀ (x : ℕ → Bool) (j m : ℕ),
      Code.eval (oracleOfReal (realJoin x a) : ℕ →. ℕ) (cRemap j) m =
        Code.eval (oracleOfReal (realJoin x (aSeq j)) : ℕ →. ℕ) (cSeq j) m := by
    intro x j m
    exact congrFun (eval_remapOracle (hcIdx j) (hagree x j) (cSeq j)) m
  let addrFn : ℕ → ℕ := fun q ↦ 2 * Nat.pair (2 * q.unpair.1 + 1) q.unpair.2 + 1
  have haddrFn : Primrec addrFn :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec₂.natPair.comp
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.fst.comp Primrec.unpair)))
        (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨cAddr, hcAddr⟩ := eval_total_code_of_primrec haddrFn
  obtain ⟨cSub1, hcSub1⟩ := eval_total_code_of_primrec (Primrec.nat_sub.comp (Primrec.const 1) .id)
  let cfFind : Code := Code.comp cSub1 (Code.comp Code.oracle cAddr)
  have hcfFind : ∀ (x : ℕ → Bool) (j k : ℕ),
      Code.eval (oracleOfReal (realJoin x a) : ℕ →. ℕ) cfFind (Nat.pair j k) =
        Part.some (if Encodable.encode (cRemap j) = k then 0 else 1) := by
    intro x j k
    dsimp only [cfFind]
    rw [eval_comp_some (eval_comp_some (hcAddr _ _) |>.trans (eval_oracle_nat _ _)), hcSub1]
    simp only [addrFn, Nat.unpair_pair, id_eq, oracleOfReal, realJoin_two_mul_add_one, ha_odd]
    by_cases hjk : Encodable.encode (cRemap j) = k <;> simp [hjk]
  have hrfind : ∀ (x : ℕ → Bool) (j : ℕ),
      Code.eval (oracleOfReal (realJoin x a) : ℕ →. ℕ) (Code.rfind' cfFind) (Nat.pair j 0) =
        Part.some (Encodable.encode (cRemap j)) := by
    intro x j
    rw [Code.eval_rfind']
    ext y
    simp only [Part.mem_map_iff, hcfFind, Part.map_eq_map, Part.map_some, add_zero,
      Part.mem_some_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨hn0, -⟩ := Nat.mem_rfind.mp hn
      rw [Part.mem_some_iff] at hn0
      by_cases hne : Encodable.encode (cRemap j) = n
      · exact hne.symm
      · simp [hne] at hn0
    · rintro rfl
      refine ⟨Encodable.encode (cRemap j), Nat.mem_rfind.mpr ⟨?_, fun {i} hi ↦ ?_⟩, rfl⟩
      · simp
      · have hne : Encodable.encode (cRemap j) ≠ i := Nat.ne_of_gt hi
        simp [hne]
  let cGetCode : Code := Code.comp (Code.rfind' cfFind) (Code.pair Code.left Code.zero)
  let cUni : Code := Code.comp Code.universal (Code.pair cGetCode Code.right)
  refine ⟨a, fun p ↦ R p.unpair.1 p.unpair.2, ⟨cUni, fun x p ↦ ?_⟩, fun j m ↦ by simp⟩
  let O : ℕ → ℕ := oracleOfReal (realJoin x a)
  have hget : Code.eval (O : ℕ →. ℕ) cGetCode p =
      Part.some (Encodable.encode (cRemap p.unpair.1)) := by
    dsimp only [cGetCode]
    rw [eval_comp_some (eval_pair_some (Code.eval_left p) (Code.eval_zero p))]
    exact hrfind x p.unpair.1
  have huni : Code.eval (O : ℕ →. ℕ) cUni p =
      Code.eval (oracleOfReal (realJoin x (aSeq p.unpair.1)) : ℕ →. ℕ)
        (cSeq p.unpair.1) p.unpair.2 := by
    dsimp only [cUni]
    rw [eval_comp_some (eval_pair_some hget (Code.eval_right p)), Code.eval_universal,
      Denumerable.ofNat_encode]
    exact hremap_eval x p.unpair.1 p.unpair.2
  rw [huni]
  exact hcSeq p.unpair.1 x p.unpair.2

private theorem isSigma0AndPi0Code_uniform (d : ℕ) :
    (∀ {R : ℕ → ℕ → Set (ℕ → Bool)},
      (∀ j : ℕ, ∃ a : ℕ → Bool, IsSigma0Code d a (R j)) →
      ∃ (a : ℕ → Bool) (Q : ℕ → Set (ℕ → Bool)),
        IsSigma0Code d a Q ∧ ∀ j m, R j m = Q (Nat.pair j m)) ∧
    (∀ {R : ℕ → ℕ → Set (ℕ → Bool)},
      (∀ j : ℕ, ∃ a : ℕ → Bool, IsPi0Code d a (R j)) →
      ∃ (a : ℕ → Bool) (Q : ℕ → Set (ℕ → Bool)),
        IsPi0Code d a Q ∧ ∀ j m, R j m = Q (Nat.pair j m)) := by
  induction d with
  | zero =>
    exact ⟨fun hR ↦ isRecFam_uniform hR, fun hR ↦ isRecFam_uniform hR⟩
  | succ d ih =>
    have hreindex : Primrec (fun q : ℕ ↦
        Nat.pair q.unpair.1.unpair.1 (Nat.pair q.unpair.1.unpair.2 q.unpair.2)) :=
      Primrec₂.natPair.comp
        (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
        (Primrec₂.natPair.comp
          (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
          (Primrec.snd.comp Primrec.unpair))
    refine ⟨?_, ?_⟩
    · intro R hR
      choose aSeq QSeq hQSeq hR_eq using hR
      obtain ⟨a, U, hU, hU_eq⟩ := ih.2 (fun j ↦ ⟨aSeq j, hQSeq j⟩)
      let W : ℕ → Set (ℕ → Bool) := fun q ↦
        U (Nat.pair q.unpair.1.unpair.1 (Nat.pair q.unpair.1.unpair.2 q.unpair.2))
      have hW : IsPi0Code d a W := isPi0Code_comp_primrec hU hreindex
      refine ⟨a, fun p ↦ ⋃ i, W (Nat.pair p i), ⟨W, hW, fun _ ↦ rfl⟩, fun j m ↦ ?_⟩
      rw [hR_eq j m]
      refine iUnion_congr fun i ↦ ?_
      simp [W, hU_eq j (Nat.pair m i)]
    · intro R hR
      choose aSeq QSeq hQSeq hR_eq using hR
      obtain ⟨a, U, hU, hU_eq⟩ := ih.1 (fun j ↦ ⟨aSeq j, hQSeq j⟩)
      let W : ℕ → Set (ℕ → Bool) := fun q ↦
        U (Nat.pair q.unpair.1.unpair.1 (Nat.pair q.unpair.1.unpair.2 q.unpair.2))
      have hW : IsSigma0Code d a W := isSigma0Code_comp_primrec hU hreindex
      refine ⟨a, fun p ↦ ⋂ i, W (Nat.pair p i), ⟨W, hW, fun _ ↦ rfl⟩, fun j m ↦ ?_⟩
      rw [hR_eq j m]
      refine iInter_congr fun i ↦ ?_
      simp [W, hU_eq j (Nat.pair m i)]

/-- Uniformization of a countable sequence of $\Sigma^0_d(a_j)$ families into a single
$\Sigma^0_d(a)$ family. -/
theorem isSigma0Code_uniform {d : ℕ} {R : ℕ → ℕ → Set (ℕ → Bool)}
    (hR : ∀ j : ℕ, ∃ a : ℕ → Bool, IsSigma0Code d a (R j)) :
    ∃ (a : ℕ → Bool) (Q : ℕ → Set (ℕ → Bool)),
      IsSigma0Code d a Q ∧ ∀ j m, R j m = Q (Nat.pair j m) :=
  (isSigma0AndPi0Code_uniform d).1 hR

/-- Uniformization of a countable sequence of $\Pi^0_d(a_j)$ families into a single
$\Pi^0_d(a)$ family. -/
theorem isPi0Code_uniform {d : ℕ} {R : ℕ → ℕ → Set (ℕ → Bool)}
    (hR : ∀ j : ℕ, ∃ a : ℕ → Bool, IsPi0Code d a (R j)) :
    ∃ (a : ℕ → Bool) (Q : ℕ → Set (ℕ → Bool)),
      IsPi0Code d a Q ∧ ∀ j m, R j m = Q (Nat.pair j m) :=
  (isSigma0AndPi0Code_uniform d).2 hR

end RelativizedHierarchy

/-! ### Bridge to the boldface Borel hierarchy and Fact 2.1 -/

section BorelBridge

private theorem isSigma0AndPi0Code_imp_isBoldface (n : ℕ) :
    (∀ {a : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)}, IsSigma0Code n a R → ∀ m : ℕ,
      Descriptive.IsBoldfaceSigma0 n (R m)) ∧
    (∀ {a : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)}, IsPi0Code n a R → ∀ m : ℕ,
      Descriptive.IsBoldfacePi0 n (R m)) := by
  induction n with
  | zero =>
    exact ⟨fun h m ↦ Descriptive.isBoldfaceSigma0_of_isClopen (h.isClopen m) 0,
      fun h m ↦ Descriptive.isBoldfacePi0_of_isClopen (h.isClopen m) 0⟩
  | succ n ih =>
    refine ⟨fun ⟨Q, hQ, hR⟩ m ↦ ?_, fun ⟨Q, hQ, hR⟩ m ↦ ?_⟩
    · rw [hR m]
      cases n with
      | zero =>
        rw [Descriptive.isBoldfaceSigma0_one_iff]
        exact isOpen_iUnion fun j ↦ (hQ.isClopen (Nat.pair m j)).isOpen
      | succ n =>
        rw [Descriptive.isBoldfaceSigma0_add_two_iff]
        exact ⟨fun j ↦ Q (Nat.pair m j), fun j ↦ ih.2 hQ (Nat.pair m j), rfl⟩
    · rw [hR m]
      cases n with
      | zero =>
        rw [Descriptive.isBoldfacePi0_one_iff]
        exact isClosed_iInter fun j ↦ (hQ.isClopen (Nat.pair m j)).isClosed
      | succ n =>
        rw [Descriptive.isBoldfacePi0_add_two_iff]
        exact ⟨fun j ↦ Q (Nat.pair m j), fun j ↦ ih.1 hQ (Nat.pair m j), rfl⟩

/-- Every $\Sigma^0_n(a)$ family in Cantor space lies pointwise in $\boldsymbol{\Sigma}^0_n$. -/
theorem isSigma0Code_imp_isBoldfaceSigma0 {n : ℕ} {a : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)}
    (h : IsSigma0Code n a R) (m : ℕ) : Descriptive.IsBoldfaceSigma0 n (R m) :=
  (isSigma0AndPi0Code_imp_isBoldface n).1 h m

/-- Every $\Pi^0_n(a)$ family in Cantor space lies pointwise in $\boldsymbol{\Pi}^0_n$. -/
theorem isPi0Code_imp_isBoldfacePi0 {n : ℕ} {a : ℕ → Bool} {R : ℕ → Set (ℕ → Bool)}
    (h : IsPi0Code n a R) (m : ℕ) : Descriptive.IsBoldfacePi0 n (R m) :=
  (isSigma0AndPi0Code_imp_isBoldface n).2 h m

/-- Every $\Sigma^0_n(a)$ subset of Cantor space belongs to $\boldsymbol{\Sigma}^0_n$. -/
theorem isSigma0In_imp_isBoldfaceSigma0 {n : ℕ} {a : ℕ → Bool} {A : Set (ℕ → Bool)}
    (h : IsSigma0In n a A) : Descriptive.IsBoldfaceSigma0 n A :=
  isSigma0Code_imp_isBoldfaceSigma0 h 0

/-- Every $\Pi^0_n(a)$ subset of Cantor space belongs to $\boldsymbol{\Pi}^0_n$. -/
theorem isPi0In_imp_isBoldfacePi0 {n : ℕ} {a : ℕ → Bool} {A : Set (ℕ → Bool)}
    (h : IsPi0In n a A) : Descriptive.IsBoldfacePi0 n A :=
  isPi0Code_imp_isBoldfacePi0 h 0

/-- Every $\Sigma^0_n(a)$ subset of Cantor space is Borel measurable. -/
theorem IsSigma0In.measurableSet {n : ℕ} {a : ℕ → Bool} {A : Set (ℕ → Bool)}
    (h : IsSigma0In n a A) : MeasurableSet A :=
  (isSigma0In_imp_isBoldfaceSigma0 h).measurableSet

/-- Every $\Pi^0_n(a)$ subset of Cantor space is Borel measurable. -/
theorem IsPi0In.measurableSet {n : ℕ} {a : ℕ → Bool} {A : Set (ℕ → Bool)}
    (h : IsPi0In n a A) : MeasurableSet A :=
  (isPi0In_imp_isBoldfacePi0 h).measurableSet

private theorem isRecFam_wordCylinder (a : ℕ → Bool) :
    IsRecFam a
      (fun code ↦ PiNat.wordCylinder ((Encodable.decode (α := List Bool) code).getD [])) := by
  let decList : ℕ → List Bool := fun code ↦ (Encodable.decode (α := List Bool) code).getD []
  have hdec : Primrec decList :=
    (Primrec.option_getD).comp (Primrec.decode (α := List Bool)) (Primrec.const [])
  have hlen : Primrec (fun code ↦ (decList code).length) :=
    Primrec.list_length.comp hdec
  let checkCoord : ℕ → Set (ℕ → Bool) := fun p ↦
    let code := p.unpair.1
    let i := p.unpair.2
    {x : ℕ → Bool | x i = (decList code).getD i false}
  have hcoord : IsRecFam a checkCoord := by
    let valAt : ℕ → Bool := fun p ↦ ((decList p.unpair.1).getD p.unpair.2 false)
    have hvalAt : Primrec valAt := by
      have hget : Primrec₂ (fun (l : List Bool) (i : ℕ) ↦ l[i]?) := Primrec.list_getElem?
      exact (Primrec.option_getD).comp
        (hget.comp (hdec.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.snd.comp Primrec.unpair))
        (Primrec.const false)
    have hqx : IsRecFam a (fun p ↦ {x : ℕ → Bool | x p.unpair.2 = true}) :=
      isRecFam_query_left a (Primrec.snd.comp Primrec.unpair)
    have hvalTrue : IsRecFam a (fun p ↦ {x : ℕ → Bool | valAt p = true}) :=
      isRecFam_of_primrecPred a (Primrec.primrecPred hvalAt)
    have heq : checkCoord = fun p ↦
        ({x : ℕ → Bool | x p.unpair.2 = true} ∩ {x : ℕ → Bool | valAt p = true}) ∪
        ({x : ℕ → Bool | x p.unpair.2 = true}ᶜ ∩ {x : ℕ → Bool | valAt p = true}ᶜ) := by
      funext p; ext x
      simp only [checkCoord, valAt, mem_union, mem_inter_iff, mem_compl_iff, Set.mem_ofPred_eq]
      cases x p.unpair.2 <;> cases (decList p.unpair.1).getD p.unpair.2 false <;> simp
    rw [heq]
    exact (hqx.inter hvalTrue).union (hqx.compl.inter hvalTrue.compl)
  have hball := hcoord.ball_lt hlen
  have heq : (fun code ↦ PiNat.wordCylinder (decList code)) =
      (fun code ↦ ⋂ j < (decList code).length, checkCoord (Nat.pair code j)) := by
    funext code; ext x
    simp only [PiNat.mem_wordCylinder_iff, checkCoord, mem_iInter, Nat.unpair_pair,
      Set.mem_ofPred_eq, List.getD]
    refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
    · simp [List.getElem?_eq_getElem hj, h j hj]
    · have hj' := h j hj
      simpa [List.getElem?_eq_getElem hj] using hj'
  rw [heq]
  exact hball

/-- A subset `A` of Cantor space `ℕ → Bool` belongs to $\boldsymbol{\Sigma}^0_1$ iff it belongs to
$\Sigma^0_1(a)$ for some real `a : ℕ → Bool`. -/
theorem isBoldfaceSigma0_one_iff_exists_isSigma0In {A : Set (ℕ → Bool)} :
    Descriptive.IsBoldfaceSigma0 1 A ↔ ∃ a : ℕ → Bool, IsSigma0In 1 a A := by
  refine ⟨fun hA ↦ ?_, fun ⟨a, ha⟩ ↦ isSigma0In_imp_isBoldfaceSigma0 ha⟩
  rw [Descriptive.isBoldfaceSigma0_one_iff] at hA
  classical
  let a : ℕ → Bool := fun code ↦
    decide (∃ w : List Bool, Encodable.encode w = code ∧ PiNat.wordCylinder w ⊆ A)
  refine ⟨a, ?_⟩
  rw [isSigma0In_one_iff]
  let Q : ℕ → Set (ℕ → Bool) := fun code ↦
    {x : ℕ → Bool | a code = true} ∩
      PiNat.wordCylinder ((Encodable.decode (α := List Bool) code).getD [])
  refine ⟨Q, (isRecFam_query_right a .id).inter (isRecFam_wordCylinder a), ?_⟩
  ext x
  simp only [Q, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq, a, decide_eq_true_eq]
  constructor
  · intro hx
    obtain ⟨_, ⟨y, n, rfl⟩, hxy, hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ ↦ Bool)).exists_subset_of_mem_open hx hA
    rw [← PiNat.mem_cylinder_iff_eq.mp hxy, ← PiNat.wordCylinder_reverse_res] at hsub
    refine ⟨Encodable.encode (PiNat.res x n).reverse,
      ⟨(PiNat.res x n).reverse, rfl, hsub⟩, ?_⟩
    simp [Encodable.encodek]
  · rintro ⟨code, ⟨w, rfl, hw⟩, hx⟩
    rw [Encodable.encodek] at hx
    exact hw hx

/-- A subset `A` of Cantor space `ℕ → Bool` belongs to $\boldsymbol{\Pi}^0_1$ iff it belongs to
$\Pi^0_1(a)$ for some real `a : ℕ → Bool`. -/
theorem isBoldfacePi0_one_iff_exists_isPi0In {A : Set (ℕ → Bool)} :
    Descriptive.IsBoldfacePi0 1 A ↔ ∃ a : ℕ → Bool, IsPi0In 1 a A := by
  refine ⟨fun hA ↦ ?_, fun ⟨a, ha⟩ ↦ isPi0In_imp_isBoldfacePi0 ha⟩
  rw [Descriptive.isBoldfacePi0_iff] at hA
  obtain ⟨a, ha⟩ := isBoldfaceSigma0_one_iff_exists_isSigma0In.mp hA
  rw [isSigma0In_one_iff] at ha
  obtain ⟨Q, hQ, hAc⟩ := ha
  refine ⟨a, ?_⟩
  rw [isPi0In_one_iff]
  refine ⟨fun j ↦ (Q j)ᶜ, hQ.compl, ?_⟩
  rw [← compl_compl A, hAc, compl_iUnion]

private theorem isBoldfaceSigma0AndPi0_succ_iff (k : ℕ) :
    (∀ {A : Set (ℕ → Bool)},
      Descriptive.IsBoldfaceSigma0 (k + 1) A ↔ ∃ a : ℕ → Bool, IsSigma0In (k + 1) a A) ∧
    (∀ {A : Set (ℕ → Bool)},
      Descriptive.IsBoldfacePi0 (k + 1) A ↔ ∃ a : ℕ → Bool, IsPi0In (k + 1) a A) := by
  induction k with
  | zero =>
    exact ⟨isBoldfaceSigma0_one_iff_exists_isSigma0In, isBoldfacePi0_one_iff_exists_isPi0In⟩
  | succ k ih =>
    have hswap : Primrec (fun p : ℕ ↦ Nat.pair p.unpair.2 0) :=
      Primrec₂.natPair.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0)
    refine ⟨fun {A} ↦ ⟨fun hA ↦ ?_, fun ⟨a, ha⟩ ↦ isSigma0In_imp_isBoldfaceSigma0 ha⟩,
      fun {A} ↦ ⟨fun hA ↦ ?_, fun ⟨a, ha⟩ ↦ isPi0In_imp_isBoldfacePi0 ha⟩⟩
    · rw [Descriptive.isBoldfaceSigma0_add_two_iff] at hA
      obtain ⟨F, hF, rfl⟩ := hA
      have hF' : ∀ j : ℕ, ∃ a : ℕ → Bool, IsPi0Code (k + 1) a (fun _ ↦ F j) :=
        fun j ↦ ih.2.mp (hF j)
      obtain ⟨a, Q, hQ, hQ_eq⟩ := isPi0Code_uniform hF'
      refine ⟨a, fun p ↦ Q (Nat.pair p.unpair.2 0), isPi0Code_comp_primrec hQ hswap, fun m ↦ ?_⟩
      refine iUnion_congr fun j ↦ ?_
      simp [hQ_eq j 0]
    · rw [Descriptive.isBoldfacePi0_add_two_iff] at hA
      obtain ⟨F, hF, rfl⟩ := hA
      have hF' : ∀ j : ℕ, ∃ a : ℕ → Bool, IsSigma0Code (k + 1) a (fun _ ↦ F j) :=
        fun j ↦ ih.1.mp (hF j)
      obtain ⟨a, Q, hQ, hQ_eq⟩ := isSigma0Code_uniform hF'
      refine ⟨a, fun p ↦ Q (Nat.pair p.unpair.2 0),
        isSigma0Code_comp_primrec hQ hswap, fun m ↦ ?_⟩
      refine iInter_congr fun j ↦ ?_
      simp [hQ_eq j 0]

/-- A subset `A` of Cantor space `ℕ → Bool` belongs to $\boldsymbol{\Sigma}^0_n$ (`1 ≤ n`) iff it
belongs to $\Sigma^0_n(a)$ for some real `a : ℕ → Bool`. -/
theorem isBoldfaceSigma0_iff_exists_isSigma0In {n : ℕ} (hn : 1 ≤ n) {A : Set (ℕ → Bool)} :
    Descriptive.IsBoldfaceSigma0 n A ↔ ∃ a : ℕ → Bool, IsSigma0In n a A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  exact (isBoldfaceSigma0AndPi0_succ_iff k).1

/-- A subset `A` of Cantor space `ℕ → Bool` belongs to $\boldsymbol{\Pi}^0_n$ (`1 ≤ n`) iff it
belongs to $\Pi^0_n(a)$ for some real `a : ℕ → Bool`. -/
theorem isBoldfacePi0_iff_exists_isPi0In {n : ℕ} (hn : 1 ≤ n) {A : Set (ℕ → Bool)} :
    Descriptive.IsBoldfacePi0 n A ↔ ∃ a : ℕ → Bool, IsPi0In n a A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  exact (isBoldfaceSigma0AndPi0_succ_iff k).2

/-- **Fact 2.1 (`\label{fact Borel}`, general Polish Hausdorff space)**: every Borel subset of a
Hausdorff Polish space has cardinality either `≤ ℵ₀` or `2 ^ ℵ₀`. -/
theorem fact_borel_card_dichotomy_space {X : Type*} [TopologicalSpace X] [T2Space X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : Set X} (hs : MeasurableSet s) :
    #s ≤ ℵ₀ ∨ #s = 2 ^ ℵ₀ := by
  by_cases hcnt : s.Countable
  · exact Or.inl hcnt.le_aleph0
  · refine Or.inr ?_
    have hcard := hs.analyticSet.mk_eq_continuum_of_not_countable hcnt
    simpa using hcard

/-- **Fact 2.1 (`\label{fact Borel}`, Cantor space)**: every Borel subset of Cantor space
`ℕ → Bool` has cardinality either `≤ ℵ₀` or `2 ^ ℵ₀`. -/
theorem fact_borel_card_dichotomy {s : Set (ℕ → Bool)} (hs : MeasurableSet s) :
    #s ≤ ℵ₀ ∨ #s = 2 ^ ℵ₀ := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  exact fact_borel_card_dichotomy_space hs

/-- Every $\Pi^0_n(a)$ subset of Cantor space has cardinality either `≤ ℵ₀` or `2 ^ ℵ₀`. -/
theorem IsPi0In.card_dichotomy {n : ℕ} {a : ℕ → Bool} {s : Set (ℕ → Bool)} (hs : IsPi0In n a s) :
    #s ≤ ℵ₀ ∨ #s = 2 ^ ℵ₀ :=
  fact_borel_card_dichotomy hs.measurableSet

/-- Every $\Sigma^0_n(a)$ subset of Cantor space has cardinality either `≤ ℵ₀` or `2 ^ ℵ₀`. -/
theorem IsSigma0In.card_dichotomy {n : ℕ} {a : ℕ → Bool} {s : Set (ℕ → Bool)}
    (hs : IsSigma0In n a s) : #s ≤ ℵ₀ ∨ #s = 2 ^ ℵ₀ :=
  fact_borel_card_dichotomy hs.measurableSet

end BorelBridge

end Papers.arxiv_2603_27203
