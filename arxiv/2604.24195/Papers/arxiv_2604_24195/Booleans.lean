module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Trélat, Matteo Pouillat, "ZFLean: a
   framework for set-level mathematics in Lean", arXiv:2604.24195,
   https://arxiv.org/abs/2604.24195. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.SetTheory.ZFC.Basic

/-!
# Set-Theoretic Boolean Algebra (`ZFBool`)

This module formalizes the Boolean algebra construction and bridge from Sections 4.1 and 4.2 of
Vincent Trélat and Matteo Pouillat, "ZFLean: a framework for set-level mathematics in Lean"
(`arXiv:2604.24195`).

## Main definitions

* `Papers.arxiv_2604_24195.zfBoolSet`: the two-element ZFC set
  $\mathbb{B} = \{\varnothing, \{\varnothing\}\}$.
* `Papers.arxiv_2604_24195.ZFBool`: the extensional subtype
  $\{ x : \mathsf{ZFSet} // x \in \mathbb{B} \}$.
* `Papers.arxiv_2604_24195.ZFBool.casesOn`: case eliminator for `ZFBool` (`lst:zfbool-casesOn`).
* `Papers.arxiv_2604_24195.ZFBool.and`, `ZFBool.or`, `ZFBool.not`: Boolean operations on
  `ZFBool`, yielding a `BooleanAlgebra ZFBool` instance.
* `Papers.arxiv_2604_24195.zfBoolEquivBool`: type-level equivalence `ZFBool ≃ Bool`.

## Main results

* `Papers.arxiv_2604_24195.ZFBool.zfBoolSet_sdiff_not_mem`: witness that literal complement
  relative to $\mathbb{B}$ ($\mathbb{B} \setminus p$) never belongs to $\mathbb{B}$, whereas
  complement relative to $\top = \{\varnothing\}$ (or $\bigcup(\mathbb{B} \setminus \{p\})$)
  realizes Boolean negation on $\mathbb{B} = \mathcal{P}(\{\varnothing\})$.
* Algebraic laws from `lst:bool-lemmas` (`and_comm`, `and_assoc`, `and_true`, `and_intro`).
* `Papers.arxiv_2604_24195.ZFBool.and_or_distrib_left`: distributivity proved by transporting
  Lean's `Bool.and_or_distrib_left` along `zfBoolEquivBool` (Section 4.2 Example).
-/

public section

namespace Papers.arxiv_2604_24195

open scoped ZFSet

universe u v

/-- The set-theoretic Boolean false element $\bot \triangleq \varnothing$. -/
def zfBoolFalse : ZFSet.{u} := ∅

/-- The set-theoretic Boolean true element $\top \triangleq \{\varnothing\}$. -/
def zfBoolTrue : ZFSet.{u} := {∅}

/-- The canonical two-element ZFC Boolean set $\mathbb{B} \triangleq \{\bot, \top\}$. -/
def zfBoolSet : ZFSet.{u} := {zfBoolFalse, zfBoolTrue}

/-- $\bot \neq \top$ in `ZFSet`. -/
theorem zfBoolFalse_ne_zfBoolTrue : zfBoolFalse.{u} ≠ zfBoolTrue.{u} := by
  intro h
  have hmem : (∅ : ZFSet.{u}) ∈ zfBoolFalse.{u} := by
    rw [h]
    exact ZFSet.mem_singleton.mpr rfl
  exact ZFSet.notMem_empty ∅ hmem

/-- Membership characterization of `zfBoolSet`. -/
theorem mem_zfBoolSet_iff {x : ZFSet.{u}} :
    x ∈ zfBoolSet.{u} ↔ x = zfBoolFalse.{u} ∨ x = zfBoolTrue.{u} := by
  simp [zfBoolSet]

/-- The type of ZFC Booleans $\mathsf{ZFBool} \triangleq \{ x : \mathsf{ZFSet} // x \in \mathbb{B}
\}$ (Section 4.1). -/
@[expose]
def ZFBool : Type (u + 1) :=
  { x : ZFSet.{u} // x ∈ zfBoolSet.{u} }

namespace ZFBool

/-- Extensionality for `ZFBool`: two elements are equal iff their underlying sets are equal. -/
@[ext]
theorem ext {p q : ZFBool.{u}} (h : p.1 = q.1) : p = q :=
  Subtype.ext h

/-- The bottom element $\bot = \langle \varnothing, \cdot \rangle : \mathsf{ZFBool}$. -/
def false : ZFBool.{u} :=
  ⟨zfBoolFalse, mem_zfBoolSet_iff.mpr (Or.inl rfl)⟩

/-- The top element $\top = \langle \{\varnothing\}, \cdot \rangle : \mathsf{ZFBool}$. -/
def true : ZFBool.{u} :=
  ⟨zfBoolTrue, mem_zfBoolSet_iff.mpr (Or.inr rfl)⟩

/-- Every element of `ZFBool` is either `ZFBool.false` or `ZFBool.true`. -/
private theorem eq_false_or_eq_true (p : ZFBool.{u}) : p = ZFBool.false ∨ p = ZFBool.true := by
  rcases mem_zfBoolSet_iff.mp p.2 with h | h
  · exact Or.inl (ZFBool.ext h)
  · exact Or.inr (ZFBool.ext h)

/-- Conjunction on `ZFBool`, defined via set intersection (Section 4.1 Definition). -/
def and (p q : ZFBool.{u}) : ZFBool.{u} :=
  ⟨p.1 ∩ q.1, by
    rcases eq_false_or_eq_true p with rfl | rfl <;> rcases eq_false_or_eq_true q with rfl | rfl
    · have h : (∅ : ZFSet.{u}) ∩ ∅ = ∅ := by ext z; simp
      change zfBoolFalse ∩ zfBoolFalse ∈ zfBoolSet
      rw [zfBoolFalse, h]; exact ZFBool.false.2
    · have h : (∅ : ZFSet.{u}) ∩ {∅} = ∅ := by ext z; simp
      change zfBoolFalse ∩ zfBoolTrue ∈ zfBoolSet
      rw [zfBoolFalse, zfBoolTrue, h]; exact ZFBool.false.2
    · have h : ({∅} : ZFSet.{u}) ∩ ∅ = ∅ := by ext z; simp
      change zfBoolTrue ∩ zfBoolFalse ∈ zfBoolSet
      rw [zfBoolTrue, zfBoolFalse, h]; exact ZFBool.false.2
    · have h : ({∅} : ZFSet.{u}) ∩ {∅} = {∅} := by ext z; simp
      change zfBoolTrue ∩ zfBoolTrue ∈ zfBoolSet
      rw [zfBoolTrue, h]; exact ZFBool.true.2⟩

/-- Disjunction on `ZFBool`, defined via set union (Section 4.1). -/
def or (p q : ZFBool.{u}) : ZFBool.{u} :=
  ⟨p.1 ∪ q.1, by
    rcases eq_false_or_eq_true p with rfl | rfl <;> rcases eq_false_or_eq_true q with rfl | rfl
    · have h : (∅ : ZFSet.{u}) ∪ ∅ = ∅ := by ext z; simp
      change zfBoolFalse ∪ zfBoolFalse ∈ zfBoolSet
      rw [zfBoolFalse, h]; exact ZFBool.false.2
    · have h : (∅ : ZFSet.{u}) ∪ {∅} = {∅} := by ext z; simp
      change zfBoolFalse ∪ zfBoolTrue ∈ zfBoolSet
      rw [zfBoolFalse, zfBoolTrue, h]; exact ZFBool.true.2
    · have h : ({∅} : ZFSet.{u}) ∪ ∅ = {∅} := by ext z; simp
      change zfBoolTrue ∪ zfBoolFalse ∈ zfBoolSet
      rw [zfBoolTrue, zfBoolFalse, h]; exact ZFBool.true.2
    · have h : ({∅} : ZFSet.{u}) ∪ {∅} = {∅} := by ext z; simp
      change zfBoolTrue ∪ zfBoolTrue ∈ zfBoolSet
      rw [zfBoolTrue, h]; exact ZFBool.true.2⟩

/-- Negation on `ZFBool`, defined as complement relative to $\top = \{\varnothing\}$ (the top
element of the powerset Boolean algebra $\mathbb{B} = \mathcal{P}(\{\varnothing\})$). -/
def not (p : ZFBool.{u}) : ZFBool.{u} :=
  ⟨zfBoolTrue \ p.1, by
    rcases eq_false_or_eq_true p with rfl | rfl
    · have h : ({∅} : ZFSet.{u}) \ ∅ = {∅} := by ext z; simp
      change zfBoolTrue \ zfBoolFalse ∈ zfBoolSet
      rw [zfBoolTrue, zfBoolFalse, h]; exact ZFBool.true.2
    · have h : ({∅} : ZFSet.{u}) \ {∅} = ∅ := by ext z; simp
      change zfBoolTrue \ zfBoolTrue ∈ zfBoolSet
      rw [zfBoolTrue, h]; exact ZFBool.false.2⟩

/-- Boolean algebra instance on `ZFBool` (Section 4.1). Provides the unique canonical `Bot` and
`Top` instances on `ZFBool`. -/
instance instBooleanAlgebra : BooleanAlgebra ZFBool.{u} where
  le p q := p.1 ⊆ q.1
  le_refl p := subset_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := ZFBool.ext (le_antisymm h₁ h₂)
  sup := ZFBool.or
  le_sup_left p q := by intro z hz; exact ZFSet.mem_union.mpr (Or.inl hz)
  le_sup_right p q := by intro z hz; exact ZFSet.mem_union.mpr (Or.inr hz)
  sup_le p q r hp hq := by
    intro z hz; exact (ZFSet.mem_union.mp hz).elim (fun h ↦ hp h) (fun h ↦ hq h)
  inf := ZFBool.and
  inf_le_left p q := by intro z hz; exact (ZFSet.mem_inter.mp hz).1
  inf_le_right p q := by intro z hz; exact (ZFSet.mem_inter.mp hz).2
  le_inf p q r hp hq := by intro z hz; exact ZFSet.mem_inter.mpr ⟨hp hz, hq hz⟩
  le_sup_inf p q r := by
    change ((p.or q).and (p.or r)).1 ⊆ (p.or (q.and r)).1
    rcases eq_false_or_eq_true p with rfl | rfl <;>
      rcases eq_false_or_eq_true q with rfl | rfl <;>
      rcases eq_false_or_eq_true r with rfl | rfl <;>
      intro z hz <;>
      simp only [ZFBool.or, ZFBool.and, ZFBool.false, ZFBool.true, zfBoolFalse, zfBoolTrue,
        ZFSet.mem_inter, ZFSet.mem_union, ZFSet.notMem_empty, ZFSet.mem_singleton,
        or_false, false_or, and_false, false_and, and_self, or_self] at hz ⊢ <;>
      exact hz
  top := ZFBool.true
  le_top p := by
    rcases eq_false_or_eq_true p with rfl | rfl
    · exact ZFSet.empty_subset _
    · exact subset_rfl
  bot := ZFBool.false
  bot_le p := by exact ZFSet.empty_subset _
  compl := ZFBool.not
  sdiff p q := p.and q.not
  himp p q := p.not.or q
  inf_compl_le_bot p := by
    change (p.and p.not).1 ⊆ ZFBool.false.1
    rcases eq_false_or_eq_true p with rfl | rfl <;>
      intro z hz <;> simp [ZFBool.and, ZFBool.not, ZFBool.false, ZFBool.true, zfBoolFalse,
        zfBoolTrue] at hz
  top_le_sup_compl p := by
    change ZFBool.true.1 ⊆ (p.or p.not).1
    rcases eq_false_or_eq_true p with rfl | rfl <;>
      intro z hz <;>
      simp only [ZFBool.or, ZFBool.not, ZFBool.false, ZFBool.true, zfBoolFalse, zfBoolTrue,
        ZFSet.mem_union, ZFSet.mem_sdiff, ZFSet.notMem_empty, ZFSet.mem_singleton,
        not_false_eq_true, and_true, false_or, and_not_self, or_false] at hz ⊢ <;>
      exact hz
  sdiff_eq _ _ := by rfl
  himp_eq p q := by
    change p.not.or q = q.or p.not
    apply ZFBool.ext; ext z; simp [ZFBool.or, _root_.or_comm]

instance instInhabited : Inhabited ZFBool.{u} := ⟨⊥⟩

/-- Underlying set of `⊥ : ZFBool` is `∅`. -/
@[simp]
theorem val_bot : (⊥ : ZFBool.{u}).1 = ∅ := by rfl

/-- Underlying set of `⊤ : ZFBool` is `{∅}`. -/
@[simp]
theorem val_top : (⊤ : ZFBool.{u}).1 = {∅} := by rfl

/-- `⊥ ≠ ⊤` in `ZFBool`. -/
theorem bot_ne_top : (⊥ : ZFBool.{u}) ≠ ⊤ := fun h ↦
  zfBoolFalse_ne_zfBoolTrue (congrArg Subtype.val h)

/-- Every element of `ZFBool` is either `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top (p : ZFBool.{u}) : p = ⊥ ∨ p = ⊤ :=
  eq_false_or_eq_true p

/-- Case eliminator for `ZFBool` (`lst:zfbool-casesOn`). -/
@[cases_eliminator]
noncomputable def casesOn {motive : ZFBool.{u} → Sort v} (p : ZFBool.{u})
    (false : motive ⊥) (true : motive ⊤) : motive p :=
  let _ : Decidable (p = ⊥) := Classical.propDecidable _
  if h : p = ⊥ then h ▸ false
  else
    have ht : p = ⊤ := (eq_bot_or_eq_top p).resolve_left h
    ht ▸ true

/-- Computation rule for `ZFBool.casesOn` on `⊥`. -/
@[simp]
theorem casesOn_bot {motive : ZFBool.{u} → Sort v}
    (false : motive ⊥) (true : motive ⊤) :
    ZFBool.casesOn ⊥ false true = false := by
  unfold casesOn
  simp

/-- Computation rule for `ZFBool.casesOn` on `⊤`. -/
@[simp]
theorem casesOn_top {motive : ZFBool.{u} → Sort v}
    (false : motive ⊥) (true : motive ⊤) :
    ZFBool.casesOn ⊤ false true = true := by
  unfold casesOn
  simp [bot_ne_top.symm]

/-- Witness for the Section 4.1 formalization note: the literal set-theoretic complement
$\mathbb{B} \setminus p$ relative to $\mathbb{B} = \{\varnothing, \{\varnothing\}\}$ never lies
in $\mathbb{B}$ for any $p \in \mathbb{B}$. -/
theorem zfBoolSet_sdiff_not_mem (p : ZFBool.{u}) : zfBoolSet.{u} \ p.1 ∉ zfBoolSet.{u} := by
  intro hmem
  rcases eq_bot_or_eq_top p with rfl | rfl
  · rcases mem_zfBoolSet_iff.mp hmem with h0 | h1
    · have : (∅ : ZFSet.{u}) ∈ zfBoolFalse.{u} := by
        rw [← h0]
        simp [zfBoolSet, zfBoolFalse]
      exact ZFSet.notMem_empty ∅ this
    · have hmem1 : ({∅} : ZFSet.{u}) ∈ zfBoolTrue.{u} := by
        rw [← h1]
        simp [zfBoolSet, zfBoolTrue]
      exact ZFSet.mem_irrefl {∅} hmem1
  · have hne : ({∅} : ZFSet.{u}) ≠ ∅ := zfBoolFalse_ne_zfBoolTrue.symm
    rcases mem_zfBoolSet_iff.mp hmem with h0 | h1
    · have : ({∅} : ZFSet.{u}) ∈ zfBoolFalse.{u} := by
        rw [← h0]
        simp [zfBoolSet, zfBoolTrue, hne]
      exact ZFSet.notMem_empty {∅} this
    · have hmem1 : ({∅} : ZFSet.{u}) ∈ zfBoolTrue.{u} := by
        rw [← h1]
        simp [zfBoolSet, zfBoolTrue, hne]
      exact ZFSet.mem_irrefl {∅} hmem1

/-- Negation also coincides with $\bigcup (\mathbb{B} \setminus \{p\})$. -/
theorem val_not_eq_sUnion_sdiff_singleton (p : ZFBool.{u}) :
    p.not.1 = ⋃₀ (zfBoolSet.{u} \ {p.1}) := by
  rcases eq_bot_or_eq_top p with rfl | rfl
  · have h1 : zfBoolSet.{u} \ {∅} = {{∅}} := by
      ext z
      simp only [ZFSet.mem_sdiff, mem_zfBoolSet_iff, ZFSet.mem_singleton, zfBoolFalse, zfBoolTrue]
      constructor
      · rintro ⟨rfl | rfl, hne⟩
        · exact (hne rfl).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, zfBoolFalse_ne_zfBoolTrue.symm⟩
    have h2 : ({∅} : ZFSet.{u}) \ ∅ = {∅} := by ext z; simp
    simp [not, zfBoolTrue, h1, h2]
  · have h1 : zfBoolSet.{u} \ {{∅}} = {∅} := by
      ext z
      simp only [ZFSet.mem_sdiff, mem_zfBoolSet_iff, ZFSet.mem_singleton, zfBoolFalse, zfBoolTrue]
      constructor
      · rintro ⟨rfl | rfl, hne⟩
        · rfl
        · exact (hne rfl).elim
      · rintro rfl
        exact ⟨Or.inl rfl, zfBoolFalse_ne_zfBoolTrue⟩
    have h2 : ({∅} : ZFSet.{u}) \ {∅} = ∅ := by ext z; simp
    simp [not, zfBoolTrue, h1, h2]

/-- Conjunction with `⊥` on the left. -/
@[simp] theorem bot_and (p : ZFBool.{u}) : ZFBool.and ⊥ p = ⊥ := by
  apply ZFBool.ext; ext z; simp [and]

/-- Conjunction with `⊥` on the right. -/
@[simp] theorem and_bot (p : ZFBool.{u}) : ZFBool.and p ⊥ = ⊥ := by
  apply ZFBool.ext; ext z; simp [and]

/-- Conjunction with `⊤` on the left. -/
@[simp] theorem top_and (p : ZFBool.{u}) : ZFBool.and ⊤ p = p := by
  rcases eq_bot_or_eq_top p with rfl | rfl <;> apply ZFBool.ext <;> ext z <;> simp [and]

/-- Conjunction with `⊤` on the right (`lst:bool-lemmas`: `and_true`). -/
@[simp] theorem and_true (p : ZFBool.{u}) : ZFBool.and p ⊤ = p := by
  rcases eq_bot_or_eq_top p with rfl | rfl <;> apply ZFBool.ext <;> ext z <;> simp [and]

/-- Commutativity of conjunction (`lst:bool-lemmas`: `and_comm`). -/
theorem and_comm (p q : ZFBool.{u}) : p.and q = q.and p := by
  apply ZFBool.ext; ext z; simp [and, _root_.and_comm]

/-- Associativity of conjunction (`lst:bool-lemmas`: `and_assoc`). -/
theorem and_assoc (p q r : ZFBool.{u}) : (p.and q).and r = p.and (q.and r) := by
  apply ZFBool.ext; ext z; simp [and, _root_.and_assoc]

/-- Introduction rule for conjunction (`lst:bool-lemmas`: `and_intro`). -/
theorem and_intro (p q : ZFBool.{u}) : p = ⊤ ∧ q = ⊤ → p.and q = ⊤ := by
  rintro ⟨rfl, rfl⟩
  exact and_true ⊤

/-- Disjunction with `⊥` on the left. -/
@[simp] theorem bot_or (p : ZFBool.{u}) : ZFBool.or ⊥ p = p := by
  apply ZFBool.ext; ext z; simp [or]

/-- Disjunction with `⊥` on the right. -/
@[simp] theorem or_bot (p : ZFBool.{u}) : ZFBool.or p ⊥ = p := by
  apply ZFBool.ext; ext z; simp [or]

/-- Disjunction with `⊤` on the left. -/
@[simp] theorem top_or (p : ZFBool.{u}) : ZFBool.or ⊤ p = ⊤ := by
  rcases eq_bot_or_eq_top p with rfl | rfl <;> apply ZFBool.ext <;> ext z <;> simp [or]

/-- Disjunction with `⊤` on the right. -/
@[simp] theorem or_top (p : ZFBool.{u}) : ZFBool.or p ⊤ = ⊤ := by
  rcases eq_bot_or_eq_top p with rfl | rfl <;> apply ZFBool.ext <;> ext z <;> simp [or]

/-- Negation of `⊥` is `⊤`. -/
@[simp] theorem not_bot : ZFBool.not (⊥ : ZFBool.{u}) = ⊤ := by
  apply ZFBool.ext; ext z; simp [not, zfBoolTrue]

/-- Negation of `⊤` is `⊥`. -/
@[simp] theorem not_top : ZFBool.not (⊤ : ZFBool.{u}) = ⊥ := by
  apply ZFBool.ext; ext z; simp [not, zfBoolTrue]

end ZFBool

/-- Canonical bridge `ZFBool ≃ Bool` between set-theoretic Booleans and Lean's native `Bool`
(Section 4.2). -/
noncomputable def zfBoolEquivBool : ZFBool.{u} ≃ Bool where
  toFun p := ZFBool.casesOn (motive := fun _ ↦ Bool) p false true
  invFun b := if b then ⊤ else ⊥
  left_inv p := by
    rcases ZFBool.eq_bot_or_eq_top p with rfl | rfl <;> simp
  right_inv b := by
    cases b <;> simp

/-- `zfBoolEquivBool` maps `⊥` to `false`. -/
@[simp]
theorem zfBoolEquivBool_bot : zfBoolEquivBool (⊥ : ZFBool.{u}) = false := by
  simp [zfBoolEquivBool]

/-- `zfBoolEquivBool` maps `⊤` to `true`. -/
@[simp]
theorem zfBoolEquivBool_top : zfBoolEquivBool (⊤ : ZFBool.{u}) = true := by
  simp [zfBoolEquivBool]

/-- `zfBoolEquivBool` preserves conjunction. -/
theorem zfBoolEquivBool_and (p q : ZFBool.{u}) :
    zfBoolEquivBool (p.and q) = (zfBoolEquivBool p && zfBoolEquivBool q) := by
  rcases ZFBool.eq_bot_or_eq_top p with rfl | rfl <;>
    rcases ZFBool.eq_bot_or_eq_top q with rfl | rfl <;> simp

/-- `zfBoolEquivBool` preserves disjunction. -/
theorem zfBoolEquivBool_or (p q : ZFBool.{u}) :
    zfBoolEquivBool (p.or q) = (zfBoolEquivBool p || zfBoolEquivBool q) := by
  rcases ZFBool.eq_bot_or_eq_top p with rfl | rfl <;>
    rcases ZFBool.eq_bot_or_eq_top q with rfl | rfl <;> simp

/-- `zfBoolEquivBool` preserves negation. -/
theorem zfBoolEquivBool_not (p : ZFBool.{u}) :
    zfBoolEquivBool p.not = !(zfBoolEquivBool p) := by
  rcases ZFBool.eq_bot_or_eq_top p with rfl | rfl <;> simp

/-- Left distributivity of conjunction over disjunction on `ZFBool`, proved by transporting
`Bool.and_or_distrib_left` along `zfBoolEquivBool` (Section 4.2 Example). -/
theorem ZFBool.and_or_distrib_left (p q r : ZFBool.{u}) :
    p.and (q.or r) = (p.and q).or (p.and r) := by
  apply zfBoolEquivBool.injective
  rw [zfBoolEquivBool_and, zfBoolEquivBool_or, zfBoolEquivBool_or,
    zfBoolEquivBool_and, zfBoolEquivBool_and]
  exact Bool.and_or_distrib_left _ _ _

end Papers.arxiv_2604_24195

end
