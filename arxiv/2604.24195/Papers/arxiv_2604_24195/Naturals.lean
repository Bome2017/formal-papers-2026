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

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Order.Hom.Basic
public import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Tactic.Ring

/-!
# Set-Theoretic Natural Numbers (`ZFNat`)

This module formalizes the set-theoretic construction of natural numbers, their well-founded
recursor, arithmetic, linear order, commutative semiring structure, and type-level bridge from
Sections 4.1 and 4.2 of Vincent Trélat and Matteo Pouillat, "ZFLean: a framework for set-level
mathematics in Lean" (`arXiv:2604.24195`).

## Main definitions

* `Papers.arxiv_2604_24195.IsInductive`: inductive ZFC sets ($\varnothing \in X$ and closed under
  $n \mapsto n \cup \{n\}$).
* `Papers.arxiv_2604_24195.zfNatSet`: the smallest inductive set
  $\mathbb{N} = \bigcap \{ X \subseteq S^\infty \mid X \text{ inductive} \}$ (`def:nat`).
* `Papers.arxiv_2604_24195.ZFNat`: the extensional subtype
  $\{ n : \mathsf{ZFSet} // n \in \mathbb{N} \}$, equipped with `ZFNat.zero`, `ZFNat.succ`,
  `ZFNat.rec` (`@[induction_eliminator]`), `ZFNat.pred`, `ZFNat.add`, `ZFNat.sub`, `ZFNat.mul`,
  `LinearOrder ZFNat`, and `CommSemiring ZFNat`.
* `Papers.arxiv_2604_24195.zfNatEquivNat`, `zfNatRingEquivNat`, `zfNatOrderIsoNat`: bridges
  between `ZFNat` and Lean's native `ℕ`.

## Main results

* `Papers.arxiv_2604_24195.zfNatSet_eq_sInter_of_isInductive`: `def:nat` is independent of the
  choice of inductive set $S^\infty$ (Section 4.1 Remark).
* `Papers.arxiv_2604_24195.zfNatSet_eq_omega`: `zfNatSet` coincides with `ZFSet.omega`.
* `Papers.arxiv_2604_24195.ZFNat.sub_add_distrib`, `ZFNat.left_distrib`, `ZFNat.mul_lt_mono`
  (`lst:nat-lemmas`).
* `Papers.arxiv_2604_24195.ZFNat.binomial_sq`: $(a + b)^2 = a^2 + 2ab + b^2$ proved by `ring`
  (`ex:nat-ring`).
-/

public section

namespace Papers.arxiv_2604_24195

open scoped ZFSet

universe u v

/-- A ZFC set `X` is inductive if $\varnothing \in X$ and $X$ is closed under $n \mapsto n \cup
\{n\}$ (Section 4.1 Definition). -/
def IsInductive (X : ZFSet.{u}) : Prop :=
  ∅ ∈ X ∧ ∀ n ∈ X, n ∪ {n} ∈ X

/-- Helper: $n \cup \{n\} = \mathrm{insert}\ n\ n$. -/
private theorem union_singleton_eq_insert (n : ZFSet.{u}) : n ∪ {n} = insert n n := by
  ext z
  simp [or_comm]

/-- Mathlib's `ZFSet.omega` is an inductive set. -/
theorem isInductive_omega : IsInductive ZFSet.omega.{u} := by
  refine ⟨ZFSet.omega_zero, fun n hn ↦ ?_⟩
  rw [union_singleton_eq_insert]
  exact ZFSet.omega_succ hn

/-- Existence of an inductive set (Axiom of Infinity). -/
theorem exists_isInductive : ∃ S : ZFSet.{u}, IsInductive S :=
  ⟨ZFSet.omega, isInductive_omega⟩

/-- A classically chosen inductive set $S^\infty$ (Section 4.1). -/
noncomputable def sInf : ZFSet.{u} :=
  Classical.choose exists_isInductive

/-- The chosen set $S^\infty$ is inductive. -/
theorem isInductive_sInf : IsInductive sInf.{u} :=
  Classical.choose_spec exists_isInductive

/-- The set of natural numbers $\mathbb{N} \triangleq \bigcap \{ X \subseteq S^\infty \mid X \text{
is inductive} \}$ (`def:nat`). -/
noncomputable def zfNatSet : ZFSet.{u} :=
  ⋂₀ (sInf.{u}.powerset.sep IsInductive)

/-- The family of inductive subsets of `S` is nonempty whenever `S` is inductive. -/
private theorem inductiveSubsets_nonempty {S : ZFSet.{u}} (hS : IsInductive S) :
    (S.powerset.sep IsInductive).Nonempty :=
  ⟨S, ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr subset_rfl, hS⟩⟩

/-- Intersection of two inductive sets is inductive. -/
theorem isInductive_inter {X Y : ZFSet.{u}} (hX : IsInductive X) (hY : IsInductive Y) :
    IsInductive (X ∩ Y) := by
  refine ⟨ZFSet.mem_inter.mpr ⟨hX.1, hY.1⟩, fun n hn ↦ ?_⟩
  obtain ⟨hnX, hnY⟩ := ZFSet.mem_inter.mp hn
  exact ZFSet.mem_inter.mpr ⟨hX.2 n hnX, hY.2 n hnY⟩

/-- The set `zfNatSet` is inductive. -/
theorem isInductive_zfNatSet : IsInductive zfNatSet.{u} := by
  have hne := inductiveSubsets_nonempty isInductive_sInf.{u}
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [zfNatSet, ZFSet.mem_sInter hne]
    intro X hX
    exact (ZFSet.mem_sep.mp hX).2.1
  · rw [zfNatSet, ZFSet.mem_sInter hne] at hn ⊢
    intro X hX
    exact (ZFSet.mem_sep.mp hX).2.2 n (hn X hX)

/-- `zfNatSet` is contained in every inductive set. -/
theorem zfNatSet_subset_of_isInductive {Y : ZFSet.{u}} (hY : IsInductive Y) :
    zfNatSet.{u} ⊆ Y := by
  intro n hn
  have hne := inductiveSubsets_nonempty isInductive_sInf.{u}
  have hmem : sInf.{u} ∩ Y ∈ sInf.{u}.powerset.sep IsInductive := by
    refine ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ?_, isInductive_inter isInductive_sInf hY⟩
    intro z hz
    exact (ZFSet.mem_inter.mp hz).1
  exact (ZFSet.mem_inter.mp ((ZFSet.mem_sInter hne).mp hn (sInf ∩ Y) hmem)).2

/-- `def:nat` is agnostic to the choice of inductive set $S^\infty$ (Section 4.1 Remark). -/
theorem zfNatSet_eq_sInter_of_isInductive {S : ZFSet.{u}} (hS : IsInductive S) :
    ⋂₀ (S.powerset.sep IsInductive) = zfNatSet.{u} := by
  have hne := inductiveSubsets_nonempty hS
  ext n
  constructor
  · intro hn
    have hmem : S ∩ zfNatSet.{u} ∈ S.powerset.sep IsInductive := by
      refine ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ?_,
        isInductive_inter hS isInductive_zfNatSet⟩
      intro z hz
      exact (ZFSet.mem_inter.mp hz).1
    exact (ZFSet.mem_inter.mp ((ZFSet.mem_sInter hne).mp hn (S ∩ zfNatSet) hmem)).2
  · intro hn
    rw [ZFSet.mem_sInter hne]
    intro X hX
    exact zfNatSet_subset_of_isInductive (ZFSet.mem_sep.mp hX).2 hn

/-- `zfNatSet` coincides with Mathlib's `ZFSet.omega`. -/
theorem zfNatSet_eq_omega : zfNatSet.{u} = ZFSet.omega.{u} := by
  apply le_antisymm (zfNatSet_subset_of_isInductive isInductive_omega)
  intro x hx
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨⟨k⟩, hk⟩ := hx
    have hmem_ofNat : ∀ m : ℕ, ZFSet.mk (PSet.ofNat.{u} m) ∈ zfNatSet.{u} := by
      intro m
      induction m with
      | zero => exact isInductive_zfNatSet.1
      | succ m ih =>
        have hstep : ZFSet.mk (PSet.ofNat.{u} (m + 1)) =
            ZFSet.mk (PSet.ofNat.{u} m) ∪ {ZFSet.mk (PSet.ofNat.{u} m)} := by
          rw [union_singleton_eq_insert]
          rfl
        rw [hstep]
        exact isInductive_zfNatSet.2 _ ih
    have heq : ZFSet.mk p = ZFSet.mk (PSet.ofNat.{u} k) := ZFSet.sound hk
    rw [ZFSet.mk_eq, heq]
    exact hmem_ofNat k

/-- The set-theoretic type of natural numbers
$\mathsf{ZFNat} \triangleq \{ n : \mathsf{ZFSet} // n \in \mathbb{N} \}$ (Section 4.1). -/
@[expose]
def ZFNat : Type (u + 1) :=
  { n : ZFSet.{u} // n ∈ zfNatSet.{u} }

namespace ZFNat

/-- Extensionality for `ZFNat`. -/
@[ext]
theorem ext {m n : ZFNat.{u}} (h : m.1 = n.1) : m = n :=
  Subtype.ext h

/-- The natural number $0_{\mathbb{N}} \triangleq \varnothing$. -/
noncomputable def zero : ZFNat.{u} :=
  ⟨∅, isInductive_zfNatSet.1⟩

/-- The successor operation $\mathsf{succ}(n) \triangleq n \cup \{n\}$ (Section 4.1). -/
noncomputable def succ (n : ZFNat.{u}) : ZFNat.{u} :=
  ⟨n.1 ∪ {n.1}, isInductive_zfNatSet.2 n.1 n.2⟩

/-- The natural number $1_{\mathbb{N}} \triangleq \mathsf{succ}(0_{\mathbb{N}})$. -/
noncomputable def one : ZFNat.{u} :=
  succ zero

/-- Underlying set of `succ n`. -/
@[simp]
theorem val_succ (n : ZFNat.{u}) : (succ n).1 = n.1 ∪ {n.1} := by rfl

/-- Zero is not a successor. -/
private theorem succ_ne_zero_raw (n : ZFNat.{u}) : succ n ≠ zero := by
  intro h
  have hmem : n.1 ∈ zero.{u}.1 := by
    rw [← h, val_succ]
    exact ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
  exact ZFSet.notMem_empty n.1 hmem

/-- `succ` is injective on `ZFNat`. -/
theorem succ_injective : Function.Injective (@succ.{u}) := by
  intro m n h
  have hval : m.1 ∪ {m.1} = n.1 ∪ {n.1} := congrArg Subtype.val h
  have hm : m.1 ∈ n.1 ∪ {n.1} := by
    rw [← hval]
    exact ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
  have hn : n.1 ∈ m.1 ∪ {m.1} := by
    rw [hval]
    exact ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
  rcases ZFSet.mem_union.mp hm with hmn | hmeq
  · rcases ZFSet.mem_union.mp hn with hnm | hneq
    · exact (ZFSet.mem_asymm hmn hnm).elim
    · exact ZFNat.ext (ZFSet.mem_singleton.mp hneq).symm
  · exact ZFNat.ext (ZFSet.mem_singleton.mp hmeq)

/-- Raw induction principle on `ZFNat` derived directly from minimality of `zfNatSet`. -/
private theorem induction_raw {P : ZFNat.{u} → Prop} (h0 : P zero)
    (hs : ∀ n, P n → P (succ n)) : ∀ n : ZFNat.{u}, P n := by
  let S : ZFSet.{u} := zfNatSet.{u}.sep fun x ↦ ∀ hx : x ∈ zfNatSet.{u}, P ⟨x, hx⟩
  have hS : IsInductive S := by
    refine ⟨ZFSet.mem_sep.mpr ⟨isInductive_zfNatSet.1, fun _ ↦ h0⟩, fun x hx ↦ ?_⟩
    obtain ⟨hxN, hPx⟩ := ZFSet.mem_sep.mp hx
    refine ZFSet.mem_sep.mpr ⟨isInductive_zfNatSet.2 x hxN, fun _ ↦ ?_⟩
    exact hs ⟨x, hxN⟩ (hPx hxN)
  intro n
  have hnS : n.1 ∈ S := zfNatSet_subset_of_isInductive hS n.2
  exact (ZFSet.mem_sep.mp hnS).2 n.2

/-- Every `ZFNat` is either `zero` or a successor `succ m`. -/
private theorem eq_zero_or_exists_succ_raw (n : ZFNat.{u}) :
    n = zero ∨ ∃ m : ZFNat.{u}, n = succ m := by
  induction n using induction_raw with
  | h0 => exact Or.inl rfl
  | hs m _ => exact Or.inr ⟨m, rfl⟩

/-- Every element of a `ZFNat` is a subset of it (transitivity of von Neumann numerals). -/
theorem mem_subset_self (n : ZFNat.{u}) : ∀ x ∈ n.1, x ⊆ n.1 := by
  induction n using induction_raw with
  | h0 =>
    intro x hx
    exact (ZFSet.notMem_empty x hx).elim
  | hs m ih =>
    intro x hx z hz
    rw [val_succ] at hx ⊢
    rcases ZFSet.mem_union.mp hx with hxm | hxeq
    · exact ZFSet.mem_union.mpr (Or.inl (ih x hxm hz))
    · rw [ZFSet.mem_singleton.mp hxeq] at hz
      exact ZFSet.mem_union.mpr (Or.inl hz)

/-- Every set-theoretic element of a `ZFNat` is itself in `zfNatSet`. -/
theorem mem_zfNatSet_of_mem (n : ZFNat.{u}) : ∀ x ∈ n.1, x ∈ zfNatSet.{u} := by
  induction n using induction_raw with
  | h0 =>
    intro x hx
    exact (ZFSet.notMem_empty x hx).elim
  | hs m ih =>
    intro x hx
    rcases ZFSet.mem_union.mp hx with hxm | hxeq
    · exact ih x hxm
    · rw [ZFSet.mem_singleton.mp hxeq]
      exact m.2

/-! ### Ordering on `ZFNat` -/

private theorem mem_irrefl_nat (n : ZFNat.{u}) : n.1 ∉ n.1 :=
  ZFSet.mem_irrefl n.1

private theorem mem_trans_nat {a b c : ZFNat.{u}} (hab : a.1 ∈ b.1) (hbc : b.1 ∈ c.1) :
    a.1 ∈ c.1 :=
  mem_subset_self c b.1 hbc hab

private theorem mem_succ_iff_raw {m n : ZFNat.{u}} :
    m.1 ∈ (succ n).1 ↔ m.1 ∈ n.1 ∨ m = n := by
  simp only [val_succ, ZFSet.mem_union, ZFSet.mem_singleton]
  exact or_congr_right ⟨fun h ↦ ZFNat.ext h, fun h ↦ congrArg Subtype.val h⟩

private theorem zero_le_raw (n : ZFNat.{u}) : zero.1 ∈ n.1 ∨ zero = n := by
  induction n using induction_raw with
  | h0 => exact Or.inr rfl
  | hs m ih => exact Or.inl (mem_succ_iff_raw.mpr ih)

private theorem succ_mem_succ_iff_raw {m n : ZFNat.{u}} :
    (succ m).1 ∈ (succ n).1 ↔ m.1 ∈ n.1 := by
  induction n using induction_raw with
  | h0 =>
    constructor
    · intro h
      rcases mem_succ_iff_raw.mp h with hlt | heq
      · exact (ZFSet.notMem_empty _ hlt).elim
      · exact (succ_ne_zero_raw m heq).elim
    · intro h
      exact (ZFSet.notMem_empty _ h).elim
  | hs k ih =>
    rw [mem_succ_iff_raw, ih, succ_injective.eq_iff, mem_succ_iff_raw]

private theorem mem_trichotomy_raw (m n : ZFNat.{u}) :
    m.1 ∈ n.1 ∨ m = n ∨ n.1 ∈ m.1 := by
  induction n using induction_raw generalizing m with
  | h0 =>
    rcases eq_zero_or_exists_succ_raw m with rfl | ⟨k, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (mem_succ_iff_raw.mpr (zero_le_raw k)))
  | hs k ih =>
    rcases eq_zero_or_exists_succ_raw m with rfl | ⟨j, rfl⟩
    · exact Or.inl (mem_succ_iff_raw.mpr (zero_le_raw k))
    · rcases ih j with hlt | rfl | hgt
      · exact Or.inl (succ_mem_succ_iff_raw.mpr hlt)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (succ_mem_succ_iff_raw.mpr hgt))

/-- Linear order on `ZFNat` with `m < n ↔ m.1 ∈ n.1` and `m ≤ n ↔ m < n ∨ m = n` (Section 4.1).
Provides the unique canonical `LE` and `LT` instances on `ZFNat`. -/
noncomputable instance instLinearOrder : LinearOrder ZFNat.{u} where
  le m n := m.1 ∈ n.1 ∨ m = n
  lt m n := m.1 ∈ n.1
  le_refl _ := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with hab | rfl
    · rcases hbc with hbc | rfl
      · exact Or.inl (mem_trans_nat hab hbc)
      · exact Or.inl hab
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with hab | rfl
    · rcases hba with hba | rfl
      · exact (mem_irrefl_nat a (mem_trans_nat hab hba)).elim
      · rfl
    · rfl
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨Or.inl hab, fun hba ↦ ?_⟩
      rcases hba with hba | hba
      · exact mem_irrefl_nat a (mem_trans_nat hab hba)
      · rw [hba] at hab
        exact mem_irrefl_nat a hab
    · rintro ⟨hab | rfl, hnot⟩
      · exact hab
      · exact (hnot (Or.inr rfl)).elim
  le_total a b := by
    rcases mem_trichotomy_raw a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

/-- Characterization of `<` on `ZFNat`. -/
theorem lt_iff_mem {m n : ZFNat.{u}} : m < n ↔ m.1 ∈ n.1 := by rfl

/-- Characterization of `≤` on `ZFNat`. -/
theorem le_iff_lt_or_eq {m n : ZFNat.{u}} : m ≤ n ↔ m < n ∨ m = n := by rfl

/-- `m < succ n ↔ m ≤ n`. -/
theorem lt_succ_iff {m n : ZFNat.{u}} : m < succ n ↔ m ≤ n :=
  mem_succ_iff_raw

/-- `succ` strictly preserves `<`. -/
theorem succ_lt_succ_iff {m n : ZFNat.{u}} : succ m < succ n ↔ m < n :=
  succ_mem_succ_iff_raw

/-- Well-foundedness of `<` on `ZFNat`. -/
theorem lt_wf : WellFounded (fun m n : ZFNat.{u} ↦ m < n) :=
  InvImage.wf (fun n : ZFNat.{u} ↦ n.1) ZFSet.mem_wf

/-- Strong induction on `ZFNat` derived from well-foundedness of `∈`. -/
theorem strong_induction {P : ZFNat.{u} → Prop}
    (h : ∀ n : ZFNat.{u}, (∀ m : ZFNat.{u}, m < n → P m) → P n) :
    ∀ n : ZFNat.{u}, P n :=
  lt_wf.induction (C := P) (h := h)

/-! ### Well-Founded Recursor `ZFNat.rec` (`lst:nat-rec`) -/

/-- Well-founded recursor for `ZFNat` tagged `@[induction_eliminator]` (`lst:nat-rec`). -/
@[induction_eliminator]
noncomputable def rec {motive : ZFNat.{u} → Sort v} (n : ZFNat.{u})
    (hzero : motive zero) (hsucc : ∀ x, motive x → motive (succ x)) : motive n :=
  lt_wf.fix
    (C := motive)
    (fun m f ↦
      let _ : Decidable (m = zero) := Classical.propDecidable _
      if h0 : m = zero then h0 ▸ hzero
      else
        have hex : ∃ x : ZFNat.{u}, m = ZFNat.succ x :=
          (eq_zero_or_exists_succ_raw m).resolve_left h0
        let x := Classical.choose hex
        have hx : m = ZFNat.succ x := Classical.choose_spec hex
        have hlt : x < m := by
          rw [hx]
          exact lt_succ_iff.mpr (le_refl x)
        hx ▸ hsucc x (f x hlt))
    n

private theorem rec_zero_raw {motive : ZFNat.{u} → Sort v}
    (hzero : motive zero) (hsucc : ∀ x, motive x → motive (succ x)) :
    ZFNat.rec zero hzero hsucc = hzero := by
  unfold rec
  rw [WellFounded.fix_eq]
  simp

/-- Computation rule for `ZFNat.rec` on `succ n`. -/
@[simp]
theorem rec_succ {motive : ZFNat.{u} → Sort v} (n : ZFNat.{u})
    (hzero : motive zero) (hsucc : ∀ x, motive x → motive (succ x)) :
    ZFNat.rec (ZFNat.succ n) hzero hsucc = hsucc n (ZFNat.rec n hzero hsucc) := by
  unfold rec
  rw [WellFounded.fix_eq]
  have hne : ¬ ZFNat.succ n = zero := succ_ne_zero_raw n
  simp only [hne, ↓reduceDIte]
  have hex : ∃ x : ZFNat.{u}, ZFNat.succ n = ZFNat.succ x :=
    (eq_zero_or_exists_succ_raw (ZFNat.succ n)).resolve_left hne
  have hchoose : Classical.choose hex = n :=
    succ_injective (Classical.choose_spec hex).symm
  apply eq_of_heq
  refine (eqRec_heq _ _).trans ?_
  have hfn : ∀ (f : ∀ x, motive x) (x : ZFNat.{u}), x = n →
      HEq (hsucc x (f x)) (hsucc n (f n)) := by
    rintro f x rfl
    exact HEq.rfl
  exact hfn _ (Classical.choose hex) hchoose

/-! ### Arithmetic Operations, `CommSemiring`, and Lemmas (`lst:nat-lemmas`) -/

/-- Predecessor on `ZFNat` (`lst:nat-lemmas`). -/
noncomputable def pred (m : ZFNat.{u}) : ZFNat.{u} :=
  ZFNat.rec (motive := fun _ ↦ ZFNat.{u}) m zero (fun x _ ↦ x)

/-- Addition on `ZFNat` (`lst:nat-lemmas`). -/
noncomputable def add (n m : ZFNat.{u}) : ZFNat.{u} :=
  ZFNat.rec (motive := fun _ ↦ ZFNat.{u}) n m (fun _ ↦ succ)

/-- Truncated subtraction on `ZFNat` (`lst:nat-lemmas`). -/
noncomputable def sub (n m : ZFNat.{u}) : ZFNat.{u} :=
  ZFNat.rec (motive := fun _ ↦ ZFNat.{u}) m n (fun _ ↦ pred)

/-- Multiplication on `ZFNat` (`lst:nat-lemmas`). -/
noncomputable def mul (n m : ZFNat.{u}) : ZFNat.{u} :=
  ZFNat.rec (motive := fun _ ↦ ZFNat.{u}) n zero (fun _ r ↦ add r m)

/-- Natural number cast `ℕ → ZFNat`. -/
noncomputable def ofNat : ℕ → ZFNat.{u}
  | 0 => zero
  | n + 1 => succ (ofNat n)

private theorem zero_add_raw (m : ZFNat.{u}) : add zero m = m := by
  unfold add; exact rec_zero_raw m (fun _ ↦ succ)

private theorem succ_add_raw (n m : ZFNat.{u}) : add (succ n) m = succ (add n m) := by
  unfold add; exact rec_succ n m (fun _ ↦ succ)

private theorem add_zero_raw (n : ZFNat.{u}) : add n zero = n := by
  induction n using induction_raw with
  | h0 => exact zero_add_raw zero
  | hs k ih => rw [succ_add_raw, ih]

private theorem add_succ_raw (n m : ZFNat.{u}) : add n (succ m) = succ (add n m) := by
  induction n using induction_raw with
  | h0 => rw [zero_add_raw, zero_add_raw]
  | hs k ih => rw [succ_add_raw, ih, succ_add_raw]

private theorem add_assoc_raw (a b c : ZFNat.{u}) : add (add a b) c = add a (add b c) := by
  induction a using induction_raw with
  | h0 => rw [zero_add_raw, zero_add_raw]
  | hs k ih => rw [succ_add_raw, succ_add_raw, ih, succ_add_raw]

private theorem add_comm_raw (a b : ZFNat.{u}) : add a b = add b a := by
  induction a using induction_raw with
  | h0 => rw [zero_add_raw, add_zero_raw]
  | hs k ih => rw [succ_add_raw, add_succ_raw, ih]

private theorem zero_mul_raw (m : ZFNat.{u}) : mul zero m = zero := by
  unfold mul; exact rec_zero_raw zero (fun _ r ↦ add r m)

private theorem succ_mul_raw (n m : ZFNat.{u}) : mul (succ n) m = add (mul n m) m := by
  unfold mul; exact rec_succ n zero (fun _ r ↦ add r m)

private theorem mul_zero_raw (n : ZFNat.{u}) : mul n zero = zero := by
  induction n using induction_raw with
  | h0 => exact zero_mul_raw zero
  | hs k ih => rw [succ_mul_raw, ih, add_zero_raw]

private theorem mul_succ_raw (n m : ZFNat.{u}) : mul n (succ m) = add (mul n m) n := by
  induction n using induction_raw with
  | h0 => rw [zero_mul_raw, zero_mul_raw, add_zero_raw]
  | hs k ih =>
    rw [succ_mul_raw, ih, succ_mul_raw, add_succ_raw, add_succ_raw,
      add_assoc_raw, add_comm_raw k m, ← add_assoc_raw]

private theorem mul_comm_raw (a b : ZFNat.{u}) : mul a b = mul b a := by
  induction a using induction_raw with
  | h0 => rw [zero_mul_raw, mul_zero_raw]
  | hs k ih => rw [succ_mul_raw, mul_succ_raw, ih]

private theorem right_distrib_raw (a b c : ZFNat.{u}) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  induction a using induction_raw with
  | h0 => rw [zero_add_raw, zero_mul_raw, zero_add_raw]
  | hs k ih =>
    rw [succ_add_raw, succ_mul_raw, ih, succ_mul_raw, add_assoc_raw,
      add_comm_raw (mul b c) c, ← add_assoc_raw]

private theorem left_distrib_raw (a b c : ZFNat.{u}) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  rw [mul_comm_raw, right_distrib_raw, mul_comm_raw b a, mul_comm_raw c a]

private theorem mul_assoc_raw (a b c : ZFNat.{u}) : mul (mul a b) c = mul a (mul b c) := by
  induction a using induction_raw with
  | h0 => rw [zero_mul_raw, zero_mul_raw, zero_mul_raw]
  | hs k ih => rw [succ_mul_raw, right_distrib_raw, ih, succ_mul_raw]

private theorem one_mul_raw (n : ZFNat.{u}) : mul one n = n := by
  rw [one, succ_mul_raw, zero_mul_raw, zero_add_raw]

private theorem mul_one_raw (n : ZFNat.{u}) : mul n one = n := by
  rw [mul_comm_raw, one_mul_raw]

private theorem ofNat_succ_raw (n : ℕ) : ofNat.{u} (n + 1) = add (ofNat.{u} n) one := by
  rw [ofNat, one, add_succ_raw, add_zero_raw]

/-- Commutative semiring structure on `ZFNat` (Section 4.1). Provides the unique canonical
`Zero`, `One`, `Add`, and `Mul` instances on `ZFNat`. -/
noncomputable instance instCommSemiring : CommSemiring ZFNat.{u} where
  add := ZFNat.add
  add_assoc a b c := by exact add_assoc_raw a b c
  zero := ZFNat.zero
  zero_add m := by exact zero_add_raw m
  add_zero n := by exact add_zero_raw n
  nsmul := @nsmulRec ZFNat.{u} ⟨ZFNat.zero⟩ ⟨ZFNat.add⟩
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl
  add_comm a b := by exact add_comm_raw a b
  mul := ZFNat.mul
  left_distrib a b c := by exact left_distrib_raw a b c
  right_distrib a b c := by exact right_distrib_raw a b c
  zero_mul m := by exact zero_mul_raw m
  mul_zero n := by exact mul_zero_raw n
  mul_assoc a b c := by exact mul_assoc_raw a b c
  one := ZFNat.one
  one_mul n := by exact one_mul_raw n
  mul_one n := by exact mul_one_raw n
  mul_comm a b := by exact mul_comm_raw a b
  natCast := ofNat
  natCast_zero := by rfl
  natCast_succ n := by exact ofNat_succ_raw n

noncomputable instance instSub : Sub ZFNat.{u} := ⟨ZFNat.sub⟩
noncomputable instance instInhabited : Inhabited ZFNat.{u} := ⟨0⟩

/-- Underlying set of `0 : ZFNat`. -/
@[simp] theorem val_zero : (0 : ZFNat.{u}).1 = ∅ := by rfl

/-- `1 = succ 0` in `ZFNat`. -/
theorem one_eq_succ_zero : (1 : ZFNat.{u}) = succ 0 := by rfl

/-- Zero is not a successor. -/
theorem succ_ne_zero (n : ZFNat.{u}) : succ n ≠ 0 :=
  succ_ne_zero_raw n

/-- Induction principle on `ZFNat` derived directly from minimality of `zfNatSet`. -/
theorem induction {P : ZFNat.{u} → Prop} (h0 : P 0) (hs : ∀ n, P n → P (succ n)) :
    ∀ n : ZFNat.{u}, P n :=
  induction_raw h0 hs

/-- Every `ZFNat` is either `0` or a successor `succ m`. -/
theorem eq_zero_or_exists_succ (n : ZFNat.{u}) : n = 0 ∨ ∃ m : ZFNat.{u}, n = succ m :=
  eq_zero_or_exists_succ_raw n

/-- No natural number is strictly less than `0`. -/
theorem not_lt_zero (n : ZFNat.{u}) : ¬ n < 0 :=
  ZFSet.notMem_empty n.1

/-- `0 ≤ n` for every `n : ZFNat`. -/
theorem zero_le (n : ZFNat.{u}) : 0 ≤ n :=
  zero_le_raw n

/-- Computation rule for `ZFNat.rec` on `0`. -/
@[simp]
theorem rec_zero {motive : ZFNat.{u} → Sort v}
    (hzero : motive 0) (hsucc : ∀ x, motive x → motive (succ x)) :
    ZFNat.rec 0 hzero hsucc = hzero :=
  rec_zero_raw hzero hsucc

/-- `pred 0 = 0`. -/
@[simp] theorem pred_zero : pred (0 : ZFNat.{u}) = 0 := by
  unfold pred; exact rec_zero_raw (motive := fun _ ↦ ZFNat.{u}) zero _

/-- `pred (succ n) = n`. -/
@[simp] theorem pred_succ (n : ZFNat.{u}) : pred (succ n) = n := by
  unfold pred; exact rec_succ (motive := fun _ ↦ ZFNat.{u}) n zero _

/-- `succ n + m = succ (n + m)`. -/
@[simp] theorem succ_add (n m : ZFNat.{u}) : succ n + m = succ (n + m) :=
  succ_add_raw n m

/-- `n + succ m = succ (n + m)`. -/
@[simp] theorem add_succ (n m : ZFNat.{u}) : n + succ m = succ (n + m) :=
  add_succ_raw n m

/-- `n - 0 = n`. -/
@[simp] theorem sub_zero (n : ZFNat.{u}) : n - 0 = n := by
  change sub n zero = n
  unfold sub
  exact rec_zero_raw (motive := fun _ ↦ ZFNat.{u}) n _

/-- `n - succ m = pred (n - m)`. -/
@[simp] theorem sub_succ (n m : ZFNat.{u}) : n - succ m = pred (n - m) := by
  change sub n (succ m) = pred (sub n m)
  unfold sub
  exact rec_succ (motive := fun _ ↦ ZFNat.{u}) m n _

/-- `n - (m + k) = n - m - k` (`lst:nat-lemmas`: `sub_add_distrib`). -/
theorem sub_add_distrib {n m k : ZFNat.{u}} : n - (m + k) = n - m - k := by
  induction k using ZFNat.induction with
  | h0 => simp
  | hs j ih => rw [add_succ, sub_succ, sub_succ, ih]

/-- `succ n * m = n * m + m`. -/
@[simp] theorem succ_mul (n m : ZFNat.{u}) : succ n * m = n * m + m :=
  succ_mul_raw n m

/-- `n * succ m = n * m + n`. -/
@[simp] theorem mul_succ (n m : ZFNat.{u}) : n * succ m = n * m + n :=
  mul_succ_raw n m

/-- Left distributivity `n * (m + k) = n * m + n * k` (`lst:nat-lemmas`: `left_distrib`). -/
theorem left_distrib {n m k : ZFNat.{u}} : n * (m + k) = n * m + n * k :=
  left_distrib_raw n m k

/-- Strict right-monotonicity of addition on `ZFNat`. -/
theorem add_lt_add_right {a b : ZFNat.{u}} (h : a < b) (c : ZFNat.{u}) : a + c < b + c := by
  induction c using ZFNat.induction with
  | h0 => simpa using h
  | hs k ih =>
    rw [add_succ, add_succ]
    exact succ_lt_succ_iff.mpr ih

/-- Strict left-monotonicity of addition on `ZFNat`. -/
theorem add_lt_add_left {a b : ZFNat.{u}} (h : a < b) (c : ZFNat.{u}) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]
  exact add_lt_add_right h c

/-- Strict monotonicity of multiplication by a positive factor (`lst:nat-lemmas`: `mul_lt_mono`). -/
theorem mul_lt_mono {n m k : ZFNat.{u}} (h : 0 < k) : n < m → k * n < k * m := by
  intro hnm
  induction k using ZFNat.induction with
  | h0 => exact (lt_irrefl 0 h).elim
  | hs j ih =>
    rcases eq_zero_or_exists_succ j with rfl | ⟨i, rfl⟩
    · simpa [← one_eq_succ_zero] using hnm
    · have hj : 0 < succ i := lt_succ_iff.mpr (zero_le i)
      rw [succ_mul (succ i) n, succ_mul (succ i) m]
      exact lt_trans (add_lt_add_right (ih hj) n) (add_lt_add_left hnm (succ i * m))

/-- Cancellation on the right for addition in `ZFNat`. -/
theorem add_right_cancel {a b c : ZFNat.{u}} (h : a + c = b + c) : a = b := by
  induction c using ZFNat.induction with
  | h0 => simpa using h
  | hs k ih =>
    rw [add_succ, add_succ] at h
    exact ih (succ_injective h)

/-- Cancellation on the left for addition in `ZFNat`. -/
theorem add_left_cancel {a b c : ZFNat.{u}} (h : a + b = a + c) : b = c := by
  rw [add_comm a b, add_comm a c] at h
  exact add_right_cancel h

/-- Binomial square identity on `ZFNat` proved via `ring` (`ex:nat-ring`). -/
theorem binomial_sq (a b : ZFNat.{u}) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

/-! ### Bridges `ZFNat ≃ ℕ`, `ZFNat ≃+* ℕ`, and `ZFNat ≃o ℕ` (Section 4.2) -/

/-- Conversion `ZFNat → ℕ` defined via `ZFNat.rec`. -/
noncomputable def toNat (n : ZFNat.{u}) : ℕ :=
  ZFNat.rec (motive := fun _ ↦ ℕ) n 0 (fun _ r ↦ r + 1)

/-- `toNat 0 = 0`. -/
@[simp] theorem toNat_zero : toNat (0 : ZFNat.{u}) = 0 := by
  unfold toNat; exact rec_zero_raw 0 _

/-- `toNat (succ n) = toNat n + 1`. -/
@[simp] theorem toNat_succ (n : ZFNat.{u}) : toNat (succ n) = toNat n + 1 := by
  unfold toNat; exact rec_succ n 0 _

/-- `toNat (ofNat n) = n`. -/
@[simp] theorem toNat_ofNat (n : ℕ) : toNat (ofNat.{u} n) = n := by
  induction n with
  | zero => exact toNat_zero
  | succ k ih => rw [ofNat, toNat_succ, ih]

/-- `ofNat (toNat n) = n`. -/
@[simp] theorem ofNat_toNat (n : ZFNat.{u}) : ofNat (toNat n) = n := by
  induction n using ZFNat.induction with
  | h0 =>
    rw [toNat_zero]
    rfl
  | hs k ih => rw [toNat_succ, ofNat, ih]

/-- Injectivity of `toNat`. -/
theorem toNat_injective : Function.Injective (@toNat.{u}) := fun m n h ↦ by
  rw [← ofNat_toNat m, ← ofNat_toNat n, h]

/-- `toNat` preserves addition. -/
theorem toNat_add (m n : ZFNat.{u}) : toNat (m + n) = toNat m + toNat n := by
  induction m using ZFNat.induction with
  | h0 => simp
  | hs k ih => rw [succ_add, toNat_succ, toNat_succ, ih, Nat.succ_add]

/-- `toNat` preserves multiplication. -/
theorem toNat_mul (m n : ZFNat.{u}) : toNat (m * n) = toNat m * toNat n := by
  induction m using ZFNat.induction with
  | h0 => simp
  | hs k ih => rw [succ_mul, toNat_add, toNat_succ, ih, Nat.succ_mul]

/-- `toNat` strictly preserves `<`. -/
theorem toNat_lt_toNat_iff {m n : ZFNat.{u}} : toNat m < toNat n ↔ m < n := by
  induction n using ZFNat.induction generalizing m with
  | h0 =>
    simp [not_lt_zero]
  | hs k ih =>
    rcases eq_zero_or_exists_succ m with rfl | ⟨j, rfl⟩
    · simp [lt_succ_iff, zero_le]
    · rw [toNat_succ, toNat_succ, Nat.succ_lt_succ_iff, ih, succ_lt_succ_iff]

/-- `toNat` preserves and reflects `≤`. -/
theorem toNat_le_toNat_iff {m n : ZFNat.{u}} : toNat m ≤ toNat n ↔ m ≤ n := by
  rw [Nat.le_iff_lt_or_eq, le_iff_lt_or_eq, toNat_lt_toNat_iff]
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ congrArg toNat h⟩
  exact toNat_injective h

/-- `toNat` preserves truncated subtraction. -/
theorem toNat_sub (m n : ZFNat.{u}) : toNat (m - n) = toNat m - toNat n := by
  induction n using ZFNat.induction with
  | h0 => simp
  | hs k ih =>
    rw [sub_succ, toNat_succ, Nat.sub_succ, ← ih]
    rcases eq_zero_or_exists_succ (m - k) with h0 | ⟨r, hr⟩
    · rw [h0]; simp
    · rw [hr]; simp

/-- If `m ≤ n`, then `m + (n - m) = n`. -/
theorem add_sub_of_le {m n : ZFNat.{u}} (h : m ≤ n) : m + (n - m) = n := by
  apply toNat_injective
  rw [toNat_add, toNat_sub]
  exact Nat.add_sub_of_le (toNat_le_toNat_iff.mpr h)

/-- Cancellation of addition by truncated subtraction: `a + b - b = a`. -/
theorem sub_add_cancel {a b : ZFNat.{u}} : a + b - b = a := by
  apply toNat_injective
  rw [toNat_sub, toNat_add, Nat.add_sub_cancel]

end ZFNat

/-- Canonical bridge `ZFNat ≃ ℕ` (Section 4.2). -/
noncomputable def zfNatEquivNat : ZFNat.{u} ≃ ℕ where
  toFun := ZFNat.toNat
  invFun := ZFNat.ofNat
  left_inv := ZFNat.ofNat_toNat
  right_inv := ZFNat.toNat_ofNat

/-- Ring isomorphism `ZFNat ≃+* ℕ`. -/
noncomputable def zfNatRingEquivNat : ZFNat.{u} ≃+* ℕ where
  toEquiv := zfNatEquivNat
  map_mul' := ZFNat.toNat_mul
  map_add' := ZFNat.toNat_add

/-- Order isomorphism `ZFNat ≃o ℕ`. -/
noncomputable def zfNatOrderIsoNat : ZFNat.{u} ≃o ℕ where
  toEquiv := zfNatEquivNat
  map_rel_iff' := ZFNat.toNat_le_toNat_iff

end Papers.arxiv_2604_24195

end
