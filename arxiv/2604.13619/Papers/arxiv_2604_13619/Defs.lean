module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Compositions of
   $n$-homomorphisms", arXiv:2604.13619 (v1), https://arxiv.org/abs/2604.13619. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.13619/README.md.
-/

public import PaperLib.GroupTheory.Perm.FullCycle
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Central Maps, $n$-Frobenius Maps, and $n$-Homomorphisms (`arXiv:2604.13619v1`)

Core definitions and $\mathbb{Z}$-multilinearity API for Darij Grinberg, *Compositions of
$n$-homomorphisms* (`arXiv:2604.13619v1`, dated 14 April 2026;
`nfrobe.tex`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Given an associative unital ring $A$ (not assumed commutative), a commutative ring $B$, and a
$\mathbb{Z}$-linear map $f : A \to^+ B$, this module formalizes:
- the concrete cycle-decomposition example $i \mapsto 8 - i$ on $[7]$ (`reflectionPerm7`);
- centrality $f(a a') = f(a' a)$ (`IsCentral`) and rotation-invariant cycle evaluation
  (`evalCycle`);
- the explicit cycle-sum $n$-Frobenius maps (`permCycleProd`, `frobeniusMapOn`, `frobeniusMap`),
  their $\mathbb{Z}$-multilinear bundling (`frobeniusMultilinearMap`), and their finite-subset
  variants (`frobeniusMapFinset`);
- Frobenius $n$-homomorphisms (`IsFrobeniusHom`), i.e., central maps $f : A \to^+ B$ satisfying
  $f_{n+1} = 0$ identically.

## Main declarations

- `Papers.«arxiv-2604.13619».reflectionPerm7`,
  `Papers.«arxiv-2604.13619».reflectionPerm7_allCycles`: the involution $i \mapsto 8 - i$ on $[7]$
  and its four cycles $(0, 6), (1, 5), (2, 4), (3)$.
- `Papers.«arxiv-2604.13619».IsCentral`, `Papers.«arxiv-2604.13619».evalCycle`: central
  $\mathbb{Z}$-linear maps and cyclic-product evaluation on `Cycle α`.
- `Papers.«arxiv-2604.13619».permCycleProd`, `Papers.«arxiv-2604.13619».frobeniusMapOn`,
  `Papers.«arxiv-2604.13619».frobeniusMap`, `Papers.«arxiv-2604.13619».frobeniusMultilinearMap`,
  `Papers.«arxiv-2604.13619».frobeniusMapFinset`: explicit $n$-Frobenius maps, $\mathbb{Z}$-
  multilinearity, and finite-subset Frobenius evaluations.
- `Papers.«arxiv-2604.13619».IsFrobeniusHom`: Frobenius $n$-homomorphisms.

## Source correspondence

All references are to `nfrobe.tex`:
- Cycle convention example on $[7]$ (lines 195–205): `reflectionPerm7`,
  `reflectionPerm7_allCycles`.
- `\label{def.1}` part **(a)** (lines 218–222): `IsCentral`, `isCentral_iff`.
- `\label{def.1}` part **(b)** and `\label{eq.darij1.1}` (lines 225–271): `evalCycle`,
  `permCycleProd`, `frobeniusMapOn`, `frobeniusMap`, `frobeniusMap_apply`,
  `frobeniusMultilinearMap`, `frobeniusMapFinset`, `frobeniusMap_zero`, `frobeniusMap_one`.
- `\label{def.1}` part **(c)** (lines 284–287): `IsFrobeniusHom`, `isFrobeniusHom_iff`.
-/

public section

namespace Papers.arxiv_2604_13619

section ReflectionExample

/-- The order-reversing involution on `Fin 7` (`i ↦ 6 - i`), modeling the permutation
$i \mapsto 8 - i$ of $[7] = \{1, \dots, 7\}$. -/
def reflectionPerm7 : Equiv.Perm (Fin 7) where
  toFun i := ⟨6 - i.1, by omega⟩
  invFun i := ⟨6 - i.1, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

@[simp]
theorem reflectionPerm7_val (i : Fin 7) : (reflectionPerm7 i).1 = 6 - i.1 := by
  rfl

private lemma fullCycleOf_of_two_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {x y : α} (hxy : x ≠ y) (hx : σ x = y) (hy : σ y = x) :
    σ.fullCycleOf x = (([x, y] : List α) : Cycle α) := by
  have hx_ne : σ x ≠ x := hx ▸ hxy.symm
  have hsupp : (σ.cycleOf x).support = {x, y} := by
    ext z
    simp only [Equiv.Perm.mem_support_cycleOf_iff' hx_ne, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · intro hsc
      obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
      rw [← hm]
      have h2 : ∀ n : ℕ, (σ ^ n) x = x ∨ (σ ^ n) x = y := fun n ↦ by
        induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr hx
          · exact Or.inl hy
      exact h2 m
    · rintro (rfl | rfl)
      · exact Equiv.Perm.SameCycle.rfl
      · exact ⟨1, hx⟩
  rw [Equiv.Perm.fullCycleOf_eq_coe_iterate, hsupp, Finset.card_pair hxy]
  simp [List.iterate, hx]

/-- The involution `reflectionPerm7` on `Fin 7` has the four full cycles `(0, 6)`, `(1, 5)`,
`(2, 4)`, and the fixed-point `1`-cycle `(3)`. -/
theorem reflectionPerm7_allCycles :
    reflectionPerm7.allCycles =
      {(([0, 6] : List (Fin 7)) : Cycle (Fin 7)),
       (([1, 5] : List (Fin 7)) : Cycle (Fin 7)),
       (([2, 4] : List (Fin 7)) : Cycle (Fin 7)),
       (([3] : List (Fin 7)) : Cycle (Fin 7))} ∧
      reflectionPerm7.allCycles.card = 4 := by
  have h0 : reflectionPerm7.fullCycleOf 0 = (([0, 6] : List (Fin 7)) : Cycle (Fin 7)) :=
    fullCycleOf_of_two_cycle (by decide) (by decide) (by decide)
  have h1 : reflectionPerm7.fullCycleOf 1 = (([1, 5] : List (Fin 7)) : Cycle (Fin 7)) :=
    fullCycleOf_of_two_cycle (by decide) (by decide) (by decide)
  have h2 : reflectionPerm7.fullCycleOf 2 = (([2, 4] : List (Fin 7)) : Cycle (Fin 7)) :=
    fullCycleOf_of_two_cycle (by decide) (by decide) (by decide)
  have h3 : reflectionPerm7.fullCycleOf 3 = (([3] : List (Fin 7)) : Cycle (Fin 7)) :=
    Equiv.Perm.fullCycleOf_of_notMem_support (by decide)
  have h4 : reflectionPerm7.fullCycleOf 4 = (([2, 4] : List (Fin 7)) : Cycle (Fin 7)) := by
    conv_lhs => rw [show (4 : Fin 7) = reflectionPerm7 2 by decide]
    rw [reflectionPerm7.fullCycleOf_apply, h2]
  have h5 : reflectionPerm7.fullCycleOf 5 = (([1, 5] : List (Fin 7)) : Cycle (Fin 7)) := by
    conv_lhs => rw [show (5 : Fin 7) = reflectionPerm7 1 by decide]
    rw [reflectionPerm7.fullCycleOf_apply, h1]
  have h6 : reflectionPerm7.fullCycleOf 6 = (([0, 6] : List (Fin 7)) : Cycle (Fin 7)) := by
    conv_lhs => rw [show (6 : Fin 7) = reflectionPerm7 0 by decide]
    rw [reflectionPerm7.fullCycleOf_apply, h0]
  have hall : reflectionPerm7.allCycles =
      {(([0, 6] : List (Fin 7)) : Cycle (Fin 7)),
       (([1, 5] : List (Fin 7)) : Cycle (Fin 7)),
       (([2, 4] : List (Fin 7)) : Cycle (Fin 7)),
       (([3] : List (Fin 7)) : Cycle (Fin 7))} := by
    ext c
    rw [Equiv.Perm.mem_allCycles_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      fin_cases x <;> simp [h0, h1, h2, h3, h4, h5, h6]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
  refine ⟨hall, ?_⟩
  rw [hall]
  decide

end ReflectionExample

section Central

section MulAddZero

variable {A B : Type*} [Mul A] [AddZeroClass A] [AddZeroClass B]

/-- A $\mathbb{Z}$-linear map `f : A →+ B` is *central* if `f (a * a') = f (a' * a)` for all
`a, a' : A`. -/
def IsCentral (f : A →+ B) : Prop :=
  ∀ a a' : A, f (a * a') = f (a' * a)

theorem isCentral_def (f : A →+ B) :
    IsCentral f = ∀ a a' : A, f (a * a') = f (a' * a) := by
  rfl

/-- Characterization of centrality as `∀ a a' : A, f (a * a') = f (a' * a)`. -/
theorem isCentral_iff {f : A →+ B} :
    IsCentral f ↔ ∀ a a' : A, f (a * a') = f (a' * a) := by
  rfl

/-- A central map assigns equal values to `a * a'` and `a' * a`. -/
theorem IsCentral.mul_comm {f : A →+ B} (hf : IsCentral f) (a a' : A) :
    f (a * a') = f (a' * a) :=
  hf a a'

/-- Left-composing a central map `g : A →+ B` with any additive homomorphism `f : B →+ C` produces
a central map. -/
theorem IsCentral.comp {C : Type*} [AddZeroClass C] (f : B →+ C) {g : A →+ B}
    (hg : IsCentral g) : IsCentral (f.comp g) := fun a a' ↦ by
  simp [hg.mul_comm a a']

end MulAddZero

/-- Right-composing a central map `f : B →+ C` with a non-unital ring homomorphism `g : A →ₙ+* B`
produces a central map. -/
theorem IsCentral.comp_nonUnitalRingHom {A B C : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [AddZeroClass C] {f : B →+ C} (hf : IsCentral f)
    (g : A →ₙ+* B) : IsCentral (f.comp g.toAddMonoidHom) := fun a a' ↦ by
  change f (g (a * a')) = f (g (a' * a))
  rw [map_mul g, map_mul g, hf.mul_comm]

section AddCommMonoid

variable {A B : Type*} [Mul A] [AddZeroClass A] [AddCommMonoid B]

/-- The zero homomorphism `0 : A →+ B` is central. -/
@[simp]
theorem isCentral_zero : IsCentral (0 : A →+ B) := fun _ _ ↦ rfl

/-- The sum of two central maps is central. -/
theorem IsCentral.add {f g : A →+ B} (hf : IsCentral f) (hg : IsCentral g) :
    IsCentral (f + g) := fun a a' ↦ by
  simp [hf.mul_comm a a', hg.mul_comm a a']

/-- Any finite sum of central maps is central. -/
theorem IsCentral.sum {ι : Type*} (s : Finset ι) {φ : ι → A →+ B}
    (h : ∀ i ∈ s, IsCentral (φ i)) : IsCentral (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Natural-number scalar multiples of a central map are central. -/
theorem IsCentral.nsmul {f : A →+ B} (hf : IsCentral f) (k : ℕ) : IsCentral (k • f) := fun a a' ↦
  by simp [hf.mul_comm a a']

end AddCommMonoid

section AddCommGroup

variable {A B : Type*} [Mul A] [AddZeroClass A] [AddCommGroup B]

/-- The negation of a central map is central. -/
theorem IsCentral.neg {f : A →+ B} (hf : IsCentral f) : IsCentral (-f) := fun a a' ↦ by
  simp [hf.mul_comm a a']

/-- The difference of two central maps is central. -/
theorem IsCentral.sub {f g : A →+ B} (hf : IsCentral f) (hg : IsCentral g) :
    IsCentral (f - g) := fun a a' ↦ by
  simp [hf.mul_comm a a', hg.mul_comm a a']

/-- Integer scalar multiples of a central map are central. -/
theorem IsCentral.zsmul {f : A →+ B} (hf : IsCentral f) (k : ℤ) : IsCentral (k • f) := fun a a' ↦
  by simp [hf.mul_comm a a']

end AddCommGroup

/-- Every additive homomorphism out of a commutative ring is central. -/
theorem IsCentral.of_commRing {A B : Type*} [CommRing A] [AddZeroClass B] (f : A →+ B) :
    IsCentral f := fun a a' ↦ congrArg f (_root_.mul_comm a a')

end Central

section EvalCycle

variable {A B : Type*} [Ring A] [AddCommGroup B]

private lemma map_listProd_rotate_one {f : A →+ B} (hf : IsCentral f) (l : List A) :
    f (l.rotate 1).prod = f l.prod := by
  cases l with
  | nil => rfl
  | cons a as =>
    rw [List.rotate_cons_succ, List.rotate_zero, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, List.prod_cons, hf.mul_comm]

/-- A central map is invariant under cyclic rotation of list products. -/
theorem IsCentral.map_listProd_rotate {f : A →+ B} (hf : IsCentral f) (l : List A) (k : ℕ) :
    f (l.rotate k).prod = f l.prod := by
  induction k with
  | zero => simp
  | succ k ih => rw [← List.rotate_rotate, map_listProd_rotate_one hf, ih]

/-- A central map assigns equal values to products of rotationally equivalent lists. -/
theorem IsCentral.map_listProd_isRotated {f : A →+ B} (hf : IsCentral f) {l₁ l₂ : List A}
    (h : l₁ ~r l₂) : f l₁.prod = f l₂.prod := by
  obtain ⟨k, rfl⟩ := h
  exact (hf.map_listProd_rotate l₁ k).symm

/-- Evaluates a central map `f : A →+ B` along a cycle `c : Cycle α` of indices via `a : α → A`
by applying `f` to the cyclic product of `a` along `c`. -/
def evalCycle (f : A →+ B) (hf : IsCentral f) {α : Type*} (a : α → A) (c : Cycle α) : B :=
  Quot.liftOn c (fun l ↦ f (l.map a).prod) fun _ _ h ↦ hf.map_listProd_isRotated (h.map a)

theorem evalCycle_def (f : A →+ B) (hf : IsCentral f) {α : Type*} (a : α → A) (c : Cycle α) :
    evalCycle f hf a c =
      Quot.liftOn c (fun l ↦ f (l.map a).prod) fun _ _ h ↦ hf.map_listProd_isRotated (h.map a) :=
  by rfl

@[simp]
theorem evalCycle_coe (f : A →+ B) (hf : IsCentral f) {α : Type*} (a : α → A) (l : List α) :
    evalCycle f hf a (l : Cycle α) = f (l.map a).prod := by
  rfl

@[simp]
theorem evalCycle_nil (f : A →+ B) (hf : IsCentral f) {α : Type*} (a : α → A) :
    evalCycle f hf a Cycle.nil = f 1 := by
  rfl

/-- Evaluating `evalCycle` on a `1`-cycle `[x]` gives `f (a x)`. -/
theorem evalCycle_singleton (f : A →+ B) (hf : IsCentral f) {α : Type*} (a : α → A) (x : α) :
    evalCycle f hf a (([x] : List α) : Cycle α) = f (a x) := by
  simp

/-- `evalCycle` pulls back along `Cycle.map`. -/
theorem evalCycle_map (f : A →+ B) (hf : IsCentral f) {α β : Type*} (e : α → β) (a : β → A)
    (c : Cycle α) :
    evalCycle f hf a (c.map e) = evalCycle f hf (a ∘ e) c := by
  induction c using Quot.inductionOn with | _ l
  simp [List.map_map]

/-- Pointwise additivity of `evalCycle` in the central map `f`. -/
theorem evalCycle_add {f g : A →+ B} (hf : IsCentral f) (hg : IsCentral g) {α : Type*}
    (a : α → A) (c : Cycle α) :
    evalCycle (f + g) (hf.add hg) a c = evalCycle f hf a c + evalCycle g hg a c := by
  induction c using Quot.inductionOn with | _ l
  simp

/-- `evalCycle` depends only on the values of `a` at members of `c`. -/
theorem evalCycle_congr (f : A →+ B) (hf : IsCentral f) {α : Type*} {a b : α → A}
    {c : Cycle α} (h : ∀ x ∈ c, a x = b x) :
    evalCycle f hf a c = evalCycle f hf b c := by
  induction c using Quot.inductionOn with | _ l
  simp only [Cycle.mk_eq_coe, Cycle.mem_coe_iff, evalCycle_coe] at h ⊢
  rw [List.map_congr_left h]

/-- Updating `a` outside `c` leaves `evalCycle` unchanged. -/
theorem evalCycle_update_of_notMem (f : A →+ B) (hf : IsCentral f) {α : Type*} [DecidableEq α]
    (a : α → A) {i : α} (x : A) {c : Cycle α} (hi : i ∉ c) :
    evalCycle f hf (Function.update a i x) c = evalCycle f hf a c :=
  evalCycle_congr f hf fun y hy ↦ Function.update_of_ne (fun h ↦ hi (by subst h; exact hy)) x a

/-- For a duplicate-free cycle containing `i`, `evalCycle` is additive in the `i`-th entry. -/
theorem evalCycle_update_add (f : A →+ B) (hf : IsCentral f) {α : Type*} [DecidableEq α]
    (a : α → A) {i : α} (x y : A) {c : Cycle α} (hc : c.Nodup) (hi : i ∈ c) :
    evalCycle f hf (Function.update a i (x + y)) c =
      evalCycle f hf (Function.update a i x) c + evalCycle f hf (Function.update a i y) c := by
  obtain ⟨r, rfl, hir⟩ := Cycle.exists_cons_eq_of_mem_nodup hc hi
  have hr : ∀ z : A, r.map (Function.update a i z) = r.map a := fun z ↦
    List.map_congr_left fun w hw ↦
      Function.update_of_ne (fun h ↦ hir (by subst h; exact hw)) z a
  simp only [evalCycle_coe, List.map_cons, Function.update_self, List.prod_cons, hr, add_mul,
    map_add]

/-- For a duplicate-free cycle containing `i`, `evalCycle` vanishes when the `i`-th entry is `0`.
-/
theorem evalCycle_update_zero (f : A →+ B) (hf : IsCentral f) {α : Type*} [DecidableEq α]
    (a : α → A) {i : α} {c : Cycle α} (hc : c.Nodup) (hi : i ∈ c) :
    evalCycle f hf (Function.update a i 0) c = 0 := by
  obtain ⟨r, rfl, hir⟩ := Cycle.exists_cons_eq_of_mem_nodup hc hi
  have hr : r.map (Function.update a i 0) = r.map a :=
    List.map_congr_left fun w hw ↦
      Function.update_of_ne (fun h ↦ hir (by subst h; exact hw)) 0 a
  simp only [evalCycle_coe, List.map_cons, Function.update_self, List.prod_cons, hr, zero_mul,
    map_zero]

end EvalCycle

section FrobeniusDef

variable {A B : Type*} [Ring A] [CommRing B]

/-- The product $\prod_{c \in \mathcal{C}(\sigma)} f(\prod_{i \in c} a_i)$ of cycle evaluations of
`f` over all full cycles of a permutation `σ : Equiv.Perm α`. -/
noncomputable def permCycleProd (f : A →+ B) (hf : IsCentral f) {α : Type*} [Fintype α]
    (a : α → A) (σ : Equiv.Perm α) : B := by
  classical exact ∏ c ∈ σ.allCycles, evalCycle f hf a c

theorem permCycleProd_def (f : A →+ B) (hf : IsCentral f) {α : Type*} [Fintype α]
    [DecidableEq α] (a : α → A) (σ : Equiv.Perm α) :
    permCycleProd f hf a σ = ∏ c ∈ σ.allCycles, evalCycle f hf a c := by
  rw [permCycleProd]
  congr!

/-- `permCycleProd` is covariant under conjugation by an equivalence `e : α ≃ β`. -/
theorem permCycleProd_permCongr (f : A →+ B) (hf : IsCentral f) {α β : Type*}
    [Fintype α] [Fintype β] (e : α ≃ β) (a : β → A) (σ : Equiv.Perm α) :
    permCycleProd f hf a (e.permCongr σ) = permCycleProd f hf (a ∘ e) σ := by
  classical
  rw [permCycleProd_def, permCycleProd_def, Equiv.Perm.allCycles_permCongr,
    Finset.prod_image (fun _ _ _ _ h ↦ Cycle.map_injective e.injective h)]
  exact Finset.prod_congr rfl fun c _ ↦ evalCycle_map f hf e a c

/-- Congruence of `permCycleProd` with respect to the input family `a`. -/
theorem permCycleProd_congr (f : A →+ B) (hf : IsCentral f) {α : Type*} [Fintype α]
    {a b : α → A} (h : ∀ x, a x = b x) (σ : Equiv.Perm α) :
    permCycleProd f hf a σ = permCycleProd f hf b σ := by
  rw [funext h]

/-- Additivity of `permCycleProd` in the `i`-th entry. -/
theorem permCycleProd_update_add (f : A →+ B) (hf : IsCentral f) {α : Type*}
    [Fintype α] [DecidableEq α] (a : α → A) (i : α) (x y : A) (σ : Equiv.Perm α) :
    permCycleProd f hf (Function.update a i (x + y)) σ =
      permCycleProd f hf (Function.update a i x) σ +
        permCycleProd f hf (Function.update a i y) σ := by
  simp only [permCycleProd_def]
  set c₀ := σ.fullCycleOf i
  have hc₀ : c₀ ∈ σ.allCycles := σ.fullCycleOf_mem_allCycles i
  have hi₀ : i ∈ c₀ := Equiv.Perm.mem_fullCycleOf_iff.mpr Equiv.Perm.SameCycle.rfl
  have huniq : ∀ c ∈ σ.allCycles.erase c₀, i ∉ c := fun c hc hic ↦
    (Finset.mem_erase.mp hc).1 ((σ.existsUnique_mem_allCycles i).unique
      ⟨(Finset.mem_erase.mp hc).2, hic⟩ ⟨hc₀, hi₀⟩)
  have hprod : ∀ z : A, ∏ c ∈ σ.allCycles, evalCycle f hf (Function.update a i z) c =
      evalCycle f hf (Function.update a i z) c₀ *
        ∏ c ∈ σ.allCycles.erase c₀, evalCycle f hf a c := fun z ↦ by
    rw [← Finset.mul_prod_erase _ _ hc₀]
    congr 1
    exact Finset.prod_congr rfl fun c hc ↦ evalCycle_update_of_notMem f hf a z (huniq c hc)
  rw [hprod (x + y), hprod x, hprod y,
    evalCycle_update_add f hf a x y (σ.nodup_fullCycleOf i) hi₀, add_mul]

/-- `permCycleProd` vanishes when any entry is `0`. -/
theorem permCycleProd_update_zero (f : A →+ B) (hf : IsCentral f) {α : Type*}
    [Fintype α] [DecidableEq α] (a : α → A) (i : α) (σ : Equiv.Perm α) :
    permCycleProd f hf (Function.update a i 0) σ = 0 := by
  simp only [permCycleProd_def]
  exact Finset.prod_eq_zero (σ.fullCycleOf_mem_allCycles i)
    (evalCycle_update_zero f hf a (σ.nodup_fullCycleOf i)
      (Equiv.Perm.mem_fullCycleOf_iff.mpr Equiv.Perm.SameCycle.rfl))

/-- The Frobenius map of a central map `f : A →+ B` indexed by an arbitrary finite type `α`. -/
noncomputable def frobeniusMapOn (f : A →+ B) (hf : IsCentral f) {α : Type*} [Fintype α]
    (a : α → A) : B := by
  classical exact ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : B) * permCycleProd f hf a σ

theorem frobeniusMapOn_def (f : A →+ B) (hf : IsCentral f) {α : Type*} [Fintype α]
    [DecidableEq α] (a : α → A) :
    frobeniusMapOn f hf a =
      ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : B) * permCycleProd f hf a σ := by
  rw [frobeniusMapOn]
  congr!

/-- Congruence of `frobeniusMapOn` with respect to the input family `a`. -/
theorem frobeniusMapOn_congr (f : A →+ B) (hf : IsCentral f) {α : Type*} [Fintype α]
    {a b : α → A} (h : ∀ x, a x = b x) :
    frobeniusMapOn f hf a = frobeniusMapOn f hf b := by
  rw [funext h]

/-- `frobeniusMapOn` is invariant under reindexing by any equivalence `e : α ≃ β`. -/
theorem frobeniusMapOn_equiv (f : A →+ B) (hf : IsCentral f) {α β : Type*}
    [Fintype α] [Fintype β] (e : α ≃ β) (a : β → A) :
    frobeniusMapOn f hf (a ∘ e) = frobeniusMapOn f hf a := by
  classical
  rw [frobeniusMapOn_def, frobeniusMapOn_def]
  refine Fintype.sum_equiv e.permCongr
    (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : B) * permCycleProd f hf (a ∘ e) σ)
    (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : B) * permCycleProd f hf a σ) fun σ ↦ ?_
  rw [Equiv.Perm.sign_permCongr, permCycleProd_permCongr f hf e a σ]

private noncomputable def frobeniusMapOnUpdateHom (f : A →+ B) (hf : IsCentral f) {α : Type*}
    [Fintype α] [DecidableEq α] (a : α → A) (i : α) : A →+ B where
  toFun x := frobeniusMapOn f hf (Function.update a i x)
  map_zero' := by simp [frobeniusMapOn_def, permCycleProd_update_zero f hf a i]
  map_add' x y := by
    simp only [frobeniusMapOn_def, permCycleProd_update_add f hf a i x y, mul_add,
      Finset.sum_add_distrib]

/-- Additivity of `frobeniusMapOn` in the `i`-th entry. -/
theorem frobeniusMapOn_update_add (f : A →+ B) (hf : IsCentral f) {α : Type*}
    [Fintype α] [DecidableEq α] (a : α → A) (i : α) (x y : A) :
    frobeniusMapOn f hf (Function.update a i (x + y)) =
      frobeniusMapOn f hf (Function.update a i x) +
        frobeniusMapOn f hf (Function.update a i y) :=
  (frobeniusMapOnUpdateHom f hf a i).map_add x y

/-- `frobeniusMapOn` vanishes when the `i`-th entry is `0`. -/
theorem frobeniusMapOn_update_zero (f : A →+ B) (hf : IsCentral f) {α : Type*}
    [Fintype α] [DecidableEq α] (a : α → A) (i : α) :
    frobeniusMapOn f hf (Function.update a i 0) = 0 :=
  (frobeniusMapOnUpdateHom f hf a i).map_zero

/-- `frobeniusMapOn` negates when the `i`-th entry is negated. -/
theorem frobeniusMapOn_update_neg (f : A →+ B) (hf : IsCentral f) {α : Type*}
    [Fintype α] [DecidableEq α] (a : α → A) (i : α) (x : A) :
    frobeniusMapOn f hf (Function.update a i (-x)) =
      -frobeniusMapOn f hf (Function.update a i x) :=
  (frobeniusMapOnUpdateHom f hf a i).map_neg x

/-- `frobeniusMapOn` respects subtraction in the `i`-th entry. -/
theorem frobeniusMapOn_update_sub (f : A →+ B) (hf : IsCentral f) {α : Type*}
    [Fintype α] [DecidableEq α] (a : α → A) (i : α) (x y : A) :
    frobeniusMapOn f hf (Function.update a i (x - y)) =
      frobeniusMapOn f hf (Function.update a i x) -
        frobeniusMapOn f hf (Function.update a i y) :=
  (frobeniusMapOnUpdateHom f hf a i).map_sub x y

/-- `frobeniusMapOn` distributes over finite sums in the `i`-th entry. -/
theorem frobeniusMapOn_update_sum (f : A →+ B) (hf : IsCentral f) {α ι : Type*}
    [Fintype α] [DecidableEq α] (s : Finset ι) (a : α → A) (i : α) (g : ι → A) :
    frobeniusMapOn f hf (Function.update a i (∑ j ∈ s, g j)) =
      ∑ j ∈ s, frobeniusMapOn f hf (Function.update a i (g j)) :=
  map_sum (frobeniusMapOnUpdateHom f hf a i) g s

/-- On an empty index type, `frobeniusMapOn` evaluates to `1`. -/
theorem frobeniusMapOn_of_isEmpty (f : A →+ B) (hf : IsCentral f) {α : Type*}
    [Fintype α] [IsEmpty α] (a : α → A) :
    frobeniusMapOn f hf a = 1 := by
  classical
  rw [frobeniusMapOn_def, Finset.sum_eq_single_of_mem (1 : Equiv.Perm α) (Finset.mem_univ _)]
  · have hc : (1 : Equiv.Perm α).allCycles = ∅ := by
      rw [Equiv.Perm.allCycles_def]
      simp
    simp [permCycleProd_def, hc]
  · intro σ _ hσ
    exact absurd (Subsingleton.elim σ 1) hσ

/-- On a singleton index type, `frobeniusMapOn` evaluates to `f (a default)`. -/
theorem frobeniusMapOn_unique (f : A →+ B) (hf : IsCentral f) {α : Type*}
    [Fintype α] [Unique α] (a : α → A) :
    frobeniusMapOn f hf a = f (a default) := by
  classical
  rw [frobeniusMapOn_def, Finset.sum_eq_single_of_mem (1 : Equiv.Perm α) (Finset.mem_univ _)]
  · have hc : (1 : Equiv.Perm α).allCycles = {(([default] : List α) : Cycle α)} := by
      rw [Equiv.Perm.allCycles_one]
      ext c
      simp [Unique.eq_default]
    simp [permCycleProd_def, hc]
  · intro σ _ hσ
    exact absurd (Subsingleton.elim σ 1) hσ

/-- The $n$-Frobenius map $f_n : A^n \to B$ of a central map `f : A →+ B`. -/
noncomputable def frobeniusMap (f : A →+ B) (hf : IsCentral f) (n : ℕ) (a : Fin n → A) : B :=
  frobeniusMapOn f hf a

theorem frobeniusMap_def (f : A →+ B) (hf : IsCentral f) (n : ℕ) :
    frobeniusMap f hf n = fun a ↦ frobeniusMapOn f hf a := by
  rfl

/-- `frobeniusMap f hf n a` equals `frobeniusMapOn f hf a`. -/
theorem frobeniusMap_eq_frobeniusMapOn (f : A →+ B) (hf : IsCentral f) (n : ℕ)
    (a : Fin n → A) :
    frobeniusMap f hf n a = frobeniusMapOn f hf a := by
  rfl

/-- Explicit cycle-sum expansion of $f_n(a_0, \dots, a_{n-1})$ over $\sigma \in S_n$. -/
theorem frobeniusMap_apply (f : A →+ B) (hf : IsCentral f) (n : ℕ) (a : Fin n → A) :
    frobeniusMap f hf n a =
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : B) * ∏ c ∈ σ.allCycles, evalCycle f hf a c := by
  rw [frobeniusMap_eq_frobeniusMapOn, frobeniusMapOn_def, Finset.sum_congr rfl]
  intro σ _
  rw [permCycleProd_def]

/-- The $0$-Frobenius map satisfies $f_0() = 1$. -/
@[simp]
theorem frobeniusMap_zero (f : A →+ B) (hf : IsCentral f) (a : Fin 0 → A) :
    frobeniusMap f hf 0 a = 1 :=
  frobeniusMapOn_of_isEmpty f hf a

/-- The $1$-Frobenius map satisfies $f_1(a) = f(a_0)$. -/
@[simp]
theorem frobeniusMap_one (f : A →+ B) (hf : IsCentral f) (a : Fin 1 → A) :
    frobeniusMap f hf 1 a = f (a 0) :=
  frobeniusMapOn_unique f hf a

/-- Congruence of `frobeniusMap` with respect to the input tuple `a`. -/
theorem frobeniusMap_congr (f : A →+ B) (hf : IsCentral f) {n : ℕ} {a b : Fin n → A}
    (h : ∀ i, a i = b i) :
    frobeniusMap f hf n a = frobeniusMap f hf n b :=
  frobeniusMapOn_congr f hf h

/-- Additivity of `frobeniusMap` in its `i`-th argument. -/
theorem frobeniusMap_update_add (f : A →+ B) (hf : IsCentral f) {n : ℕ} (a : Fin n → A)
    (i : Fin n) (x y : A) :
    frobeniusMap f hf n (Function.update a i (x + y)) =
      frobeniusMap f hf n (Function.update a i x) +
        frobeniusMap f hf n (Function.update a i y) :=
  frobeniusMapOn_update_add f hf a i x y

/-- `frobeniusMap` vanishes when its `i`-th argument is `0`. -/
theorem frobeniusMap_update_zero (f : A →+ B) (hf : IsCentral f) {n : ℕ} (a : Fin n → A)
    (i : Fin n) :
    frobeniusMap f hf n (Function.update a i 0) = 0 :=
  frobeniusMapOn_update_zero f hf a i

/-- `frobeniusMap` negates when its `i`-th argument is negated. -/
theorem frobeniusMap_update_neg (f : A →+ B) (hf : IsCentral f) {n : ℕ} (a : Fin n → A)
    (i : Fin n) (x : A) :
    frobeniusMap f hf n (Function.update a i (-x)) =
      -frobeniusMap f hf n (Function.update a i x) :=
  frobeniusMapOn_update_neg f hf a i x

/-- `frobeniusMap` respects subtraction in its `i`-th argument. -/
theorem frobeniusMap_update_sub (f : A →+ B) (hf : IsCentral f) {n : ℕ} (a : Fin n → A)
    (i : Fin n) (x y : A) :
    frobeniusMap f hf n (Function.update a i (x - y)) =
      frobeniusMap f hf n (Function.update a i x) -
        frobeniusMap f hf n (Function.update a i y) :=
  frobeniusMapOn_update_sub f hf a i x y

/-- `frobeniusMap` distributes over finite sums in its `i`-th argument. -/
theorem frobeniusMap_update_sum (f : A →+ B) (hf : IsCentral f) {n : ℕ} {ι : Type*}
    (s : Finset ι) (a : Fin n → A) (i : Fin n) (g : ι → A) :
    frobeniusMap f hf n (Function.update a i (∑ j ∈ s, g j)) =
      ∑ j ∈ s, frobeniusMap f hf n (Function.update a i (g j)) :=
  frobeniusMapOn_update_sum f hf s a i g

/-- The $n$-Frobenius map of a central map `f : A →+ B` bundled as a $\mathbb{Z}$-multilinear
map $A^n \to B$. -/
noncomputable def frobeniusMultilinearMap (f : A →+ B) (hf : IsCentral f) (n : ℕ) :
    MultilinearMap (RingHom.id ℤ) (fun _ : Fin n ↦ A) B :=
  MultilinearMap.mk' (frobeniusMap f hf n)
    (fun m i x y ↦ frobeniusMap_update_add f hf m i x y)
    (fun m i c x ↦ by
      let φ : A →+ B :=
        { toFun := fun z ↦ frobeniusMap f hf n (Function.update m i z)
          map_zero' := frobeniusMap_update_zero f hf m i
          map_add' := frobeniusMap_update_add f hf m i }
      exact φ.map_zsmul c x)

theorem frobeniusMultilinearMap_def (f : A →+ B) (hf : IsCentral f) (n : ℕ) :
    ⇑(frobeniusMultilinearMap f hf n) = frobeniusMap f hf n := by
  rfl

@[simp]
theorem frobeniusMultilinearMap_apply (f : A →+ B) (hf : IsCentral f) (n : ℕ) (a : Fin n → A) :
    frobeniusMultilinearMap f hf n a = frobeniusMap f hf n a := by
  rfl

/-- The Frobenius map indexed by a finset `P : Finset α`, evaluating `frobeniusMapOn` on the
subtype `P`. -/
noncomputable def frobeniusMapFinset (f : A →+ B) (hf : IsCentral f) {α : Type*}
    (P : Finset α) (a : α → A) : B :=
  frobeniusMapOn f hf (fun x : P ↦ a x.1)

theorem frobeniusMapFinset_def (f : A →+ B) (hf : IsCentral f) {α : Type*} (P : Finset α) :
    frobeniusMapFinset f hf P = fun a ↦ frobeniusMapOn f hf (fun x : P ↦ a x.1) := by
  rfl

/-- Explicit unfolding of `frobeniusMapFinset f hf P a` as `frobeniusMapOn` on `P`. -/
theorem frobeniusMapFinset_apply (f : A →+ B) (hf : IsCentral f) {α : Type*}
    (P : Finset α) (a : α → A) :
    frobeniusMapFinset f hf P a = frobeniusMapOn f hf (fun x : P ↦ a x.1) := by
  rfl

@[simp]
theorem frobeniusMapFinset_empty (f : A →+ B) (hf : IsCentral f) {α : Type*} (a : α → A) :
    frobeniusMapFinset f hf (∅ : Finset α) a = 1 :=
  frobeniusMapOn_of_isEmpty f hf (fun x : (∅ : Finset α) ↦ a x.1)

@[simp]
theorem frobeniusMapFinset_singleton (f : A →+ B) (hf : IsCentral f) {α : Type*}
    (x : α) (a : α → A) :
    frobeniusMapFinset f hf {x} a = f (a x) := by
  let e : Fin 1 ≃ ({x} : Finset α) :=
    { toFun := fun _ ↦ ⟨x, Finset.mem_singleton_self x⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ Subsingleton.elim 0 i
      right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hy).symm }
  rw [frobeniusMapFinset_apply, ← frobeniusMapOn_equiv f hf e (fun y : ({x} : Finset α) ↦ a y.1)]
  exact frobeniusMap_one f hf _

/-- `frobeniusMapFinset f hf P a` depends only on the values of `a` on `P`. -/
theorem frobeniusMapFinset_congr (f : A →+ B) (hf : IsCentral f) {α : Type*} {P : Finset α}
    {a b : α → A} (h : ∀ x ∈ P, a x = b x) :
    frobeniusMapFinset f hf P a = frobeniusMapFinset f hf P b :=
  frobeniusMapOn_congr f hf fun x ↦ h x.1 x.2

/-- Enumerating `P : Finset α` via `e : Fin n ≃ P` identifies `frobeniusMapFinset` with
`frobeniusMap`. -/
theorem frobeniusMapFinset_eq_frobeniusMap (f : A →+ B) (hf : IsCentral f) {α : Type*}
    {P : Finset α} {n : ℕ} (e : Fin n ≃ P) (a : α → A) :
    frobeniusMapFinset f hf P a = frobeniusMap f hf n (fun i ↦ a (e i).1) :=
  (frobeniusMapOn_equiv f hf e (fun x : P ↦ a x.1)).symm

/-- On `Finset.univ`, `frobeniusMapFinset` agrees with `frobeniusMapOn`. -/
theorem frobeniusMapFinset_eq_frobeniusMapOn_univ (f : A →+ B) (hf : IsCentral f) {α : Type*}
    [Fintype α] (a : α → A) :
    frobeniusMapFinset f hf Finset.univ a = frobeniusMapOn f hf a :=
  frobeniusMapOn_equiv f hf (Equiv.subtypeUnivEquiv Finset.mem_univ) a

omit [Ring A] [CommRing B] in
private lemma frobeniusMapFinset_update_sub_eq {α : Type*} [DecidableEq α] {P : Finset α}
    {i : α} (hi : i ∈ P) (a : α → A) (z : A) :
    (fun p : P ↦ Function.update a i z p.1) = Function.update (fun p : P ↦ a p.1) ⟨i, hi⟩ z := by
  ext p
  by_cases hp : p = ⟨i, hi⟩
  · subst hp
    simp
  · simp [hp, show p.1 ≠ i from fun h ↦ hp (Subtype.ext h)]

/-- Additivity of `frobeniusMapFinset` in an entry indexed by `i ∈ P`. -/
theorem frobeniusMapFinset_update_add (f : A →+ B) (hf : IsCentral f) {α : Type*} [DecidableEq α]
    {P : Finset α} {i : α} (hi : i ∈ P) (a : α → A) (x y : A) :
    frobeniusMapFinset f hf P (Function.update a i (x + y)) =
      frobeniusMapFinset f hf P (Function.update a i x) +
        frobeniusMapFinset f hf P (Function.update a i y) := by
  simp only [frobeniusMapFinset_apply, frobeniusMapFinset_update_sub_eq hi]
  exact frobeniusMapOn_update_add f hf (fun p : P ↦ a p.1) ⟨i, hi⟩ x y

/-- `frobeniusMapFinset` vanishes when an entry indexed by `i ∈ P` is updated to `0`. -/
theorem frobeniusMapFinset_update_zero (f : A →+ B) (hf : IsCentral f) {α : Type*} [DecidableEq α]
    {P : Finset α} {i : α} (hi : i ∈ P) (a : α → A) :
    frobeniusMapFinset f hf P (Function.update a i 0) = 0 := by
  rw [frobeniusMapFinset_apply, frobeniusMapFinset_update_sub_eq hi]
  exact frobeniusMapOn_update_zero f hf (fun p : P ↦ a p.1) ⟨i, hi⟩

/-- `frobeniusMapFinset` respects subtraction in an entry indexed by `i ∈ P`. -/
theorem frobeniusMapFinset_update_sub (f : A →+ B) (hf : IsCentral f) {α : Type*} [DecidableEq α]
    {P : Finset α} {i : α} (hi : i ∈ P) (a : α → A) (x y : A) :
    frobeniusMapFinset f hf P (Function.update a i (x - y)) =
      frobeniusMapFinset f hf P (Function.update a i x) -
        frobeniusMapFinset f hf P (Function.update a i y) := by
  simp only [frobeniusMapFinset_apply, frobeniusMapFinset_update_sub_eq hi]
  exact frobeniusMapOn_update_sub f hf (fun p : P ↦ a p.1) ⟨i, hi⟩ x y

/-- `frobeniusMapFinset` distributes over finite sums in an entry indexed by `i ∈ P`. -/
theorem frobeniusMapFinset_update_sum (f : A →+ B) (hf : IsCentral f) {α ι : Type*} [DecidableEq α]
    {P : Finset α} {i : α} (hi : i ∈ P) (s : Finset ι) (a : α → A) (g : ι → A) :
    frobeniusMapFinset f hf P (Function.update a i (∑ j ∈ s, g j)) =
      ∑ j ∈ s, frobeniusMapFinset f hf P (Function.update a i (g j)) := by
  simp only [frobeniusMapFinset_apply, frobeniusMapFinset_update_sub_eq hi]
  exact frobeniusMapOn_update_sum f hf s (fun p : P ↦ a p.1) ⟨i, hi⟩ g

/-- `frobeniusMapFinset f hf P a` vanishes whenever `a x = 0` for some `x ∈ P`. -/
theorem frobeniusMapFinset_eq_zero_of_exists_zero (f : A →+ B) (hf : IsCentral f) {α : Type*}
    {P : Finset α} {a : α → A} {x : α} (hx : x ∈ P) (hax : a x = 0) :
    frobeniusMapFinset f hf P a = 0 := by
  classical
  have hcongr : frobeniusMapFinset f hf P a =
      frobeniusMapFinset f hf P (Function.update a x 0) :=
    frobeniusMapFinset_congr f hf fun y _ ↦ by
      by_cases hy : y = x
      · subst hy
        simp [hax]
      · simp [hy]
  rw [hcongr, frobeniusMapFinset_update_zero f hf hx a]

end FrobeniusDef

section FrobeniusHom

variable {A B : Type*} [Ring A] [CommRing B]

/-- A $\mathbb{Z}$-linear map `f : A →+ B` is an *$n$-homomorphism* (or *Frobenius
$n$-homomorphism*) if `f` is central and its $(n + 1)$-Frobenius map $f_{n+1}$ vanishes
identically. -/
def IsFrobeniusHom (f : A →+ B) (n : ℕ) : Prop :=
  ∃ hf : IsCentral f, ∀ a : Fin (n + 1) → A, frobeniusMap f hf (n + 1) a = 0

theorem isFrobeniusHom_def (f : A →+ B) (n : ℕ) :
    IsFrobeniusHom f n =
      ∃ hf : IsCentral f, ∀ a : Fin (n + 1) → A, frobeniusMap f hf (n + 1) a = 0 := by
  rfl

/-- Characterization of `IsFrobeniusHom f n` via centrality and vanishing of $f_{n+1}$. -/
theorem isFrobeniusHom_iff {f : A →+ B} {n : ℕ} :
    IsFrobeniusHom f n ↔
      ∃ hf : IsCentral f, ∀ a : Fin (n + 1) → A, frobeniusMap f hf (n + 1) a = 0 := by
  rfl

/-- Every Frobenius $n$-homomorphism is central. -/
theorem IsFrobeniusHom.isCentral {f : A →+ B} {n : ℕ} (h : IsFrobeniusHom f n) : IsCentral f :=
  h.1

/-- The $(n + 1)$-Frobenius map of an $n$-homomorphism vanishes on every $(n + 1)$-tuple. -/
theorem IsFrobeniusHom.frobeniusMap_succ_eq_zero {f : A →+ B} {n : ℕ} (h : IsFrobeniusHom f n)
    (a : Fin (n + 1) → A) :
    frobeniusMap f h.isCentral (n + 1) a = 0 :=
  h.2 a

/-- Constructor for `IsFrobeniusHom` from centrality and vanishing of $f_{n+1}$. -/
theorem isFrobeniusHom_of_isCentral {f : A →+ B} {n : ℕ} (hf : IsCentral f)
    (h : ∀ a : Fin (n + 1) → A, frobeniusMap f hf (n + 1) a = 0) :
    IsFrobeniusHom f n :=
  ⟨hf, h⟩

end FrobeniusHom

end Papers.arxiv_2604_13619
