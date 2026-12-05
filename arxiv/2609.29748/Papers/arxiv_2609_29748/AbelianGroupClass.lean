module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna De Lauri, Dan Fretwell, Jack Ye,
   "On smooth elements in arithmetic semigroups", arXiv:2609.29748,
   https://arxiv.org/abs/2609.29748. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Isomorphism Classes of Finite Abelian Groups (`arXiv:2609.29748`, Section 5, Example 1)

This module formalizes the finite abelian group isomorphism-class carrier and arithmetic semigroup
construction from Section 5, Example 1 (`sec:app`) of Giovanna De Lauri, Dan Fretwell, and
Jack Ye, *"On smooth elements in arithmetic semigroups"* (`arXiv:2609.29748`), under standard Lean
axioms.

## Main declarations

- `FiniteAbelianGroupClass`, `FiniteAbelianGroupClass.Representative`,
  `FiniteAbelianGroupClass.natNorm`: isomorphism classes of finite abelian groups, canonical
  prime-power direct-product representatives, and group cardinality
- `FiniteAbelianGroupClass.exists_representative_addEquiv`,
  `FiniteAbelianGroupClass.nonempty_addEquiv_representative_iff`,
  `FiniteAbelianGroupClass.existsUnique_representative_addEquiv`: existence and uniqueness of
  canonical representatives up to additive isomorphism
- `abelianGroupPrimes`, `abelianGroupArithmeticSemigroup`,
  `abelianGroupArithmeticSemigroup_not_additively_graded`: arithmetic semigroup structure on
  $G_{\mathrm{ab}}$ and failure of additive grading

## Source correspondence

Corresponds to `arXiv:2609.29748` (Section 5, Example 1):
- Semigroup $G_{\mathrm{ab}}$ and prime generators $P_{\mathrm{ab}}$: `FiniteAbelianGroupClass`,
  `FiniteAbelianGroupClass.existsUnique_representative_addEquiv`, `abelianGroupPrimes`,
  `abelianGroupArithmeticSemigroup`, `abelianGroupArithmeticSemigroup_not_additively_graded`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29748

open Filter Finset
open scoped DirectSum

/-! ### Section 5, Example 1 (`sec:app`): Isomorphism Classes of Finite Abelian Groups -/

section FiniteAbelianGroupCarrier

/-- Isomorphism class of a finite abelian group represented by the multiplicities
`exponents (p, r) : ℕ` of cyclic prime-power summands `ZMod (p ^ r)` (`p` prime, `r ≥ 1`) in its
canonical primary decomposition. -/
@[ext]
structure FiniteAbelianGroupClass where
  /-- Multiplicity of `ZMod (p ^ r)` in the primary decomposition. -/
  exponents : Nat.Primes × ℕ+ →₀ ℕ
  deriving DecidableEq

namespace FiniteAbelianGroupClass

/-- Direct-sum commutative monoid structure on finite abelian group isomorphism classes. -/
noncomputable instance instCommMonoidFiniteAbelianGroupClass :
    CommMonoid FiniteAbelianGroupClass where
  one := ⟨0⟩
  mul F G := ⟨F.exponents + G.exponents⟩
  mul_assoc _ _ _ := by ext; exact add_assoc _ _ _
  one_mul _ := by ext; exact zero_add _
  mul_one _ := by ext; exact add_zero _
  mul_comm _ _ := by ext; exact add_comm _ _

@[simp]
theorem exponents_one : (1 : FiniteAbelianGroupClass).exponents = 0 := rfl

@[simp]
theorem exponents_mul (F G : FiniteAbelianGroupClass) :
    (F * G).exponents = F.exponents + G.exponents := rfl

/-- The prime-power cyclic class corresponding to `ZMod (p ^ r)` for prime `p` and `r ≥ 1`. -/
noncomputable def cyclicPrimePower (p : Nat.Primes) (r : ℕ+) : FiniteAbelianGroupClass :=
  ⟨Finsupp.single (p, r) 1⟩

/-- Unfolding characterization of `cyclicPrimePower`. -/
theorem cyclicPrimePower_def (p : Nat.Primes) (r : ℕ+) :
    cyclicPrimePower p r = ⟨Finsupp.single (p, r) 1⟩ := by
  rw [cyclicPrimePower]

@[simp]
theorem exponents_cyclicPrimePower (p : Nat.Primes) (r : ℕ+) :
    (cyclicPrimePower p r).exponents = Finsupp.single (p, r) 1 := by
  rw [cyclicPrimePower_def]

/-- Distinct `(p, r)` pairs yield distinct cyclic prime-power isomorphism classes. -/
theorem cyclicPrimePower_injective :
    Function.Injective (fun pr : Nat.Primes × ℕ+ ↦ cyclicPrimePower pr.1 pr.2) := by
  intro pr₁ pr₂ h
  exact Finsupp.single_left_injective Nat.one_ne_zero
    (congrArg FiniteAbelianGroupClass.exponents h)

/-- Cardinality of a finite abelian group in isomorphism class `F`:
`#F = ∏_{(p, r)} (p ^ r) ^ F(p, r)`. -/
def natNorm (F : FiniteAbelianGroupClass) : ℕ :=
  F.exponents.prod fun pr k ↦ ((pr.1 : ℕ) ^ (pr.2 : ℕ)) ^ k

/-- Unfolding characterization of `natNorm`. -/
theorem natNorm_def (F : FiniteAbelianGroupClass) :
    F.natNorm = F.exponents.prod fun pr k ↦ ((pr.1 : ℕ) ^ (pr.2 : ℕ)) ^ k := by
  rw [natNorm]

@[simp]
theorem natNorm_one : (1 : FiniteAbelianGroupClass).natNorm = 1 := by simp [natNorm_def]

@[simp]
theorem natNorm_mul (F G : FiniteAbelianGroupClass) :
    (F * G).natNorm = F.natNorm * G.natNorm := by
  simp only [natNorm_def, exponents_mul]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

@[simp]
theorem natNorm_cyclicPrimePower (p : Nat.Primes) (r : ℕ+) :
    (cyclicPrimePower p r).natNorm = (p : ℕ) ^ (r : ℕ) := by
  simp [natNorm_def, cyclicPrimePower_def]

/-- Every finite abelian group isomorphism class has cardinality at least `1`. -/
theorem one_le_natNorm (F : FiniteAbelianGroupClass) : 1 ≤ F.natNorm := by
  rw [natNorm_def, Finsupp.prod]
  refine Finset.one_le_prod fun pr _ ↦ Nat.one_le_pow _ _ ?_
  exact Nat.one_le_pow _ _ pr.1.2.pos

/-- Canonical finite `AddCommGroup` representative of `F : FiniteAbelianGroupClass`, realized as
the direct product/sum of `F.exponents (p, r)` copies of `ZMod (p ^ r)`. -/
@[expose] def Representative (F : FiniteAbelianGroupClass) : Type :=
  Π pr : F.exponents.support, Fin (F.exponents pr) → ZMod ((pr.1.1 : ℕ) ^ (pr.1.2 : ℕ))

private lemma neZero_representativeMod (F : FiniteAbelianGroupClass)
    (pr : F.exponents.support) : NeZero ((pr.1.1 : ℕ) ^ (pr.1.2 : ℕ)) :=
  ⟨pow_ne_zero (pr.1.2 : ℕ) pr.1.1.2.ne_zero⟩

/-- Additive commutative group structure on the canonical representative `F.Representative`. -/
instance instAddCommGroupRepresentative (F : FiniteAbelianGroupClass) :
    AddCommGroup F.Representative :=
  inferInstanceAs (AddCommGroup (Π pr : F.exponents.support,
    Fin (F.exponents pr) → ZMod ((pr.1.1 : ℕ) ^ (pr.1.2 : ℕ))))

/-- Finiteness of the canonical representative `F.Representative`. -/
instance instFiniteRepresentative (F : FiniteAbelianGroupClass) :
    Finite F.Representative := by
  let _ (pr : F.exponents.support) : NeZero ((pr.1.1 : ℕ) ^ (pr.1.2 : ℕ)) :=
    ⟨pow_ne_zero (pr.1.2 : ℕ) pr.1.1.2.ne_zero⟩
  dsimp only [Representative]
  infer_instance

/-- Canonical `Fintype` structure on `F.Representative`. -/
instance instFintypeRepresentative (F : FiniteAbelianGroupClass) :
    Fintype F.Representative := by
  let _ (pr : F.exponents.support) : NeZero ((pr.1.1 : ℕ) ^ (pr.1.2 : ℕ)) :=
    ⟨pow_ne_zero (pr.1.2 : ℕ) pr.1.1.2.ne_zero⟩
  dsimp only [Representative]
  infer_instance

/-- Extensionality for elements of `F.Representative`. -/
@[ext]
theorem Representative.ext {F : FiniteAbelianGroupClass} {x y : F.Representative}
    (h : ∀ pr k, x pr k = y pr k) : x = y :=
  funext fun pr ↦ funext fun k ↦ h pr k

/-- The cardinality of the canonical finite abelian group `F.Representative` equals `F.natNorm`. -/
theorem fintypeCard_representative (F : FiniteAbelianGroupClass) :
    Fintype.card F.Representative = F.natNorm := by
  let _ (pr : F.exponents.support) := neZero_representativeMod F pr
  let e : F.Representative ≃ Π pr : F.exponents.support,
      Fin (F.exponents pr) → ZMod ((pr.1.1 : ℕ) ^ (pr.1.2 : ℕ)) := Equiv.refl _
  rw [Fintype.card_congr e]
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_fin, natNorm_def,
    Finsupp.prod]
  exact Finset.prod_coe_sort F.exponents.support
    fun pr ↦ ((pr.1 : ℕ) ^ (pr.2 : ℕ)) ^ F.exponents pr

private def zmodAddEquivOfEq {m n : ℕ} (h : m = n) : ZMod m ≃+ ZMod n :=
  h ▸ AddEquiv.refl (ZMod m)

private lemma zmodAddEquivOfEq_heq {m n : ℕ} (h : m = n) (x : ZMod m) :
    HEq (zmodAddEquivOfEq h x) x := by
  subst h; rfl

private lemma zmodAddEquivOfEq_symm_heq {m n : ℕ} (h : m = n) (y : ZMod n) :
    HEq ((zmodAddEquivOfEq h).symm y) y := by
  subst h; rfl

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on <;> simp [*]

/-- Every finite `AddCommGroup` is additively isomorphic to `F.Representative` for some
`F : FiniteAbelianGroupClass`. -/
theorem exists_representative_addEquiv (H : Type*) [AddCommGroup H] [Finite H] :
    ∃ F : FiniteAbelianGroupClass, Nonempty (H ≃+ F.Representative) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite H
  let idxOf : ι → Option (Nat.Primes × ℕ+) := fun i ↦
    if he : e i = 0 then none else some (⟨p i, hp i⟩, ⟨e i, Nat.pos_of_ne_zero he⟩)
  let F : FiniteAbelianGroupClass :=
    ⟨∑ i : ι, match idxOf i with
      | none => 0
      | some pr => Finsupp.single pr 1⟩
  have hcard_fiber : ∀ pr : F.exponents.support,
      Fintype.card {i : ι // idxOf i = some pr.1} = F.exponents pr.1 := by
    intro pr
    rw [Fintype.card_subtype]
    dsimp only [F]
    rw [Finset.card_filter, finsupp_finset_sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [idxOf]
    by_cases he : e i = 0
    · simp [he]
    · simp only [he, ↓reduceDIte, Option.some.injEq, Finsupp.single_apply]
  have hmem_of_idx : ∀ (i : ι) (pr : Nat.Primes × ℕ+),
      idxOf i = some pr → pr ∈ F.exponents.support := by
    intro i pr h
    rw [Finsupp.mem_support_iff]
    dsimp only [F]
    rw [finsupp_finset_sum_apply]
    refine Nat.ne_of_gt (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i, ?_⟩)
    simp [h]
  have hfiber_mod : ∀ (pr : F.exponents.support) (i : {i : ι // idxOf i = some pr.1}),
      p i.1 ^ e i.1 = (pr.1.1 : ℕ) ^ (pr.1.2 : ℕ) := by
    intro pr ⟨i, hi⟩
    simp only [idxOf] at hi
    split_ifs at hi with he
    simp only [Option.some.injEq] at hi
    exact congrArg₂ (· ^ ·)
      (congrArg (fun x : Nat.Primes × ℕ+ ↦ (x.1 : ℕ)) hi)
      (congrArg (fun x : Nat.Primes × ℕ+ ↦ (x.2 : ℕ)) hi)
  have hzero_subsing : ∀ i : ι, idxOf i = none → Subsingleton (ZMod (p i ^ e i)) := by
    intro i hi
    simp only [idxOf] at hi
    split_ifs at hi with he
    rw [he, pow_zero]
    infer_instance
  let e_fib (pr : F.exponents.support) :
      {i : ι // idxOf i = some pr.1} ≃ Fin (F.exponents pr.1) :=
    Fintype.equivFinOfCardEq (hcard_fiber pr)
  let ψ : (⨁ i : ι, ZMod (p i ^ e i)) ≃+ F.Representative :=
    (DirectSum.addEquivProd fun i ↦ ZMod (p i ^ e i)).trans
      { toFun := fun x pr k ↦
          zmodAddEquivOfEq (hfiber_mod pr ((e_fib pr).symm k)) (x ((e_fib pr).symm k).1)
        invFun := fun y i ↦
          if h : (idxOf i).isSome then
            let pr : Nat.Primes × ℕ+ := (idxOf i).get h
            let pr' : F.exponents.support := ⟨pr, hmem_of_idx i pr (Option.some_get h).symm⟩
            (zmodAddEquivOfEq (hfiber_mod pr' ⟨i, (Option.some_get h).symm⟩)).symm
              (y pr' (e_fib pr' ⟨i, (Option.some_get h).symm⟩))
          else 0
        left_inv := fun x ↦ by
          ext i
          by_cases h : (idxOf i).isSome
          · simp only [h, ↓reduceDIte]
            let pr' : F.exponents.support :=
              ⟨(idxOf i).get h, hmem_of_idx i _ (Option.some_get h).symm⟩
            have hidx_eq : ((e_fib pr').symm (e_fib pr' ⟨i, (Option.some_get h).symm⟩)).1 = i :=
              congrArg Subtype.val ((e_fib pr').symm_apply_apply ⟨i, (Option.some_get h).symm⟩)
            apply eq_of_heq
            refine (zmodAddEquivOfEq_symm_heq _ _).trans ((zmodAddEquivOfEq_heq _ _).trans ?_)
            rw [hidx_eq]
          · simp only [h]
            exact @Subsingleton.elim _ (hzero_subsing i (Option.not_isSome_iff_eq_none.mp h)) _ _
        right_inv := fun y ↦ by
          ext pr k
          have hi : idxOf ((e_fib pr).symm k).1 = some pr.1 := ((e_fib pr).symm k).2
          have hsome : (idxOf ((e_fib pr).symm k).1).isSome := by simp [hi]
          simp only [hsome, ↓reduceDIte]
          have hpr_eq :
              (⟨(idxOf ((e_fib pr).symm k).1).get hsome,
                hmem_of_idx _ _ (Option.some_get hsome).symm⟩ : F.exponents.support) = pr :=
            Subtype.ext (Option.some.inj ((Option.some_get hsome).trans hi))
          have hcongr : ∀ (pr₁ pr₂ : F.exponents.support) (hpr : pr₁ = pr₂)
              (k : Fin (F.exponents pr₂.1))
              (hidx : idxOf ((e_fib pr₂).symm k).1 = some pr₁.1),
              HEq (y pr₁ (e_fib pr₁ ⟨((e_fib pr₂).symm k).1, hidx⟩)) (y pr₂ k) := by
            intro pr₁ pr₂ hpr k hidx
            subst hpr
            have hsub_eq : (⟨((e_fib pr₁).symm k).1, hidx⟩ :
                {i : ι // idxOf i = some pr₁.1}) = (e_fib pr₁).symm k := Subtype.ext rfl
            rw [hsub_eq, (e_fib pr₁).apply_symm_apply k]
          apply eq_of_heq
          refine (zmodAddEquivOfEq_heq _ _).trans ((zmodAddEquivOfEq_symm_heq _ _).trans ?_)
          exact hcongr _ pr hpr_eq k (Option.some_get hsome).symm
        map_add' := fun x₁ x₂ ↦ by
          ext pr k
          rw [Pi.add_apply, map_add]
          rfl }
  exact ⟨F, ⟨φ.trans ψ⟩⟩

private def nsmulZeroEquiv {H₁ H₂ : Type*} [AddCommGroup H₁] [AddCommGroup H₂]
    (φ : H₁ ≃+ H₂) (n : ℕ) : {x : H₁ // n • x = 0} ≃ {y : H₂ // n • y = 0} where
  toFun x := ⟨φ x.1, by rw [← map_nsmul, x.2, map_zero]⟩
  invFun y := ⟨φ.symm y.1, by rw [← map_nsmul, y.2, map_zero]⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)

private def piNsmulZeroEquiv {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)] (n : ℕ) :
    {x : Π i, G i // n • x = 0} ≃ Π i, {y : G i // n • y = 0} where
  toFun x i := ⟨x.1 i, congrFun x.2 i⟩
  invFun y := ⟨fun i ↦ (y i).1, funext fun i ↦ (y i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma nsmul_eq_zero_zmod_iff (m n : ℕ) [NeZero m] (z : ZMod m) :
    n • z = 0 ↔ (m / Nat.gcd m n) ∣ z.val := by
  have hm_pos : 0 < m := NeZero.pos m
  have hg_pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm_pos
  have hgm : Nat.gcd m n * (m / Nat.gcd m n) = m :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hgn : Nat.gcd m n * (n / Nat.gcd m n) = n :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hcop : Nat.Coprime (m / Nat.gcd m n) (n / Nat.gcd m n) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have h1 : n • z = 0 ↔ m ∣ n * z.val := by
    conv_lhs => rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val z, ← Nat.cast_mul]
    exact ZMod.natCast_eq_zero_iff (n * z.val) m
  rw [h1]
  refine ⟨fun hdvd ↦ ?_, fun hdvd ↦ ?_⟩
  · have hdvd' : Nat.gcd m n * (m / Nat.gcd m n) ∣
        Nat.gcd m n * ((n / Nat.gcd m n) * z.val) := by
      rwa [hgm, ← mul_assoc, hgn]
    exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg_pos hdvd')
  · rcases hdvd with ⟨k, hk⟩
    refine ⟨(n / Nat.gcd m n) * k, ?_⟩
    calc n * z.val = (Nat.gcd m n * (n / Nat.gcd m n)) * ((m / Nat.gcd m n) * k) := by
          rw [hgn, hk]
      _ = (Nat.gcd m n * (m / Nat.gcd m n)) * ((n / Nat.gcd m n) * k) := by ring
      _ = m * ((n / Nat.gcd m n) * k) := by rw [hgm]

private lemma natCard_nsmulZero_zmod (m n : ℕ) [NeZero m] :
    Nat.card {z : ZMod m // n • z = 0} = Nat.gcd m n := by
  have hm_pos : 0 < m := NeZero.pos m
  let g : ℕ := Nat.gcd m n
  let d : ℕ := m / g
  have hgd : g * d = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hd_pos : 0 < d :=
    Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m n)) (Nat.gcd_pos_of_pos_left n hm_pos)
  let e : Fin g ≃ {z : ZMod m // n • z = 0} :=
    { toFun := fun j ↦
        ⟨((j.1 * d : ℕ) : ZMod m), (nsmul_eq_zero_zmod_iff m n _).mpr (by
          have hlt : j.1 * d < m := by
            calc j.1 * d < g * d := Nat.mul_lt_mul_of_pos_right j.2 hd_pos
              _ = m := hgd
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_left d j.1)⟩
      invFun := fun z ↦
        ⟨z.1.val / d, Nat.div_lt_of_lt_mul (by rw [mul_comm, hgd]; exact ZMod.val_lt z.1)⟩
      left_inv := fun j ↦ by
        have hlt : j.1 * d < m := by
          calc j.1 * d < g * d := Nat.mul_lt_mul_of_pos_right j.2 hd_pos
            _ = m := hgd
        ext
        dsimp only
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_left j.1 hd_pos]
      right_inv := fun z ↦ by
        have hdvd : d ∣ z.1.val := (nsmul_eq_zero_zmod_iff m n z.1).mp z.2
        ext
        exact congrArg (Nat.cast : ℕ → ZMod m) (Nat.div_mul_cancel hdvd) |>.trans
          (ZMod.natCast_zmod_val z.1) }
  rw [← Nat.card_congr e, Nat.card_fin]

private def representativeAddEquiv (F : FiniteAbelianGroupClass) :
    F.Representative ≃+
      Π pr : F.exponents.support, Fin (F.exponents pr) → ZMod ((pr.1.1 : ℕ) ^ (pr.1.2 : ℕ)) where
  toEquiv := Equiv.refl _
  map_add' _ _ := rfl

private lemma natCard_nsmulZero_representative (F : FiniteAbelianGroupClass) (n : ℕ) :
    Nat.card {x : F.Representative // n • x = 0} =
      ∏ pr ∈ F.exponents.support,
        (Nat.gcd ((pr.1 : ℕ) ^ (pr.2 : ℕ)) n) ^ F.exponents pr := by
  let _ (pr : F.exponents.support) := neZero_representativeMod F pr
  rw [Nat.card_congr ((nsmulZeroEquiv (representativeAddEquiv F) n).trans
    (piNsmulZeroEquiv _ n)), Nat.card_pi]
  have hfiber : ∀ pr : F.exponents.support,
      Nat.card {y : Fin (F.exponents pr) → ZMod ((pr.1.1 : ℕ) ^ (pr.1.2 : ℕ)) // n • y = 0} =
        (Nat.gcd ((pr.1.1 : ℕ) ^ (pr.1.2 : ℕ)) n) ^ F.exponents pr := by
    intro pr
    rw [Nat.card_congr (piNsmulZeroEquiv _ n), Nat.card_pi, Finset.prod_const, Finset.card_fin,
      natCard_nsmulZero_zmod]
  simp_rw [hfiber]
  exact Finset.prod_coe_sort F.exponents.support
    fun pr ↦ (Nat.gcd ((pr.1 : ℕ) ^ (pr.2 : ℕ)) n) ^ F.exponents pr

private lemma gcd_prime_pow_left (q p : Nat.Primes) (r : ℕ+) (k : ℕ) :
    Nat.gcd ((q : ℕ) ^ (r : ℕ)) ((p : ℕ) ^ k) =
      if q = p then (p : ℕ) ^ min (r : ℕ) k else 1 := by
  by_cases hqp : q = p
  · subst hqp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rcases le_total (r : ℕ) k with hrk | hkr
    · rw [min_eq_left hrk, Nat.gcd_eq_left (Nat.pow_dvd_pow (q : ℕ) hrk)]
    · rw [min_eq_right hkr, Nat.gcd_eq_right (Nat.pow_dvd_pow (q : ℕ) hkr)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqp)]
    have hne : (q : ℕ) ≠ (p : ℕ) := fun h ↦ hqp (Subtype.ext h)
    exact ((Nat.coprime_primes q.2 p.2).mpr hne).pow (r : ℕ) k |>.gcd_eq_one

private def torsionExponentSum (F : FiniteAbelianGroupClass) (p : Nat.Primes) (k : ℕ) : ℕ :=
  ∑ pr ∈ F.exponents.support with pr.1 = p, F.exponents pr * min (pr.2 : ℕ) k

private lemma factorization_natCard_nsmulZero_representative
    (F : FiniteAbelianGroupClass) (p : Nat.Primes) (k : ℕ) :
    (Nat.card {x : F.Representative // ((p : ℕ) ^ k) • x = 0}).factorization (p : ℕ) =
      torsionExponentSum F p k := by
  classical
  rw [natCard_nsmulZero_representative, Nat.factorization_prod]
  · rw [finsupp_finset_sum_apply, torsionExponentSum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun pr _ ↦ ?_
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, gcd_prime_pow_left]
    by_cases hp : pr.1 = p
    · simp only [hp, ↓reduceIte, p.2.factorization_pow, Finsupp.single_eq_same]
    · simp only [hp, ↓reduceIte, Nat.factorization_one, Finsupp.zero_apply, mul_zero]
  · intro pr _
    exact pow_ne_zero _ (Nat.gcd_pos_of_pos_left _ (pow_pos pr.1.2.pos _)).ne'

private def torsionTailSum (F : FiniteAbelianGroupClass) (p : Nat.Primes) (k : ℕ) : ℕ :=
  ∑ pr ∈ F.exponents.support with pr.1 = p ∧ k ≤ (pr.2 : ℕ), F.exponents pr

private lemma torsionExponentSum_pred_add_tail
    (F : FiniteAbelianGroupClass) (p : Nat.Primes) {k : ℕ} (hk : 1 ≤ k) :
    torsionExponentSum F p (k - 1) + torsionTailSum F p k = torsionExponentSum F p k := by
  classical
  dsimp only [torsionExponentSum, torsionTailSum]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun pr _ ↦ ?_
  by_cases hp : pr.1 = p
  · by_cases hle : k ≤ (pr.2 : ℕ)
    · simp only [hp, hle, and_self, ↓reduceIte, min_eq_right (by omega : k - 1 ≤ (pr.2 : ℕ)),
        min_eq_right hle]
      have hmul : F.exponents pr * (k - 1) + F.exponents pr = F.exponents pr * (k - 1 + 1) := by
        ring
      rw [hmul, Nat.sub_add_cancel hk]
    · simp only [hp, hle, and_false, ↓reduceIte, add_zero,
        min_eq_left (by omega : (pr.2 : ℕ) ≤ k - 1), min_eq_left (by omega : (pr.2 : ℕ) ≤ k)]
  · simp only [hp, false_and, ↓reduceIte, add_zero]

private lemma torsionTailSum_eq_exponents_add_succ
    (F : FiniteAbelianGroupClass) (p : Nat.Primes) (r : ℕ+) :
    torsionTailSum F p (r : ℕ) = F.exponents (p, r) + torsionTailSum F p ((r : ℕ) + 1) := by
  classical
  dsimp only [torsionTailSum]
  have hsplit : ∀ s : Finset (Nat.Primes × ℕ+),
      (∑ pr ∈ s with pr.1 = p ∧ (r : ℕ) ≤ (pr.2 : ℕ), F.exponents pr) =
        (∑ pr ∈ s with pr = (p, r), F.exponents pr) +
          ∑ pr ∈ s with pr.1 = p ∧ (r : ℕ) + 1 ≤ (pr.2 : ℕ), F.exponents pr := by
    intro s
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun pr _ ↦ ?_
    by_cases hp : pr.1 = p
    · have hle_iff : pr = (p, r) ↔ (pr.2 : ℕ) = (r : ℕ) := by
        refine ⟨fun h ↦ by rw [h], fun h ↦ Prod.ext hp (PNat.eq h)⟩
      by_cases h1 : (r : ℕ) ≤ (pr.2 : ℕ)
      · by_cases h2 : (r : ℕ) + 1 ≤ (pr.2 : ℕ)
        · have hne : pr ≠ (p, r) := fun h ↦ by rw [hle_iff] at h; omega
          simp [hp, h1, h2, hne]
        · have heq : pr = (p, r) := hle_iff.mpr (by omega)
          simp [heq]
      · have hne : pr ≠ (p, r) := fun h ↦ by rw [hle_iff] at h; omega
        have h2 : ¬ ((r : ℕ) + 1 ≤ (pr.2 : ℕ)) := by omega
        simp [hp, h1, h2, hne]
    · have hne : pr ≠ (p, r) := fun h ↦ hp (congrArg Prod.fst h)
      simp [hp, hne]
  rw [hsplit]
  congr 1
  by_cases hmem : (p, r) ∈ F.exponents.support
  · rw [Finset.sum_filter, Finset.sum_eq_single (p, r)]
    · simp
    · intro pr _ hne
      simp [hne]
    · intro hnot
      exact absurd hmem hnot
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun pr hpr ↦ ?_
    simp only [Finset.mem_filter] at hpr
    exact absurd (hpr.2 ▸ hpr.1) hmem

/-- Two finite abelian group classes have additively isomorphic canonical representatives if and
only if they are equal. -/
theorem nonempty_addEquiv_representative_iff {F₁ F₂ : FiniteAbelianGroupClass} :
    Nonempty (F₁.Representative ≃+ F₂.Representative) ↔ F₁ = F₂ := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun h ↦ h ▸ ⟨AddEquiv.refl _⟩⟩
  have htor : ∀ (p : Nat.Primes) (k : ℕ),
      torsionExponentSum F₁ p k = torsionExponentSum F₂ p k := by
    intro p k
    rw [← factorization_natCard_nsmulZero_representative F₁ p k,
      ← factorization_natCard_nsmulZero_representative F₂ p k,
      Nat.card_congr (nsmulZeroEquiv φ ((p : ℕ) ^ k))]
  have htail : ∀ (p : Nat.Primes) (k : ℕ), 1 ≤ k →
      torsionTailSum F₁ p k = torsionTailSum F₂ p k := by
    intro p k hk
    have h1 := torsionExponentSum_pred_add_tail F₁ p hk
    have h2 := torsionExponentSum_pred_add_tail F₂ p hk
    rw [htor p (k - 1), htor p k] at h1
    exact Nat.add_left_cancel (h1.trans h2.symm)
  ext ⟨p, r⟩
  have hcur := htail p (r : ℕ) r.2
  have hnext := htail p ((r : ℕ) + 1) (by omega)
  rw [torsionTailSum_eq_exponents_add_succ F₁ p r,
    torsionTailSum_eq_exponents_add_succ F₂ p r, hnext] at hcur
  exact Nat.add_right_cancel hcur

/-- Every finite `AddCommGroup` is additively isomorphic to `F.Representative` for a unique
`F : FiniteAbelianGroupClass`. -/
theorem existsUnique_representative_addEquiv (H : Type*) [AddCommGroup H] [Finite H] :
    ∃! F : FiniteAbelianGroupClass, Nonempty (H ≃+ F.Representative) := by
  obtain ⟨F, ⟨φ⟩⟩ := exists_representative_addEquiv H
  refine ⟨F, ⟨φ⟩, fun G ⟨ψ⟩ ↦ ?_⟩
  exact nonempty_addEquiv_representative_iff.mp ⟨ψ.symm.trans φ⟩

end FiniteAbelianGroupClass

/-! ### Arithmetic Semigroup Structure on `FiniteAbelianGroupClass` -/

/-- Prime elements $P_{\mathrm{ab}} = \{\mathbb{Z}/p^r\mathbb{Z} : p \text{ prime},\ r \ge 1\}$. -/
noncomputable def abelianGroupPrimes : Set FiniteAbelianGroupClass :=
  Set.range fun pr : Nat.Primes × ℕ+ ↦ FiniteAbelianGroupClass.cyclicPrimePower pr.1 pr.2

/-- Unfolding characterization of `abelianGroupPrimes`. -/
theorem abelianGroupPrimes_def :
    abelianGroupPrimes =
      Set.range fun pr : Nat.Primes × ℕ+ ↦ FiniteAbelianGroupClass.cyclicPrimePower pr.1 pr.2 := by
  rw [abelianGroupPrimes]

@[simp]
theorem mem_abelianGroupPrimes {F : FiniteAbelianGroupClass} :
    F ∈ abelianGroupPrimes ↔
      ∃ p : Nat.Primes, ∃ r : ℕ+, F = FiniteAbelianGroupClass.cyclicPrimePower p r := by
  simp only [abelianGroupPrimes_def, Set.mem_range, Prod.exists, eq_comm]

private lemma abelianGroup_natNorm_prod_le {F : FiniteAbelianGroupClass}
    {pr : Nat.Primes × ℕ+} (hpr : pr ∈ F.exponents.support) :
    ((pr.1 : ℕ) ^ (pr.2 : ℕ)) ^ F.exponents pr ≤ F.natNorm := by
  classical
  rw [FiniteAbelianGroupClass.natNorm_def, Finsupp.prod,
    ← Finset.prod_sdiff (Finset.singleton_subset_iff.mpr hpr), Finset.prod_singleton]
  exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun q _ ↦ pow_pos (pow_pos q.1.2.pos _) _)

/-- Finiteness of isomorphism classes of finite abelian groups of order `≤ x`. -/
theorem abelianGroup_finite_norm_le (x : ℝ) :
    {F : FiniteAbelianGroupClass | (F.natNorm : ℝ) ≤ x}.Finite := by
  by_cases hx : x < 1
  · suffices {F : FiniteAbelianGroupClass | (F.natNorm : ℝ) ≤ x} = ∅ by simp [this]
    ext F; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have h1 : (1 : ℝ) ≤ (F.natNorm : ℝ) := by exact_mod_cast F.one_le_natNorm
    linarith
  · push Not at hx
    let N : ℕ := ⌊x⌋₊
    let Pset : Finset Nat.Primes := (Finset.Icc 2 N).subtype Nat.Prime
    let Rset : Finset ℕ+ := (Finset.Icc 1 N).subtype (fun r ↦ 0 < r)
    let suppBound : Finset (Nat.Primes × ℕ+) := Pset ×ˢ Rset
    let valBound : Finset ℕ := Finset.range (N + 1)
    let box : Set (Nat.Primes × ℕ+ →₀ ℕ) :=
      {f | f.support ⊆ suppBound ∧ ∀ pr ∈ suppBound, f pr ∈ valBound}
    have hbox : box.Finite := by
      refine Set.Finite.subset ((suppBound.pi fun _ ↦ valBound).image fun g ↦
        Finsupp.onFinset suppBound (fun pr ↦ if h : pr ∈ suppBound then g pr h else 0)
          (fun pr hne ↦ by by_contra hns; simp [hns] at hne)).finite_toSet ?_
      intro f ⟨hsupp, hval⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_pi]
      refine ⟨fun pr hpr ↦ f pr, fun pr hpr ↦ hval pr hpr, ?_⟩
      ext pr; simp only [Finsupp.onFinset_apply]
      split_ifs with hpr
      · rfl
      · exact (Finsupp.notMem_support_iff.mp fun hs ↦ hpr (hsupp hs)).symm
    refine Set.Finite.subset (hbox.image FiniteAbelianGroupClass.mk) ?_
    intro F hFx
    have hFN : F.natNorm ≤ N := Nat.le_floor hFx
    refine ⟨F.exponents, ⟨fun pr hpr ↦ ?_, fun pr _ ↦ ?_⟩, rfl⟩
    · have hpow_le : ((pr.1 : ℕ) ^ (pr.2 : ℕ)) ^ F.exponents pr ≤ N :=
        (abelianGroup_natNorm_prod_le hpr).trans hFN
      have hk1 : 1 ≤ F.exponents pr := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hpr)
      have hp2 : 2 ≤ (pr.1 : ℕ) := pr.1.2.two_le
      have hr1 : 1 ≤ (pr.2 : ℕ) := pr.2.2
      have hp_le : (pr.1 : ℕ) ≤ N := by
        have h1 : (pr.1 : ℕ) ≤ (pr.1 : ℕ) ^ (pr.2 : ℕ) :=
          le_self_pow₀ pr.1.2.one_lt.le (by omega)
        exact (h1.trans (le_self_pow₀ (Nat.one_le_pow _ _ pr.1.2.pos) (by omega))).trans hpow_le
      have hr_le : (pr.2 : ℕ) ≤ N := by
        have h1 : (pr.2 : ℕ) ≤ (pr.1 : ℕ) ^ (pr.2 : ℕ) :=
          (Nat.lt_two_pow_self (n := (pr.2 : ℕ))).le.trans (Nat.pow_le_pow_left hp2 _)
        exact (h1.trans (le_self_pow₀ (Nat.one_le_pow _ _ pr.1.2.pos) (by omega))).trans hpow_le
      exact Finset.mem_product.mpr ⟨Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨hp2, hp_le⟩),
        Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨hr1, hr_le⟩)⟩
    · simp only [valBound, Finset.mem_range]
      by_cases hpr : pr ∈ F.exponents.support
      · have hpow_le : ((pr.1 : ℕ) ^ (pr.2 : ℕ)) ^ F.exponents pr ≤ N :=
          (abelianGroup_natNorm_prod_le hpr).trans hFN
        have hbase2 : 2 ≤ (pr.1 : ℕ) ^ (pr.2 : ℕ) :=
          (Nat.pow_le_pow_left pr.1.2.two_le 1).trans (Nat.pow_le_pow_right pr.1.2.pos pr.2.2)
        have hlt : F.exponents pr < ((pr.1 : ℕ) ^ (pr.2 : ℕ)) ^ F.exponents pr :=
          Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hbase2 _)
        omega
      · rw [Finsupp.notMem_support_iff.mp hpr]; exact Nat.succ_pos N

/-- Unique prime-power factorization on `FiniteAbelianGroupClass` over `abelianGroupPrimes`. -/
theorem abelianGroup_bijective_factorization :
    Function.Bijective (NumberTheory.primeFactorizationHom abelianGroupPrimes) := by
  classical
  let e : (Nat.Primes × ℕ+) ≃ abelianGroupPrimes :=
    Equiv.ofInjective (fun pr : Nat.Primes × ℕ+ ↦
      FiniteAbelianGroupClass.cyclicPrimePower pr.1 pr.2)
      FiniteAbelianGroupClass.cyclicPrimePower_injective
  have hformula : ∀ m : abelianGroupPrimes →₀ ℕ,
      (NumberTheory.primeFactorizationHom abelianGroupPrimes (Multiplicative.ofAdd m)).exponents =
        m.equivMapDomain e.symm := by
    intro m
    induction m using Finsupp.induction with
    | zero => rw [ofAdd_zero, map_one]; rfl
    | single_add a b f _ _ ih =>
      rw [ofAdd_add, map_mul, FiniteAbelianGroupClass.exponents_mul, ih]
      ext q; simp only [Finsupp.add_apply, Finsupp.equivMapDomain_apply]; congr 1
      rw [NumberTheory.primeFactorizationHom_apply,
        Finsupp.prod_single_index
          (h := fun (p : abelianGroupPrimes) (k : ℕ) ↦ (p : FiniteAbelianGroupClass) ^ k)
          (pow_zero _)]
      obtain ⟨pr, hpr⟩ := a.2
      have ha : a = e pr := Subtype.ext hpr.symm
      rw [ha, Equiv.symm_symm]
      change ((e pr).1 ^ b).exponents q = Finsupp.single (e pr) b (e q)
      have hpow : ∀ k : ℕ, ((e pr).1 ^ k).exponents = k • (e pr).1.exponents := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ihk => rw [pow_succ, FiniteAbelianGroupClass.exponents_mul, ihk, succ_nsmul]
      rw [hpow b, ← ha, ← hpr, FiniteAbelianGroupClass.exponents_cyclicPrimePower,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hpq : pr = q
      · subst hpq; simp [ha]
      · have hne : a ≠ e q := fun h ↦ hpq (e.injective (ha.symm.trans h))
        simp [hpq, hne]
  have hinj_map :
      Function.Injective (fun m : abelianGroupPrimes →₀ ℕ ↦ m.equivMapDomain e.symm) := by
    intro x₁ x₂ h; ext a
    have := congrFun (congrArg DFunLike.coe h) (e.symm a)
    simpa [Finsupp.equivMapDomain_apply] using this
  refine ⟨fun m₁ m₂ heq ↦ ?_, fun F ↦ ?_⟩
  · have hexp := congrArg FiniteAbelianGroupClass.exponents heq
    rw [← ofAdd_toAdd m₁, ← ofAdd_toAdd m₂, hformula, hformula] at hexp
    exact Multiplicative.toAdd.injective (hinj_map hexp)
  · refine ⟨Multiplicative.ofAdd (F.exponents.equivMapDomain e), ?_⟩
    ext pr
    have hexp := congrFun (congrArg DFunLike.coe (hformula (F.exponents.equivMapDomain e))) pr
    simpa using hexp

/-- The arithmetic semigroup $G_{\mathrm{ab}}$ of isomorphism classes of finite abelian groups
under direct sum with norm $|F| = \#F$ and prime generators
$P_{\mathrm{ab}} = \{\mathbb{Z}/p^r\mathbb{Z} : p \text{ prime},\ r \ge 1\}$. -/
noncomputable def abelianGroupArithmeticSemigroup :
    NumberTheory.ArithmeticSemigroup FiniteAbelianGroupClass where
  primes := abelianGroupPrimes
  norm F := (F.natNorm : ℝ)
  norm_one := by simp
  one_lt_norm_prime {p} hp := by
    obtain ⟨q, r, rfl⟩ := mem_abelianGroupPrimes.mp hp
    simp only [FiniteAbelianGroupClass.natNorm_cyclicPrimePower, Nat.cast_pow]
    exact one_lt_pow₀ (Nat.one_lt_cast.mpr q.2.one_lt) r.2.ne'
  norm_mul F G := by simp only [FiniteAbelianGroupClass.natNorm_mul, Nat.cast_mul]
  finite_norm_le := abelianGroup_finite_norm_le
  bijective_factorization := abelianGroup_bijective_factorization

@[simp]
theorem abelianGroupArithmeticSemigroup_primes :
    abelianGroupArithmeticSemigroup.primes = abelianGroupPrimes := by
  rw [abelianGroupArithmeticSemigroup]

@[simp]
theorem abelianGroupArithmeticSemigroup_norm (F : FiniteAbelianGroupClass) :
    abelianGroupArithmeticSemigroup.norm F = (F.natNorm : ℝ) := by
  rw [abelianGroupArithmeticSemigroup]

/-- The arithmetic semigroup $G_{\mathrm{ab}}$ is not additively graded:
$|\mathbb{Z}/2\mathbb{Z} \oplus \mathbb{Z}/3\mathbb{Z}| = 6 \ne 2 + 3 =
|\mathbb{Z}/2\mathbb{Z}| + |\mathbb{Z}/3\mathbb{Z}|$. -/
theorem abelianGroupArithmeticSemigroup_not_additively_graded :
    ∃ G H : FiniteAbelianGroupClass,
      abelianGroupArithmeticSemigroup.norm (G * H) ≠
        abelianGroupArithmeticSemigroup.norm G + abelianGroupArithmeticSemigroup.norm H := by
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  refine ⟨FiniteAbelianGroupClass.cyclicPrimePower p2 1,
    FiniteAbelianGroupClass.cyclicPrimePower p3 1, ?_⟩
  intro h
  rw [abelianGroupArithmeticSemigroup_norm, abelianGroupArithmeticSemigroup_norm,
    abelianGroupArithmeticSemigroup_norm, FiniteAbelianGroupClass.natNorm_mul,
    FiniteAbelianGroupClass.natNorm_cyclicPrimePower p2 1,
    FiniteAbelianGroupClass.natNorm_cyclicPrimePower p3 1] at h
  norm_num [p2, p3] at h

end FiniteAbelianGroupCarrier

end Papers.arxiv_2609_29748
