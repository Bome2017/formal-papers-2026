module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjul Bhargava, "The existence and
   uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect magic
   squares, cubes, and hypercubes", arXiv:2609.26762 (v2), https://arxiv.org/abs/2609.26762.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26762.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Walsh-Hadamard Fourier Analysis on Face-Magic Hypercubes

Formalization of Remark `rem:fourier` of Manjul Bhargava's paper *The existence and uniqueness of
magic-faced hypercubes, and applications to Khajuraho most-perfect magic squares, cubes, and
hypercubes* (`arXiv:2609.26762v2`), proved under standard Lean axioms.

Every result is proved over an arbitrary abelian group `F` (`[AddCommGroup F]`) in which doubling
`x ↦ x + x` is bijective (or merely injective where sufficient), matching the remark's explicit
observation that no multiplicative structure on `F` is needed.

## Main results

* `walshSign`, `walshFourier`, `walshFourier_inversion`: the Walsh character `(-1)^⟨x, y⟩ ∈ ℤ`,
  the Walsh-Hadamard Fourier transform on `Fin n → Bool`, and Fourier inversion
  `(2 ^ n : ℕ) • A x = ∑ y, walshSign x y • walshFourier A y`.
* `isFaceMagic_iff_walshFourier_eq_zero`: `A` is face-magic if and only if `walshFourier A y = 0`
  for every `y` of Hamming weight in `{1, ..., n - 2}`.
* `walshBasisVec`, `walshFourier_faceMagic_expansion`: the collapsed Fourier expansion of a
  face-magic hypercube over `0` and the `n + 1` high-weight basis vectors `e_0, ..., e_n`.
* `two_mul_coordHypercube_eq_walshSum`, `walshFourier_coordHypercube`,
  `coordHypercube_b_eq_walshFourier`, `coordHypercube_b_eq_walshFourier_field`: the exact
  conversion between Walsh-Fourier coefficients and Bhargava's coordinates `(a₀, b)`.
* Walsh-basis analysis of `FQ_n`, associativity (`b 0 = 0`), and `H_j FQ_n` (`b j.succ = 0`)
  for `coordHypercube` and arbitrary face-magic hypercubes (final paragraphs of `rem:fourier`).
-/

public section

namespace Papers.arxiv_2609_26762

open scoped BigOperators

/-! ### Walsh characters and doubling helpers -/

/-- The Walsh character `(-1)^⟨x, y⟩ ∈ ℤ` on `Fin n → Bool`. -/
def walshSign {n : ℕ} (x y : Fin n → Bool) : ℤ :=
  if Even (vertexSupport x ∩ vertexSupport y).card then 1 else -1

theorem walshSign_def {n : ℕ} (x y : Fin n → Bool) :
    walshSign x y = if Even (vertexSupport x ∩ vertexSupport y).card then 1 else -1 := by
  rfl

theorem walshSign_comm {n : ℕ} (x y : Fin n → Bool) :
    walshSign x y = walshSign y x := by
  simp [walshSign, Finset.inter_comm]

@[simp]
theorem walshSign_const_false_left {n : ℕ} (y : Fin n → Bool) :
    walshSign (fun _ ↦ false) y = 1 := by
  simp [walshSign]

@[simp]
theorem walshSign_const_false_right {n : ℕ} (x : Fin n → Bool) :
    walshSign x (fun _ ↦ false) = 1 := by
  simp [walshSign]

private theorem walshSign_eq_prod {n : ℕ} (x y : Fin n → Bool) :
    walshSign x y = ∏ i : Fin n, if x i && y i then (-1 : ℤ) else 1 := by
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ x i && y i) =
      vertexSupport x ∩ vertexSupport y := by
    ext i; simp
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hfilt, walshSign]
  by_cases h : Even (vertexSupport x ∩ vertexSupport y).card
  · simp only [h, ite_true, h.neg_one_pow]
  · simp only [h, ite_false, (Nat.not_even_iff_odd.mp h).neg_one_pow]

private def vertexXor {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ xor (x i) (y i)

private theorem vertexXor_eq_const_false_iff {n : ℕ} (x y : Fin n → Bool) :
    vertexXor x y = (fun _ ↦ false) ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    cases hx : x i <;> cases hy : y i <;> simp [vertexXor, hx, hy] at hi ⊢
  · rintro rfl
    funext i
    simp [vertexXor]

private theorem walshSign_mul_left {n : ℕ} (x y z : Fin n → Bool) :
    walshSign x z * walshSign y z = walshSign (vertexXor x y) z := by
  rw [walshSign_eq_prod, walshSign_eq_prod, walshSign_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hx : x i <;> cases hy : y i <;> cases z i <;> simp [vertexXor, hx, hy]

private theorem sum_walshSign_left {n : ℕ} (y : Fin n → Bool) :
    ∑ x : Fin n → Bool, walshSign x y =
      if y = fun _ ↦ false then (2 : ℤ) ^ n else 0 := by
  have hprod :
      ∑ x : Fin n → Bool, walshSign x y =
        ∏ i : Fin n, ∑ b : Bool, (if b && y i then (-1 : ℤ) else 1) := by
    simp_rw [walshSign_eq_prod]
    exact (Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
      if b && y i then (-1 : ℤ) else 1).symm
  rw [hprod]
  have hterm : ∀ i : Fin n,
      (∑ b : Bool, if b && y i then (-1 : ℤ) else 1) = if y i then 0 else 2 := by
    intro i; cases hy : y i <;> simp
  simp_rw [hterm]
  by_cases hy : y = fun _ ↦ false
  · subst hy; simp
  · simp only [hy, ite_false]
    have hex : ∃ i : Fin n, y i = true := by
      by_contra hall
      push Not at hall
      apply hy; funext i
      cases h : y i
      · rfl
      · exact absurd h (hall i)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem sum_walshSign_right {n : ℕ} (x : Fin n → Bool) :
    ∑ y : Fin n → Bool, walshSign x y =
      if x = fun _ ↦ false then (2 : ℤ) ^ n else 0 := by
  simp_rw [walshSign_comm x]
  exact sum_walshSign_left x

private theorem walshSign_flipBit_left {n : ℕ} (i : Fin n) (x y : Fin n → Bool) :
    walshSign (flipBit i x) y = (if y i then -1 else 1) * walshSign x y := by
  rw [walshSign_eq_prod, walshSign_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest :
      ∏ j ∈ Finset.univ.erase i, (if flipBit i x j && y j then (-1 : ℤ) else 1) =
        ∏ j ∈ Finset.univ.erase i, (if x j && y j then (-1 : ℤ) else 1) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [flipBit_apply_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, flipBit_apply_same, ← mul_assoc]
  congr 1
  cases x i <;> cases y i <;> simp

private theorem injective_two_nsmul {F : Type*} [AddCommGroup F]
    (h2 : Function.Injective (fun x : F ↦ x + x)) :
    Function.Injective (fun x : F ↦ (2 : ℕ) • x) := by
  simpa [two_nsmul] using h2

private theorem injective_four_nsmul {F : Type*} [AddCommGroup F]
    (h2 : Function.Injective (fun x : F ↦ x + x)) :
    Function.Injective (fun x : F ↦ (4 : ℕ) • x) := by
  have hcomp : (fun x : F ↦ (4 : ℕ) • x) =
      (fun x : F ↦ (2 : ℕ) • x) ∘ (fun x : F ↦ (2 : ℕ) • x) := by
    funext x; simp [← mul_nsmul]
  rw [hcomp]
  exact (injective_two_nsmul h2).comp (injective_two_nsmul h2)

private theorem bijective_two_pow_nsmul {F : Type*} [AddCommGroup F]
    (h2 : Function.Bijective (fun x : F ↦ x + x)) :
    ∀ k : ℕ, Function.Bijective (fun x : F ↦ (2 ^ k : ℕ) • x)
  | 0 => ⟨fun _ _ h ↦ by simpa using h, fun y ↦ ⟨y, by simp⟩⟩
  | k + 1 => by
    have hcomp : (fun x : F ↦ (2 ^ (k + 1) : ℕ) • x) =
        (fun y : F ↦ y + y) ∘ (fun x : F ↦ (2 ^ k : ℕ) • x) := by
      funext x
      simp [pow_succ', mul_nsmul, two_nsmul]
    rw [hcomp]
    exact h2.comp (bijective_two_pow_nsmul h2 k)

/-! ### Walsh-Hadamard Fourier transform and face-magic characterization -/

/-- The Walsh-Hadamard Fourier transform on `Fin n → Bool` with values in an abelian group `F`. -/
def walshFourier {n : ℕ} {F : Type*} [AddCommGroup F] (A : (Fin n → Bool) → F)
    (y : Fin n → Bool) : F :=
  ∑ x : Fin n → Bool, walshSign x y • A x

theorem walshFourier_def {n : ℕ} {F : Type*} [AddCommGroup F] (A : (Fin n → Bool) → F) :
    walshFourier A = fun y ↦ ∑ x : Fin n → Bool, walshSign x y • A x := by
  rfl

@[simp]
theorem walshFourier_apply {n : ℕ} {F : Type*} [AddCommGroup F] (A : (Fin n → Bool) → F)
    (y : Fin n → Bool) :
    walshFourier A y = ∑ x : Fin n → Bool, walshSign x y • A x := by
  rfl

/-- Walsh-Hadamard Fourier inversion on `Fin n → Bool` over any abelian group `F`:
`(2 ^ n : ℕ) • A x = ∑ y, walshSign x y • walshFourier A y`. -/
theorem walshFourier_inversion {n : ℕ} {F : Type*} [AddCommGroup F]
    (A : (Fin n → Bool) → F) (x : Fin n → Bool) :
    (2 ^ n : ℕ) • A x = ∑ y : Fin n → Bool, walshSign x y • walshFourier A y := by
  simp only [walshFourier_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    (2 ^ n : ℕ) • A x
      = ∑ z : Fin n → Bool,
          (if vertexXor x z = fun _ ↦ false then (2 : ℤ) ^ n else 0) • A z := by
        rw [Finset.sum_eq_single x]
        · simp [vertexXor_eq_const_false_iff, ← natCast_zsmul]
        · intro z _ hzx
          have hne : vertexXor x z ≠ fun _ ↦ false := by
            simp [vertexXor_eq_const_false_iff, Ne.symm hzx]
          simp [hne]
        · intro hx; exact absurd (Finset.mem_univ x) hx
    _ = ∑ z : Fin n → Bool, (∑ y : Fin n → Bool, walshSign (vertexXor x z) y) • A z :=
        Finset.sum_congr rfl fun z _ ↦ by rw [sum_walshSign_right]
    _ = ∑ z : Fin n → Bool, ∑ y : Fin n → Bool, walshSign x y • (walshSign z y • A z) :=
        Finset.sum_congr rfl fun z _ ↦ by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [← walshSign_mul_left, mul_smul]

private theorem walshFourier_comp_flipBit {n : ℕ} {F : Type*} [AddCommGroup F]
    (A : (Fin n → Bool) → F) (i : Fin n) (y : Fin n → Bool) :
    walshFourier (fun x ↦ A (flipBit i x)) y =
      (if y i then (-1 : ℤ) else 1) • walshFourier A y := by
  simp only [walshFourier_apply, Finset.smul_sum]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨flipBit i, flipBit i, flipBit_flipBit i, flipBit_flipBit i⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change walshSign (flipBit i x) y • A (flipBit i (flipBit i x)) =
    (if y i then (-1 : ℤ) else 1) • (walshSign x y • A x)
  rw [flipBit_flipBit, walshSign_flipBit_left, mul_smul]

private theorem walshFourier_faceSum {n : ℕ} {F : Type*} [AddCommGroup F]
    (A : (Fin n → Bool) → F) (i j : Fin n) (y : Fin n → Bool) :
    walshFourier (fun x ↦ A x + A (flipBit i x) + A (flipBit j x) + A (flipBit i (flipBit j x)))
      y =
      ((1 + if y i then (-1 : ℤ) else 1) * (1 + if y j then (-1 : ℤ) else 1)) •
        walshFourier A y := by
  have hsplit :
      walshFourier (fun x ↦ A x + A (flipBit i x) + A (flipBit j x) +
          A (flipBit i (flipBit j x))) y =
        walshFourier A y + walshFourier (fun x ↦ A (flipBit i x)) y +
          walshFourier (fun x ↦ A (flipBit j x)) y +
          walshFourier (fun x ↦ A (flipBit i (flipBit j x))) y := by
    simp only [walshFourier_apply, smul_add, Finset.sum_add_distrib]
  rw [hsplit, walshFourier_comp_flipBit A i y, walshFourier_comp_flipBit A j y,
    show (fun x ↦ A (flipBit i (flipBit j x))) = (fun x ↦ (fun z ↦ A (flipBit i z)) (flipBit j x))
      from rfl,
    walshFourier_comp_flipBit (fun z ↦ A (flipBit i z)) j y, walshFourier_comp_flipBit A i y]
  cases y i <;> cases y j
  · simp; abel
  · simp
  · simp
  · simp

/-- Walsh-Fourier characterization of face-magic hypercubes (Remark `rem:fourier`): over any
abelian group `F` in which doubling `x ↦ x + x` is bijective, `A` is face-magic if and only if
`walshFourier A y = 0` for all `y` of Hamming weight in `{1, ..., n - 2}`. -/
theorem isFaceMagic_iff_walshFourier_eq_zero {n : ℕ} {F : Type*} [AddCommGroup F]
    (h2 : Function.Bijective (fun x : F ↦ x + x)) (A : (Fin n → Bool) → F) :
    IsFaceMagic A ↔
      ∀ y : Fin n → Bool, 1 ≤ (vertexSupport y).card → (vertexSupport y).card + 2 ≤ n →
        walshFourier A y = 0 := by
  rw [isFaceMagic_iff]
  constructor
  · rintro ⟨C, hAC⟩ y hy1 hy2
    rw [isFaceMagicWith_iff] at hAC
    have hcompl_card : 1 < (vertexSupport y)ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcompl_card
    have hyi : y i = false := by simpa using Finset.mem_compl.mp hi
    have hyj : y j = false := by simpa using Finset.mem_compl.mp hj
    have hconst : (fun x ↦ A x + A (flipBit i x) + A (flipBit j x) +
        A (flipBit i (flipBit j x))) = fun _ ↦ C := funext fun x ↦ hAC x i j hij
    have hwf := walshFourier_faceSum A i j y
    rw [hconst] at hwf
    have hne0 : y ≠ fun _ ↦ false := by rintro rfl; simp at hy1
    have hconst_wf : walshFourier (fun _ ↦ C) y = 0 := by
      rw [walshFourier_apply, ← Finset.sum_smul, sum_walshSign_left]
      simp [hne0]
    rw [hconst_wf, hyi, hyj] at hwf
    have h4 : (4 : ℕ) • walshFourier A y = (4 : ℕ) • (0 : F) := by
      have h4z : ((4 : ℕ) : ℤ) • walshFourier A y = 0 := by
        simpa [show ((1 : ℤ) + 1) * (1 + 1) = ((4 : ℕ) : ℤ) by norm_num] using hwf.symm
      rw [natCast_zsmul] at h4z
      simpa using h4z
    exact injective_four_nsmul h2.injective h4
  · intro hvanish
    obtain ⟨C, hC2⟩ := (bijective_two_pow_nsmul h2 n).surjective
      ((4 : ℕ) • walshFourier A (fun _ ↦ false))
    dsimp only at hC2
    refine ⟨C, (isFaceMagicWith_iff _ _).mpr fun x i j hij ↦ ?_⟩
    apply (bijective_two_pow_nsmul h2 n).injective
    dsimp only
    rw [hC2]
    let Fij : (Fin n → Bool) → F :=
      fun z ↦ A z + A (flipBit i z) + A (flipBit j z) + A (flipBit i (flipBit j z))
    change (2 ^ n : ℕ) • Fij x = (4 : ℕ) • walshFourier A (fun _ ↦ false)
    rw [walshFourier_inversion Fij x, Finset.sum_eq_single (fun _ ↦ false)]
    · rw [walshSign_const_false_right, one_zsmul]
      change walshFourier _ (fun _ ↦ false) = _
      rw [walshFourier_faceSum]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show ((1 : ℤ) + 1) * (1 + 1) = ((4 : ℕ) : ℤ) by norm_num, natCast_zsmul]
    · intro y _ hy0
      rw [walshFourier_faceSum]
      by_cases hyi : y i = true
      · simp [hyi]
      · by_cases hyj : y j = true
        · simp [hyj]
        · have hy1 : 1 ≤ (vertexSupport y).card := by
            have hne : (vertexSupport y).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              apply hy0; funext k
              have hk : k ∉ vertexSupport y := by simp [hemp]
              simpa using hk
            exact Finset.one_le_card.mpr hne
          have hsub : ({i, j} : Finset (Fin n)) ⊆ (vertexSupport y)ᶜ := by
            intro k hk
            rcases Finset.mem_insert.mp hk with rfl | hk'
            · simp [hyi]
            · rw [Finset.mem_singleton.mp hk']; simp [hyj]
          have hcard2 : 2 ≤ (vertexSupport y)ᶜ.card := by
            calc
              2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hij).symm
              _ ≤ (vertexSupport y)ᶜ.card := Finset.card_le_card hsub
          rw [Finset.card_compl, Fintype.card_fin] at hcard2
          rw [hvanish y hy1 (by omega), smul_zero, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ### High-weight Walsh basis and coordinate conversion -/

/-- The `n + 1` high-weight Walsh basis vectors `e_0, e_1, ..., e_n ∈ Fin n → Bool`:
`e_0` is the all-`true` vector of weight `n`, and `e_{i+1}` has `false` at position `i` and
`true` elsewhere (weight `n - 1`). -/
def walshBasisVec {n : ℕ} (k : Fin (n + 1)) : Fin n → Bool :=
  Fin.cases (fun _ ↦ true) (fun i ↦ flipBit i (fun _ ↦ true)) k

@[simp]
theorem walshBasisVec_zero {n : ℕ} :
    walshBasisVec (n := n) 0 = fun _ ↦ true := by
  rfl

@[simp]
theorem walshBasisVec_succ {n : ℕ} (i : Fin n) :
    walshBasisVec i.succ = flipBit i (fun _ ↦ true) := by
  rfl

private theorem walshBasisVec_ne_const_false {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1)) :
    walshBasisVec k ≠ fun _ ↦ false := by
  refine Fin.cases ?_ ?_ k
  · intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  · intro i h
    let j : Fin n := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hji : j ≠ i := fun heq ↦ by
      have hval := congrArg Fin.val heq
      by_cases hi0 : i.1 = 0 <;> simp [j, hi0] at hval
      exact hi0 hval.symm
    have := congrFun h j
    simp [flipBit_apply_ne hji] at this

private theorem walshBasisVec_injective {n : ℕ} :
    Function.Injective (walshBasisVec (n := n)) := by
  intro k₁ k₂
  refine Fin.cases ?_ ?_ k₁ <;> refine Fin.cases ?_ ?_ k₂
  · intro _; rfl
  · intro j heq; have := congrFun heq j; simp at this
  · intro i heq; have := congrFun heq i; simp at this
  · intro i j heq
    congr 1
    by_contra hne
    have := congrFun heq i
    simp [flipBit_apply_ne (Ne.symm hne)] at this

/-- Collapsed Walsh-Fourier inversion for face-magic hypercubes (Remark `rem:fourier`, eq.
`\ref{inft}`): over any abelian group `F` with bijective doubling and `2 ≤ n`, `2^n • A x` is the
sum over only `0` and the `n + 1` high-weight vectors `walshBasisVec k`. -/
theorem walshFourier_faceMagic_expansion {n : ℕ} (hn : 2 ≤ n) {F : Type*} [AddCommGroup F]
    (h2 : Function.Bijective (fun x : F ↦ x + x)) {A : (Fin n → Bool) → F}
    (hA : IsFaceMagic A) (x : Fin n → Bool) :
    (2 ^ n : ℕ) • A x =
      walshFourier A (fun _ ↦ false) +
        ∑ k : Fin (n + 1), walshSign x (walshBasisVec k) • walshFourier A (walshBasisVec k) := by
  have hvanish := (isFaceMagic_iff_walshFourier_eq_zero h2 A).mp hA
  let S : Finset (Fin n → Bool) := insert (fun _ ↦ false) (Finset.univ.image walshBasisVec)
  rw [walshFourier_inversion A x]
  have hsub :
      ∑ y : Fin n → Bool, walshSign x y • walshFourier A y =
        ∑ y ∈ S, walshSign x y • walshFourier A y := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun y _ hyS ↦ ?_
    have hy0 : y ≠ fun _ ↦ false := fun h ↦ hyS (by simp [S, h])
    have hy1 : 1 ≤ (vertexSupport y).card := by
      have hne : (vertexSupport y).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hy0; funext i
        have hi : i ∉ vertexSupport y := by simp [hemp]
        simpa using hi
      exact Finset.one_le_card.mpr hne
    have hy_not_n : (vertexSupport y).card ≠ n := by
      intro hcard
      apply hyS
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩)
      have hall : vertexSupport y = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
      funext i
      have hmem : i ∈ vertexSupport y := by simp [hall]
      have ht : y i = true := by simpa using hmem
      exact ht.symm
    have hy_not_nm1 : (vertexSupport y).card ≠ n - 1 := by
      intro hcard
      have hcompl : (vertexSupport y)ᶜ.card = 1 := by
        have hle : (vertexSupport y).card ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (vertexSupport y)
        rw [Finset.card_compl, Fintype.card_fin]; omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcompl
      apply hyS
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, ?_⟩)
      funext j
      by_cases hji : j = i
      · subst hji
        have hjc : j ∈ (vertexSupport y)ᶜ := by simp [hi]
        have hjf : y j = false := by simpa using Finset.mem_compl.mp hjc
        simp [hjf]
      · have hjnc : j ∉ (vertexSupport y)ᶜ := by simp [hi, hji]
        have hjt : y j = true := by simpa using hjnc
        simp [flipBit_apply_ne hji, hjt]
    have hle : (vertexSupport y).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (vertexSupport y)
    rw [hvanish y hy1 (by omega), smul_zero]
  rw [hsub]
  have hnotmem : (fun _ : Fin n ↦ false) ∉ Finset.univ.image walshBasisVec := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k ↦ walshBasisVec_ne_const_false hn k
  rw [Finset.sum_insert hnotmem, walshSign_const_false_right, one_zsmul,
    Finset.sum_image (fun a _ b _ h ↦ walshBasisVec_injective h)]

/-- Expression of `(2 : ℕ) • coordHypercube a₀ b x` in terms of the Walsh characters at
`walshBasisVec k`, valid over any abelian group `F` (Remark `rem:fourier`). -/
theorem two_mul_coordHypercube_eq_walshSum {n : ℕ} {F : Type*} [AddCommGroup F]
    (a₀ : F) (b : Fin (n + 1) → F) (x : Fin n → Bool) :
    (2 : ℕ) • coordHypercube a₀ b x =
      (2 : ℕ) • a₀ + ∑ k : Fin (n + 1), (1 - walshSign x (walshBasisVec k)) • b k := by
  rw [Fin.sum_univ_succ, walshBasisVec_zero]
  have h0 : vertexSupport x ∩ vertexSupport (fun _ : Fin n ↦ true) = vertexSupport x := by
    ext i; simp
  have hs0 : walshSign x (fun _ ↦ true) =
      if Even (vertexSupport x).card then 1 else -1 := by rw [walshSign_def, h0]
  have hsucc : ∀ i : Fin n,
      vertexSupport x ∩ vertexSupport (flipBit i (fun _ ↦ true)) = (vertexSupport x).erase i := by
    intro i; ext j; by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hterm : ∀ i : Fin n,
      (1 - walshSign x (walshBasisVec i.succ)) • b i.succ =
        if Even (vertexSupport x).card then
          if i ∈ vertexSupport x then (2 : ℕ) • b i.succ else 0
        else
          if i ∈ vertexSupport x then 0 else (2 : ℕ) • b i.succ := by
    intro i
    rw [walshBasisVec_succ, walshSign_def, hsucc i]
    by_cases hev : Even (vertexSupport x).card <;> by_cases hi : i ∈ vertexSupport x
    · have hpos : 1 ≤ (vertexSupport x).card := Finset.one_le_card.mpr ⟨i, hi⟩
      have hodd : ¬ Even ((vertexSupport x).erase i).card := by
        rw [Finset.card_erase_of_mem hi]
        rcases hev with ⟨m, hm⟩; rintro ⟨k, hk⟩; omega
      simp only [hev, hi, hodd, ite_true, ite_false, sub_neg_eq_add]
      rw [show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by norm_num, natCast_zsmul]
    · simp [hev, hi]
    · have hpos : 1 ≤ (vertexSupport x).card := Finset.one_le_card.mpr ⟨i, hi⟩
      have hev' : Even ((vertexSupport x).erase i).card := by
        rw [Finset.card_erase_of_mem hi]
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
        exact ⟨m, by omega⟩
      simp only [hev, hi, hev', ite_true, ite_false, sub_self, zero_zsmul]
    · simp only [hev, hi, Finset.erase_eq_of_notMem hi, ite_false, sub_neg_eq_add]
      rw [show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by norm_num, natCast_zsmul]
  simp_rw [hterm]
  by_cases hev : Even (vertexSupport x).card
  · simp only [hev, ite_true, hs0, coordHypercube_apply_even _ _ hev, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, sub_self, zero_zsmul, zero_add]
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ i ∈ vertexSupport x) = vertexSupport x := by
      ext i; simp
    rw [hfilt, smul_add, Finset.smul_sum]
  · simp only [hev, ite_false, hs0, coordHypercube_apply_odd _ _ hev, Finset.sum_ite,
      Finset.sum_const_zero, zero_add, sub_neg_eq_add]
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ i ∉ vertexSupport x) =
        (vertexSupport x)ᶜ := by ext i; simp
    rw [hfilt, show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by norm_num, natCast_zsmul,
      smul_add, smul_add, Finset.smul_sum, add_assoc]

/-- The Walsh-Fourier coefficients of `coordHypercube a₀ b` at `walshBasisVec k` satisfy
`walshFourier (coordHypercube a₀ b) (walshBasisVec k) = -((2 ^ (n - 1) : ℕ) • b k)` over any
abelian group `F` with injective doubling `x ↦ x + x` and `2 ≤ n` (Remark `rem:fourier`). -/
theorem walshFourier_coordHypercube {n : ℕ} (hn : 2 ≤ n) {F : Type*} [AddCommGroup F]
    (h2 : Function.Injective (fun x : F ↦ x + x)) (a₀ : F) (b : Fin (n + 1) → F)
    (k : Fin (n + 1)) :
    walshFourier (coordHypercube a₀ b) (walshBasisVec k) = -((2 ^ (n - 1) : ℕ) • b k) := by
  apply injective_two_nsmul h2
  dsimp only
  have h2pow : (2 : ℕ) • (-((2 ^ (n - 1) : ℕ) • b k)) = -((2 ^ n : ℕ) • b k) := by
    rw [smul_neg, ← mul_nsmul, ← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [h2pow, walshFourier_apply, Finset.smul_sum]
  have hstep :
      ∑ x : Fin n → Bool, (2 : ℕ) • (walshSign x (walshBasisVec k) • coordHypercube a₀ b x) =
        ∑ x : Fin n → Bool, walshSign x (walshBasisVec k) •
          ((2 : ℕ) • a₀ + ∑ m : Fin (n + 1), (1 - walshSign x (walshBasisVec m)) • b m) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [← two_mul_coordHypercube_eq_walshSum, ← natCast_zsmul, ← natCast_zsmul, smul_comm]
  rw [hstep]
  have hinner : ∀ x : Fin n → Bool,
      walshSign x (walshBasisVec k) •
          ((2 : ℕ) • a₀ + ∑ m : Fin (n + 1), (1 - walshSign x (walshBasisVec m)) • b m) =
        walshSign x (walshBasisVec k) • ((2 : ℕ) • a₀ + ∑ m : Fin (n + 1), b m) -
          ∑ m : Fin (n + 1),
            (walshSign x (walshBasisVec k) * walshSign x (walshBasisVec m)) • b m := by
    intro x
    simp only [smul_add, Finset.smul_sum, sub_smul, one_zsmul, smul_sub, Finset.sum_sub_distrib,
      smul_smul, add_sub_assoc]
  simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [sum_walshSign_left]
  simp only [walshBasisVec_ne_const_false hn k, ite_false, zero_zsmul, zero_sub]
  rw [Finset.sum_comm]
  have hortho : ∀ m : Fin (n + 1),
      ∑ x : Fin n → Bool,
          (walshSign x (walshBasisVec k) * walshSign x (walshBasisVec m)) • b m =
        if m = k then (2 ^ n : ℕ) • b k else 0 := by
    intro m
    rw [← Finset.sum_smul]
    have hmul : ∀ x : Fin n → Bool,
        walshSign x (walshBasisVec k) * walshSign x (walshBasisVec m) =
          walshSign x (vertexXor (walshBasisVec k) (walshBasisVec m)) := fun x ↦ by
      rw [walshSign_comm x, walshSign_comm x, walshSign_comm x, walshSign_mul_left]
    simp_rw [hmul]
    rw [sum_walshSign_left]
    by_cases hmk : m = k
    · subst hmk
      simp [vertexXor_eq_const_false_iff, ← natCast_zsmul]
    · have hne' : walshBasisVec k ≠ walshBasisVec m :=
        fun h ↦ hmk (walshBasisVec_injective h).symm
      have hne : vertexXor (walshBasisVec k) (walshBasisVec m) ≠ fun _ ↦ false := by
        simp [vertexXor_eq_const_false_iff, hne']
      simp [hmk, hne]
  simp_rw [hortho]
  rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hmk; simp [hmk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Over any abelian group `F` with injective doubling `x ↦ x + x` and `2 ≤ n`, the coordinate
`b k` satisfies `(2 ^ (n - 1) : ℕ) • b k = -walshFourier (coordHypercube a₀ b) (e_k)` (Remark
`rem:fourier`). -/
theorem coordHypercube_b_eq_walshFourier {n : ℕ} (hn : 2 ≤ n) {F : Type*} [AddCommGroup F]
    (h2 : Function.Injective (fun x : F ↦ x + x)) (a₀ : F) (b : Fin (n + 1) → F)
    (k : Fin (n + 1)) :
    (2 ^ (n - 1) : ℕ) • b k = -walshFourier (coordHypercube a₀ b) (walshBasisVec k) := by
  rw [walshFourier_coordHypercube hn h2 a₀ b k, neg_neg]

/-- Specialization of `coordHypercube_b_eq_walshFourier` to a field `F` of characteristic not `2`:
`b k = -walshFourier (coordHypercube a₀ b) (e_k) / 2^(n-1)`. -/
theorem coordHypercube_b_eq_walshFourier_field {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (a₀ : F) (b : Fin (n + 1) → F) (k : Fin (n + 1)) :
    b k = -walshFourier (coordHypercube a₀ b) (walshBasisVec k) / (2 : F) ^ (n - 1) := by
  have hinj : Function.Injective (fun x : F ↦ x + x) := fun x y hxy ↦ by
    have hmul : (2 : F) * x = (2 : F) * y := by simpa [two_mul] using hxy
    exact mul_left_cancel₀ h2 hmul
  have hrel := coordHypercube_b_eq_walshFourier hn hinj a₀ b k
  rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hrel
  have hpow : (2 : F) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) h2
  rw [← hrel, mul_div_cancel_left₀ _ hpow]

/-! ### Walsh basis properties on $FQ_n$, associativity, and $H_j FQ_n$ -/
private theorem walshSign_antipode {n : ℕ} (x y : Fin n → Bool) :
    walshSign (antipode x) y = walshSign (fun _ ↦ true) y * walshSign x y := by
  rw [show antipode x = vertexXor x (fun _ ↦ true) from funext fun _ ↦ by simp [vertexXor],
    ← walshSign_mul_left, mul_comm]
private theorem walshSign_true_true {n : ℕ} :
    walshSign (fun _ : Fin n ↦ true) (fun _ ↦ true) = if Even n then 1 else -1 := by
  simp [walshSign_def, show vertexSupport (fun _ : Fin n ↦ true) = Finset.univ by ext; simp]
private theorem walshSign_true_basis_succ {n : ℕ} (i : Fin n) : walshSign (fun _ ↦ true)
    (walshBasisVec i.succ) = -walshSign (fun _ : Fin n ↦ true) (fun _ ↦ true) := by
  rw [walshSign_comm, walshBasisVec_succ, walshSign_flipBit_left]; simp
private theorem two_nsmul_coordHypercube_walsh {n : ℕ} {F : Type*} [AddCommGroup F] (a₀ : F)
    (b : Fin (n + 1) → F) (x : Fin n → Bool) : (2 : ℕ) • coordHypercube a₀ b x =
      ((2 : ℕ) • a₀ + ∑ k, b k) + ∑ k, walshSign x (walshBasisVec k) • (-b k) := by
  rw [two_mul_coordHypercube_eq_walshSum]
  simp_rw [sub_smul, one_zsmul, Finset.sum_sub_distrib, smul_neg, Finset.sum_neg_distrib]; abel
private theorem walshSum_four {n m : ℕ} {F : Type*} [AddCommGroup F] {f : (Fin n → Bool) → F}
    {c₀ : F} {g : Fin (n + 1) → F} (he : ∀ x, m • f x = c₀ + ∑ k, walshSign x (walshBasisVec k) •
      g k) (v₀ v₁ v₂ v₃) : m • (f v₀ + f v₁ + f v₂ + f v₃) = (4 : ℕ) • c₀ + ∑ k, (walshSign v₀
        (walshBasisVec k) • g k + walshSign v₁ (walshBasisVec k) • g k + walshSign v₂
        (walshBasisVec k) • g k + walshSign v₃ (walshBasisVec k) • g k) := by
  simp only [smul_add, he]; rw [show ∀ a b c d e : F, (a + b) + (a + c) + (a + d) + (a + e) =
    (4 : ℕ) • a + (b + c + d + e) from fun _ _ _ _ _ ↦ by abel, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
private theorem eq_zero_of_walsh_const {n m : ℕ} {F : Type*} [AddCommGroup F]
    (h2 : Function.Injective fun x : F ↦ x + x) (hinj : Function.Injective fun x : F ↦ m • x)
    (y : Fin n → Bool) {i : Fin n} (hy : y i = true) {c C : F}
    (hs : ∀ x, ((m : ℤ) * walshSign x y) • c = C) : c = 0 := by
  have h0 := hs (fun _ ↦ false); have h1 := hs (flipBit i (fun _ ↦ false))
  simp only [walshSign_flipBit_left, hy, ↓reduceIte, walshSign_const_false_left,
    mul_one, mul_neg, neg_smul] at h0 h1
  exact hinj <| injective_two_nsmul h2 <| by
    dsimp only; rw [two_nsmul, smul_zero, smul_zero, ← natCast_zsmul,
      show (m : ℤ) • c + (m : ℤ) • c = (m : ℤ) • c - -((m : ℤ) • c) by abel, h1, h0, sub_self]
private theorem walshBasis_graphMagic_of_diag {n : ℕ} {F : Type*} [AddCommGroup F]
    {G : SimpleGraph (Fin n → Bool)} {t : Fin n → Bool}
    (hstep : ∀ u v, G.Adj u v → (∃ i, v = flipBit i u) ∨ vertexXor u v = t)
    {k : Fin (n + 1)} (ht : k = 0 ∨ walshSign t (walshBasisVec k) = -1) (c : F) :
    IsGraphFaceMagicWith G (fun x ↦ walshSign x (walshBasisVec k) • c) 0 := by
  refine (isGraphFaceMagicWith_iff _ _ _).mpr fun v₀ v₁ v₂ v₃ hcyc ↦ ?_
  rcases (isFourCycle_iff _ _ _ _ _).mp hcyc with ⟨_, h02, _, _, h13, _, h01, h12, h23, h30⟩
  let w x := walshSign x (walshBasisVec k)
  let s : Fin n → Bool := Fin.cases t (fun r ↦ flipBit r (fun _ ↦ false)) k
  have huniq : ∀ u v, G.Adj u v → vertexXor u v = s ∨ w u * w v = -1 := fun u v h ↦ by
    dsimp only [w]; rw [walshSign_mul_left]; rcases hstep u v h with ⟨i, rfl⟩ | hdt
    · rw [show vertexXor u (flipBit i u) = flipBit i (fun _ ↦ false) from
        funext fun r ↦ by by_cases hr : r = i <;> simp [vertexXor, hr]]
      cases k using Fin.cases with
      | zero => exact Or.inr (by simp [walshSign_flipBit_left])
      | succ r => exact if hir : i = r then Or.inl (by subst hir; simp [s])
        else Or.inr (by simp [walshSign_flipBit_left, hir])
    · exact hdt ▸ ht.elim (fun hk ↦ Or.inl (by subst hk; simp [s])) Or.inr
  have hna : ∀ {a b d}, a ≠ d → G.Adj a b → G.Adj b d → w a * w b = 1 → w b * w d = 1 → False :=
    fun {a b d} hneq hab hbd _ _ ↦ hneq <| funext fun r ↦ by
      have e := congrFun (((huniq _ _ hab).resolve_right (by omega)).trans
        ((huniq _ _ hbd).resolve_right (by omega)).symm) r
      simp only [vertexXor] at e; revert e; cases a r <;> cases b r <;> cases d r <;> decide
  have hpm : ∀ x, w x = 1 ∨ w x = -1 := fun x ↦ by dsimp [w]; rw [walshSign_def]; split_ifs <;> simp
  have _ := hna h02 h01 h12; have _ := hna h13 h12 h23
  have _ := hna h02.symm h23 h30; have _ := hna h13.symm h30 h01
  rw [← add_smul, ← add_smul, ← add_smul]; convert zero_zsmul c
  change w v₀ + w v₁ + w v₂ + w v₃ = 0
  rcases hpm v₀ with _ | _ <;> rcases hpm v₁ with _ | _ <;>
    rcases hpm v₂ with _ | _ <;> rcases hpm v₃ with _ | _ <;> simp_all
/-- Every Walsh basis hypercube `x ↦ walshSign x (walshBasisVec k) • c` is face-magic with `0`. -/
theorem walshBasis_isFaceMagicWith {n : ℕ} {F : Type*} [AddCommGroup F] (k : Fin (n + 1)) (c : F) :
    IsFaceMagicWith (fun x ↦ walshSign x (walshBasisVec k) • c) 0 :=
  (isFaceMagicWith_iff _ _).mpr fun x i j hij ↦ by
    rw [← add_smul, ← add_smul, ← add_smul]; convert zero_zsmul c
    simp only [walshSign_flipBit_left]; cases k using Fin.cases with
    | zero => simp | succ r => by_cases hi : i = r <;> by_cases hj : j = r <;> simp_all
/-- Every constant labeling is graph face-magic on any `G` (including $FQ_n$, $H_j FQ_n$). -/
theorem const_isGraphFaceMagicWith {V F : Type*} [AddCommMonoid F] (G : SimpleGraph V) (c : F) :
    IsGraphFaceMagicWith G (fun _ ↦ c) ((4 : ℕ) • c) := (isGraphFaceMagicWith_iff _ _ _).mpr
  fun _ _ _ _ _ ↦ by rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul, add_assoc]
/-- In even dimension, every Walsh basis hypercube is a face-magic $FQ_n$ with constant `0`. -/
theorem walshBasis_isGraphFaceMagicWith_foldedHypercubeGraph {n : ℕ} (hn : Even n)
    {F : Type*} [AddCommGroup F] (k : Fin (n + 1)) (c : F) :
    IsGraphFaceMagicWith (foldedHypercubeGraph n)
      (fun x ↦ walshSign x (walshBasisVec k) • c) 0 := by
  refine walshBasis_graphMagic_of_diag (t := fun _ ↦ true) (fun _ _ h ↦ ?_) ?_ c
  · rw [foldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit] at h
    exact h.elim Or.inl fun ⟨_, e⟩ ↦ Or.inr (by subst e; exact funext fun _ ↦ by simp [vertexXor])
  · cases k using Fin.cases with | zero => exact Or.inl rfl | succ _ =>
    exact Or.inr (by rw [walshSign_true_basis_succ, walshSign_true_true]; simp [hn])
/-- Fourier proof that in even dimension `coordHypercube a₀ b` is a face-magic $FQ_n$. -/
theorem coordHypercube_isGraphFaceMagicWith_foldedHypercubeGraph_fourier {n : ℕ} (hn : Even n)
    {F : Type*} [AddCommGroup F] (h2 : Function.Injective (fun x : F ↦ x + x)) (a₀ : F)
    (b : Fin (n + 1) → F) : IsGraphFaceMagicWith (foldedHypercubeGraph n) (coordHypercube a₀ b)
      ((4 : ℕ) • a₀ + (2 : ℕ) • ∑ k, b k) :=
  (isGraphFaceMagicWith_iff _ _ _).mpr fun _ _ _ _ h ↦ injective_two_nsmul h2 <| by
    dsimp only; rw [walshSum_four (two_nsmul_coordHypercube_walsh a₀ b), Finset.sum_eq_zero
      fun k _ ↦ (isGraphFaceMagicWith_iff _ _ _).mp
        (walshBasis_isGraphFaceMagicWith_foldedHypercubeGraph hn k (-b k)) _ _ _ _ h]; abel
/-- Fourier proof of `thm:extra` for even `n` over abelian groups with bijective doubling. -/
theorem isGraphFaceMagicWith_foldedHypercubeGraph_of_isFaceMagicWith_fourier {n : ℕ} (hn : Even n)
    {F : Type*} [AddCommGroup F] (h2 : Function.Bijective (fun x : F ↦ x + x))
    {A : (Fin n → Bool) → F} {C : F} (hA : IsFaceMagicWith A C) :
    IsGraphFaceMagicWith (foldedHypercubeGraph n) A C :=
  (isGraphFaceMagicWith_iff _ _ _).mpr fun v₀ v₁ _ _ hc ↦ by
    rcases eq_or_ne n 0 with rfl | h0
    · exact absurd (Subsingleton.elim v₀ v₁) ((isFourCycle_iff _ _ _ _ _).mp hc).1
    · have hn2 : 2 ≤ n := by rcases hn with ⟨m, rfl⟩; omega
      have he := walshFourier_faceMagic_expansion hn2 h2 ((isFaceMagic_iff _).mpr ⟨C, hA⟩)
      have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      apply (bijective_two_pow_nsmul h2 n).injective; dsimp only
      rw [walshSum_four he, Finset.sum_eq_zero fun k _ ↦ (isGraphFaceMagicWith_iff _ _ _).mp
        (walshBasis_isGraphFaceMagicWith_foldedHypercubeGraph hn k _) _ _ _ _ hc,
        ← (isFaceMagicWith_iff _ _).mp hA (fun _ ↦ false) ⟨0, by omega⟩ ⟨1, by omega⟩ hij,
        walshSum_four he, Finset.sum_eq_zero fun k _ ↦
          (isFaceMagicWith_iff _ _).mp (walshBasis_isFaceMagicWith k _) _ _ _ hij]
/-- Every constant hypercube is associative with antipodal sum `2 • c` (Remark `rem:fourier`). -/
theorem const_isAssociativeWith {n : ℕ} {F : Type*} [AddCommMonoid F] (c : F) :
    IsAssociativeWith (fun _ : Fin n → Bool ↦ c) ((2 : ℕ) • c) :=
  (isAssociativeWith_iff _ _).mpr fun _ ↦ by simp [two_nsmul]
/-- In even dimension, each `e_{i+1}` (`k ≥ 1`) Walsh basis hypercube is associative with `0`. -/
theorem walshBasis_succ_isAssociativeWith {n : ℕ} (hn : Even n) {F : Type*} [AddCommGroup F]
    (i : Fin n) (c : F) : IsAssociativeWith (fun x ↦ walshSign x (walshBasisVec i.succ) • c) 0 :=
  (isAssociativeWith_iff _ _).mpr fun x ↦ by
    rw [walshSign_antipode, walshSign_true_basis_succ, ← add_smul]; simp [walshSign_true_true, hn]
/-- In positive even dim, the `e_0` Walsh basis hypercube is not associative when `c ≠ 0`. -/
theorem walshBasis_zero_not_isAssociative {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    {F : Type*} [AddCommGroup F] (h2 : Function.Injective (fun x : F ↦ x + x)) {c : F}
    (hc : c ≠ 0) : ¬ IsAssociative (fun x : Fin n → Bool ↦ walshSign x (walshBasisVec 0) • c) := by
  intro hA; rcases (isAssociative_iff _).mp hA with ⟨D, hD⟩
  exact hc <| eq_zero_of_walsh_const h2 (injective_two_nsmul h2) (walshBasisVec 0) (i := ⟨0, hn0⟩)
    (by simp) fun x ↦ by
      rw [show ((2 : ℕ) : ℤ) * walshSign x _ = walshSign x _ + walshSign (antipode x) _ by
        rw [walshSign_antipode, walshBasisVec_zero, walshSign_true_true]; simp [hn]; ring,
        add_smul]; exact (isAssociativeWith_iff _ _).mp hD x
/-- Fourier proof: in positive even dimension `coordHypercube a₀ b` is associative iff `b 0 = 0`. -/
theorem coordHypercube_isAssociative_iff_b_zero_fourier {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    {F : Type*} [AddCommGroup F] (h2 : Function.Injective (fun x : F ↦ x + x))
    (a₀ : F) (b : Fin (n + 1) → F) : IsAssociative (coordHypercube a₀ b) ↔ b 0 = 0 := by
  let c₀ := (2 : ℕ) • a₀ + ∑ k, b k
  have hp : ∀ x, (2 : ℕ) • (coordHypercube a₀ b x + coordHypercube a₀ b (antipode x)) +
      (walshSign x (walshBasisVec 0) • b 0 + walshSign (antipode x) (walshBasisVec 0) • b 0) =
      (2 : ℕ) • c₀ := fun x ↦ by
    simp only [smul_add, two_nsmul_coordHypercube_walsh]
    rw [show ∀ a b c : F, (a + b) + (a + c) = (2 : ℕ) • a + (b + c) from fun _ _ _ ↦ by abel,
      ← Finset.sum_add_distrib]; nth_rw 2 [Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero fun i _ ↦ (isAssociativeWith_iff _ _).mp
      (walshBasis_succ_isAssociativeWith hn i (-b i.succ)) x, add_zero]
    simp only [c₀, smul_neg]; abel
  refine ⟨fun hA ↦ by_contra fun hb0 ↦ ?_, fun hb0 ↦ (isAssociative_iff _).mpr ⟨c₀,
    (isAssociativeWith_iff _ _).mpr fun x ↦ injective_two_nsmul h2 (by simpa [hb0] using hp x)⟩⟩
  rcases (isAssociative_iff _).mp hA with ⟨D, hD⟩
  exact walshBasis_zero_not_isAssociative hn hn0 h2 hb0 <| (isAssociative_iff _).mpr
    ⟨(2 : ℕ) • c₀ - (2 : ℕ) • D, (isAssociativeWith_iff _ _).mpr fun x ↦ by
      have hx := hp x; rw [(isAssociativeWith_iff _ _).mp hD x] at hx; rw [← hx]; abel⟩
/-- In odd dim, `x ↦ walshSign x (walshBasisVec k) • c` is face-magic on $H_j FQ_n$ (`k ≠ j+1`). -/
theorem walshBasis_isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph {n : ℕ} (hn : Odd n)
    {F : Type*} [AddCommGroup F] (j : Fin n) (k : Fin (n + 1)) (hk : k ≠ j.succ) (c : F) :
    IsGraphFaceMagicWith (hierarchicalFoldedHypercubeGraph n j)
      (fun x ↦ walshSign x (walshBasisVec k) • c) 0 := by
  refine walshBasis_graphMagic_of_diag (t := walshBasisVec j.succ) (fun _ _ h ↦ ?_) ?_ c
  · rw [hierarchicalFoldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit] at h
    exact h.elim Or.inl fun ⟨_, hj, hr⟩ ↦ Or.inr (funext fun r ↦ by
      by_cases h : r = j; · subst h; simp [vertexXor, hj]
      · simp [vertexXor, hr r h, flipBit_apply_ne h])
  · cases k using Fin.cases with | zero => exact Or.inl rfl | succ m => exact Or.inr (by
      rw [walshBasisVec_succ, walshSign_flipBit_left, walshSign_true_basis_succ]
      simp [walshSign_true_true, Nat.not_even_iff_odd.mpr hn,
        flipBit_apply_ne (show j ≠ m from fun e ↦ hk (by rw [e]))])
/-- In odd dim `n ≥ 3`, the `e_{j+1}` Walsh basis fails to be face-magic on $H_j FQ_n$ (`c ≠ 0`). -/
theorem walshBasis_succ_not_isGraphFaceMagic_hierarchicalFoldedHypercubeGraph {n : ℕ} (hn : Odd n)
    (hn3 : 3 ≤ n) {F : Type*} [AddCommGroup F] (h2 : Function.Injective (fun x : F ↦ x + x))
    (j : Fin n) {c : F} (hc : c ≠ 0) : ¬ IsGraphFaceMagic (hierarchicalFoldedHypercubeGraph n j)
      (fun x ↦ walshSign x (walshBasisVec j.succ) • c) := by
  intro hG; rcases (isGraphFaceMagic_iff _ _).mp hG with ⟨C, hC⟩
  let i : Fin n := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := fun h ↦ by
    have := congrArg Fin.val h; by_cases h0 : j.1 = 0 <;> simp [i, h0] at this; omega
  have ha : ∀ z, (hierarchicalFoldedHypercubeGraph n j).Adj z (flipBit j z) := fun _ ↦
    hierarchicalFoldedHypercubeGraph_adj.mpr (Or.inl (hypercubeGraph_adj_iff_flipBit.mpr ⟨j, rfl⟩))
  have hdiag : ∀ x, (hierarchicalFoldedHypercubeGraph n j).Adj (flipBit j x) (antipode x) := fun x ↦
    hierarchicalFoldedHypercubeGraph_adj.mpr (Or.inr ⟨fun h ↦ by
      have := congrFun h i; cases hx : x i <;> simp [flipBit_apply_ne hij, hx] at this,
      by simp, fun r hr ↦ by simp [flipBit_apply_ne hr]⟩)
  let y := walshBasisVec j.succ
  exact hc <| eq_zero_of_walsh_const h2 (injective_four_nsmul h2) y (i := i)
    (by simp [y, flipBit_apply_ne hij]) fun x ↦ by
      have hd2 := antipode_antipode x ▸ hdiag (antipode x)
      rw [show ((4 : ℕ) : ℤ) * walshSign x y = walshSign x y + walshSign (flipBit j x) y +
          walshSign (antipode x) y + walshSign (flipBit j (antipode x)) y by
        rw [walshSign_flipBit_left j (antipode x), walshSign_antipode, walshSign_true_basis_succ,
          walshSign_flipBit_left]; simp [y, walshSign_true_true, Nat.not_even_iff_odd.mpr hn,
          flipBit_apply_same]; ring, add_smul, add_smul, add_smul]
      exact (isGraphFaceMagicWith_iff _ _ _).mp hC _ _ _ _ ((isFourCycle_iff _ _ _ _ _).mpr
        ⟨(flipBit_ne_self j x).symm, (antipode_ne_self (by omega) x).symm, hd2.ne.symm,
          (hdiag x).ne, fun h ↦ antipode_ne_self (by omega) x (flipBit_injective j h).symm,
          (flipBit_ne_self j _).symm, ha x, hdiag x, ha _, hd2⟩)
/-- Fourier proof of `thm:extra` for odd `n`: `b j.succ = 0` yields a face-magic $H_j FQ_n$. -/
theorem coordHypercube_isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph_fourier {n : ℕ}
    (hn : Odd n) {F : Type*} [AddCommGroup F] (h2 : Function.Injective (fun x : F ↦ x + x))
    (a₀ : F) (b : Fin (n + 1) → F) (j : Fin n) (hbj : b j.succ = 0) :
    IsGraphFaceMagicWith (hierarchicalFoldedHypercubeGraph n j) (coordHypercube a₀ b)
      ((4 : ℕ) • a₀ + (2 : ℕ) • ∑ k, b k) :=
  (isGraphFaceMagicWith_iff _ _ _).mpr fun _ _ _ _ h ↦ injective_two_nsmul h2 <| by
    dsimp only; rw [walshSum_four (two_nsmul_coordHypercube_walsh a₀ b), Finset.sum_eq_zero
      fun k _ ↦ if hk : k = j.succ then by simp [hk, hbj] else (isGraphFaceMagicWith_iff _ _ _).mp
        (walshBasis_isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph hn j k hk (-b k))
        _ _ _ _ h]; abel
/-- In odd dim `n ≥ 3`, `coordHypercube a₀ b` is a face-magic $H_j FQ_n$ iff `b j.succ = 0`. -/
theorem coordHypercube_isGraphFaceMagic_hierarchicalFoldedHypercubeGraph_iff_fourier {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) {F : Type*} [AddCommGroup F]
    (h2 : Function.Injective (fun x : F ↦ x + x)) (a₀ : F) (b : Fin (n + 1) → F) (j : Fin n) :
    IsGraphFaceMagic (hierarchicalFoldedHypercubeGraph n j) (coordHypercube a₀ b) ↔
      b j.succ = 0 := by
  refine ⟨fun hG ↦ by_contra fun hbj ↦ ?_, fun hbj ↦ (isGraphFaceMagic_iff _ _).mpr ⟨_,
    coordHypercube_isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph_fourier hn h2 a₀ b j hbj⟩⟩
  rcases (isGraphFaceMagic_iff _ _).mp hG with ⟨C, hC⟩
  refine walshBasis_succ_not_isGraphFaceMagic_hierarchicalFoldedHypercubeGraph hn hn3 h2 j hbj <|
    (isGraphFaceMagic_iff _ _).mpr ⟨(4 : ℕ) • ((2 : ℕ) • a₀ + ∑ k, b k) - (2 : ℕ) • C,
      (isGraphFaceMagicWith_iff _ _ _).mpr fun v₀ v₁ v₂ v₃ hc ↦ ?_⟩
  have h1 := walshSum_four (two_nsmul_coordHypercube_walsh a₀ b) v₀ v₁ v₂ v₃
  rw [(isGraphFaceMagicWith_iff _ _ _).mp hC _ _ _ _ hc] at h1
  nth_rw 2 [← Finset.add_sum_erase _ _ (Finset.mem_univ j.succ)] at h1
  rw [Finset.sum_eq_zero fun k hk ↦ (isGraphFaceMagicWith_iff _ _ _).mp
    (walshBasis_isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph hn j k
      (Finset.ne_of_mem_erase hk) (-b k)) _ _ _ _ hc, add_zero] at h1
  simp only [smul_neg] at h1; rw [h1]; abel
end Papers.arxiv_2609_26762
