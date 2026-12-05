module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Junjie Liao,
"Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and Catalan Forms",
arXiv:2609.17027v1 (2026-09-15), https://arxiv.org/abs/2609.17027v1.
Original paper copyright (c) 2026 Junjie Liao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import PaperLib.GroupTheory.Coxeter.AbsoluteOrder
public import PaperLib.GroupTheory.Coxeter.Universal
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2609_17027.Trees

/-!
# Palindromes, Universal Coxeter Extensions, and Reflection Length in Free Groups

Let `F = FreeGroup X` be the free group on an arbitrary basis `X`. An element `p : FreeGroup X` is
a *palindrome* (`IsPalindrome`) if it is represented by a freely reduced word equal to its own
reversal (`IsPalindromeWord`), and the *palindromic length* `palindromicLength g` (`\mathrm{pl}(g)`)
of `g : FreeGroup X` is the minimum number of palindromes whose product in `FreeGroup X` equals
`g`.

This module constructs the index-two universal Coxeter extension of `FreeGroup X` and proves, under
standard Lean axioms, the exact metric correspondence between palindromic length in `FreeGroup X`
and reflection length in the extension:

1. **Palindromes and palindromic length**: `IsPalindrome`, reduced-word and decidability
   characterizations under `[DecidableEq X]`, `k`-fold palindrome products (`IsPalindromeProd`) with
   identity padding, and `palindromicLength` with its fundamental metric laws.
2. **The inverting automorphism `θ`**: `palindromicAut X : FreeGroup X ≃* FreeGroup X` inverting
   every generator `x ↦ x⁻¹`, acting on words by `θ(u) = \overline{u}^{-1}`, and characterizing
   palindromes by the Bardakov–Shpilrain–Tolstykh identity `θ(p) = p⁻¹`
   (`isPalindrome_iff_palindromicAut_eq_inv`).
3. **The semidirect-product universal Coxeter extension**:
   `PalindromicExtension X := FreeGroup X ⋊[palindromicAutHom X] Multiplicative (ZMod 2)` with
   parity involution `t = parityInvolution`, simple generators `s_0 = t` and `s_x = x t`
   (`coxeterGen`), explicit group isomorphism `palindromicExtensionGroupEquiv` onto
   `(CoxeterMatrix.universal (Option X)).Group`, universal Coxeter system
   `palindromicExtensionCoxeterSystem`, free-product isomorphism
   `palindromicExtensionCoprodIEquiv`, and coset reflection-length parity laws.
4. **Mechanical Coxeter encoding `κ_ε(w)`**: `rawCoxeterLetter`, `rawCoxeterEncode`, and the
   computable reduced Coxeter representative `coxeterEncode` spelling `g t^ε` of length at most
   `2 |w| + 1`.
5. **Palindrome–reflection bijection and exact length formulas**: computable equivalence
   `palindromeReflectionEquiv` (`p ↦ p t`, inverse `r ↦ r.left`), computable factor-list converters
   `palindromesToReflections` and `reflectionsToPalindromes`, the parity-tracked bound
   `palindromicLength_le_iff_reflectionLength_le`, and the exact identity
   `palindromicLength_eq_min_reflectionLength`:
   `\mathrm{pl}(g) = \min\{\ell_T(g), \ell_T(g t)\}`.

## Main declarations

* `IsPalindrome`, `IsPalindromeProd`, `palindromicLength`: palindromic elements, `k`-factor
  palindrome products, and palindromic length in `FreeGroup X`.
* `palindromicAut`, `isPalindrome_iff_palindromicAut_eq_inv`: generator-inverting automorphism `θ`
  and the `θ(p) = p⁻¹` palindrome criterion.
* `palindromicAutHom`, `PalindromicExtension`, `parityInvolution`, `coxeterGen`: the semidirect
  product `F ⋊_θ C₂`, parity involution `t`, and simple Coxeter involutions indexed by `Option X`.
* `palindromicExtensionGroupEquiv`, `palindromicExtensionCoxeterSystem`,
  `palindromicExtensionCoprodIEquiv`: universal Coxeter structure and free-product decomposition
  `W ≃* *_{Option X} C₂`.
* `rawCoxeterLetter`, `rawCoxeterEncode`, `coxeterEncode`: mechanical Coxeter encoding `κ_ε(w)` of
  signed free-group words.
* `isReflection_inl_mul_parityInvolution_iff`, `palindromeReflectionEquiv`: bijection `p ↦ p t`
  between palindromes in `F` and reflections in `W`.
* `palindromesToReflections`, `reflectionsToPalindromes`: computable parity-alternating converters
  between palindrome factor lists and reflection lists.
* `palindromicLength_le_iff_reflectionLength_le`, `palindromicLength_eq_min_reflectionLength`:
  parity-tracked equivalence and exact formula `\mathrm{pl}(g) = \min\{\ell_T(g), \ell_T(g t)\}`.

## Source correspondence

Source: Junjie Liao, `arXiv:2609.17027v1` (2026-09-15).

* Section 1 & Section 2 (palindrome elements, `\mathrm{pl}(g)`, reversal vs. inversion example
  `a b⁻¹ c`, and examples `a b⁻¹ a` and `a b⁻¹ a⁻¹`): `IsPalindrome`, `IsPalindromeProd`,
  `palindromicLength`, `reverse_and_invRev_example_abc`, `isPalindrome_example_aba`,
  `not_isPalindrome_example_aba_inv`, `palindromicLength_example_aba_inv`.
* Section 2, inverting automorphism `θ` and Bardakov–Shpilrain–Tolstykh criterion:
  `palindromicAut`, `palindromicAut_mk`, `isPalindrome_iff_palindromicAut_eq_inv`,
  `isPalindrome_palindromicAut_iff`.
* Section 2, universal Coxeter extension `W = F ⋊_θ ⟨t | t² = 1⟩ ≅ *_{{0} ⊔ X} C₂`:
  `palindromicAutHom`, `PalindromicExtension`, `parityInvolution`, `coxeterGen`,
  `palindromicExtensionGroupEquiv`, `palindromicExtensionCoxeterSystem`,
  `palindromicExtensionCoprodIEquiv`, `right_wordProd`, `even_reflectionLength_inl`,
  `odd_reflectionLength_inl_mul_parityInvolution`.
* Section 2, Coxeter encoding `κ_ε(w)` and example `κ_0(a b⁻¹ a) = s_a s_b s_a s_0`:
  `rawCoxeterLetter`, `rawCoxeterEncode`, `coxeterEncode`, `wordProd_coxeterEncode`,
  `universalWord_inl_mul_parityInvolution_pow`, `length_coxeterEncode_le`,
  `length_coxeterEncode_le_succ`, `coxeterEncode_example_aba`.
* Section 2, Lemma 2.1 (`lem:pal-ref`): `isReflection_inl_mul_parityInvolution_iff`,
  `isReflection_iff_exists_isPalindrome`, `palindromeReflectionEquiv`.
* Section 2, Proposition 2.2 (`prop:bounded`) and Section 3 factor reconstruction:
  `palindromesToReflections`, `reflectionsToPalindromes`,
  `palindromicLength_le_iff_reflectionLength_le`.
* Section 2, Theorem 2.3 (`thm:length-formula`) and Section 1 Eq. (`eq:intro-length`):
  `palindromicLength_eq_min_reflectionLength`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17027

/-! ### 1. Palindrome group elements and palindromic length -/

section Palindromes

variable {X : Type*}

private lemma red_step_reverse {L₁ L₂ : List (X × Bool)} (h : FreeGroup.Red.Step L₁ L₂) :
    FreeGroup.Red.Step L₁.reverse L₂.reverse := by
  rcases h with @⟨A, B, x, b⟩
  simp [List.reverse_append, List.append_assoc]

private lemma isReduced_reverse {u : List (X × Bool)} (h : FreeGroup.IsReduced u) :
    FreeGroup.IsReduced u.reverse :=
  FreeGroup.isReduced_iff_not_step.mpr fun L₂ hs ↦
    h.not_step (by simpa only [List.reverse_reverse] using red_step_reverse hs)

private lemma red_reverse {L₁ L₂ : List (X × Bool)} (h : FreeGroup.Red L₁ L₂) :
    FreeGroup.Red L₁.reverse L₂.reverse := by
  induction h with
  | refl => exact FreeGroup.Red.refl
  | tail _ hs ih => exact ih.tail (red_step_reverse hs)

private lemma reduce_reverse [DecidableEq X] (u : List (X × Bool)) :
    FreeGroup.reduce u.reverse = (FreeGroup.reduce u).reverse := by
  have hred : FreeGroup.Red u.reverse (FreeGroup.reduce u).reverse :=
    red_reverse FreeGroup.reduce.red
  have hmin : FreeGroup.IsReduced (FreeGroup.reduce u).reverse :=
    isReduced_reverse (FreeGroup.isReduced_iff_reduce_eq.mpr FreeGroup.reduce.idem)
  rw [FreeGroup.reduce.eq_of_red hred, hmin.reduce_eq]

/-- An element of `FreeGroup X` is a palindrome (with respect to the basis `X`) if it is
represented by a freely reduced word over `X × Bool` equal to its own reversal. -/
@[expose]
def IsPalindrome (p : FreeGroup X) : Prop :=
  ∃ u : List (X × Bool), IsPalindromeWord u ∧ FreeGroup.mk u = p

/-- Definitional unfolding of `IsPalindrome`. -/
theorem isPalindrome_def (p : FreeGroup X) :
    IsPalindrome p = (∃ u : List (X × Bool), IsPalindromeWord u ∧ FreeGroup.mk u = p) := by rfl

@[grind =]
theorem isPalindrome_iff {p : FreeGroup X} :
    IsPalindrome p ↔ ∃ u : List (X × Bool), IsPalindromeWord u ∧ FreeGroup.mk u = p := Iff.rfl

/-- Every palindrome word projects to a palindrome element of `FreeGroup X`. -/
theorem IsPalindromeWord.isPalindrome_mk {u : List (X × Bool)} (hu : IsPalindromeWord u) :
    IsPalindrome (FreeGroup.mk u) :=
  ⟨u, hu, rfl⟩

@[simp]
theorem isPalindrome_one : IsPalindrome (1 : FreeGroup X) :=
  ⟨[], isPalindromeWord_nil, rfl⟩

@[simp]
theorem isPalindrome_mk_singleton (a : X × Bool) : IsPalindrome (FreeGroup.mk [a]) :=
  ⟨[a], isPalindromeWord_singleton a, rfl⟩

@[simp]
theorem isPalindrome_of (x : X) : IsPalindrome (FreeGroup.of x) :=
  isPalindrome_mk_singleton (x, true)

/-- When `X` has decidable equality, an element `p : FreeGroup X` is a palindrome if and only if
its canonical reduced representative `p.toWord` equals its own reversal. -/
theorem isPalindrome_iff_toWord_reverse [DecidableEq X] {p : FreeGroup X} :
    IsPalindrome p ↔ p.toWord.reverse = p.toWord := by
  refine ⟨?_, fun h ↦ ⟨p.toWord, isPalindromeWord_iff.mpr ⟨FreeGroup.isReduced_toWord, h⟩,
    FreeGroup.mk_toWord⟩⟩
  rintro ⟨u, hu, rfl⟩
  rw [isPalindromeWord_iff] at hu
  rw [FreeGroup.toWord_mk, hu.1.reduce_eq]
  exact hu.2

/-- When `X` has decidable equality, `p.toWord` is a palindrome word if and only if `p` is a
palindrome in `FreeGroup X`. -/
theorem isPalindromeWord_toWord_iff [DecidableEq X] {p : FreeGroup X} :
    IsPalindromeWord p.toWord ↔ IsPalindrome p := by
  rw [isPalindromeWord_iff, isPalindrome_iff_toWord_reverse,
    and_iff_right FreeGroup.isReduced_toWord]

/-- Computable decidability of `IsPalindrome` when `X` has decidable equality. -/
instance instDecidablePredIsPalindrome [DecidableEq X] :
    DecidablePred (IsPalindrome (X := X)) :=
  fun p ↦ decidable_of_iff (p.toWord.reverse = p.toWord) isPalindrome_iff_toWord_reverse.symm

/-- Any word invariant under reversal (even before free reduction) represents a palindrome element
of `FreeGroup X`. -/
theorem isPalindrome_mk_of_reverse_eq {u : List (X × Bool)} (hu : u.reverse = u) :
    IsPalindrome (FreeGroup.mk u) := by
  classical
  rw [isPalindrome_iff_toWord_reverse, FreeGroup.toWord_mk, ← reduce_reverse, hu]

/-- The inverse of a palindrome in `FreeGroup X` is again a palindrome. -/
theorem IsPalindrome.inv {p : FreeGroup X} (hp : IsPalindrome p) : IsPalindrome p⁻¹ := by
  classical
  rw [isPalindrome_iff_toWord_reverse] at hp ⊢
  rw [FreeGroup.toWord_inv, FreeGroup.invRev, List.reverse_reverse]
  conv_rhs => rw [← hp, List.map_reverse, List.reverse_reverse]

@[simp]
theorem isPalindrome_inv_iff {p : FreeGroup X} : IsPalindrome p⁻¹ ↔ IsPalindrome p :=
  ⟨fun h ↦ inv_inv p ▸ h.inv, IsPalindrome.inv⟩

/-- Predicate asserting that `g : FreeGroup X` can be written as the product of a list of exactly
`k` palindromes in `FreeGroup X`. -/
@[expose]
def IsPalindromeProd (k : ℕ) (g : FreeGroup X) : Prop :=
  ∃ L : List (FreeGroup X), L.length = k ∧ (∀ p ∈ L, IsPalindrome p) ∧ L.prod = g

/-- Definitional unfolding of `IsPalindromeProd`. -/
theorem isPalindromeProd_def (k : ℕ) (g : FreeGroup X) :
    IsPalindromeProd k g =
      (∃ L : List (FreeGroup X), L.length = k ∧ (∀ p ∈ L, IsPalindrome p) ∧ L.prod = g) := by rfl

@[grind =]
theorem isPalindromeProd_iff {k : ℕ} {g : FreeGroup X} :
    IsPalindromeProd k g ↔
      ∃ L : List (FreeGroup X), L.length = k ∧ (∀ p ∈ L, IsPalindrome p) ∧ L.prod = g := Iff.rfl

@[simp]
theorem isPalindromeProd_zero_iff {g : FreeGroup X} : IsPalindromeProd 0 g ↔ g = 1 := by
  refine ⟨?_, fun h ↦ ⟨[], rfl, by simp, h.symm⟩⟩
  rintro ⟨L, hlen, -, rfl⟩
  rw [List.eq_nil_of_length_eq_zero hlen, List.prod_nil]

/-- An element is a product of `1` palindrome if and only if it is a palindrome. -/
theorem isPalindromeProd_one_iff {g : FreeGroup X} :
    IsPalindromeProd 1 g ↔ IsPalindrome g := by
  refine ⟨?_, fun hg ↦ ⟨[g], rfl, List.forall_mem_singleton.mpr hg, List.prod_singleton⟩⟩
  rintro ⟨L, hlen, hall, rfl⟩
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlen
  simpa using hall p (List.mem_singleton_self p)

/-- Monotonicity of `IsPalindromeProd` in the factor count via padding with the identity
palindrome `1`. -/
theorem IsPalindromeProd.mono {r k : ℕ} {g : FreeGroup X}
    (h : IsPalindromeProd r g) (hrk : r ≤ k) : IsPalindromeProd k g := by
  obtain ⟨L, hlen, hall, hprod⟩ := h
  refine ⟨L ++ List.replicate (k - r) 1, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate, hlen]
    omega
  · intro p hp
    rcases List.mem_append.mp hp with hpL | hp1
    · exact hall p hpL
    · rw [List.eq_of_mem_replicate hp1]
      exact isPalindrome_one
  · rw [List.prod_append, List.prod_replicate, one_pow, mul_one, hprod]

/-- Multiplying a product of `k₁` palindromes by a product of `k₂` palindromes gives a product of
`k₁ + k₂` palindromes. -/
theorem IsPalindromeProd.mul {k₁ k₂ : ℕ} {g₁ g₂ : FreeGroup X}
    (h₁ : IsPalindromeProd k₁ g₁) (h₂ : IsPalindromeProd k₂ g₂) :
    IsPalindromeProd (k₁ + k₂) (g₁ * g₂) := by
  obtain ⟨L₁, hlen₁, hall₁, hprod₁⟩ := h₁
  obtain ⟨L₂, hlen₂, hall₂, hprod₂⟩ := h₂
  refine ⟨L₁ ++ L₂, by rw [List.length_append, hlen₁, hlen₂], ?_,
    by rw [List.prod_append, hprod₁, hprod₂]⟩
  intro p hp
  rcases List.mem_append.mp hp with hp₁ | hp₂
  · exact hall₁ p hp₁
  · exact hall₂ p hp₂

private lemma prod_map_mk_singleton (u : List (X × Bool)) :
    (u.map fun a ↦ FreeGroup.mk [a]).prod = FreeGroup.mk u := by
  induction u with
  | nil => rfl
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, ih, FreeGroup.mul_mk, List.singleton_append]

/-- Every element of `FreeGroup X` is a finite product of palindromes (for instance, single-letter
palindromes). -/
theorem exists_isPalindromeProd (g : FreeGroup X) : ∃ k : ℕ, IsPalindromeProd k g := by
  refine Quot.inductionOn g fun u ↦ ⟨u.length, u.map fun a ↦ FreeGroup.mk [a],
    List.length_map _, ?_, prod_map_mk_singleton u⟩
  intro p hp
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
  exact isPalindrome_mk_singleton a

/-- The *palindromic length* `\mathrm{pl}(g)` of `g : FreeGroup X`: the least natural number `k`
such that `g` is a product of `k` palindromes in `FreeGroup X`. -/
noncomputable def palindromicLength (g : FreeGroup X) : ℕ :=
  @Nat.find (fun k ↦ IsPalindromeProd k g) (Classical.decPred _) (exists_isPalindromeProd g)

/-- Definitional unfolding of `palindromicLength`. -/
theorem palindromicLength_def (g : FreeGroup X) :
    palindromicLength g =
      @Nat.find (fun k ↦ IsPalindromeProd k g) (Classical.decPred _)
        (exists_isPalindromeProd g) := by rfl

/-- Every `g : FreeGroup X` can be written as a product of `palindromicLength g` palindromes. -/
theorem isPalindromeProd_palindromicLength (g : FreeGroup X) :
    IsPalindromeProd (palindromicLength g) g :=
  @Nat.find_spec (fun k ↦ IsPalindromeProd k g) (Classical.decPred _) (exists_isPalindromeProd g)

/-- Any `k`-palindrome factorization of `g` bounds `palindromicLength g` above by `k`. -/
theorem palindromicLength_le_of_isPalindromeProd {k : ℕ} {g : FreeGroup X}
    (h : IsPalindromeProd k g) : palindromicLength g ≤ k :=
  @Nat.find_min' (fun n ↦ IsPalindromeProd n g) (Classical.decPred _)
    (exists_isPalindromeProd g) k h

/-- An element `g : FreeGroup X` has `palindromicLength g ≤ k` if and only if `g` is a product of
exactly `k` palindromes (allowing identity padding). -/
theorem palindromicLength_le_iff {g : FreeGroup X} {k : ℕ} :
    palindromicLength g ≤ k ↔ IsPalindromeProd k g :=
  ⟨fun h ↦ (isPalindromeProd_palindromicLength g).mono h, palindromicLength_le_of_isPalindromeProd⟩

/-- Equivalent bounded-length list characterization of `palindromicLength g ≤ k`. -/
theorem palindromicLength_le_iff_exists_list {g : FreeGroup X} {k : ℕ} :
    palindromicLength g ≤ k ↔
      ∃ L : List (FreeGroup X), L.length ≤ k ∧ (∀ p ∈ L, IsPalindrome p) ∧ L.prod = g := by
  rw [palindromicLength_le_iff]
  refine ⟨fun ⟨L, hlen, hall, hprod⟩ ↦ ⟨L, hlen.le, hall, hprod⟩, ?_⟩
  rintro ⟨L, hlen, hall, hprod⟩
  exact IsPalindromeProd.mono ⟨L, rfl, hall, hprod⟩ hlen

@[simp]
theorem palindromicLength_one : palindromicLength (1 : FreeGroup X) = 0 :=
  Nat.eq_zero_of_le_zero
    (palindromicLength_le_of_isPalindromeProd (isPalindromeProd_zero_iff.mpr rfl))

@[simp]
theorem palindromicLength_eq_zero_iff {g : FreeGroup X} :
    palindromicLength g = 0 ↔ g = 1 :=
  ⟨fun h ↦ isPalindromeProd_zero_iff.mp (h ▸ isPalindromeProd_palindromicLength g),
    fun h ↦ h ▸ palindromicLength_one⟩

/-- Every palindrome has palindromic length at most `1`. -/
theorem palindromicLength_le_one_of_isPalindrome {p : FreeGroup X} (hp : IsPalindrome p) :
    palindromicLength p ≤ 1 :=
  palindromicLength_le_of_isPalindromeProd (isPalindromeProd_one_iff.mpr hp)

/-- Every non-identity palindrome has palindromic length equal to `1`. -/
theorem palindromicLength_of_isPalindrome {p : FreeGroup X} (hp : IsPalindrome p) (hne : p ≠ 1) :
    palindromicLength p = 1 := by
  have hle := palindromicLength_le_one_of_isPalindrome hp
  have hne0 : palindromicLength p ≠ 0 := mt palindromicLength_eq_zero_iff.mp hne
  omega

/-- An element has palindromic length `1` if and only if it is a non-identity palindrome. -/
theorem palindromicLength_eq_one_iff {p : FreeGroup X} :
    palindromicLength p = 1 ↔ IsPalindrome p ∧ p ≠ 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hp, hne⟩ ↦ palindromicLength_of_isPalindrome hp hne⟩
  · exact isPalindromeProd_one_iff.mp (palindromicLength_le_iff.mp h.le)
  · rintro rfl
    simp at h

/-- Subadditivity of `palindromicLength` under group multiplication. -/
theorem palindromicLength_mul_le (g₁ g₂ : FreeGroup X) :
    palindromicLength (g₁ * g₂) ≤ palindromicLength g₁ + palindromicLength g₂ :=
  palindromicLength_le_of_isPalindromeProd
    ((isPalindromeProd_palindromicLength g₁).mul (isPalindromeProd_palindromicLength g₂))

private lemma list_prod_reverse_map_inv {G : Type*} [Group G] (L : List G) :
    (L.reverse.map Inv.inv).prod = L.prod⁻¹ := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton, List.prod_cons, mul_inv_rev]

@[simp]
theorem palindromicLength_inv (g : FreeGroup X) :
    palindromicLength g⁻¹ = palindromicLength g := by
  have hle : ∀ x : FreeGroup X, palindromicLength x⁻¹ ≤ palindromicLength x := fun x ↦ by
    obtain ⟨L, hlen, hall, hprod⟩ := isPalindromeProd_palindromicLength x
    refine palindromicLength_le_of_isPalindromeProd ⟨L.reverse.map Inv.inv, by simp [hlen], ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (hall q (List.mem_reverse.mp hq)).inv
    · rw [list_prod_reverse_map_inv, hprod]
  exact le_antisymm (hle g) (by simpa using hle g⁻¹)

end Palindromes

/-! ### 2. The generator-inverting automorphism `θ` -/

section PalindromicAut

/-- The involutive group automorphism `θ : FreeGroup X ≃* FreeGroup X` sending every basis
generator `FreeGroup.of x` to its inverse `(FreeGroup.of x)⁻¹`. -/
@[expose]
def palindromicAut (X : Type*) : FreeGroup X ≃* FreeGroup X :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun x : X ↦ (FreeGroup.of x)⁻¹)
    (FreeGroup.lift fun x : X ↦ (FreeGroup.of x)⁻¹)
    (by ext x; simp)
    (by ext x; simp)

/-- Underlying monoid homomorphism of `palindromicAut`. -/
theorem palindromicAut_def (X : Type*) :
    (palindromicAut X).toMonoidHom = FreeGroup.lift (fun x : X ↦ (FreeGroup.of x)⁻¹) := by rfl

@[simp]
theorem palindromicAut_of {X : Type*} (x : X) :
    palindromicAut X (FreeGroup.of x) = (FreeGroup.of x)⁻¹ :=
  FreeGroup.lift_apply_of (f := fun x : X ↦ (FreeGroup.of x)⁻¹)

@[simp]
theorem palindromicAut_apply_palindromicAut {X : Type*} (g : FreeGroup X) :
    palindromicAut X (palindromicAut X g) = g :=
  (palindromicAut X).left_inv g

@[simp]
theorem palindromicAut_symm (X : Type*) :
    (palindromicAut X).symm = palindromicAut X :=
  MulEquiv.ext fun _ ↦ rfl

/-- Action of `palindromicAut` on a word `FreeGroup.mk u` by flipping the sign of every letter in
place. -/
theorem palindromicAut_mk_map {X : Type*} (u : List (X × Bool)) :
    palindromicAut X (FreeGroup.mk u) = FreeGroup.mk (u.map fun a ↦ (a.1, !a.2)) := by
  induction u with
  | nil => exact map_one (palindromicAut X)
  | cons a tl ih =>
    rcases a with ⟨x, b⟩
    have hcons : FreeGroup.mk ((x, b) :: tl) = FreeGroup.mk [(x, b)] * FreeGroup.mk tl := rfl
    rw [hcons, map_mul, ih]
    cases b
    · have hinv : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := rfl
      rw [hinv, map_inv, palindromicAut_of, inv_inv]
      rfl
    · change palindromicAut X (FreeGroup.of x) * _ = _
      rw [palindromicAut_of]
      rfl

/-- Word-reversal formula for `palindromicAut`: `θ(u) = \overline{u}^{-1}`. -/
theorem palindromicAut_mk {X : Type*} (u : List (X × Bool)) :
    palindromicAut X (FreeGroup.mk u) = (FreeGroup.mk u.reverse)⁻¹ := by
  rw [palindromicAut_mk_map, FreeGroup.inv_mk, FreeGroup.invRev, List.map_reverse,
    List.reverse_reverse]

/-- Bardakov–Shpilrain–Tolstykh palindrome criterion: an element `p : FreeGroup X` is a palindrome
if and only if `palindromicAut X p = p⁻¹`. -/
theorem isPalindrome_iff_palindromicAut_eq_inv {X : Type*} {p : FreeGroup X} :
    IsPalindrome p ↔ palindromicAut X p = p⁻¹ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩
    rw [palindromicAut_mk, hu.reverse_eq]
  · classical
    rw [← FreeGroup.mk_toWord (x := p), palindromicAut_mk, inv_inj] at h
    exact isPalindrome_iff_toWord_reverse.mpr <| by
      have hred := congrArg FreeGroup.toWord h
      rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk,
        (isReduced_reverse FreeGroup.isReduced_toWord).reduce_eq,
        FreeGroup.isReduced_toWord.reduce_eq] at hred

@[simp]
theorem isPalindrome_palindromicAut_iff {X : Type*} {p : FreeGroup X} :
    IsPalindrome (palindromicAut X p) ↔ IsPalindrome p := by
  rw [isPalindrome_iff_palindromicAut_eq_inv, isPalindrome_iff_palindromicAut_eq_inv,
    palindromicAut_apply_palindromicAut]
  exact ⟨fun h ↦ inv_eq_iff_eq_inv.mp h.symm, fun h ↦ (inv_eq_iff_eq_inv.mpr h).symm⟩

end PalindromicAut

/-! ### 3. The semidirect-product universal Coxeter extension `W = F ⋊_θ C₂` -/

section PalindromicExtension

private lemma zmodTwoCases {P : ZMod 2 → Prop} (h0 : P 0) (h1 : P 1) (a : ZMod 2) : P a := by
  match a with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

/-- Homomorphism `Multiplicative (ZMod 2) →* MulAut (FreeGroup X)` sending the generator of order
`2` to `palindromicAut X`. -/
@[expose]
def palindromicAutHom (X : Type*) : Multiplicative (ZMod 2) →* MulAut (FreeGroup X) where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else palindromicAut X
  map_one' := rfl
  map_mul' x y := by
    refine zmodTwoCases (P := fun a ↦ ∀ b : ZMod 2,
      (if a + b = 0 then (1 : MulAut (FreeGroup X)) else palindromicAut X) =
        (if a = 0 then 1 else palindromicAut X) * (if b = 0 then 1 else palindromicAut X))
      (fun b ↦ by rw [zero_add, ite_eq_left rfl, one_mul]) (fun b ↦ ?_) x.toAdd y.toAdd
    refine zmodTwoCases (P := fun b ↦
      (if (1 : ZMod 2) + b = 0 then (1 : MulAut (FreeGroup X)) else palindromicAut X) =
        (if (1 : ZMod 2) = 0 then 1 else palindromicAut X) *
          (if b = 0 then 1 else palindromicAut X)) ?_ ?_ b
    · rw [add_zero, ite_eq_left rfl, mul_one]
    · have h11 : ((1 : ZMod 2) + 1) = 0 := rfl
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [ite_eq_left h11, ite_eq_right h10]
      exact (MulEquiv.ext palindromicAut_apply_palindromicAut).symm

/-- Definitional formula for `palindromicAutHom`. -/
theorem palindromicAutHom_def (X : Type*) (x : Multiplicative (ZMod 2)) :
    palindromicAutHom X x = if Multiplicative.toAdd x = 0 then 1 else palindromicAut X := by rfl

@[simp]
theorem palindromicAutHom_ofAdd_one (X : Type*) :
    palindromicAutHom X (Multiplicative.ofAdd (1 : ZMod 2)) = palindromicAut X := rfl

/-- The index-two semidirect-product extension `W = FreeGroup X ⋊_θ C₂` in which conjugation by
the nontrivial element of `C₂` acts via `palindromicAut X`. -/
abbrev PalindromicExtension (X : Type*) : Type _ :=
  FreeGroup X ⋊[palindromicAutHom X] Multiplicative (ZMod 2)

/-- The parity involution `t = (1, 1)` generating the `C₂` factor of `PalindromicExtension X`. -/
@[expose]
def parityInvolution {X : Type*} : PalindromicExtension X :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))

/-- Definitional unfolding of `parityInvolution`. -/
theorem parityInvolution_def {X : Type*} :
    (parityInvolution : PalindromicExtension X) =
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)) := by rfl

@[simp]
theorem left_parityInvolution {X : Type*} :
    (parityInvolution : PalindromicExtension X).left = 1 := rfl

@[simp]
theorem right_parityInvolution {X : Type*} :
    (parityInvolution : PalindromicExtension X).right = Multiplicative.ofAdd (1 : ZMod 2) := rfl

@[simp]
theorem parityInvolution_mul_self {X : Type*} :
    (parityInvolution : PalindromicExtension X) * parityInvolution = 1 := by
  rw [parityInvolution_def, ← map_mul, ← ofAdd_add]
  rfl

@[simp]
theorem parityInvolution_sq {X : Type*} :
    (parityInvolution : PalindromicExtension X) ^ 2 = 1 := by
  rw [sq, parityInvolution_mul_self]

@[simp]
theorem parityInvolution_inv {X : Type*} :
    (parityInvolution : PalindromicExtension X)⁻¹ = parityInvolution :=
  inv_eq_of_mul_eq_one_right parityInvolution_mul_self

/-- The free-group component of `SemidirectProduct.inl p * parityInvolution` is `p`. -/
theorem left_inl_mul_parityInvolution {X : Type*} (p : FreeGroup X) :
    (SemidirectProduct.inl p * (parityInvolution : PalindromicExtension X)).left = p := by
  simp

/-- The coset component of `SemidirectProduct.inl p * parityInvolution` is the generator
`Multiplicative.ofAdd 1`. -/
theorem right_inl_mul_parityInvolution {X : Type*} (p : FreeGroup X) :
    (SemidirectProduct.inl p * (parityInvolution : PalindromicExtension X)).right =
      Multiplicative.ofAdd (1 : ZMod 2) := by
  simp

/-- Conjugating an element `g` of the even subgroup `FreeGroup X` by `parityInvolution` applies
`palindromicAut X`: `t g t = θ(g)`. -/
theorem parityInvolution_conj_inl {X : Type*} (g : FreeGroup X) :
    parityInvolution * SemidirectProduct.inl g * parityInvolution =
      SemidirectProduct.inl (palindromicAut X g) := by
  ext
  · simp
  · change Multiplicative.ofAdd (1 : ZMod 2) * 1 * Multiplicative.ofAdd 1 = 1
    rw [mul_one, ← ofAdd_add]
    rfl

/-- Squaring a coset element `p t` in `PalindromicExtension X` produces `p θ(p)` in the free-group
subgroup: `(p t)² = p θ(p)`. -/
theorem inl_mul_parityInvolution_mul_self {X : Type*} (p : FreeGroup X) :
    (SemidirectProduct.inl p * parityInvolution) * (SemidirectProduct.inl p * parityInvolution) =
      SemidirectProduct.inl (p * palindromicAut X p) := by
  calc
    (SemidirectProduct.inl p * parityInvolution) * (SemidirectProduct.inl p * parityInvolution)
      = SemidirectProduct.inl p *
          (parityInvolution * SemidirectProduct.inl p * parityInvolution) := by group
    _ = SemidirectProduct.inl p * SemidirectProduct.inl (palindromicAut X p) := by
      rw [parityInvolution_conj_inl]
    _ = SemidirectProduct.inl (p * palindromicAut X p) := (map_mul _ _ _).symm

/-- Simple Coxeter generators of `PalindromicExtension X` indexed by `Option X`: `none` maps to
`s_0 = t` and `some x` maps to `s_x = x t`. -/
@[expose]
def coxeterGen {X : Type*} : Option X → PalindromicExtension X
  | none => parityInvolution
  | some x => SemidirectProduct.inl (FreeGroup.of x) * parityInvolution

/-- Defining case split for `coxeterGen`. -/
theorem coxeterGen_def {X : Type*} (o : Option X) :
    coxeterGen o = match o with
      | none => parityInvolution
      | some x => SemidirectProduct.inl (FreeGroup.of x) * parityInvolution := by
  cases o <;> rfl

@[simp, grind =]
theorem coxeterGen_none {X : Type*} :
    (coxeterGen none : PalindromicExtension X) = parityInvolution := rfl

@[simp, grind =]
theorem coxeterGen_some {X : Type*} (x : X) :
    coxeterGen (some x) = SemidirectProduct.inl (FreeGroup.of x) * parityInvolution := rfl

@[simp]
theorem right_coxeterGen {X : Type*} (o : Option X) :
    (coxeterGen o).right = Multiplicative.ofAdd (1 : ZMod 2) := by
  cases o <;> simp

@[simp]
theorem coxeterGen_mul_self {X : Type*} (o : Option X) :
    coxeterGen o * coxeterGen o = 1 := by
  cases o with
  | none => exact parityInvolution_mul_self
  | some x =>
    rw [coxeterGen_some, inl_mul_parityInvolution_mul_self, palindromicAut_of, mul_inv_cancel,
      map_one]

/-- Every positive basis generator `x : X` is recovered in `PalindromicExtension X` as `s_x s_0`. -/
theorem coxeterGen_some_mul_coxeterGen_none {X : Type*} (x : X) :
    coxeterGen (some x) * coxeterGen none = SemidirectProduct.inl (FreeGroup.of x) := by
  rw [coxeterGen_some, coxeterGen_none, mul_assoc, parityInvolution_mul_self, mul_one]

/-- Every inverted basis generator `x⁻¹` is recovered in `PalindromicExtension X` as `s_0 s_x`. -/
theorem coxeterGen_none_mul_coxeterGen_some {X : Type*} (x : X) :
    coxeterGen none * coxeterGen (some x) = SemidirectProduct.inl (FreeGroup.of x)⁻¹ := by
  rw [coxeterGen_none, coxeterGen_some, ← mul_assoc, parityInvolution_conj_inl, palindromicAut_of]

private lemma isLiftable_coxeterGen (X : Type*) :
    (CoxeterMatrix.universal (Option X)).IsLiftable (coxeterGen (X := X)) := by
  intro o₁ o₂
  by_cases h : o₁ = o₂
  · subst h
    rw [(CoxeterMatrix.universal (Option X)).diagonal, pow_one, coxeterGen_mul_self]
  · rw [CoxeterMatrix.universal_apply_of_ne h, pow_zero]

private noncomputable def universalFreeHom (X : Type*) :
    FreeGroup X →* (CoxeterMatrix.universal (Option X)).Group :=
  FreeGroup.lift fun x ↦
    (CoxeterMatrix.universal (Option X)).toCoxeterSystem.simple (some x) *
      (CoxeterMatrix.universal (Option X)).toCoxeterSystem.simple none

private noncomputable def universalParityHom (X : Type*) :
    Multiplicative (ZMod 2) →* (CoxeterMatrix.universal (Option X)).Group where
  toFun z :=
    if Multiplicative.toAdd z = 0 then 1
    else (CoxeterMatrix.universal (Option X)).toCoxeterSystem.simple none
  map_one' := rfl
  map_mul' z₁ z₂ := by
    let s0 := (CoxeterMatrix.universal (Option X)).toCoxeterSystem.simple none
    refine zmodTwoCases (P := fun a ↦ ∀ b : ZMod 2,
      (if a + b = 0 then 1 else s0) =
        (if a = 0 then 1 else s0) * (if b = 0 then 1 else s0))
      (fun b ↦ by simp) (fun b ↦ ?_) z₁.toAdd z₂.toAdd
    refine zmodTwoCases (P := fun b ↦
      (if (1 : ZMod 2) + b = 0 then 1 else s0) =
        (if (1 : ZMod 2) = 0 then 1 else s0) * (if b = 0 then 1 else s0)) ?_ ?_ b
    · simp
    · have h11 : ((1 : ZMod 2) + 1) = 0 := rfl
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [ite_eq_left h11, ite_eq_right h10]
      exact ((CoxeterMatrix.universal (Option X)).toCoxeterSystem.simple_mul_simple_self none).symm

private lemma universalParityHom_ofAdd_one (X : Type*) :
    universalParityHom X (Multiplicative.ofAdd (1 : ZMod 2)) =
      (CoxeterMatrix.universal (Option X)).toCoxeterSystem.simple none := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  change (if (1 : ZMod 2) = 0 then 1
    else (CoxeterMatrix.universal (Option X)).toCoxeterSystem.simple none) = _
  exact ite_eq_right h10

private lemma universalFreeHom_compat (X : Type*) (z : Multiplicative (ZMod 2)) :
    (universalFreeHom X).comp (palindromicAutHom X z).toMonoidHom =
      (MulAut.conj (universalParityHom X z)).toMonoidHom.comp (universalFreeHom X) := by
  have hz : z = Multiplicative.ofAdd z.toAdd := rfl
  rw [hz]
  refine zmodTwoCases (P := fun a ↦
    (universalFreeHom X).comp (palindromicAutHom X (Multiplicative.ofAdd a)).toMonoidHom =
      (MulAut.conj (universalParityHom X (Multiplicative.ofAdd a))).toMonoidHom.comp
        (universalFreeHom X)) ?_ ?_ z.toAdd
  · ext x
    simp [universalParityHom]
  · ext x
    let cs₀ := (CoxeterMatrix.universal (Option X)).toCoxeterSystem
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, palindromicAutHom_ofAdd_one,
      palindromicAut_of, map_inv, universalFreeHom, FreeGroup.lift_apply_of, MulAut.conj_apply,
      universalParityHom_ofAdd_one]
    change (cs₀.simple (some x) * cs₀.simple none)⁻¹ =
      cs₀.simple none * (cs₀.simple (some x) * cs₀.simple none) * (cs₀.simple none)⁻¹
    rw [mul_inv_rev, cs₀.inv_simple, cs₀.inv_simple, mul_assoc, mul_assoc,
      cs₀.simple_mul_simple_self, mul_one]

private noncomputable def palindromicExtensionToUniversalHom (X : Type*) :
    PalindromicExtension X →* (CoxeterMatrix.universal (Option X)).Group :=
  SemidirectProduct.lift (universalFreeHom X) (universalParityHom X) (universalFreeHom_compat X)

private noncomputable def universalToPalindromicExtensionHom (X : Type*) :
    (CoxeterMatrix.universal (Option X)).Group →* PalindromicExtension X :=
  (CoxeterMatrix.universal (Option X)).toCoxeterSystem.lift ⟨coxeterGen, isLiftable_coxeterGen X⟩

/-- Explicit group isomorphism identifying `PalindromicExtension X` with the universal Coxeter
group on `Option X`, sending `FreeGroup.of x ↦ s_{some x} s_{none}` and `t ↦ s_{none}`, with
inverse sending `s_o ↦ coxeterGen o`. -/
noncomputable def palindromicExtensionGroupEquiv (X : Type*) :
    PalindromicExtension X ≃* (CoxeterMatrix.universal (Option X)).Group :=
  MonoidHom.toMulEquiv
    (palindromicExtensionToUniversalHom X)
    (universalToPalindromicExtensionHom X)
    (by
      refine SemidirectProduct.hom_ext ?_ ?_
      · refine FreeGroup.ext_hom _ _ fun x ↦ ?_
        let cs₀ := (CoxeterMatrix.universal (Option X)).toCoxeterSystem
        change universalToPalindromicExtensionHom X
            (palindromicExtensionToUniversalHom X (SemidirectProduct.inl (FreeGroup.of x))) =
          SemidirectProduct.inl (FreeGroup.of x)
        rw [palindromicExtensionToUniversalHom, SemidirectProduct.lift_inl, universalFreeHom,
          FreeGroup.lift_apply_of, map_mul, universalToPalindromicExtensionHom,
          cs₀.lift_apply_simple, cs₀.lift_apply_simple, coxeterGen_some_mul_coxeterGen_none]
      · refine MonoidHom.ext fun z ↦ ?_
        have hz : z = Multiplicative.ofAdd z.toAdd := rfl
        rw [hz]
        refine zmodTwoCases (P := fun a ↦
          universalToPalindromicExtensionHom X
              (palindromicExtensionToUniversalHom X
                (SemidirectProduct.inr (Multiplicative.ofAdd a))) =
            SemidirectProduct.inr (Multiplicative.ofAdd a)) ?_ ?_ z.toAdd
        · simp
        · change universalToPalindromicExtensionHom X
              (palindromicExtensionToUniversalHom X parityInvolution) = parityInvolution
          rw [parityInvolution_def, palindromicExtensionToUniversalHom,
            SemidirectProduct.lift_inr, universalParityHom_ofAdd_one,
            universalToPalindromicExtensionHom,
            (CoxeterMatrix.universal (Option X)).toCoxeterSystem.lift_apply_simple,
            coxeterGen_none, parityInvolution_def])
    (by
      let cs₀ := (CoxeterMatrix.universal (Option X)).toCoxeterSystem
      refine cs₀.ext_simple fun o ↦ ?_
      change palindromicExtensionToUniversalHom X
          (universalToPalindromicExtensionHom X (cs₀.simple o)) = cs₀.simple o
      rw [universalToPalindromicExtensionHom, cs₀.lift_apply_simple]
      cases o with
      | none =>
        rw [coxeterGen_none, parityInvolution_def, palindromicExtensionToUniversalHom,
          SemidirectProduct.lift_inr, universalParityHom_ofAdd_one]
      | some x =>
        rw [coxeterGen_some, map_mul, palindromicExtensionToUniversalHom,
          SemidirectProduct.lift_inl, parityInvolution_def, SemidirectProduct.lift_inr,
          universalFreeHom, FreeGroup.lift_apply_of, universalParityHom_ofAdd_one]
        exact cs₀.simple_mul_simple_cancel_right none)

@[simp]
theorem palindromicExtensionGroupEquiv_symm_simple {X : Type*} (o : Option X) :
    (palindromicExtensionGroupEquiv X).symm
        ((CoxeterMatrix.universal (Option X)).simple o) =
      coxeterGen o :=
  (CoxeterMatrix.universal (Option X)).toCoxeterSystem.lift_apply_simple
    (isLiftable_coxeterGen X) o

@[simp]
theorem palindromicExtensionGroupEquiv_coxeterGen {X : Type*} (o : Option X) :
    palindromicExtensionGroupEquiv X (coxeterGen o) =
      (CoxeterMatrix.universal (Option X)).simple o := by
  rw [← palindromicExtensionGroupEquiv_symm_simple o, MulEquiv.apply_symm_apply]

/-- Universal Coxeter system structure on `PalindromicExtension X` indexed by `Option X`, with
simple reflections `s_{none} = t` and `s_{some x} = x t`. -/
noncomputable def palindromicExtensionCoxeterSystem (X : Type*) :
    CoxeterSystem (CoxeterMatrix.universal (Option X)) (PalindromicExtension X) :=
  ⟨palindromicExtensionGroupEquiv X⟩

/-- Definitional unfolding of `palindromicExtensionCoxeterSystem`. -/
theorem palindromicExtensionCoxeterSystem_def (X : Type*) :
    palindromicExtensionCoxeterSystem X = ⟨palindromicExtensionGroupEquiv X⟩ := by rfl

@[simp, grind =]
theorem palindromicExtensionCoxeterSystem_simple {X : Type*} (o : Option X) :
    (palindromicExtensionCoxeterSystem X).simple o = coxeterGen o :=
  palindromicExtensionGroupEquiv_symm_simple o

/-- Group isomorphism identifying `PalindromicExtension X` with the indexed free product
`Monoid.CoprodI (fun _ : Option X ↦ Multiplicative (ZMod 2))` of two-element cyclic groups. -/
noncomputable def palindromicExtensionCoprodIEquiv (X : Type*) :
    PalindromicExtension X ≃* Monoid.CoprodI (fun _ : Option X ↦ Multiplicative (ZMod 2)) :=
  (palindromicExtensionCoxeterSystem X).universalCoprodIEquiv
    (CoxeterMatrix.isUniversal_universal (Option X))

/-- Definitional unfolding of `palindromicExtensionCoprodIEquiv`. -/
theorem palindromicExtensionCoprodIEquiv_def (X : Type*) :
    palindromicExtensionCoprodIEquiv X =
      (palindromicExtensionCoxeterSystem X).universalCoprodIEquiv
        (CoxeterMatrix.isUniversal_universal (Option X)) := by rfl

@[simp]
theorem palindromicExtensionCoprodIEquiv_coxeterGen {X : Type*} (o : Option X) :
    palindromicExtensionCoprodIEquiv X (coxeterGen o) =
      Monoid.CoprodI.of (M := fun _ : Option X ↦ Multiplicative (ZMod 2)) (i := o)
        (Multiplicative.ofAdd (1 : ZMod 2)) := by
  rw [palindromicExtensionCoprodIEquiv_def, ← palindromicExtensionCoxeterSystem_simple]
  exact (palindromicExtensionCoxeterSystem X).universalCoprodIEquiv_simple
    (CoxeterMatrix.isUniversal_universal (Option X)) o

/-- The coset component `.right` of the product of a Coxeter word `v : List (Option X)` equals the
parity of `v.length` in `Multiplicative (ZMod 2)`. -/
theorem right_wordProd {X : Type*} (v : List (Option X)) :
    ((palindromicExtensionCoxeterSystem X).wordProd v).right =
      Multiplicative.ofAdd (v.length : ZMod 2) := by
  induction v with
  | nil => simp
  | cons o tl ih =>
    rw [(palindromicExtensionCoxeterSystem X).wordProd_cons, SemidirectProduct.mul_right,
      palindromicExtensionCoxeterSystem_simple, right_coxeterGen, ih, ← ofAdd_add,
      List.length_cons, Nat.cast_add, add_comm]
    rfl

private lemma lengthParity_eq_rightHom (X : Type*) :
    (palindromicExtensionCoxeterSystem X).lengthParity = SemidirectProduct.rightHom := by
  refine (palindromicExtensionCoxeterSystem X).ext_simple fun o ↦ ?_
  rw [(palindromicExtensionCoxeterSystem X).lengthParity_simple]
  simp

/-- The coset component `w.right` of any `w : PalindromicExtension X` equals the parity of its
reflection length `(palindromicExtensionCoxeterSystem X).reflectionLength w`. -/
theorem right_eq_ofAdd_reflectionLength {X : Type*} (w : PalindromicExtension X) :
    w.right =
      Multiplicative.ofAdd
        (((palindromicExtensionCoxeterSystem X).reflectionLength w : ℕ) : ZMod 2) := by
  have h := (palindromicExtensionCoxeterSystem X).lengthParity_eq_ofAdd_reflectionLength w
  rwa [lengthParity_eq_rightHom X, SemidirectProduct.rightHom_eq_right] at h

/-- Every element `g` of the even subgroup `FreeGroup X` has even reflection length in
`PalindromicExtension X`. -/
theorem even_reflectionLength_inl {X : Type*} (g : FreeGroup X) :
    Even ((palindromicExtensionCoxeterSystem X).reflectionLength (SemidirectProduct.inl g)) := by
  have h := right_eq_ofAdd_reflectionLength (SemidirectProduct.inl g)
  rw [SemidirectProduct.right_inl] at h
  have hz : (((palindromicExtensionCoxeterSystem X).reflectionLength
      (SemidirectProduct.inl g) : ℕ) : ZMod 2) = 0 :=
    Multiplicative.ofAdd.injective (h.symm.trans rfl)
  exact (ZMod.natCast_eq_zero_iff_even).mp hz

/-- Every odd-coset element `g t` has odd reflection length in `PalindromicExtension X`. -/
theorem odd_reflectionLength_inl_mul_parityInvolution {X : Type*} (g : FreeGroup X) :
    Odd ((palindromicExtensionCoxeterSystem X).reflectionLength
      (SemidirectProduct.inl g * parityInvolution)) := by
  have h := right_eq_ofAdd_reflectionLength (SemidirectProduct.inl g * parityInvolution)
  rw [right_inl_mul_parityInvolution] at h
  have hz : (((palindromicExtensionCoxeterSystem X).reflectionLength
      (SemidirectProduct.inl g * parityInvolution) : ℕ) : ZMod 2) = 1 :=
    Multiplicative.ofAdd.injective h.symm
  exact (ZMod.natCast_eq_one_iff_odd).mp hz

end PalindromicExtension

/-! ### 4. Mechanical Coxeter encoding `κ_ε(w)` -/

section CoxeterEncode

/-- Two-letter unreduced Coxeter encoding of a signed free-group letter: `(x, true) ↦ [s_x, s_0]`
and `(x, false) ↦ [s_0, s_x]`. -/
@[expose]
def rawCoxeterLetter {X : Type*} : X × Bool → List (Option X)
  | (x, true) => [some x, none]
  | (x, false) => [none, some x]

/-- Defining case split for `rawCoxeterLetter`. -/
theorem rawCoxeterLetter_def {X : Type*} (a : X × Bool) :
    rawCoxeterLetter a = match a with
      | (x, true) => [some x, none]
      | (x, false) => [none, some x] := by
  rcases a with ⟨_, _ | _⟩ <;> rfl

@[simp, grind =]
theorem rawCoxeterLetter_true {X : Type*} (x : X) :
    rawCoxeterLetter (x, true) = [some x, none] := rfl

@[simp, grind =]
theorem rawCoxeterLetter_false {X : Type*} (x : X) :
    rawCoxeterLetter (x, false) = [none, some x] := rfl

@[simp, grind =]
theorem length_rawCoxeterLetter {X : Type*} (a : X × Bool) :
    (rawCoxeterLetter a).length = 2 := by
  rcases a with ⟨_, _ | _⟩ <;> rfl

@[simp]
theorem wordProd_rawCoxeterLetter {X : Type*} (a : X × Bool) :
    (palindromicExtensionCoxeterSystem X).wordProd (rawCoxeterLetter a) =
      SemidirectProduct.inl (FreeGroup.mk [a]) := by
  rcases a with ⟨x, _ | _⟩
  · rw [rawCoxeterLetter_false, (palindromicExtensionCoxeterSystem X).wordProd_cons,
      (palindromicExtensionCoxeterSystem X).wordProd_singleton,
      palindromicExtensionCoxeterSystem_simple, palindromicExtensionCoxeterSystem_simple,
      coxeterGen_none_mul_coxeterGen_some]
    rfl
  · rw [rawCoxeterLetter_true, (palindromicExtensionCoxeterSystem X).wordProd_cons,
      (palindromicExtensionCoxeterSystem X).wordProd_singleton,
      palindromicExtensionCoxeterSystem_simple, palindromicExtensionCoxeterSystem_simple,
      coxeterGen_some_mul_coxeterGen_none]
    rfl

/-- Unreduced Coxeter encoding of a signed word `w : List (X × Bool)` with coset flag `ε : Bool`,
concatenating `rawCoxeterLetter` across `w` and appending `[none]` (`s_0 = t`) when `ε = true`. -/
@[expose]
def rawCoxeterEncode {X : Type*} (ε : Bool) (w : List (X × Bool)) : List (Option X) :=
  (w.map rawCoxeterLetter).flatten ++ if ε then [none] else []

/-- Definitional unfolding of `rawCoxeterEncode`. -/
theorem rawCoxeterEncode_def {X : Type*} (ε : Bool) (w : List (X × Bool)) :
    rawCoxeterEncode ε w = (w.map rawCoxeterLetter).flatten ++ if ε then [none] else [] := by rfl

@[simp, grind =]
theorem length_rawCoxeterEncode {X : Type*} (ε : Bool) (w : List (X × Bool)) :
    (rawCoxeterEncode ε w).length = 2 * w.length + if ε then 1 else 0 := by
  rw [rawCoxeterEncode_def, List.length_append]
  have hflat : (w.map rawCoxeterLetter).flatten.length = 2 * w.length := by
    induction w with
    | nil => simp
    | cons a tl ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, length_rawCoxeterLetter, ih,
        List.length_cons]
      omega
  rw [hflat]
  cases ε <;> simp

private lemma wordProd_flatten_map_rawCoxeterLetter {X : Type*} (w : List (X × Bool)) :
    (palindromicExtensionCoxeterSystem X).wordProd (w.map rawCoxeterLetter).flatten =
      SemidirectProduct.inl (FreeGroup.mk w) := by
  induction w with
  | nil =>
    rw [List.map_nil, List.flatten_nil, (palindromicExtensionCoxeterSystem X).wordProd_nil,
      ← FreeGroup.one_eq_mk, map_one]
  | cons a tl ih =>
    rw [List.map_cons, List.flatten_cons, (palindromicExtensionCoxeterSystem X).wordProd_append,
      wordProd_rawCoxeterLetter, ih, ← map_mul, FreeGroup.mul_mk, List.singleton_append]

/-- The unreduced Coxeter encoding `rawCoxeterEncode ε w` spells `g t^ε` where
`g = FreeGroup.mk w`. -/
@[simp, grind =]
theorem wordProd_rawCoxeterEncode {X : Type*} (ε : Bool) (w : List (X × Bool)) :
    (palindromicExtensionCoxeterSystem X).wordProd (rawCoxeterEncode ε w) =
      SemidirectProduct.inl (FreeGroup.mk w) * parityInvolution ^ (if ε then 1 else 0) := by
  rw [rawCoxeterEncode_def, (palindromicExtensionCoxeterSystem X).wordProd_append,
    wordProd_flatten_map_rawCoxeterLetter]
  cases ε <;> simp

/-- Computable reduced Coxeter encoding `κ_ε(w)` obtained by applying adjacent equal-letter
cancellation (`List.coxeterReduce`) to `rawCoxeterEncode ε w`. -/
@[expose]
def coxeterEncode {X : Type*} [DecidableEq X] (ε : Bool) (w : List (X × Bool)) :
    List (Option X) :=
  (rawCoxeterEncode ε w).coxeterReduce

/-- Definitional unfolding of `coxeterEncode`. -/
theorem coxeterEncode_def {X : Type*} [DecidableEq X] (ε : Bool) (w : List (X × Bool)) :
    coxeterEncode ε w = (rawCoxeterEncode ε w).coxeterReduce := by rfl

/-- `coxeterEncode ε w` is stutter-free (`IsChain (· ≠ ·)`). -/
@[simp]
theorem isChain_ne_coxeterEncode {X : Type*} [DecidableEq X] (ε : Bool) (w : List (X × Bool)) :
    (coxeterEncode ε w).IsChain (· ≠ ·) :=
  List.isChain_ne_coxeterReduce (rawCoxeterEncode ε w)

/-- `coxeterEncode ε w` is a reduced word in `palindromicExtensionCoxeterSystem X`. -/
@[simp]
theorem isReduced_coxeterEncode {X : Type*} [DecidableEq X] (ε : Bool) (w : List (X × Bool)) :
    (palindromicExtensionCoxeterSystem X).IsReduced (coxeterEncode ε w) :=
  ((palindromicExtensionCoxeterSystem X).isReduced_iff_isChain_ne
    (CoxeterMatrix.isUniversal_universal (Option X))).mpr (isChain_ne_coxeterEncode ε w)

/-- `coxeterEncode ε w` spells `FreeGroup.mk w * parityInvolution ^ (if ε then 1 else 0)` in
`PalindromicExtension X`. -/
@[simp, grind =]
theorem wordProd_coxeterEncode {X : Type*} [DecidableEq X] (ε : Bool) (w : List (X × Bool)) :
    (palindromicExtensionCoxeterSystem X).wordProd (coxeterEncode ε w) =
      SemidirectProduct.inl (FreeGroup.mk w) * parityInvolution ^ (if ε then 1 else 0) := by
  rw [coxeterEncode_def, (palindromicExtensionCoxeterSystem X).wordProd_coxeterReduce,
    wordProd_rawCoxeterEncode]

/-- `coxeterEncode ε w` coincides with the canonical reduced universal Coxeter representative of
`FreeGroup.mk w * parityInvolution ^ (if ε then 1 else 0)`. -/
theorem universalWord_inl_mul_parityInvolution_pow {X : Type*} [DecidableEq X]
    (ε : Bool) (w : List (X × Bool)) :
    (palindromicExtensionCoxeterSystem X).universalWord
        (CoxeterMatrix.isUniversal_universal (Option X))
        (SemidirectProduct.inl (FreeGroup.mk w) * parityInvolution ^ (if ε then 1 else 0)) =
      coxeterEncode ε w := by
  rw [← wordProd_rawCoxeterEncode,
    (palindromicExtensionCoxeterSystem X).universalWord_wordProd_eq_coxeterReduce,
    ← coxeterEncode_def]

/-- The reduced Coxeter encoding `coxeterEncode ε w` has length at most
`2 * w.length + if ε then 1 else 0`. -/
theorem length_coxeterEncode_le {X : Type*} [DecidableEq X] (ε : Bool) (w : List (X × Bool)) :
    (coxeterEncode ε w).length ≤ 2 * w.length + if ε then 1 else 0 :=
  (List.length_coxeterReduce_le (rawCoxeterEncode ε w)).trans_eq (length_rawCoxeterEncode ε w)

/-- Uniform upper bound `(coxeterEncode ε w).length ≤ 2 * w.length + 1` for either coset flag
`ε`. -/
theorem length_coxeterEncode_le_succ {X : Type*} [DecidableEq X] (ε : Bool) (w : List (X × Bool)) :
    (coxeterEncode ε w).length ≤ 2 * w.length + 1 :=
  (length_coxeterEncode_le ε w).trans (by cases ε <;> simp)

/-- Concrete Coxeter encoding of the palindrome word `a b⁻¹ a` for distinct basis elements `a ≠ b`:
`(s_a s_0)(s_0 s_b)(s_a s_0)` reduces to `s_a s_b s_a s_0`. -/
theorem coxeterEncode_example_aba {X : Type*} [DecidableEq X] {a b : X} (hab : a ≠ b) :
    coxeterEncode false [(a, true), (b, false), (a, true)] =
      [some a, some b, some a, none] := by
  have hraw : rawCoxeterEncode false [(a, true), (b, false), (a, true)] =
      some a :: none :: none :: [some b, some a, none] := rfl
  have htail_chain : ([some b, some a, none] : List (Option X)).IsChain (· ≠ ·) := by
    simp [hab.symm]
  have hne : (some a : Option X) ≠ some b := Option.some_injective X |>.ne hab
  rw [coxeterEncode_def, hraw, List.coxeterReduce_cons, List.coxeterReduce_cons_cons_self,
    List.coxeterReduce_eq_self_of_isChain_ne htail_chain]
  dsimp only
  exact ite_eq_right hne

end CoxeterEncode

/-! ### 5. Palindrome–reflection bijection, factor converters, and exact length formulas -/

section ReflectionCorrespondence

variable {X : Type*}

/-- Every element in the odd coset `r.right = Multiplicative.ofAdd 1` has the normal form
`SemidirectProduct.inl r.left * parityInvolution`. -/
theorem inl_left_mul_parityInvolution_of_right_eq {r : PalindromicExtension X}
    (hr : r.right = Multiplicative.ofAdd (1 : ZMod 2)) :
    SemidirectProduct.inl r.left * parityInvolution = r := by
  rw [parityInvolution_def, ← hr, SemidirectProduct.inl_left_mul_inr_right]

/-- Every reflection in `PalindromicExtension X` lies in the odd coset
`r.right = Multiplicative.ofAdd 1`. -/
theorem right_of_isReflection {r : PalindromicExtension X}
    (hr : (palindromicExtensionCoxeterSystem X).IsReflection r) :
    r.right = Multiplicative.ofAdd (1 : ZMod 2) := by
  rw [right_eq_ofAdd_reflectionLength,
    (palindromicExtensionCoxeterSystem X).reflectionLength_of_isReflection hr, Nat.cast_one]

/-- An odd-coset element `p t` is a reflection of `PalindromicExtension X` if and only if `p` is a
palindrome in `FreeGroup X`. -/
theorem isReflection_inl_mul_parityInvolution_iff {p : FreeGroup X} :
    (palindromicExtensionCoxeterSystem X).IsReflection
        (SemidirectProduct.inl p * parityInvolution) ↔
      IsPalindrome p := by
  rw [(palindromicExtensionCoxeterSystem X).isReflection_iff_mul_self_eq_one_and_ne_one
    (CoxeterMatrix.isUniversal_universal (Option X)), inl_mul_parityInvolution_mul_self]
  have hne : SemidirectProduct.inl p * parityInvolution ≠ 1 := by
    intro h1
    have hr := congrArg SemidirectProduct.right h1
    rw [right_inl_mul_parityInvolution, SemidirectProduct.one_right] at hr
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hr
  have h1 : (1 : PalindromicExtension X) = SemidirectProduct.inl 1 :=
    (map_one _).symm
  rw [and_iff_left hne, h1, SemidirectProduct.inl_inj,
    isPalindrome_iff_palindromicAut_eq_inv]
  exact ⟨fun h ↦ eq_inv_of_mul_eq_one_right h, fun h ↦ by rw [h, mul_inv_cancel]⟩

/-- The free-group component `r.left` of any reflection `r` in `PalindromicExtension X` is a
palindrome. -/
theorem isPalindrome_left_of_isReflection {r : PalindromicExtension X}
    (hr : (palindromicExtensionCoxeterSystem X).IsReflection r) :
    IsPalindrome r.left :=
  isReflection_inl_mul_parityInvolution_iff.mp <| by
    rwa [inl_left_mul_parityInvolution_of_right_eq (right_of_isReflection hr)]

/-- An element `r : PalindromicExtension X` is a reflection if and only if `r = p t` for some
palindrome `p : FreeGroup X`. -/
theorem isReflection_iff_exists_isPalindrome {r : PalindromicExtension X} :
    (palindromicExtensionCoxeterSystem X).IsReflection r ↔
      ∃ p : FreeGroup X, IsPalindrome p ∧ r = SemidirectProduct.inl p * parityInvolution :=
  ⟨fun hr ↦ ⟨r.left, isPalindrome_left_of_isReflection hr,
    (inl_left_mul_parityInvolution_of_right_eq (right_of_isReflection hr)).symm⟩,
   by rintro ⟨p, hp, rfl⟩; exact isReflection_inl_mul_parityInvolution_iff.mpr hp⟩

/-- Computable bijection `p ↦ p t` (with inverse `r ↦ r.left`) from the subtype of palindromes in
`FreeGroup X` (including `1`) onto the subtype of reflections in `PalindromicExtension X`. -/
@[expose]
def palindromeReflectionEquiv (X : Type*) :
    {p : FreeGroup X // IsPalindrome p} ≃
      {r : PalindromicExtension X // (palindromicExtensionCoxeterSystem X).IsReflection r} where
  toFun p := ⟨SemidirectProduct.inl p.1 * parityInvolution,
    isReflection_inl_mul_parityInvolution_iff.mpr p.2⟩
  invFun r := ⟨r.1.left, isPalindrome_left_of_isReflection r.2⟩
  left_inv p := Subtype.ext (left_inl_mul_parityInvolution p.1)
  right_inv r := Subtype.ext (inl_left_mul_parityInvolution_of_right_eq (right_of_isReflection r.2))

@[simp, grind =]
theorem palindromeReflectionEquiv_apply_coe
    (p : {p : FreeGroup X // IsPalindrome p}) :
    ((palindromeReflectionEquiv X p :
        {r : PalindromicExtension X // (palindromicExtensionCoxeterSystem X).IsReflection r}) :
      PalindromicExtension X) =
      SemidirectProduct.inl p.1 * parityInvolution := rfl

@[simp, grind =]
theorem palindromeReflectionEquiv_symm_apply_coe
    (r : {r : PalindromicExtension X // (palindromicExtensionCoxeterSystem X).IsReflection r}) :
    ((palindromeReflectionEquiv X).symm r : FreeGroup X) = r.1.left := rfl

/-- Computable converter turning a list of free-group elements `[p₁, p₂, p₃, p₄, ...]` into the
odd-coset factor list `[p₁ t, θ(p₂) t, p₃ t, θ(p₄) t, ...]`, mapping palindrome lists to
reflection lists with the same product up to `t^{|L| mod 2}`. -/
@[expose]
def palindromesToReflections (L : List (FreeGroup X)) : List (PalindromicExtension X) :=
  L.mapIdx fun i p ↦
    SemidirectProduct.inl (if i % 2 = 0 then p else palindromicAut X p) * parityInvolution

/-- Definitional unfolding of `palindromesToReflections`. -/
theorem palindromesToReflections_def (L : List (FreeGroup X)) :
    palindromesToReflections L =
      L.mapIdx fun i p ↦
        SemidirectProduct.inl (if i % 2 = 0 then p else palindromicAut X p) * parityInvolution :=
  by rfl

@[simp, grind =]
theorem palindromesToReflections_nil :
    palindromesToReflections ([] : List (FreeGroup X)) = [] := rfl

@[simp, grind =]
theorem length_palindromesToReflections (L : List (FreeGroup X)) :
    (palindromesToReflections L).length = L.length := by
  simp [palindromesToReflections_def]

/-- If every entry of `L` is a palindrome in `FreeGroup X`, then every entry of
`palindromesToReflections L` is a reflection in `PalindromicExtension X`. -/
theorem isReflection_of_mem_palindromesToReflections {L : List (FreeGroup X)}
    (hL : ∀ p ∈ L, IsPalindrome p) :
    ∀ r ∈ palindromesToReflections L, (palindromicExtensionCoxeterSystem X).IsReflection r := by
  intro r hr
  rw [palindromesToReflections_def, List.mem_iff_getElem] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  rw [List.length_mapIdx] at hi
  rw [List.getElem_mapIdx, isReflection_inl_mul_parityInvolution_iff]
  split_ifs
  · exact hL L[i] (List.getElem_mem hi)
  · exact isPalindrome_palindromicAut_iff.mpr (hL L[i] (List.getElem_mem hi))

/-- Product identity for `palindromesToReflections`:
`(palindromesToReflections L).prod = L.prod * t^{|L| mod 2}`. -/
@[simp, grind =]
theorem prod_palindromesToReflections (L : List (FreeGroup X)) :
    (palindromesToReflections L).prod =
      SemidirectProduct.inl L.prod * parityInvolution ^ (L.length % 2) := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L p ih =>
    have happ : palindromesToReflections (L ++ [p]) =
        palindromesToReflections L ++
          [SemidirectProduct.inl (if L.length % 2 = 0 then p else palindromicAut X p) *
            parityInvolution] := by
      simp [palindromesToReflections_def, List.mapIdx_append]
    rw [happ, List.prod_append, ih, List.prod_singleton, List.prod_append, List.prod_singleton,
      List.length_append, List.length_singleton]
    rcases Nat.mod_two_eq_zero_or_one L.length with heven | hodd
    · have hmod : (L.length + 1) % 2 = 1 := by omega
      rw [heven, hmod]
      simp only [↓reduceIte, pow_zero, mul_one, pow_one, ← mul_assoc, ← map_mul]
    · have hmod : (L.length + 1) % 2 = 0 := by omega
      rw [hodd, hmod]
      simp only [one_ne_zero, ↓reduceIte, pow_one, pow_zero, mul_one]
      calc
        (SemidirectProduct.inl L.prod * parityInvolution) *
            (SemidirectProduct.inl (palindromicAut X p) * parityInvolution)
          = SemidirectProduct.inl L.prod *
              (parityInvolution * SemidirectProduct.inl (palindromicAut X p) * parityInvolution) :=
            by group
        _ = SemidirectProduct.inl L.prod * SemidirectProduct.inl p := by
          rw [parityInvolution_conj_inl, palindromicAut_apply_palindromicAut]
        _ = SemidirectProduct.inl (L.prod * p) := (map_mul _ _ _).symm

/-- Computable converter turning a list `R = [r₁, r₂, r₃, r₄, ...]` in `PalindromicExtension X`
into `[r₁.left, θ(r₂.left), r₃.left, θ(r₄.left), ...]` in `FreeGroup X`, mapping reflection lists
to palindrome lists. -/
@[expose]
def reflectionsToPalindromes (R : List (PalindromicExtension X)) : List (FreeGroup X) :=
  R.mapIdx fun i r ↦ if i % 2 = 0 then r.left else palindromicAut X r.left

/-- Definitional unfolding of `reflectionsToPalindromes`. -/
theorem reflectionsToPalindromes_def (R : List (PalindromicExtension X)) :
    reflectionsToPalindromes R =
      R.mapIdx fun i r ↦ if i % 2 = 0 then r.left else palindromicAut X r.left := by rfl

@[simp, grind =]
theorem reflectionsToPalindromes_nil :
    reflectionsToPalindromes ([] : List (PalindromicExtension X)) = [] := rfl

@[simp, grind =]
theorem length_reflectionsToPalindromes (R : List (PalindromicExtension X)) :
    (reflectionsToPalindromes R).length = R.length := by
  simp [reflectionsToPalindromes_def]

@[simp]
theorem reflectionsToPalindromes_palindromesToReflections (L : List (FreeGroup X)) :
    reflectionsToPalindromes (palindromesToReflections L) = L := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [palindromesToReflections_def, reflectionsToPalindromes_def, List.getElem_mapIdx,
    left_inl_mul_parityInvolution]
  split_ifs
  · rfl
  · exact palindromicAut_apply_palindromicAut L[i]

/-- If every entry of `R` is a reflection in `PalindromicExtension X`, then every entry of
`reflectionsToPalindromes R` is a palindrome in `FreeGroup X`. -/
theorem isPalindrome_of_mem_reflectionsToPalindromes {R : List (PalindromicExtension X)}
    (hR : ∀ r ∈ R, (palindromicExtensionCoxeterSystem X).IsReflection r) :
    ∀ p ∈ reflectionsToPalindromes R, IsPalindrome p := by
  intro p hp
  rw [reflectionsToPalindromes_def, List.mem_iff_getElem] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.length_mapIdx] at hi
  rw [List.getElem_mapIdx]
  have hpal : IsPalindrome R[i].left :=
    isPalindrome_left_of_isReflection (hR R[i] (List.getElem_mem hi))
  split_ifs
  · exact hpal
  · exact isPalindrome_palindromicAut_iff.mpr hpal

/-- Product identity for `reflectionsToPalindromes` on any list `R` of odd-coset elements:
`(reflectionsToPalindromes R).prod * t^{|R| mod 2} = R.prod`. -/
theorem inl_prod_reflectionsToPalindromes_mul_parityInvolution_pow
    {R : List (PalindromicExtension X)}
    (hR : ∀ r ∈ R, r.right = Multiplicative.ofAdd (1 : ZMod 2)) :
    SemidirectProduct.inl (reflectionsToPalindromes R).prod *
        parityInvolution ^ (R.length % 2) =
      R.prod := by
  induction R using List.reverseRecOn with
  | nil => simp
  | append_singleton R r ih =>
    have hR_init : ∀ x ∈ R, x.right = Multiplicative.ofAdd (1 : ZMod 2) :=
      fun x hx ↦ hR x (List.mem_append_left [r] hx)
    have hr : SemidirectProduct.inl r.left * parityInvolution = r :=
      inl_left_mul_parityInvolution_of_right_eq (hR r (by simp))
    have happ : reflectionsToPalindromes (R ++ [r]) =
        reflectionsToPalindromes R ++
          [if R.length % 2 = 0 then r.left else palindromicAut X r.left] := by
      simp [reflectionsToPalindromes_def, List.mapIdx_append]
    rw [happ, List.prod_append, List.prod_singleton, List.prod_append, List.prod_singleton,
      List.length_append, List.length_singleton, ← ih hR_init]
    rcases Nat.mod_two_eq_zero_or_one R.length with heven | hodd
    · have hmod : (R.length + 1) % 2 = 1 := by omega
      rw [heven, hmod]
      simp only [↓reduceIte, pow_one, pow_zero, mul_one, map_mul, mul_assoc, hr]
    · have hmod : (R.length + 1) % 2 = 0 := by omega
      rw [hodd, hmod]
      simp only [one_ne_zero, ↓reduceIte, pow_zero, mul_one, pow_one, map_mul]
      rw [← parityInvolution_conj_inl r.left]
      calc
        SemidirectProduct.inl (reflectionsToPalindromes R).prod *
            (parityInvolution * SemidirectProduct.inl r.left * parityInvolution)
          = (SemidirectProduct.inl (reflectionsToPalindromes R).prod * parityInvolution) *
              (SemidirectProduct.inl r.left * parityInvolution) := by group
        _ = (SemidirectProduct.inl (reflectionsToPalindromes R).prod * parityInvolution) * r := by
          rw [hr]

/-- If every entry of `R` lies in the odd coset and `R.prod = g * t^{|R| mod 2}`, then
`(reflectionsToPalindromes R).prod = g`. -/
theorem prod_reflectionsToPalindromes_eq {R : List (PalindromicExtension X)} {g : FreeGroup X}
    (hR : ∀ r ∈ R, r.right = Multiplicative.ofAdd (1 : ZMod 2))
    (hprod : R.prod = SemidirectProduct.inl g * parityInvolution ^ (R.length % 2)) :
    (reflectionsToPalindromes R).prod = g := by
  have heq := (inl_prod_reflectionsToPalindromes_mul_parityInvolution_pow hR).trans hprod
  exact SemidirectProduct.inl_injective (mul_right_cancel heq)

/-- Specialization of `prod_reflectionsToPalindromes_eq` to lists of reflections: if every `r ∈ R`
is a reflection and `R.prod = g * t^{|R| mod 2}`, then `(reflectionsToPalindromes R).prod = g`. -/
theorem prod_reflectionsToPalindromes_of_isReflection
    {R : List (PalindromicExtension X)} {g : FreeGroup X}
    (hR : ∀ r ∈ R, (palindromicExtensionCoxeterSystem X).IsReflection r)
    (hprod : R.prod = SemidirectProduct.inl g * parityInvolution ^ (R.length % 2)) :
    (reflectionsToPalindromes R).prod = g :=
  prod_reflectionsToPalindromes_eq (fun r hr ↦ right_of_isReflection (hR r hr)) hprod

private lemma reflectionLength_le_of_list_prod {R : List (PalindromicExtension X)}
    {w : PalindromicExtension X}
    (hR : ∀ r ∈ R, (palindromicExtensionCoxeterSystem X).IsReflection r)
    (hprod : R.prod = w) :
    (palindromicExtensionCoxeterSystem X).reflectionLength w ≤ R.length := by
  refine (palindromicExtensionCoxeterSystem X).reflectionLength_le_of_monodromyProd_eq
    (t := fun i : Fin R.length ↦ R[i.1])
    ((palindromicExtensionCoxeterSystem X).isReflectionTuple_iff.mpr
      fun i ↦ hR R[i.1] (List.getElem_mem i.isLt)) ?_
  rw [PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd_def]
  have hfn : (List.ofFn fun i : Fin R.length ↦ R[i.1]) = R := List.ofFn_getElem
  rw [hfn, hprod]

private lemma exists_list_isReflection_prod (w : PalindromicExtension X) :
    ∃ R : List (PalindromicExtension X),
      R.length = (palindromicExtensionCoxeterSystem X).reflectionLength w ∧
        (∀ r ∈ R, (palindromicExtensionCoxeterSystem X).IsReflection r) ∧
        R.prod = w := by
  obtain ⟨t, ht_red⟩ :=
    (palindromicExtensionCoxeterSystem X).exists_isReducedReflectionTuple w
  rw [CoxeterSystem.isReducedReflectionTuple_iff, CoxeterSystem.isReflectionTuple_iff] at ht_red
  obtain ⟨ht, hprod, -⟩ := ht_red
  refine ⟨List.ofFn t, List.length_ofFn, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact ht i
  · rwa [← PaperLib.GroupTheory.Braid.HurwitzAction.monodromyProd_def]

/-- Parity-tracked equivalence between palindromic length in `FreeGroup X` and reflection length in
`PalindromicExtension X`: for every `g : FreeGroup X` and `k : ℕ`,
`\mathrm{pl}(g) \le k` holds if and only if `\ell_T(g t^{k \bmod 2}) \le k`. -/
theorem palindromicLength_le_iff_reflectionLength_le (g : FreeGroup X) (k : ℕ) :
    palindromicLength g ≤ k ↔
      (palindromicExtensionCoxeterSystem X).reflectionLength
        (SemidirectProduct.inl g * parityInvolution ^ (k % 2)) ≤ k := by
  rw [palindromicLength_le_iff]
  refine ⟨fun ⟨L, hlen, hall, hprod⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hlenR : (palindromesToReflections L).length = k :=
      (length_palindromesToReflections L).trans hlen
    refine (reflectionLength_le_of_list_prod (isReflection_of_mem_palindromesToReflections hall)
      ?_).trans_eq hlenR
    rw [prod_palindromesToReflections, hprod, hlen]
  · set w := SemidirectProduct.inl g * parityInvolution ^ (k % 2)
    obtain ⟨R₀, hlen₀, hall₀, hprod₀⟩ := exists_list_isReflection_prod w
    have hmod : R₀.length % 2 = k % 2 := by
      rw [hlen₀]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have heven : Even ((palindromicExtensionCoxeterSystem X).reflectionLength w) := by
          simpa [w, hk0] using even_reflectionLength_inl g
        rw [hk0, Nat.even_iff.mp heven]
      · have hodd : Odd ((palindromicExtensionCoxeterSystem X).reflectionLength w) := by
          simpa [w, hk1] using odd_reflectionLength_inl_mul_parityInvolution g
        rw [hk1, Nat.odd_iff.mp hodd]
    have hlen_le : R₀.length ≤ k := hlen₀.trans_le hle
    let q := (k - R₀.length) / 2
    let R := R₀ ++ List.replicate (2 * q) parityInvolution
    have hR_len : R.length = k := by
      rw [List.length_append, List.length_replicate]
      omega
    have hR_refl : ∀ r ∈ R, (palindromicExtensionCoxeterSystem X).IsReflection r := by
      intro r hr
      rcases List.mem_append.mp hr with hr₀ | hr_pad
      · exact hall₀ r hr₀
      · rw [List.eq_of_mem_replicate hr_pad, ← coxeterGen_none,
          ← palindromicExtensionCoxeterSystem_simple]
        exact (palindromicExtensionCoxeterSystem X).isReflection_simple none
    have hR_prod : R.prod = SemidirectProduct.inl g * parityInvolution ^ (R.length % 2) := by
      rw [hR_len, List.prod_append, List.prod_replicate, pow_mul, parityInvolution_sq, one_pow,
        mul_one, hprod₀]
    exact ⟨reflectionsToPalindromes R, (length_reflectionsToPalindromes R).trans hR_len,
      isPalindrome_of_mem_reflectionsToPalindromes hR_refl,
      prod_reflectionsToPalindromes_of_isReflection hR_refl hR_prod⟩

/-- Exact palindromic-length formula: for every `g : FreeGroup X`,
`\mathrm{pl}(g) = \min\{\ell_T(g), \ell_T(g t)\}`. -/
theorem palindromicLength_eq_min_reflectionLength (g : FreeGroup X) :
    palindromicLength g =
      min ((palindromicExtensionCoxeterSystem X).reflectionLength (SemidirectProduct.inl g))
        ((palindromicExtensionCoxeterSystem X).reflectionLength
          (SemidirectProduct.inl g * parityInvolution)) := by
  set k₀ := (palindromicExtensionCoxeterSystem X).reflectionLength (SemidirectProduct.inl g)
  set k₁ := (palindromicExtensionCoxeterSystem X).reflectionLength
    (SemidirectProduct.inl g * parityInvolution)
  refine le_antisymm (le_min ?_ ?_) ?_
  · have hk₀ : k₀ % 2 = 0 := Nat.even_iff.mp (even_reflectionLength_inl g)
    exact (palindromicLength_le_iff_reflectionLength_le g k₀).mpr (by simp [hk₀, k₀])
  · have hk₁ : k₁ % 2 = 1 := Nat.odd_iff.mp (odd_reflectionLength_inl_mul_parityInvolution g)
    exact (palindromicLength_le_iff_reflectionLength_le g k₁).mpr (by simp [hk₁, k₁])
  · have h := (palindromicLength_le_iff_reflectionLength_le g (palindromicLength g)).mp le_rfl
    rcases Nat.mod_two_eq_zero_or_one (palindromicLength g) with h0 | h1
    · rw [h0, pow_zero, mul_one] at h
      exact (min_le_left k₀ k₁).trans h
    · rw [h1, pow_one] at h
      exact (min_le_right k₀ k₁).trans h

end ReflectionCorrespondence

/-! ### 6. Concrete reversal-versus-inversion, palindrome, and non-palindrome examples -/

section Examples

/-- Reversal versus formal inversion on the three-letter signed word `a b⁻¹ c`: reversal reverses
letter order without flipping signs (`c b⁻¹ a`), whereas `FreeGroup.invRev` reverses letter order
and negates every sign (`c⁻¹ b a⁻¹`). -/
theorem reverse_and_invRev_example_abc {X : Type*} (a b c : X) :
    ([(a, true), (b, false), (c, true)] : List (X × Bool)).reverse =
      [(c, true), (b, false), (a, true)] ∧
    FreeGroup.invRev ([(a, true), (b, false), (c, true)] : List (X × Bool)) =
      [(c, false), (b, true), (a, false)] :=
  ⟨rfl, rfl⟩

/-- For any basis elements `a, b : X`, the word `a b⁻¹ a` represents a palindrome in
`FreeGroup X`. -/
theorem isPalindrome_example_aba {X : Type*} (a b : X) :
    IsPalindrome (FreeGroup.mk [(a, true), (b, false), (a, true)]) :=
  isPalindrome_mk_of_reverse_eq rfl

/-- For distinct basis elements `a ≠ b`, the word `a b⁻¹ a⁻¹` is freely reduced yet not equal to
its own reversal, hence does not represent a palindrome in `FreeGroup X`. -/
theorem not_isPalindrome_example_aba_inv {X : Type*} {a b : X} (hab : a ≠ b) :
    ¬ IsPalindrome (FreeGroup.mk [(a, true), (b, false), (a, false)]) := by
  classical
  have hred : FreeGroup.IsReduced [(a, true), (b, false), (a, false)] := by
    simp [FreeGroup.isReduced_cons_cons, hab, hab.symm]
  rw [isPalindrome_iff_toWord_reverse, FreeGroup.toWord_mk, hred.reduce_eq]
  simp

/-- For distinct basis elements `a ≠ b`, `a b⁻¹ a⁻¹ = (a b⁻¹ a) * (a⁻²)` has exact palindromic
length `2`. -/
theorem palindromicLength_example_aba_inv {X : Type*} {a b : X} (hab : a ≠ b) :
    palindromicLength (FreeGroup.mk [(a, true), (b, false), (a, false)]) = 2 := by
  set g := FreeGroup.mk [(a, true), (b, false), (a, false)]
  have hle : palindromicLength g ≤ 2 := by
    refine palindromicLength_le_of_isPalindromeProd
      ⟨[FreeGroup.mk [(a, true), (b, false), (a, true)], FreeGroup.mk [(a, false), (a, false)]],
        rfl, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact isPalindrome_example_aba a b
      · exact isPalindrome_mk_of_reverse_eq rfl
    · simp only [List.prod_cons, List.prod_nil, mul_one, FreeGroup.mul_mk, g]
      exact Quot.sound (by
        simpa using FreeGroup.Red.Step.not (L₁ := [(a, true), (b, false)]) (L₂ := [(a, false)])
          (x := a) (b := true))
  have hnot_g : ¬ IsPalindrome g := not_isPalindrome_example_aba_inv hab
  have hne0 : palindromicLength g ≠ 0 := fun h0 ↦
    hnot_g ((palindromicLength_eq_zero_iff.mp h0).symm ▸ isPalindrome_one)
  have hne1 : palindromicLength g ≠ 1 := fun h1 ↦
    hnot_g (palindromicLength_eq_one_iff.mp h1).1
  omega

end Examples

end Papers.arxiv_2609_17027
