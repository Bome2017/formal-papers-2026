module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Xiao, "Schanuel Integration and
   Euler Characteristic of Semi-algebraic Sets", arXiv:2607.07180,
   https://arxiv.org/abs/2607.07180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2607_07180.OneDimIntegral

import Mathlib.LinearAlgebra.StdBasis

/-!
# Iterated Schanuel Integration and Ordered-Basis Schanuel--Euler Characteristic

Formalization of iterated standard-basis Schanuel integration, block-splitting (`Fin.append`),
ordered-basis Schanuel integrals, linearity, and the basis-independent Schanuel--Euler
characteristic (`arXiv:2607.07180`, Section 2, lines 158--242).

## Main declarations

- **Iterated**: `stepIntegral`, `IsStdIntegrable`, `stdIntegral`, `iteratedSlice`,
  `isStdIntegrable_iff_forall_iteratedSlice`, `IsStdIntegrable.add`, `IsStdIntegrable.const_mul`,
  `stdIntegral_add`, `stdIntegral_const_mul`, `isStdIntegrable_append_iff`,
  `stdIntegral_append_eq`.
- **Ordered bases & characteristic**: `basisEquivFunSymm_single`, `IsIntegrableWrt`,
  `integralWrt`, `IsIntegrable`, `eulerCharFun`, `schanuelEulerChar`,
  `integralWrt_eq_eulerCharFun_of_isIntegrable`, `schanuelEulerChar_empty`,
  `schanuelEulerChar_univ`, `schanuelEulerChar_singleton`.

## Source correspondence

`Euler_Characteristic_of_Semi_Algebraic_Sets.tex` (Section 2,
lines 158--242): Definitions 2.2, 2.4, 2.5, and Proposition 2.3.

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2607_07180

/-! ### Section 2: Iterated Schanuel Integration and Linearity -/

section IteratedStandard
/-- One step of Schanuel integration over the last coordinate of `Fin (n + 1) → ℝ`. -/
noncomputable def stepIntegral {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  integral1D (fun t ↦ f (Fin.snoc x t))
theorem stepIntegral_def {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) :
    stepIntegral f = fun x ↦ integral1D (fun t ↦ f (Fin.snoc x t)) := rfl
@[simp] theorem stepIntegral_apply {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (x : Fin n → ℝ) :
    stepIntegral f x = integral1D (fun t ↦ f (Fin.snoc x t)) := rfl
/-- Iterated Schanuel integrability with respect to the standard ordered basis `(e_n, …, e_1)`. -/
def IsStdIntegrable : ∀ {n : ℕ}, ((Fin n → ℝ) → ℝ) → Prop
  | 0, _ => True
  | _ + 1, f => (∀ x, IsIntegrable1D (fun t ↦ f (Fin.snoc x t))) ∧ IsStdIntegrable (stepIntegral f)
/-- Iterated Schanuel integral with respect to the standard ordered basis `(e_n, …, e_1)`. -/
noncomputable def stdIntegral : ∀ {n : ℕ}, ((Fin n → ℝ) → ℝ) → ℝ
  | 0, f => f 0
  | _ + 1, f => stdIntegral (stepIntegral f)
@[simp] theorem isStdIntegrable_zero (f : (Fin 0 → ℝ) → ℝ) : IsStdIntegrable f := trivial
@[simp] theorem isStdIntegrable_succ {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) : IsStdIntegrable f ↔
    (∀ x : Fin n → ℝ, IsIntegrable1D (fun t ↦ f (Fin.snoc x t))) ∧
      IsStdIntegrable (stepIntegral f) := Iff.rfl
@[simp] theorem stdIntegral_zero (f : (Fin 0 → ℝ) → ℝ) : stdIntegral f = f 0 := rfl
@[simp] theorem stdIntegral_succ {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) :
    stdIntegral f = stdIntegral (stepIntegral f) := rfl
/-- In dimension `1`, `IsStdIntegrable` reduces to 1D Schanuel integrability. -/
theorem isStdIntegrable_fin_one_iff (f : (Fin 1 → ℝ) → ℝ) :
    IsStdIntegrable f ↔ IsIntegrable1D (fun t ↦ f (fun _ ↦ t)) := by
  simp only [isStdIntegrable_succ, isStdIntegrable_zero, and_true]
  exact ⟨fun h ↦ by simpa [Fin.snoc_zero] using h 0,
    fun h x ↦ by rw [Subsingleton.elim x 0]; simpa [Fin.snoc_zero] using h⟩
/-- In dimension `1`, `stdIntegral` reduces to `integral1D`. -/
theorem stdIntegral_fin_one (f : (Fin 1 → ℝ) → ℝ) :
    stdIntegral f = integral1D (fun t ↦ f (fun _ ↦ t)) := by simp [Fin.snoc_zero]
/-- Recursive partial iterated integral `I_k^f : ℝ^k → ℝ` for `k ≤ n`. -/
noncomputable def iteratedSlice :
    ∀ {n : ℕ} (k : ℕ), k ≤ n → ((Fin n → ℝ) → ℝ) → (Fin k → ℝ) → ℝ
  | 0, 0, _, f => f
  | n + 1, k, hk, f =>
    if h : k = n + 1 then h ▸ f
    else iteratedSlice k (Nat.lt_succ_iff.mp (lt_of_le_of_ne hk h)) (stepIntegral f)
/-- `I_n^f = f`. -/
@[simp] theorem iteratedSlice_self {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    iteratedSlice n le_rfl f = f := by cases n <;> simp [iteratedSlice]
private lemma iteratedSlice_lt {n k : ℕ} (hk : k ≤ n) (f : (Fin (n + 1) → ℝ) → ℝ) :
    iteratedSlice k (Nat.le_succ_of_le hk) f = iteratedSlice k hk (stepIntegral f) := by
  simp [iteratedSlice, Nat.ne_of_lt (Nat.lt_succ_of_le hk)]
/-- Recursive step `I_k^f(a) = ∫_ε I_{k+1}^f(a, t) dt` for `k + 1 ≤ n`. -/
theorem iteratedSlice_step {n k : ℕ} (hk : k + 1 ≤ n) (f : (Fin n → ℝ) → ℝ) (x : Fin k → ℝ) :
    iteratedSlice k (Nat.le_of_succ_le hk) f x =
      integral1D (fun t ↦ iteratedSlice (k + 1) hk f (Fin.snoc x t)) := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k = m
    · subst hkm; rw [iteratedSlice_lt le_rfl, iteratedSlice_self, iteratedSlice_self]; rfl
    · have hk' : k + 1 ≤ m := by omega
      rw [iteratedSlice_lt (Nat.le_of_succ_le hk'), iteratedSlice_lt hk']; exact ih hk' _ x
/-- At level `0`, `iteratedSlice` evaluates to `stdIntegral f`. -/
theorem iteratedSlice_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    iteratedSlice 0 (Nat.zero_le n) f 0 = stdIntegral f := by
  induction n with
  | zero => simp
  | succ m ih => rw [iteratedSlice_lt (Nat.zero_le m), stdIntegral_succ]; exact ih (stepIntegral f)
/-- `IsStdIntegrable` holds iff every 1D fiber of every intermediate slice `I_{k+1}^f` is
1D Schanuel integrable. -/
theorem isStdIntegrable_iff_forall_iteratedSlice {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    IsStdIntegrable f ↔ ∀ (k : ℕ) (hk : k + 1 ≤ n) (x : Fin k → ℝ),
      IsIntegrable1D (fun t ↦ iteratedSlice (k + 1) hk f (Fin.snoc x t)) := by
  induction n with
  | zero => simp only [isStdIntegrable_zero, true_iff]; intro k hk; omega
  | succ m ih =>
    rw [isStdIntegrable_succ, ih (stepIntegral f)]
    refine ⟨?_, fun hall ↦ ⟨fun x ↦ by simpa [iteratedSlice_self] using hall m le_rfl x,
      fun k hk x ↦ by rw [← iteratedSlice_lt hk]; exact hall k (Nat.le_succ_of_le hk) x⟩⟩
    rintro ⟨hhead, htail⟩ k hk x; by_cases hkm : k = m
    · subst hkm; simpa [iteratedSlice_self] using hhead x
    · have hk' : k + 1 ≤ m := by omega
      rw [iteratedSlice_lt hk']; exact htail k hk' x
/-- Constant functions are standard-basis Schanuel integrable in every dimension. -/
theorem isStdIntegrable_const {n : ℕ} (c : ℝ) : IsStdIntegrable (fun _ : Fin n → ℝ ↦ c) := by
  induction n generalizing c with
  | zero => simp
  | succ m ih => exact ⟨fun _ ↦ IsIntegrable1D.const c, by simpa [stepIntegral_def] using ih (-c)⟩
/-- The iterated Schanuel integral of a constant `c` on `ℝ^n` is `(-1)^n * c`. -/
@[simp] theorem stdIntegral_const {n : ℕ} (c : ℝ) :
    stdIntegral (fun _ : Fin n → ℝ ↦ c) = (-1 : ℝ) ^ n * c := by
  induction n generalizing c with
  | zero => simp
  | succ m ih =>
    rw [stdIntegral_succ, show stepIntegral (fun _ : Fin (m + 1) → ℝ ↦ c) = fun _ ↦ -c from
      funext fun _ ↦ by simp [stepIntegral_apply], ih (-c), pow_succ]; ring
/-- The zero function is standard-basis Schanuel integrable in every dimension. -/
@[simp] theorem isStdIntegrable_zero_fun (n : ℕ) : IsStdIntegrable (0 : (Fin n → ℝ) → ℝ) :=
  isStdIntegrable_const 0
/-- The iterated Schanuel integral of `0` is `0`. -/
@[simp, grind =] theorem stdIntegral_zero_fun (n : ℕ) : stdIntegral (0 : (Fin n → ℝ) → ℝ) = 0 := by
  rw [show (0 : (Fin n → ℝ) → ℝ) = fun _ ↦ 0 from rfl, stdIntegral_const, mul_zero]
/-- Sum of two standard-basis Schanuel integrable functions is standard-basis integrable. -/
theorem IsStdIntegrable.add {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsStdIntegrable f) (hg : IsStdIntegrable g) : IsStdIntegrable (fun x ↦ f x + g x) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [isStdIntegrable_succ] at hf hg ⊢
    rw [show stepIntegral (fun y ↦ f y + g y) = fun x ↦ stepIntegral f x + stepIntegral g x from
      funext fun x ↦ integral1D_add (hf.1 x) (hg.1 x)]
    exact ⟨fun x ↦ (hf.1 x).add (hg.1 x), ih hf.2 hg.2⟩
/-- Additivity of the iterated standard-basis Schanuel integral. -/
theorem stdIntegral_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsStdIntegrable f) (hg : IsStdIntegrable g) :
    stdIntegral (fun x ↦ f x + g x) = stdIntegral f + stdIntegral g := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [isStdIntegrable_succ] at hf hg; rw [stdIntegral_succ, stdIntegral_succ, stdIntegral_succ,
      show stepIntegral (fun y ↦ f y + g y) = fun x ↦ stepIntegral f x + stepIntegral g x from
        funext fun x ↦ integral1D_add (hf.1 x) (hg.1 x)]
    exact ih hf.2 hg.2
/-- Scalar multiple of a standard-basis Schanuel integrable function is integrable. -/
theorem IsStdIntegrable.const_mul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : IsStdIntegrable f) :
    IsStdIntegrable (fun x ↦ c * f x) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [isStdIntegrable_succ] at hf ⊢; rw [show stepIntegral (fun y ↦ c * f y) =
      fun x ↦ c * stepIntegral f x from funext fun x ↦ integral1D_const_mul c (hf.1 x)]
    exact ⟨fun x ↦ (hf.1 x).const_mul c, ih hf.2⟩
/-- Homogeneity of the iterated standard-basis Schanuel integral. -/
theorem stdIntegral_const_mul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : IsStdIntegrable f) :
    stdIntegral (fun x ↦ c * f x) = c * stdIntegral f := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [isStdIntegrable_succ] at hf; rw [stdIntegral_succ, stdIntegral_succ, show stepIntegral
      (fun y ↦ c * f y) = fun x ↦ c * stepIntegral f x from
      funext fun x ↦ integral1D_const_mul c (hf.1 x)]
    exact ih hf.2
/-- Negation preserves standard-basis Schanuel integrability. -/
theorem IsStdIntegrable.neg {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsStdIntegrable f) :
    IsStdIntegrable (fun x ↦ -f x) := by simpa using hf.const_mul (-1)
/-- Negation pulls out of the iterated standard-basis Schanuel integral. -/
theorem stdIntegral_neg {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsStdIntegrable f) :
    stdIntegral (fun x ↦ -f x) = -stdIntegral f := by simpa using stdIntegral_const_mul (-1) hf
/-- Difference of two standard-basis Schanuel integrable functions is integrable. -/
theorem IsStdIntegrable.sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsStdIntegrable f) (hg : IsStdIntegrable g) :
    IsStdIntegrable (fun x ↦ f x - g x) := by simpa [sub_eq_add_neg] using hf.add hg.neg
/-- Additivity of the iterated standard-basis Schanuel integral for differences. -/
theorem stdIntegral_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsStdIntegrable f) (hg : IsStdIntegrable g) :
    stdIntegral (fun x ↦ f x - g x) = stdIntegral f - stdIntegral g := by
  simpa [sub_eq_add_neg] using (stdIntegral_add hf hg.neg).trans (by rw [stdIntegral_neg hg])
/-- Finite sum of standard-basis Schanuel integrable functions is standard-basis integrable. -/
theorem isStdIntegrable_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin n → ℝ) → ℝ) (hF : ∀ i ∈ s, IsStdIntegrable (F i)) :
    IsStdIntegrable (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isStdIntegrable_const 0
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
/-- Linearity of the iterated standard-basis Schanuel integral over finite sums. -/
theorem stdIntegral_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin n → ℝ) → ℝ) (hF : ∀ i ∈ s, IsStdIntegrable (F i)) :
    stdIntegral (fun x ↦ ∑ i ∈ s, F i x) = ∑ i ∈ s, stdIntegral (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha, stdIntegral_add (hF a (Finset.mem_insert_self a s))
      (isStdIntegrable_finset_sum s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
/-! #### Block-Splitting / Append API -/
private lemma append_fin_zero {n : ℕ} (x : Fin n → ℝ) (y : Fin 0 → ℝ) : Fin.append x y = x :=
  funext fun i ↦ Fin.append_left x y i
private lemma eq_append_castAdd_natAdd {n m : ℕ} (z : Fin (n + m) → ℝ) :
    z = Fin.append (z ∘ Fin.castAdd m) (z ∘ Fin.natAdd n) := by
  ext i; exact Fin.addCases
    (fun l ↦ by rw [Fin.append_left]; rfl) (fun r ↦ by rw [Fin.append_right]; rfl) i
private lemma stepIntegral_append {n m : ℕ} (f : (Fin (n + (m + 1)) → ℝ) → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    stepIntegral f (Fin.append x y) = stepIntegral (fun y' ↦ f (Fin.append x y')) y := by
  simp only [stepIntegral_apply, Fin.append_snoc]
/-- Block-splitting characterization of `IsStdIntegrable` on `Fin (n + m) → ℝ`. -/
theorem isStdIntegrable_append_iff {n m : ℕ} (f : (Fin (n + m) → ℝ) → ℝ) : IsStdIntegrable f ↔
    (∀ x : Fin n → ℝ, IsStdIntegrable (fun y : Fin m → ℝ ↦ f (Fin.append x y))) ∧
      IsStdIntegrable (fun x : Fin n → ℝ ↦ stdIntegral
        (fun y : Fin m → ℝ ↦ f (Fin.append x y))) := by
  induction m with
  | zero => simp [append_fin_zero]
  | succ m ih =>
    rw [isStdIntegrable_succ, ih (stepIntegral f), show (fun x : Fin n → ℝ ↦ stdIntegral
        (fun y : Fin m → ℝ ↦ stepIntegral f (Fin.append x y))) = fun x ↦ stdIntegral
        (fun y' : Fin (m + 1) → ℝ ↦ f (Fin.append x y')) from by
      ext x; rw [stdIntegral_succ]; congr 1; ext y; exact stepIntegral_append f x y]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun x ↦ (isStdIntegrable_succ _).mpr ⟨fun y ↦ by
        simpa [Fin.append_snoc] using h1 (Fin.append x y), by rw [show stepIntegral
          (fun y' ↦ f (Fin.append x y')) = fun y ↦ stepIntegral f (Fin.append x y) from
            funext fun y ↦ (stepIntegral_append f x y).symm]; exact h2 x⟩, h3⟩,
      fun ⟨h1, h3⟩ ↦ ⟨fun z ↦ by rw [eq_append_castAdd_natAdd z]; simpa [Fin.append_snoc] using
          ((isStdIntegrable_succ _).mp (h1 (z ∘ Fin.castAdd m))).1 (z ∘ Fin.natAdd n),
        fun x ↦ by rw [show (fun y ↦ stepIntegral f (Fin.append x y)) =
            stepIntegral (fun y' ↦ f (Fin.append x y')) from
          funext fun y ↦ stepIntegral_append f x y]; exact ((isStdIntegrable_succ _).mp (h1 x)).2,
        h3⟩⟩
/-- Unconditional block-splitting identity for `stdIntegral` on `Fin (n + m) → ℝ`. -/
theorem stdIntegral_append_eq {n m : ℕ} (f : (Fin (n + m) → ℝ) → ℝ) : stdIntegral f =
    stdIntegral (fun x : Fin n → ℝ ↦ stdIntegral (fun y : Fin m → ℝ ↦ f (Fin.append x y))) := by
  induction m with
  | zero => simp [append_fin_zero]
  | succ m ih =>
    rw [stdIntegral_succ, ih (stepIntegral f)]; congr 1; ext x; rw [stdIntegral_succ]
    congr 1; ext y; exact stepIntegral_append f x y
end IteratedStandard

/-! ### Section 3: Ordered Bases and Basis-Independent Schanuel--Euler Characteristic -/

section OrderedBases

variable {n : ℕ}
/-- The isomorphism `v.equivFun.symm` maps `Pi.single i 1` to the `i`-th basis vector `v i`. -/
theorem basisEquivFunSymm_single (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (i : Fin n) :
    v.equivFun.symm (Pi.single i 1) = v i := Basis.equivFun_symm_single v i
private lemma piBasisFun_equivFun_symm_apply (x : Fin n → ℝ) :
    (Pi.basisFun ℝ (Fin n)).equivFun.symm x = x := by simp [Pi.basisFun_equivFun]
/-- Schanuel integrability of `f : (Fin n → ℝ) → ℝ` with respect to an ordered basis `v`. -/
def IsIntegrableWrt (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsStdIntegrable (f ∘ v.equivFun.symm)
theorem isIntegrableWrt_def (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    IsIntegrableWrt v f = IsStdIntegrable (f ∘ v.equivFun.symm) := rfl
@[grind =] theorem isIntegrableWrt_iff (v : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) : IsIntegrableWrt v f ↔ IsStdIntegrable (f ∘ v.equivFun.symm) := Iff.rfl
/-- Iterated Schanuel integral of `f : (Fin n → ℝ) → ℝ` with respect to an ordered basis `v`. -/
noncomputable def integralWrt (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    ℝ := stdIntegral (f ∘ v.equivFun.symm)
theorem integralWrt_def (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    integralWrt v f = stdIntegral (f ∘ v.equivFun.symm) := rfl
/-- Constant functions are Schanuel integrable with respect to every ordered basis. -/
theorem isIntegrableWrt_const (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (c : ℝ) :
    IsIntegrableWrt v (fun _ ↦ c) := isStdIntegrable_const c
/-- Schanuel integral of a constant `c` with respect to any ordered basis is `(-1)^n * c`. -/
@[simp] theorem integralWrt_const (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (c : ℝ) :
    integralWrt v (fun _ ↦ c) = (-1 : ℝ) ^ n * c := stdIntegral_const c
/-- The zero function is Schanuel integrable with respect to every ordered basis. -/
@[simp] theorem isIntegrableWrt_zero (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    IsIntegrableWrt v (0 : (Fin n → ℝ) → ℝ) := isIntegrableWrt_const v 0
/-- The Schanuel integral of `0` with respect to any ordered basis is `0`. -/
@[simp, grind =] theorem integralWrt_zero (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    integralWrt v (0 : (Fin n → ℝ) → ℝ) = 0 := by simp [integralWrt_def]
/-- Sum of two `v`-integrable functions is `v`-integrable. -/
theorem IsIntegrableWrt.add {v : Module.Basis (Fin n) ℝ (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsIntegrableWrt v f) (hg : IsIntegrableWrt v g) :
    IsIntegrableWrt v (fun x ↦ f x + g x) := IsStdIntegrable.add hf hg
/-- Additivity of `integralWrt`. -/
theorem integralWrt_add (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) {f g : (Fin n → ℝ) → ℝ}
    (hf : IsIntegrableWrt v f) (hg : IsIntegrableWrt v g) :
    integralWrt v (fun x ↦ f x + g x) = integralWrt v f + integralWrt v g := stdIntegral_add hf hg
/-- Scalar multiple of a `v`-integrable function is `v`-integrable. -/
theorem IsIntegrableWrt.const_mul {v : Module.Basis (Fin n) ℝ (Fin n → ℝ)} (c : ℝ)
    {f : (Fin n → ℝ) → ℝ} (hf : IsIntegrableWrt v f) :
    IsIntegrableWrt v (fun x ↦ c * f x) := IsStdIntegrable.const_mul c hf
/-- Homogeneity of `integralWrt`. -/
theorem integralWrt_const_mul (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (c : ℝ)
    {f : (Fin n → ℝ) → ℝ} (hf : IsIntegrableWrt v f) :
    integralWrt v (fun x ↦ c * f x) = c * integralWrt v f := stdIntegral_const_mul c hf
/-- Negation preserves `v`-integrability. -/
theorem IsIntegrableWrt.neg {v : Module.Basis (Fin n) ℝ (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsIntegrableWrt v f) : IsIntegrableWrt v (fun x ↦ -f x) := IsStdIntegrable.neg hf
/-- Negation pulls out of `integralWrt`. -/
theorem integralWrt_neg (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) {f : (Fin n → ℝ) → ℝ}
    (hf : IsIntegrableWrt v f) :
    integralWrt v (fun x ↦ -f x) = -integralWrt v f := stdIntegral_neg hf
/-- Difference of two `v`-integrable functions is `v`-integrable. -/
theorem IsIntegrableWrt.sub {v : Module.Basis (Fin n) ℝ (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsIntegrableWrt v f) (hg : IsIntegrableWrt v g) :
    IsIntegrableWrt v (fun x ↦ f x - g x) := IsStdIntegrable.sub hf hg
/-- Additivity of `integralWrt` for differences. -/
theorem integralWrt_sub (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) {f g : (Fin n → ℝ) → ℝ}
    (hf : IsIntegrableWrt v f) (hg : IsIntegrableWrt v g) :
    integralWrt v (fun x ↦ f x - g x) = integralWrt v f - integralWrt v g := stdIntegral_sub hf hg
/-- Finite sum of `v`-integrable functions is `v`-integrable. -/
theorem isIntegrableWrt_finset_sum (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) {ι : Type*}
    (s : Finset ι) (F : ι → (Fin n → ℝ) → ℝ) (hF : ∀ i ∈ s, IsIntegrableWrt v (F i)) :
    IsIntegrableWrt v (fun x ↦ ∑ i ∈ s, F i x) :=
  isStdIntegrable_finset_sum s (fun i ↦ F i ∘ v.equivFun.symm) hF
/-- Linearity of `integralWrt` over finite sums. -/
theorem integralWrt_finset_sum (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) {ι : Type*}
    (s : Finset ι) (F : ι → (Fin n → ℝ) → ℝ) (hF : ∀ i ∈ s, IsIntegrableWrt v (F i)) :
    integralWrt v (fun x ↦ ∑ i ∈ s, F i x) = ∑ i ∈ s, integralWrt v (F i) :=
  stdIntegral_finset_sum s (fun i ↦ F i ∘ v.equivFun.symm) hF
/-- Schanuel integrability with respect to `Pi.basisFun ℝ (Fin n)` equals `IsStdIntegrable`. -/
@[simp] theorem isIntegrableWrt_piBasisFun (f : (Fin n → ℝ) → ℝ) :
    IsIntegrableWrt (Pi.basisFun ℝ (Fin n)) f ↔ IsStdIntegrable f := by
  rw [isIntegrableWrt_def, show f ∘ (Pi.basisFun ℝ (Fin n)).equivFun.symm = f from
    funext fun x ↦ congrArg f (piBasisFun_equivFun_symm_apply x)]
/-- The Schanuel integral with respect to `Pi.basisFun ℝ (Fin n)` equals `stdIntegral`. -/
@[simp] theorem integralWrt_piBasisFun (f : (Fin n → ℝ) → ℝ) :
    integralWrt (Pi.basisFun ℝ (Fin n)) f = stdIntegral f := by
  rw [integralWrt_def, show f ∘ (Pi.basisFun ℝ (Fin n)).equivFun.symm = f from
    funext fun x ↦ congrArg f (piBasisFun_equivFun_symm_apply x)]
/-- Basis-independent Schanuel integrability: `f` is integrable with respect to every ordered
basis of `ℝ^n` and `integralWrt v f` is independent of `v`. -/
def IsIntegrable (f : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ v : Module.Basis (Fin n) ℝ (Fin n → ℝ), IsIntegrableWrt v f) ∧
    (∀ v w : Module.Basis (Fin n) ℝ (Fin n → ℝ), integralWrt v f = integralWrt w f)
theorem isIntegrable_def (f : (Fin n → ℝ) → ℝ) : IsIntegrable f =
    ((∀ v : Module.Basis (Fin n) ℝ (Fin n → ℝ), IsIntegrableWrt v f) ∧
      (∀ v w : Module.Basis (Fin n) ℝ (Fin n → ℝ), integralWrt v f = integralWrt w f)) := rfl
@[grind =] theorem isIntegrable_iff (f : (Fin n → ℝ) → ℝ) : IsIntegrable f ↔
    (∀ v : Module.Basis (Fin n) ℝ (Fin n → ℝ), IsIntegrableWrt v f) ∧
      (∀ v w : Module.Basis (Fin n) ℝ (Fin n → ℝ), integralWrt v f = integralWrt w f) := Iff.rfl
/-- A basis-independent Schanuel integrable function is standard-basis integrable. -/
theorem IsIntegrable.isStdIntegrable {f : (Fin n → ℝ) → ℝ} (hf : IsIntegrable f) :
    IsStdIntegrable f := (isIntegrableWrt_piBasisFun f).mp (hf.1 (Pi.basisFun ℝ (Fin n)))
/-- Schanuel--Euler characteristic `χ(f)` of a function `f : (Fin n → ℝ) → ℝ`. -/
noncomputable def eulerCharFun (f : (Fin n → ℝ) → ℝ) : ℝ := stdIntegral f
theorem eulerCharFun_def (f : (Fin n → ℝ) → ℝ) : eulerCharFun f = stdIntegral f := rfl
/-- For any basis-independent Schanuel integrable function `f`, `integralWrt v f = χ(f)`. -/
theorem integralWrt_eq_eulerCharFun_of_isIntegrable {f : (Fin n → ℝ) → ℝ}
    (hf : IsIntegrable f) (v : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    integralWrt v f = eulerCharFun f := by
  rw [hf.2 v (Pi.basisFun ℝ (Fin n)), integralWrt_piBasisFun, eulerCharFun_def]
/-- Schanuel--Euler characteristic `χ(A)` of a subset `A ⊆ Fin n → ℝ`. -/
noncomputable def schanuelEulerChar (A : Set (Fin n → ℝ)) : ℝ :=
  eulerCharFun (A.indicator (fun _ ↦ (1 : ℝ)))
theorem schanuelEulerChar_def (A : Set (Fin n → ℝ)) :
    schanuelEulerChar A = eulerCharFun (A.indicator (fun _ ↦ (1 : ℝ))) := rfl
/-- Constant functions are basis-independent Schanuel integrable. -/
theorem isIntegrable_const (c : ℝ) : IsIntegrable (fun _ : Fin n → ℝ ↦ c) :=
  ⟨fun v ↦ isIntegrableWrt_const v c, fun _ _ ↦ by simp⟩
/-- The Schanuel--Euler characteristic of a constant `c` on `ℝ^n` is `(-1)^n * c`. -/
@[simp] theorem eulerCharFun_const (c : ℝ) :
    eulerCharFun (fun _ : Fin n → ℝ ↦ c) = (-1 : ℝ) ^ n * c := stdIntegral_const c
/-- The zero function is basis-independent Schanuel integrable. -/
@[simp] theorem isIntegrable_zero (n : ℕ) : IsIntegrable (0 : (Fin n → ℝ) → ℝ) :=
  isIntegrable_const 0
/-- The Schanuel--Euler characteristic of `0` is `0`. -/
@[simp, grind =] theorem eulerCharFun_zero (n : ℕ) :
    eulerCharFun (0 : (Fin n → ℝ) → ℝ) = 0 := by simp [eulerCharFun_def]
/-- Sum of two Schanuel integrable functions is Schanuel integrable. -/
theorem IsIntegrable.add {f g : (Fin n → ℝ) → ℝ} (hf : IsIntegrable f) (hg : IsIntegrable g) :
    IsIntegrable (fun x ↦ f x + g x) := ⟨fun v ↦ (hf.1 v).add (hg.1 v), fun v w ↦ by
  rw [integralWrt_add v (hf.1 v) (hg.1 v), integralWrt_add w (hf.1 w) (hg.1 w), hf.2 v w, hg.2 v w]⟩
/-- Additivity of `eulerCharFun`. -/
theorem eulerCharFun_add {f g : (Fin n → ℝ) → ℝ} (hf : IsIntegrable f) (hg : IsIntegrable g) :
    eulerCharFun (fun x ↦ f x + g x) = eulerCharFun f + eulerCharFun g :=
  stdIntegral_add hf.isStdIntegrable hg.isStdIntegrable
/-- Scalar multiple of a Schanuel integrable function is Schanuel integrable. -/
theorem IsIntegrable.const_mul (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : IsIntegrable f) :
    IsIntegrable (fun x ↦ c * f x) := ⟨fun v ↦ (hf.1 v).const_mul c, fun v w ↦ by
  rw [integralWrt_const_mul v c (hf.1 v), integralWrt_const_mul w c (hf.1 w), hf.2 v w]⟩
/-- Homogeneity of `eulerCharFun`. -/
theorem eulerCharFun_const_mul (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : IsIntegrable f) :
    eulerCharFun (fun x ↦ c * f x) = c * eulerCharFun f :=
  stdIntegral_const_mul c hf.isStdIntegrable
/-- Negation preserves basis-independent Schanuel integrability. -/
theorem IsIntegrable.neg {f : (Fin n → ℝ) → ℝ} (hf : IsIntegrable f) :
    IsIntegrable (fun x ↦ -f x) := by simpa using hf.const_mul (-1)
/-- Negation pulls out of `eulerCharFun`. -/
theorem eulerCharFun_neg {f : (Fin n → ℝ) → ℝ} (hf : IsIntegrable f) :
    eulerCharFun (fun x ↦ -f x) = -eulerCharFun f := by
  simpa using eulerCharFun_const_mul (-1) hf
/-- Difference of two Schanuel integrable functions is Schanuel integrable. -/
theorem IsIntegrable.sub {f g : (Fin n → ℝ) → ℝ} (hf : IsIntegrable f) (hg : IsIntegrable g) :
    IsIntegrable (fun x ↦ f x - g x) := by simpa [sub_eq_add_neg] using hf.add hg.neg
/-- Additivity of `eulerCharFun` for differences. -/
theorem eulerCharFun_sub {f g : (Fin n → ℝ) → ℝ} (hf : IsIntegrable f) (hg : IsIntegrable g) :
    eulerCharFun (fun x ↦ f x - g x) = eulerCharFun f - eulerCharFun g := by
  simpa [sub_eq_add_neg] using (eulerCharFun_add hf hg.neg).trans (by rw [eulerCharFun_neg hg])
/-- Finite sum of Schanuel integrable functions is Schanuel integrable. -/
theorem isIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → (Fin n → ℝ) → ℝ) (hF : ∀ i ∈ s, IsIntegrable (F i)) :
    IsIntegrable (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isIntegrable_const 0
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
/-- Linearity of `eulerCharFun` over finite sums. -/
theorem eulerCharFun_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → (Fin n → ℝ) → ℝ) (hF : ∀ i ∈ s, IsIntegrable (F i)) :
    eulerCharFun (fun x ↦ ∑ i ∈ s, F i x) = ∑ i ∈ s, eulerCharFun (F i) :=
  stdIntegral_finset_sum s F fun i hi ↦ (hF i hi).isStdIntegrable
/-- The Schanuel--Euler characteristic of the empty set is `0`. -/
@[simp, grind =] theorem schanuelEulerChar_empty (n : ℕ) :
    schanuelEulerChar (∅ : Set (Fin n → ℝ)) = 0 := by simp [schanuelEulerChar]
/-- The Schanuel--Euler characteristic of `Set.univ` in `ℝ^n` is `(-1)^n`. -/
@[simp] theorem schanuelEulerChar_univ (n : ℕ) :
    schanuelEulerChar (Set.univ : Set (Fin n → ℝ)) = (-1 : ℝ) ^ n := by simp [schanuelEulerChar_def]
private lemma stepIntegral_indicator_singleton {m : ℕ} (y : Fin (m + 1) → ℝ) (x : Fin m → ℝ) :
    IsIntegrable1D (fun t ↦ ({y} : Set (Fin (m + 1) → ℝ)).indicator
        (fun _ ↦ (1 : ℝ)) (Fin.snoc x t)) ∧
      stepIntegral (({y} : Set (Fin (m + 1) → ℝ)).indicator (fun _ ↦ (1 : ℝ))) x =
        ({Fin.init y} : Set (Fin m → ℝ)).indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [stepIntegral_apply]; by_cases hx : x = Fin.init y
  · have hm : ∀ t, Fin.snoc x t = y ↔ t = y (Fin.last m) := fun t ↦
      ⟨fun h ↦ by simpa using congrFun h (Fin.last m),
        fun h ↦ by subst h; rw [hx]; exact Fin.snoc_init_self y⟩
    rw [show (fun t ↦ ({y} : Set (Fin (m + 1) → ℝ)).indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t))
        = ({y (Fin.last m)} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) from funext fun t ↦ by
      by_cases ht : t = y (Fin.last m)
      · rw [Set.indicator_of_mem ((hm t).mpr ht), Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem (mt (hm t).mp ht), Set.indicator_of_notMem ht],
      integral1D_indicator_singleton, Set.indicator_of_mem hx]
    exact ⟨isIntegrable1D_indicator_singleton _, rfl⟩
  · rw [show (fun t ↦ ({y} : Set (Fin (m + 1) → ℝ)).indicator (fun _ ↦ (1 : ℝ)) (Fin.snoc x t))
      = 0 from funext fun t ↦ by rw [Set.indicator_of_notMem fun h ↦
        hx (by simpa [Fin.init_snoc] using congrArg Fin.init h), Pi.zero_apply],
      integral1D_zero, Set.indicator_of_notMem hx]
    exact ⟨isIntegrable1D_zero, rfl⟩
private lemma singleton_std_spec : ∀ {m : ℕ} (y : Fin m → ℝ),
    IsStdIntegrable (({y} : Set (Fin m → ℝ)).indicator (fun _ ↦ (1 : ℝ))) ∧
      stdIntegral (({y} : Set (Fin m → ℝ)).indicator (fun _ ↦ (1 : ℝ))) = 1
  | 0, y => ⟨trivial, by simp [Subsingleton.elim (0 : Fin 0 → ℝ) y]⟩
  | _ + 1, y => by
    have hs : stepIntegral (({y} : Set _).indicator (fun _ ↦ (1 : ℝ))) =
        ({Fin.init y} : Set _).indicator (fun _ ↦ (1 : ℝ)) :=
      funext fun x ↦ (stepIntegral_indicator_singleton y x).2
    have ih := singleton_std_spec (Fin.init y)
    exact ⟨(isStdIntegrable_succ _).mpr ⟨fun x ↦ (stepIntegral_indicator_singleton y x).1,
      hs ▸ ih.1⟩, by rw [stdIntegral_succ, hs, ih.2]⟩
/-- The indicator of a singleton `{x}` in `ℝ^n` is basis-independent Schanuel integrable. -/
theorem isIntegrable_indicator_singleton (x : Fin n → ℝ) :
    IsIntegrable (({x} : Set (Fin n → ℝ)).indicator (fun _ ↦ (1 : ℝ))) := by
  have hcomp : ∀ v : Module.Basis (Fin n) ℝ (Fin n → ℝ),
      (({x} : Set (Fin n → ℝ)).indicator (fun _ ↦ (1 : ℝ)) ∘ v.equivFun.symm) =
        ({v.equivFun x} : Set (Fin n → ℝ)).indicator (fun _ ↦ (1 : ℝ)) := fun v ↦ by
    ext y; have hm : v.equivFun.symm y = x ↔ y = v.equivFun x := v.equivFun.symm_apply_eq
    by_cases hy : y = v.equivFun x
    · rw [Function.comp_apply, Set.indicator_of_mem (hm.mpr hy), Set.indicator_of_mem hy]
    · rw [Function.comp_apply, Set.indicator_of_notMem (mt hm.mp hy), Set.indicator_of_notMem hy]
  exact ⟨fun v ↦ by rw [isIntegrableWrt_def, hcomp v]; exact (singleton_std_spec _).1,
    fun v w ↦ by rw [integralWrt_def, integralWrt_def, hcomp v, hcomp w,
      (singleton_std_spec _).2, (singleton_std_spec _).2]⟩
/-- The Schanuel--Euler characteristic of any singleton `{x}` in `ℝ^n` is `1`. -/
@[simp] theorem schanuelEulerChar_singleton (x : Fin n → ℝ) :
    schanuelEulerChar ({x} : Set (Fin n → ℝ)) = 1 := by
  rw [schanuelEulerChar_def, eulerCharFun_def]; exact (singleton_std_spec x).2

end OrderedBases

end Papers.arxiv_2607_07180
