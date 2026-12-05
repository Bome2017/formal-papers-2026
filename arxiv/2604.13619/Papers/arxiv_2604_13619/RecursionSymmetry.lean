module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Compositions of
   $n$-homomorphisms", arXiv:2604.13619 (v1), https://arxiv.org/abs/2604.13619. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.13619/README.md.
-/

public import Papers.arxiv_2604_13619.Defs

import Mathlib.GroupTheory.Perm.Fin

/-!
# Recursion, Low-Degree Characterizations, Symmetry, and Monotonicity (`arXiv:2604.13619v1`)

Formalizes the recursive formula and equivalence with the explicit cycle-sum definition
(`\label{prop.2}`), the low-degree expansions ($n = 2, 3$) and $0$-, $1$-, and $2$-homomorphism
characterizations from Definition 1 and Example 2, symmetry under $S_n$ (`\label{prop.3}`),
bijection invariance on finite subsets of $\mathbb{Z}$ (`\label{prop.3g}`), and vanishing
monotonicity (`\label{lem.5}`) from Darij Grinberg, *Compositions of $n$-homomorphisms*
(`arXiv:2604.13619v1`, dated 14 April 2026; `nfrobe.tex`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2604.13619».frobeniusMap_succ`, `Papers.«arxiv-2604.13619».frobeniusMapRec`,
  `Papers.«arxiv-2604.13619».frobeniusMapRec_eq_frobeniusMap`,
  `Papers.«arxiv-2604.13619».frobeniusMap_eq_of_rec`,
  `Papers.«arxiv-2604.13619».frobeniusMap_iff_rec`,
  `Papers.«arxiv-2604.13619».frobeniusMapFinset_insert`,
  `Papers.«arxiv-2604.13619».frobeniusMapFinset_eq_of_rec`: Proposition `\label{prop.2}` and its
  finite-set counterpart.
- `Papers.«arxiv-2604.13619».frobeniusMap_two`, `Papers.«arxiv-2604.13619».frobeniusMap_three`,
  `Papers.«arxiv-2604.13619».isFrobeniusHom_zero_iff`,
  `Papers.«arxiv-2604.13619».isFrobeniusHom_one_iff`,
  `Papers.«arxiv-2604.13619».frobHomOneEquivNonUnitalRingHom`,
  `Papers.«arxiv-2604.13619».isFrobeniusHom_two_iff`: explicit formulas for $f_2, f_3$ and
  characterizations of $0$-, $1$-, and $2$-homomorphisms.
- `Papers.«arxiv-2604.13619».frobeniusMap_comp_perm`: Proposition `\label{prop.3}`.
- `Papers.«arxiv-2604.13619».frobeniusMap_fin_equiv`,
  `Papers.«arxiv-2604.13619».frobeniusMap_intFinset_equiv_subtype`,
  `Papers.«arxiv-2604.13619».frobeniusMap_intFinset_equiv`: Proposition `\label{prop.3g}`.
- `Papers.«arxiv-2604.13619».frobeniusMap_eq_zero_of_le`,
  `Papers.«arxiv-2604.13619».frobeniusMapOn_eq_zero_of_le`,
  `Papers.«arxiv-2604.13619».frobeniusMapFinset_eq_zero_of_le`,
  `Papers.«arxiv-2604.13619».IsFrobeniusHom.mono`: Lemma `\label{lem.5}`.

## Source correspondence

All references are to `nfrobe.tex`:
- `\label{def.1}` part **(b)** examples & `\label{eq.darij1.2}` (lines 234–281):
  `frobeniusMap_two`, `frobeniusMap_three`, `frobeniusMap_succ`, `frobeniusMapRec`.
- First `Example` (lines 290–300): `isFrobeniusHom_zero_iff`, `isFrobeniusHom_one_iff`,
  `frobHomOneEquivNonUnitalRingHom`, `isFrobeniusHom_two_iff`.
- `\label{prop.2}` (lines 400–632): `frobeniusMap_succ`, `frobeniusMapRec_eq_frobeniusMap`,
  `frobeniusMap_eq_of_rec`, `frobeniusMap_iff_rec`, `frobeniusMapFinset_insert`,
  `frobeniusMapFinset_eq_of_rec`.
- `\label{prop.3}` (lines 638–715): `frobeniusMap_comp_perm`.
- `\label{prop.3g}` (lines 721–815): `frobeniusMap_fin_equiv`,
  `frobeniusMap_intFinset_equiv_subtype`, `frobeniusMap_intFinset_equiv`.
- `\label{lem.5}` (lines 821–831): `frobeniusMap_eq_zero_of_le`, `frobeniusMapOn_eq_zero_of_le`,
  `frobeniusMapFinset_eq_zero_of_le`, `IsFrobeniusHom.mono`.
-/

public section

namespace Papers.arxiv_2604_13619

section SymmetryAndBijection

variable {A B : Type*} [Ring A] [CommRing B]

/-- The $n$-Frobenius map $f_n : A^n \to B$ is symmetric in its $n$ inputs: for every permutation
$\tau \in S_n$, $f_n(a \circ \tau) = f_n(a)$. -/
theorem frobeniusMap_comp_perm (f : A →+ B) (hf : IsCentral f) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (a : Fin n → A) :
    frobeniusMap f hf n (a ∘ τ) = frobeniusMap f hf n a := by
  rw [frobeniusMap_eq_frobeniusMapOn, frobeniusMap_eq_frobeniusMapOn]
  exact frobeniusMapOn_equiv f hf τ a

/-- Reindexing any finite type `α` along a bijection `e : Fin n ≃ α` identifies `frobeniusMap`
with `frobeniusMapOn`. -/
theorem frobeniusMap_fin_equiv (f : A →+ B) (hf : IsCentral f) {α : Type*} [Fintype α]
    {n : ℕ} (e : Fin n ≃ α) (a : α → A) :
    frobeniusMap f hf n (a ∘ e) = frobeniusMapOn f hf a := by
  rw [frobeniusMap_eq_frobeniusMapOn]
  exact frobeniusMapOn_equiv f hf e a

/-- Bijection invariance for a finite set of integers `U : Finset ℤ` enumerated by a bijection
`e : Fin n ≃ U`, given an element `a u : A` for each `u ∈ U`. -/
theorem frobeniusMap_intFinset_equiv_subtype (f : A →+ B) (hf : IsCentral f)
    {U : Finset ℤ} {n : ℕ} (e : Fin n ≃ U) (a : U → A) :
    frobeniusMap f hf n (a ∘ e) =
      ∑ α : Equiv.Perm U,
        ((Equiv.Perm.sign α : ℤ) : B) * ∏ c ∈ α.allCycles, evalCycle f hf a c := by
  rw [frobeniusMap_fin_equiv f hf e a, frobeniusMapOn_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [permCycleProd_def]

/-- Bijection invariance for a finite set of integers `U : Finset ℤ` enumerated by `e : Fin n ≃ U`
for a sequence `a : ℤ → A`. -/
theorem frobeniusMap_intFinset_equiv (f : A →+ B) (hf : IsCentral f)
    {U : Finset ℤ} {n : ℕ} (e : Fin n ≃ U) (a : ℤ → A) :
    frobeniusMap f hf n (fun i ↦ a (e i).1) =
      ∑ α : Equiv.Perm U,
        ((Equiv.Perm.sign α : ℤ) : B) *
          ∏ c ∈ α.allCycles, evalCycle f hf (fun u : U ↦ a u.1) c :=
  frobeniusMap_intFinset_equiv_subtype f hf e (fun u : U ↦ a u.1)

end SymmetryAndBijection

section Recursion

variable {A B : Type*} [Ring A] [CommRing B]

private lemma optionSwap_evalCycle_fullCycleOf_some {α : Type*} [Fintype α] [DecidableEq α]
    (f : A →+ B) (hf : IsCentral f) (τ : Equiv.Perm α) (i : α) (b : Option α → A) :
    let σ : Equiv.Perm (Option α) := τ.optionCongr * Equiv.swap (some i) none
    evalCycle f hf b (σ.fullCycleOf (some i)) =
      evalCycle f hf (Function.update (b ∘ some) i (b (some i) * b none)) (τ.fullCycleOf i) := by
  intro σ
  set b' := Function.update (b ∘ some) i (b (some i) * b none)
  obtain ⟨r, hir, hτ, hσ⟩ := τ.exists_optionSwap_fullCycleOf_some i
  have hr_map : r.map b' = r.map (b ∘ some) :=
    List.map_congr_left fun w hw ↦
      Function.update_of_ne (fun h ↦ hir (by subst h; exact hw)) _ (b ∘ some)
  rw [show σ.fullCycleOf (some i) =
      ((some i :: none :: r.map some : List (Option α)) : Cycle (Option α)) from hσ,
    ← hτ, evalCycle_coe, evalCycle_coe, List.map_cons, List.map_cons, List.map_cons,
    List.map_map, hr_map]
  simp [b', mul_assoc]

private lemma frobeniusMapOn_option_succ {α : Type*} [Fintype α] [DecidableEq α]
    (f : A →+ B) (hf : IsCentral f) (b : Option α → A) :
    frobeniusMapOn f hf b =
      f (b none) * frobeniusMapOn f hf (b ∘ some) -
        ∑ i : α, frobeniusMapOn f hf (Function.update (b ∘ some) i (b (some i) * b none)) := by
  rw [frobeniusMapOn_def, Fintype.sum_equiv (Equiv.Perm.decomposePermOption α) _
    (fun p ↦ ((Equiv.Perm.sign ((Equiv.Perm.decomposePermOption α).symm p) : ℤ) : B) *
      permCycleProd f hf b ((Equiv.Perm.decomposePermOption α).symm p)) (fun σ ↦ by simp),
    Fintype.sum_prod_type, Fintype.sum_option, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Equiv.Perm.decomposePermOption_symm_apply, Equiv.swap_self,
      show Equiv.refl (Option α) = (1 : Equiv.Perm (Option α)) from rfl, mul_one,
      Equiv.optionCongr_sign, frobeniusMapOn_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hnone_notMem : (([none] : List (Option α)) : Cycle (Option α)) ∉
        τ.allCycles.image (Cycle.map some) := by
      rintro h
      obtain ⟨d, _, hd⟩ := Finset.mem_image.mp h
      have hmem : none ∈ d.map some := hd ▸ Cycle.mem_coe_iff.mpr (List.mem_singleton_self none)
      obtain ⟨_, _, h⟩ := Cycle.mem_map.mp hmem
      simp at h
    rw [permCycleProd_def, Equiv.Perm.allCycles_optionCongr, Finset.prod_insert hnone_notMem,
      Finset.prod_image (fun _ _ _ _ h ↦ Cycle.map_injective (Option.some_injective α) h),
      evalCycle_singleton, permCycleProd_def,
      Finset.prod_congr rfl fun c _ ↦ evalCycle_map f hf some b c]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.Perm.decomposePermOption_symm_apply, frobeniusMapOn_def,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hsign : Equiv.Perm.sign (τ.optionCongr * Equiv.swap (some i) none) =
        -Equiv.Perm.sign τ := by
      rw [Equiv.Perm.sign_mul, Equiv.optionCongr_sign,
        Equiv.Perm.sign_swap (Option.some_ne_none i), mul_neg, mul_one]
    rw [hsign, Units.val_neg, Int.cast_neg, neg_mul]
    congr 2
    rw [permCycleProd_def, permCycleProd_def, Equiv.Perm.allCycles_optionSwap]
    set σ : Equiv.Perm (Option α) := τ.optionCongr * Equiv.swap (some i) none
    have hnotmem : σ.fullCycleOf (some i) ∉
        (τ.allCycles.erase (τ.fullCycleOf i)).image (Cycle.map some) := by
      rintro h
      obtain ⟨d, _, hd_eq⟩ := Finset.mem_image.mp h
      have hnone : none ∈ d.map some :=
        hd_eq ▸ Equiv.Perm.mem_fullCycleOf_iff.mpr ⟨1, by simp [σ]⟩
      obtain ⟨_, _, h⟩ := Cycle.mem_map.mp hnone
      simp at h
    rw [Finset.prod_insert hnotmem,
      Finset.prod_image (fun _ _ _ _ h ↦ Cycle.map_injective (Option.some_injective α) h),
      optionSwap_evalCycle_fullCycleOf_some]
    rw [Finset.prod_congr rfl fun c hc ↦ ?_,
      ← Finset.mul_prod_erase _ _ (τ.fullCycleOf_mem_allCycles i)]
    rw [evalCycle_map]
    have hic : i ∉ c := fun hic ↦ (Finset.mem_erase.mp hc).1
      ((τ.existsUnique_mem_allCycles i).unique ⟨(Finset.mem_erase.mp hc).2, hic⟩
        ⟨τ.fullCycleOf_mem_allCycles i,
          Equiv.Perm.mem_fullCycleOf_iff.mpr Equiv.Perm.SameCycle.rfl⟩)
    exact (evalCycle_update_of_notMem f hf (b ∘ some) _ hic).symm

/-- Recursive formula for the $(n + 1)$-Frobenius map in terms of the $n$-Frobenius map:
$f_{n+1}(a_0, \dots, a_n) = f(a_n) f_n(a_0, \dots, a_{n-1}) -
\sum_{i=0}^{n-1} f_n(a_0, \dots, a_i a_n, \dots, a_{n-1})$. -/
theorem frobeniusMap_succ (f : A →+ B) (hf : IsCentral f) (n : ℕ) (a : Fin (n + 1) → A) :
    frobeniusMap f hf (n + 1) a =
      f (a (Fin.last n)) * frobeniusMap f hf n (a ∘ Fin.castSucc) -
        ∑ i : Fin n, frobeniusMap f hf n
          (Function.update (a ∘ Fin.castSucc) i (a (Fin.castSucc i) * a (Fin.last n))) := by
  have heq : frobeniusMap f hf (n + 1) a = frobeniusMapOn f hf (a ∘ finSuccEquivLast.symm) := by
    rw [frobeniusMap_eq_frobeniusMapOn, frobeniusMapOn_equiv f hf finSuccEquivLast.symm a]
  have hcomp : (a ∘ finSuccEquivLast.symm) ∘ some = a ∘ Fin.castSucc := by
    ext i
    simp
  rw [heq, frobeniusMapOn_option_succ f hf (a ∘ finSuccEquivLast.symm), Function.comp_apply,
    finSuccEquivLast_symm_none, hcomp, frobeniusMap_eq_frobeniusMapOn]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [frobeniusMap_eq_frobeniusMapOn, Function.comp_apply, finSuccEquivLast_symm_some]

/-- Direct structural-recursive definition of the $n$-Frobenius map $f_n : A^n \to B$ with base
case $f_0() = 1$ and step $f_{n+1}(a_0, \dots, a_n) = f(a_n) f_n(a_0, \dots, a_{n-1}) -
\sum_{i=0}^{n-1} f_n(a_0, \dots, a_i a_n, \dots, a_{n-1})$. -/
def frobeniusMapRec (f : A →+ B) : (n : ℕ) → (Fin n → A) → B
  | 0, _ => 1
  | n + 1, a =>
    f (a (Fin.last n)) * frobeniusMapRec f n (a ∘ Fin.castSucc) -
      ∑ i : Fin n, frobeniusMapRec f n
        (Function.update (a ∘ Fin.castSucc) i (a (Fin.castSucc i) * a (Fin.last n)))

@[simp]
theorem frobeniusMapRec_zero (f : A →+ B) (a : Fin 0 → A) :
    frobeniusMapRec f 0 a = 1 := by
  rfl

@[simp]
theorem frobeniusMapRec_succ (f : A →+ B) (n : ℕ) (a : Fin (n + 1) → A) :
    frobeniusMapRec f (n + 1) a =
      f (a (Fin.last n)) * frobeniusMapRec f n (a ∘ Fin.castSucc) -
        ∑ i : Fin n, frobeniusMapRec f n
          (Function.update (a ∘ Fin.castSucc) i (a (Fin.castSucc i) * a (Fin.last n))) := by
  rfl

/-- Uniqueness of the Frobenius recursion: any family `F : ∀ n, (Fin n → A) → B` with `F 0 = 1`
satisfying the Frobenius recursion agrees with `frobeniusMap f hf`. -/
theorem frobeniusMap_eq_of_rec (f : A →+ B) (hf : IsCentral f) (F : ∀ n : ℕ, (Fin n → A) → B)
    (h0 : ∀ a : Fin 0 → A, F 0 a = 1)
    (hsucc : ∀ (n : ℕ) (a : Fin (n + 1) → A),
      F (n + 1) a =
        f (a (Fin.last n)) * F n (a ∘ Fin.castSucc) -
          ∑ i : Fin n, F n
            (Function.update (a ∘ Fin.castSucc) i (a (Fin.castSucc i) * a (Fin.last n))))
    (n : ℕ) (a : Fin n → A) :
    F n a = frobeniusMap f hf n a := by
  induction n with
  | zero => rw [h0, frobeniusMap_zero]
  | succ n ih =>
    rw [hsucc, frobeniusMap_succ f hf, ih]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ ih _

/-- For every central map `f : A →+ B`, the recursively defined map `frobeniusMapRec f n` equals
the explicit cycle-sum map `frobeniusMap f hf n`. -/
theorem frobeniusMapRec_eq_frobeniusMap (f : A →+ B) (hf : IsCentral f) (n : ℕ) (a : Fin n → A) :
    frobeniusMapRec f n a = frobeniusMap f hf n a :=
  frobeniusMap_eq_of_rec f hf (frobeniusMapRec f) (frobeniusMapRec_zero f) (frobeniusMapRec_succ f)
    n a

/-- Full equivalence of the recursive and explicit definitions of $n$-Frobenius maps: a family
`F : ∀ n, (Fin n → A) → B` coincides with `frobeniusMap f hf` if and only if it satisfies the base
case `F 0 = 1` and the Frobenius recursion. -/
theorem frobeniusMap_iff_rec (f : A →+ B) (hf : IsCentral f) (F : ∀ n : ℕ, (Fin n → A) → B) :
    (∀ (n : ℕ) (a : Fin n → A), F n a = frobeniusMap f hf n a) ↔
      (∀ a : Fin 0 → A, F 0 a = 1) ∧
        ∀ (n : ℕ) (a : Fin (n + 1) → A),
          F (n + 1) a =
            f (a (Fin.last n)) * F n (a ∘ Fin.castSucc) -
              ∑ i : Fin n, F n
                (Function.update (a ∘ Fin.castSucc) i (a (Fin.castSucc i) * a (Fin.last n))) := by
  refine ⟨fun h ↦ ⟨fun a ↦ (h 0 a).trans (frobeniusMap_zero f hf a), fun n a ↦ ?_⟩,
    fun ⟨h0, hsucc⟩ n a ↦ frobeniusMap_eq_of_rec f hf F h0 hsucc n a⟩
  rw [h (n + 1) a, frobeniusMap_succ f hf n a, ← h n (a ∘ Fin.castSucc)]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (h n _).symm

/-- Inserting a fresh element `x ∉ P` into `frobeniusMapFinset f hf P a` obeys the finite-set
Frobenius recursion. -/
theorem frobeniusMapFinset_insert (f : A →+ B) (hf : IsCentral f) {α : Type*} [DecidableEq α]
    {P : Finset α} {x : α} (hx : x ∉ P) (a : α → A) :
    frobeniusMapFinset f hf (insert x P) a =
      f (a x) * frobeniusMapFinset f hf P a -
        ∑ i ∈ P, frobeniusMapFinset f hf P (Function.update a i (a i * a x)) := by
  let n := P.card
  let e : Fin n ≃ P := P.equivFin.symm
  let eOpt : Option P ≃ ↥(insert x P) :=
    { toFun := fun o ↦ match o with
        | none => ⟨x, Finset.mem_insert_self x P⟩
        | some p => ⟨p.1, Finset.mem_insert_of_mem p.2⟩
      invFun := fun q ↦ if hq : q.1 = x then none
        else some ⟨q.1, (Finset.mem_insert.mp q.2).resolve_left hq⟩
      left_inv := fun o ↦ by
        rcases o with _ | p
        · simp
        · have hp : p.1 ≠ x := fun h ↦ hx (h ▸ p.2)
          simp [hp]
      right_inv := fun q ↦ by
        rcases q with ⟨q, hq_mem⟩
        by_cases hq : q = x
        · subst hq
          simp
        · simp [hq] }
  let e' : Fin (n + 1) ≃ ↥(insert x P) :=
    finSuccEquivLast.trans ((Equiv.optionCongr e).trans eOpt)
  let b : Fin (n + 1) → A := fun j ↦ a (e' j).1
  have hb_last : b (Fin.last n) = a x := by simp [b, e', eOpt]
  have hb_cast : b ∘ Fin.castSucc = fun i ↦ a (e i).1 := by
    ext i
    simp [b, e', eOpt]
  have hb_cast_apply : ∀ i : Fin n, b i.castSucc = a (e i).1 := fun i ↦ congrFun hb_cast i
  rw [frobeniusMapFinset_eq_frobeniusMap f hf e' a, frobeniusMap_succ f hf n b,
    hb_last, hb_cast, ← frobeniusMapFinset_eq_frobeniusMap f hf e a]
  congr 1
  have hsum : ∑ i : Fin n, frobeniusMap f hf n
      (Function.update (fun i ↦ a (e i).1) i (b (Fin.castSucc i) * a x)) =
      ∑ p : P, frobeniusMapFinset f hf P (Function.update a p.1 (a p.1 * a x)) := by
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    have hupd : Function.update (fun j ↦ a (e j).1) i (b (Fin.castSucc i) * a x) =
        fun j ↦ Function.update a (e i).1 (a (e i).1 * a x) (e j).1 := by
      ext j
      by_cases hij : j = i
      · subst hij
        simp [hb_cast_apply]
      · simp [hij, show (e j).1 ≠ (e i).1 from fun h ↦ hij (e.injective (Subtype.ext h))]
    rw [hupd, ← frobeniusMapFinset_eq_frobeniusMap f hf e]
  rw [hsum, ← Finset.sum_attach P
    (fun i ↦ frobeniusMapFinset f hf P (Function.update a i (a i * a x)))]
  rfl

/-- Uniqueness of the finite-set Frobenius recursion: any family `F` sending `∅` to `1` and obeying
the insertion recursion for all `x ∉ P` coincides with `frobeniusMapFinset`. -/
theorem frobeniusMapFinset_eq_of_rec (f : A →+ B) (hf : IsCentral f) {α : Type*} [DecidableEq α]
    (F : Finset α → (α → A) → B)
    (h0 : ∀ a : α → A, F ∅ a = 1)
    (hins : ∀ {P : Finset α} {x : α}, x ∉ P → ∀ a : α → A,
      F (insert x P) a = f (a x) * F P a - ∑ i ∈ P, F P (Function.update a i (a i * a x)))
    (P : Finset α) (a : α → A) :
    F P a = frobeniusMapFinset f hf P a := by
  induction P using Finset.induction_on generalizing a with
  | empty => rw [h0, frobeniusMapFinset_empty]
  | insert x P hx ih =>
    rw [hins hx, frobeniusMapFinset_insert f hf hx, ih]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ ih _

end Recursion

section LowDegree

variable {A B : Type*} [Ring A] [CommRing B]

/-- Explicit expansion of the $2$-Frobenius map: $f_2(a_0, a_1) = f(a_0) f(a_1) - f(a_0 a_1)$. -/
theorem frobeniusMap_two (f : A →+ B) (hf : IsCentral f) (a : Fin 2 → A) :
    frobeniusMap f hf 2 a = f (a 0) * f (a 1) - f (a 0 * a 1) := by
  rw [frobeniusMap_succ f hf 1 a, Fin.sum_univ_one]
  simp [frobeniusMap_one, mul_comm]

/-- Explicit $6$-term expansion of the $3$-Frobenius map $f_3(a_0, a_1, a_2)$. -/
theorem frobeniusMap_three (f : A →+ B) (hf : IsCentral f) (a : Fin 3 → A) :
    frobeniusMap f hf 3 a =
      f (a 0) * f (a 1) * f (a 2) - f (a 0) * f (a 1 * a 2) - f (a 1) * f (a 0 * a 2) -
        f (a 2) * f (a 0 * a 1) + f (a 0 * a 1 * a 2) + f (a 0 * a 2 * a 1) := by
  rw [frobeniusMap_succ f hf 2 a, Fin.sum_univ_two, frobeniusMap_two, frobeniusMap_two,
    frobeniusMap_two]
  have hc0 : Fin.castSucc (0 : Fin 2) = (0 : Fin 3) := rfl
  have hc1 : Fin.castSucc (1 : Fin 2) = (1 : Fin 3) := rfl
  have hl2 : Fin.last 2 = (2 : Fin 3) := rfl
  simp only [Function.comp_apply, hc0, hc1, hl2, Function.update_self,
    Function.update_of_ne Fin.zero_ne_one, Function.update_of_ne Fin.zero_ne_one.symm]
  have h1 : f (a 0 * (a 1 * a 2)) = f (a 0 * a 1 * a 2) := by rw [mul_assoc]
  have h2 : f (a 0 * a 2 * a 1) = f (a 1 * (a 0 * a 2)) := hf.mul_comm (a 0 * a 2) (a 1)
  rw [h1, h2]
  ring

/-- The only Frobenius $0$-homomorphism is the zero map. -/
theorem isFrobeniusHom_zero_iff (f : A →+ B) : IsFrobeniusHom f 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext x
    have h0 := h.frobeniusMap_succ_eq_zero (fun _ ↦ x)
    rwa [frobeniusMap_one] at h0
  · rintro rfl
    exact isFrobeniusHom_of_isCentral isCentral_zero fun a ↦ by simp

/-- A $\mathbb{Z}$-linear map `f : A →+ B` is a Frobenius $1$-homomorphism if and only if it
preserves multiplication. -/
theorem isFrobeniusHom_one_iff (f : A →+ B) :
    IsFrobeniusHom f 1 ↔ ∀ a b : A, f (a * b) = f a * f b := by
  refine ⟨fun h a b ↦ ?_, fun hmul ↦ ?_⟩
  · have h1 := h.frobeniusMap_succ_eq_zero ![a, b]
    rw [frobeniusMap_two] at h1
    exact (sub_eq_zero.mp h1).symm
  · have hf : IsCentral f := isCentral_iff.mpr fun a b ↦ by rw [hmul, hmul, mul_comm]
    refine isFrobeniusHom_of_isCentral hf fun a ↦ ?_
    rw [frobeniusMap_two f hf a, hmul, sub_self]

/-- Every non-unital ring homomorphism into a commutative ring is a Frobenius $1$-homomorphism. -/
theorem isFrobeniusHom_one_of_nonUnitalRingHom (f : A →ₙ+* B) :
    IsFrobeniusHom f.toAddMonoidHom 1 :=
  (isFrobeniusHom_one_iff _).mpr f.map_mul

/-- Every unital ring homomorphism into a commutative ring is a Frobenius $1$-homomorphism. -/
theorem isFrobeniusHom_one_of_ringHom (f : A →+* B) : IsFrobeniusHom (f : A →+ B) 1 :=
  (isFrobeniusHom_one_iff _).mpr f.map_mul

/-- Canonical equivalence identifying Frobenius $1$-homomorphisms `A →+ B` with non-unital ring
homomorphisms `A →ₙ+* B`. -/
def frobHomOneEquivNonUnitalRingHom :
    { f : A →+ B // IsFrobeniusHom f 1 } ≃ (A →ₙ+* B) where
  toFun f :=
    { f.1 with
      map_mul' := (isFrobeniusHom_one_iff f.1).mp f.2 }
  invFun φ := ⟨φ.toAddMonoidHom, isFrobeniusHom_one_of_nonUnitalRingHom φ⟩
  left_inv f := by ext; rfl
  right_inv φ := by ext; rfl

@[simp]
theorem frobHomOneEquivNonUnitalRingHom_apply_coe
    (f : { f : A →+ B // IsFrobeniusHom f 1 }) (a : A) :
    frobHomOneEquivNonUnitalRingHom f a = f.1 a := by
  rfl

@[simp]
theorem frobHomOneEquivNonUnitalRingHom_symm_apply_coe (φ : A →ₙ+* B) :
    (frobHomOneEquivNonUnitalRingHom.symm φ).1 = φ.toAddMonoidHom := by
  rfl

/-- A $\mathbb{Z}$-linear map `f : A →+ B` is a Frobenius $2$-homomorphism if and only if it is
central and satisfies the $6$-term degree-$3$ identity for all `a, b, c : A`. -/
theorem isFrobeniusHom_two_iff (f : A →+ B) :
    IsFrobeniusHom f 2 ↔
      IsCentral f ∧ ∀ a b c : A,
        f a * f b * f c - f a * f (b * c) - f b * f (a * c) - f c * f (a * b) +
          f (a * b * c) + f (a * c * b) = 0 := by
  refine ⟨fun h ↦ ⟨h.isCentral, fun a b c ↦ ?_⟩,
    fun ⟨hf, h6⟩ ↦ isFrobeniusHom_of_isCentral hf fun x ↦ ?_⟩
  · have h3 := h.frobeniusMap_succ_eq_zero ![a, b, c]
    rwa [frobeniusMap_three] at h3
  · rw [frobeniusMap_three]
    exact h6 (x 0) (x 1) (x 2)

end LowDegree

section VanishingMono

variable {A B : Type*} [Ring A] [CommRing B]

/-- If the $m$-Frobenius map of a central map `f : A →+ B` vanishes identically, then $f_n = 0$
for all $n \ge m$. -/
theorem frobeniusMap_eq_zero_of_le (f : A →+ B) (hf : IsCentral f) {m : ℕ}
    (hm : ∀ a : Fin m → A, frobeniusMap f hf m a = 0) {n : ℕ} (hmn : m ≤ n) (a : Fin n → A) :
    frobeniusMap f hf n a = 0 := by
  induction n, hmn using Nat.le_induction with
  | base => exact hm a
  | succ k _ ih =>
    rw [frobeniusMap_succ f hf k a, ih (a ∘ Fin.castSucc), mul_zero, zero_sub]
    simp [ih]

/-- If $f_m = 0$, then `frobeniusMapOn f hf` vanishes on any finite type of cardinality at least
`m`. -/
theorem frobeniusMapOn_eq_zero_of_le (f : A →+ B) (hf : IsCentral f) {m : ℕ}
    (hm : ∀ a : Fin m → A, frobeniusMap f hf m a = 0) {α : Type*} [Fintype α]
    (h : m ≤ Fintype.card α) (a : α → A) :
    frobeniusMapOn f hf a = 0 := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  rw [← frobeniusMap_fin_equiv f hf e a]
  exact frobeniusMap_eq_zero_of_le f hf hm h (a ∘ e)

/-- If $f_m = 0$, then `frobeniusMapFinset f hf P` vanishes for any finset `P` of cardinality at
least `m`. -/
theorem frobeniusMapFinset_eq_zero_of_le (f : A →+ B) (hf : IsCentral f) {m : ℕ}
    (hm : ∀ a : Fin m → A, frobeniusMap f hf m a = 0) {α : Type*} {P : Finset α}
    (h : m ≤ P.card) (a : α → A) :
    frobeniusMapFinset f hf P a = 0 := by
  rw [frobeniusMapFinset_apply]
  exact frobeniusMapOn_eq_zero_of_le f hf hm (by simpa using h) (fun x : P ↦ a x.1)

/-- Every Frobenius $n$-homomorphism is also an $m$-homomorphism for all $m \ge n$. -/
theorem IsFrobeniusHom.mono {f : A →+ B} {n : ℕ} (h : IsFrobeniusHom f n) {m : ℕ}
    (hnm : n ≤ m) :
    IsFrobeniusHom f m :=
  isFrobeniusHom_of_isCentral h.isCentral fun a ↦
    frobeniusMap_eq_zero_of_le f h.isCentral h.frobeniusMap_succ_eq_zero (Nat.succ_le_succ hnm) a

end VanishingMono

end Papers.arxiv_2604_13619
