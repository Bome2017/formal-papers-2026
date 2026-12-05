module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02751.EffectiveSkew
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective Commutative Polynomial Factorization over `ℚ` and Lagrange Interpolation

This file provides genuine Turing-computable (`Mathlib.Computability.Computable`) algorithms for:
1. Combinatorial list generators (`listCartesianProd`, `listSublists`, `intDivisors`);
2. Lagrange interpolation over any effective characteristic-zero field `F`;
3. Complete factorization and irreducibility testing in `ℚ[X]` via Kronecker's finite evaluation
   method and Gauss's Lemma.

## Main definitions

- `Papers.arxiv_2607_02751.lagrangeInterp`: computable Lagrange interpolation at `0, 1, …, d`.
- `Papers.arxiv_2607_02751.listCartesianProd`, `listSublists`, `intDivisors`.
- `Papers.arxiv_2607_02751.isIrredRatPoly`, `factorRatPoly`: Kronecker irreducibility test
  and complete factorization in `ℚ[X]`.

## Main results

- `Papers.arxiv_2607_02751.lagrangeInterp_unique`, `comp_lagrangeInterp`.
- `Papers.arxiv_2607_02751.isIrredRatPoly_iff`, `comp_isIrredRatPoly`,
  `factorRatPoly_spec`, `comp_factorRatPoly`.
-/

public section

open scoped Polynomial NumberField

namespace Papers.arxiv_2607_02751

section CombinatorialLists

/-! ### Computable Combinatorial List Generators -/

theorem computable_list_flatMap {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → List σ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).flatMap (g a) := by
  have hmap := computable_list_map hf hg
  exact (Primrec.list_flatten.to_comp.comp hmap).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]

/-- Finite Cartesian product `l_0 × l_1 × … × l_{k-1}` as a list of lists. -/
def listCartesianProd {α : Type*} (ls : List (List α)) : List (List α) :=
  ls.foldr (fun l acc => l.flatMap fun x => acc.map (x :: ·)) [[]]

theorem mem_listCartesianProd {α : Type*} {ls : List (List α)} {xs : List α} :
    xs ∈ listCartesianProd ls ↔
      ∃ hlen : xs.length = ls.length, ∀ (i : ℕ) (hi : i < ls.length),
        xs[i]'(hlen ▸ hi) ∈ ls[i]'hi := by
  induction ls generalizing xs with
  | nil =>
    simp only [listCartesianProd, List.foldr_nil, List.mem_singleton, List.length_nil]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | cons l ls ih =>
    simp only [listCartesianProd, List.foldr_cons, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, ys, hys, rfl⟩
      obtain ⟨hylen, hyi⟩ := (ih (xs := ys)).mp hys
      refine ⟨by simp [hylen], fun i hi => ?_⟩
      cases i with
      | zero => exact hx
      | succ i => simpa using hyi i (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨hlen, hmem⟩
      cases xs with
      | nil => simp at hlen
      | cons x ys =>
        have hx : x ∈ l := hmem 0 (Nat.succ_pos _)
        have hys : ys ∈ listCartesianProd ls := (ih (xs := ys)).mpr
          ⟨by simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; exact hlen,
           fun i hi => by simpa using hmem (i + 1) (Nat.succ_lt_succ hi)⟩
        exact ⟨x, hx, ys, hys, rfl⟩

theorem comp_listCartesianProd {α : Type*} [Primcodable α] :
    Computable (@listCartesianProd α) := by
  have hinner : Computable₂ fun (x : α) (acc : List (List α)) => acc.map (x :: ·) :=
    computable_list_map Computable.snd
      (Computable₂.comp Primrec.list_cons.to_comp
        (Computable.fst.comp Computable.fst) Computable.snd)
  have hstep : Computable₂ fun (_ : List (List α)) (p : List α × List (List α)) =>
      p.1.flatMap fun x => p.2.map (x :: ·) :=
    computable_list_flatMap (Computable.fst.comp Computable.snd)
      (hinner.comp Computable.snd (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
  exact computable_list_foldr Computable.id (Computable.const ([[]] : List (List α))) hstep

/-- All sublists (preserving order) of a list `l`. -/
def listSublists {α : Type*} (l : List α) : List (List α) :=
  l.foldr (fun x acc => acc ++ acc.map (x :: ·)) [[]]

theorem mem_listSublists {α : Type*} {l s : List α} :
    s ∈ listSublists l ↔ s.Sublist l := by
  induction l generalizing s with
  | nil =>
    simp [listSublists]
  | cons x t ih =>
    simp only [listSublists, List.foldr_cons, List.mem_append, List.mem_map]
    constructor
    · rintro (hs | ⟨s', hs', rfl⟩)
      · exact List.Sublist.cons x (ih.mp hs)
      · exact List.Sublist.cons_cons x (ih.mp hs')
    · intro hsub
      cases hsub with
      | cons _ h' => exact Or.inl (ih.mpr h')
      | cons_cons _ h' => exact Or.inr ⟨_, ih.mpr h', rfl⟩

theorem comp_listSublists {α : Type*} [Primcodable α] :
    Computable (@listSublists α) := by
  have hmap : Computable fun p : List α × (α × List (List α)) => p.2.2.map (p.2.1 :: ·) :=
    computable_list_map (Computable.snd.comp Computable.snd)
      (Computable₂.comp Primrec.list_cons.to_comp
        (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
  have hstep : Computable₂ fun (_ : List α) (p : α × List (List α)) =>
      p.2 ++ p.2.map (p.1 :: ·) :=
    Computable₂.comp Primrec.list_append.to_comp
      (Computable.snd.comp Computable.snd) hmap
  exact computable_list_foldr Computable.id (Computable.const ([[]] : List (List α))) hstep

/-- All signed divisors `± d` (`1 ≤ d ≤ n`, `d ∣ n`) of a positive natural number `n`,
encoded as `SymRat` values. -/
def intDivisors (n : ℕ) : List SymRat :=
  (((List.range n).map (· + 1)).filter fun d => decide (n % d = 0)).flatMap fun d =>
    [(false, d, 0), (true, d, 0)]

theorem mem_intDivisors_of_dvd {n : ℕ} (hn : n ≠ 0) {z : ℤ} (hz : z ∣ (n : ℤ)) :
    ∃ c ∈ intDivisors n, symRatVal c = (z : ℚ) := by
  have hz0 : z ≠ 0 := by
    intro h0; subst h0; exact hn (Int.ofNat_eq_zero.mp (zero_dvd_iff.mp hz))
  have hdvd_nat : z.natAbs ∣ n := Int.natAbs_dvd_natAbs.mpr hz
  have hd_pos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
  have hd_le : z.natAbs ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd_nat
  have hmod : n % z.natAbs = 0 := Nat.mod_eq_zero_of_dvd hdvd_nat
  have hmem_filt : z.natAbs ∈ ((List.range n).map (· + 1)).filter fun d => decide (n % d = 0) := by
    rw [List.mem_filter, List.mem_map]
    exact ⟨⟨z.natAbs - 1, List.mem_range.mpr (by omega), by omega⟩, by simp [hmod]⟩
  by_cases hneg : z < 0
  · refine ⟨(true, z.natAbs, 0), List.mem_flatMap.mpr ⟨z.natAbs, hmem_filt, by simp⟩, ?_⟩
    have hcast : (z.natAbs : ℚ) = ((z.natAbs : ℤ) : ℚ) := rfl
    simp only [symRatVal_eq, ↓reduceIte, neg_mul, one_mul, Nat.zero_add, Nat.cast_one, div_one]
    rw [hcast, Int.ofNat_natAbs_of_nonpos (le_of_lt hneg), Int.cast_neg, neg_neg]
  · refine ⟨(false, z.natAbs, 0), List.mem_flatMap.mpr ⟨z.natAbs, hmem_filt, by simp⟩, ?_⟩
    have hcast : (z.natAbs : ℚ) = ((z.natAbs : ℤ) : ℚ) := rfl
    simp only [symRatVal_eq, Bool.false_eq_true, ↓reduceIte, one_mul, Nat.zero_add, Nat.cast_one,
      div_one]
    rw [hcast, Int.natAbs_of_nonneg (not_lt.mp hneg)]

theorem comp_intDivisors : Computable intDivisors := by
  have hpos : Computable fun n : ℕ => (List.range n).map (· + 1) :=
    computable_list_map Primrec.list_range.to_comp (Primrec.succ.to_comp.comp Computable.snd).to₂
  have hfilt : Computable fun n : ℕ =>
      ((List.range n).map (· + 1)).filter fun d => decide (n % d = 0) :=
    computable_list_filter hpos
      (Primrec.eq.decide.to_comp.comp
        (Primrec.nat_mod.to_comp.comp Computable.fst Computable.snd)
        (Computable.const 0)).to₂
  have hpair : Computable fun d : ℕ => ([(false, d, 0), (true, d, 0)] : List SymRat) :=
    Computable₂.comp Primrec.list_cons.to_comp
      (Computable.pair (Computable.const false)
        (Computable.pair Computable.id (Computable.const 0)))
      (Computable₂.comp Primrec.list_cons.to_comp
        (Computable.pair (Computable.const true)
          (Computable.pair Computable.id (Computable.const 0)))
        (Computable.const ([] : List SymRat)))
  exact computable_list_flatMap hfilt (hpair.comp Computable.snd).to₂

end CombinatorialLists

section LagrangeSection

/-! ### Effective Natural/Rational Embeddings and Lagrange Interpolation -/

variable {F : Type*} [Field F] (E : EffectiveField F)

/-- Effective code for `(n : F)`. -/
def natCode : ℕ → E.Code
  | 0 => E.zero
  | n + 1 => E.add (natCode n) E.one

theorem val_natCode (n : ℕ) : E.val (natCode E n) = (n : F) := by
  induction n with
  | zero => simp [natCode, E.val_zero]
  | succ n ih => simp [natCode, E.val_add, E.val_one, ih]

theorem comp_natCode : @Computable ℕ E.Code _ E.prim (natCode E) := by
  let _ : Primcodable E.Code := E.prim
  have hrec : Computable fun n : ℕ =>
      Nat.rec (motive := fun _ => E.Code) E.zero (fun _ ih => E.add ih E.one) n :=
    Computable.nat_rec Computable.id (Computable.const E.zero)
      (E.comp_add.comp (Computable.snd.comp Computable.snd) (Computable.const E.one)).to₂
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    change E.add (Nat.rec (motive := fun _ => E.Code) E.zero (fun _ ih => E.add ih E.one) n) E.one =
      E.add (natCode E n) E.one
    rw [ih]

/-- Effective code for `(symRatVal r : F)` when `F` has characteristic zero. -/
def ratToCode (r : SymRat) : E.Code :=
  let mag := E.div (natCode E r.2.1) (natCode E (r.2.2 + 1))
  cond r.1 (E.neg mag) mag

theorem val_ratToCode [CharZero F] (r : SymRat) :
    E.val (ratToCode E r) = (symRatVal r : F) := by
  rcases r with ⟨s, n, d⟩
  cases s <;>
    simp [ratToCode, symRatVal_eq, E.val_neg, E.val_div, val_natCode]

theorem comp_ratToCode : @Computable SymRat E.Code _ E.prim (ratToCode E) := by
  let _ : Primcodable E.Code := E.prim
  have hmag : Computable fun r : SymRat => E.div (natCode E r.2.1) (natCode E (r.2.2 + 1)) :=
    E.comp_div.comp
      ((comp_natCode E).comp (Computable.fst.comp Computable.snd))
      ((comp_natCode E).comp (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd)))
  exact Computable.cond Computable.fst (E.comp_neg.comp hmag) hmag

/-- Lagrange basis polynomial `L_{d, j}(X) = ∏_{k ≤ d, k ≠ j} (X - k) / (j - k)`. -/
def lagrangeBasis (d j : ℕ) : List E.Code :=
  let ks := (List.range (d + 1)).filter fun k => !(k == j)
  polyProdList E (ks.map fun k =>
    let denom := E.sub (natCode E j) (natCode E k)
    polyScale E (E.inv denom) [E.neg (natCode E k), E.one])

theorem natDegree_lagrangeBasis_le {d j : ℕ} (hj : j ≤ d) :
    (polyVal E (lagrangeBasis E d j)).natDegree ≤ d := by
  rw [lagrangeBasis, polyVal_prodList]
  have hprod_le : ∀ (l : List (List E.Code)),
      (∀ p ∈ l, (polyVal E p).natDegree ≤ 1) →
      (l.map (polyVal E)).prod.natDegree ≤ l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons p t ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons]
      have h1 := Polynomial.natDegree_mul_le (p := polyVal E p) (q := (t.map (polyVal E)).prod)
      have h2 := hl p List.mem_cons_self
      have h3 := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      omega
  have hdeg1 : ∀ p ∈ ((List.range (d + 1)).filter fun k => !(k == j)).map
      (fun k => polyScale E (E.inv (E.sub (natCode E j) (natCode E k)))
        [E.neg (natCode E k), E.one]),
      (polyVal E p).natDegree ≤ 1 := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨k, _, rfl⟩
    rw [polyVal_scale]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [polyVal_cons, polyVal_cons, polyVal_nil, mul_zero, add_zero, E.val_one, map_one, mul_one]
    exact le_trans (Polynomial.natDegree_add_le _ _) (by simp)
  have hlen : (((List.range (d + 1)).filter fun k => !(k == j)).map
      (fun k => polyScale E (E.inv (E.sub (natCode E j) (natCode E k)))
        [E.neg (natCode E k), E.one])).length ≤ d := by
    rw [List.length_map]
    have hlt : ((List.range (d + 1)).filter fun k => !(k == j)).length <
        (List.range (d + 1)).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨j, List.mem_range.mpr (by omega), by simp⟩
    rw [List.length_range] at hlt
    omega
  exact le_trans (hprod_le _ hdeg1) hlen

theorem lagrangeBasis_eval [CharZero F] {d j i : ℕ} (hi : i ≤ d) :
    (polyVal E (lagrangeBasis E d j)).eval (i : F) = if i = j then 1 else 0 := by
  rw [lagrangeBasis, polyVal_prodList, Polynomial.eval_list_prod]
  rw [List.map_map, List.map_map]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine List.prod_eq_one fun x hx => ?_
    rw [List.mem_map] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rw [List.mem_filter] at hk
    have hki : k ≠ i := by simpa using hk.2
    have hne : ((i : F) - (k : F)) ≠ 0 := by
      intro hz
      have heq : (i : F) = (k : F) := sub_eq_zero.mp hz
      exact hki (Nat.cast_injective heq).symm
    simp only [Function.comp_apply, polyVal_scale, polyVal_cons, polyVal_nil, mul_zero, add_zero,
      E.val_one, map_one, mul_one, E.val_inv, E.val_sub, E.val_neg, val_natCode,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
    rw [← sub_eq_neg_add, inv_mul_cancel₀ hne]
  · simp only [hij, ↓reduceIte]
    refine List.prod_eq_zero ?_
    rw [List.mem_map]
    refine ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hij]⟩, ?_⟩
    simp only [Function.comp_apply, polyVal_scale, polyVal_cons, polyVal_nil, mul_zero, add_zero,
      E.val_one, map_one, mul_one, E.val_neg, val_natCode, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, neg_add_cancel, mul_zero]

/-- Lagrange interpolating polynomial through `(0, vals[0]), …, (d, vals[d])` with
`d = vals.length - 1`. -/
def lagrangeInterp (vals : List E.Code) : List E.Code :=
  let d := vals.length - 1
  (List.range vals.length).foldr
    (fun j acc => polyAdd E (polyScale E (vals.getD j E.zero) (lagrangeBasis E d j)) acc) []

theorem natDegree_lagrangeInterp_le (vals : List E.Code) :
    (polyVal E (lagrangeInterp E vals)).natDegree ≤ vals.length - 1 := by
  rw [lagrangeInterp]
  set d := vals.length - 1
  suffices ∀ l : List ℕ, (∀ j ∈ l, j ≤ d) →
      (polyVal E (l.foldr
        (fun j acc => polyAdd E (polyScale E (vals.getD j E.zero) (lagrangeBasis E d j)) acc)
        [])).natDegree ≤ d by
    exact this (List.range vals.length) fun j hj => by
      have hlt := List.mem_range.mp hj
      omega
  intro l hl
  induction l with
  | nil => simp [polyVal_nil]
  | cons j t ih =>
    rw [List.foldr_cons, polyVal_add, polyVal_scale]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
        (natDegree_lagrangeBasis_le E (hl j List.mem_cons_self))
    · exact ih fun k hk => hl k (List.mem_cons_of_mem _ hk)

theorem lagrangeInterp_eval [CharZero F] (vals : List E.Code) {i : ℕ} (hi : i < vals.length) :
    (polyVal E (lagrangeInterp E vals)).eval (i : F) = E.val (vals.getD i E.zero) := by
  rw [lagrangeInterp]
  set d := vals.length - 1
  have hid : i ≤ d := by omega
  have hsum : ∀ (l : List ℕ),
      (polyVal E (l.foldr
        (fun j acc => polyAdd E (polyScale E (vals.getD j E.zero) (lagrangeBasis E d j)) acc)
        [])).eval (i : F) =
      (l.map fun j => E.val (vals.getD j E.zero) *
        (polyVal E (lagrangeBasis E d j)).eval (i : F)).sum := by
    intro l
    induction l with
    | nil => simp [polyVal_nil]
    | cons j t ih =>
      rw [List.foldr_cons, polyVal_add, polyVal_scale, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, ih, List.map_cons, List.sum_cons]
  rw [hsum]
  have hmap : ((List.range vals.length).map fun j =>
      E.val (vals.getD j E.zero) * (polyVal E (lagrangeBasis E d j)).eval (i : F)) =
      (List.range vals.length).map fun j => if i = j then E.val (vals.getD j E.zero) else 0 := by
    refine List.map_congr_left fun j _ => ?_
    rw [lagrangeBasis_eval E hid]
    split_ifs <;> simp
  rw [hmap]
  have hkr : ∀ (n : ℕ), i < n →
      ((List.range n).map fun j => if i = j then E.val (vals.getD j E.zero) else 0).sum =
        E.val (vals.getD i E.zero) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      by_cases hin : i = n
      · subst hin
        have hzero : ((List.range i).map fun j =>
            if i = j then E.val (vals.getD j E.zero) else 0).sum = 0 := by
          refine List.sum_eq_zero fun x hx => ?_
          rw [List.mem_map] at hx
          rcases hx with ⟨j, hj, rfl⟩
          have hlt := List.mem_range.mp hj
          have hne : i ≠ j := by omega
          simp [hne]
        rw [hzero, zero_add]
        simp
      · have hlt : i < n := by omega
        rw [ih hlt]
        simp [hin]
  exact hkr vals.length hi

/-- Uniqueness of Lagrange interpolation over a characteristic-zero field: any polynomial of
degree `≤ d` agreeing with `vals` at `0, 1, …, d` equals `polyVal E (lagrangeInterp E vals)`. -/
theorem lagrangeInterp_unique [CharZero F] {d : ℕ} {vals : List E.Code} (hlen : vals.length = d + 1)
    {Q : F[X]} (hdeg : Q.natDegree ≤ d)
    (heval : ∀ i ≤ d, Q.eval (i : F) = E.val (vals.getD i E.zero)) :
    polyVal E (lagrangeInterp E vals) = Q := by
  classical
  by_contra hne
  let R : F[X] := polyVal E (lagrangeInterp E vals) - Q
  have hR0 : R ≠ 0 := sub_ne_zero.mpr hne
  have hRdeg : R.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ hdeg)
    have h1 := natDegree_lagrangeInterp_le E vals
    omega
  have hroot : ∀ i ∈ Finset.range (d + 1), (i : F) ∈ R.roots := by
    intro i hi
    have hlt := Finset.mem_range.mp hi
    rw [Polynomial.mem_roots hR0, Polynomial.IsRoot, Polynomial.eval_sub,
      lagrangeInterp_eval E vals (by omega), heval i (by omega), sub_self]
  let S : Finset F := (Finset.range (d + 1)).image (Nat.cast : ℕ → F)
  have hScard : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hSsub : S.val ≤ R.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact hroot i hi
  have hcard_le : S.card ≤ R.roots.card := Multiset.card_le_card hSsub
  have hroots_le : R.roots.card ≤ R.natDegree := Polynomial.card_roots' R
  omega

private theorem comp_lagrangeBasis_aux {C : Type} [Primcodable C]
    (one : C) (natC : ℕ → C) (subC : C → C → C) (negC : C → C) (invC : C → C)
    (scaleL : C → List C → List C) (prodL : List (List C) → List C)
    (hnat : Computable natC) (hsub : Computable₂ subC) (hneg : Computable negC)
    (hinv : Computable invC) (hscale : Computable₂ scaleL) (hprod : Computable prodL) :
    Computable₂ (fun (d j : ℕ) =>
      prodL (((List.range (d + 1)).filter fun k => !(k == j)).map fun k =>
        scaleL (invC (subC (natC j) (natC k))) [negC (natC k), one])) := by
  have hks : Computable fun dj : ℕ × ℕ => (List.range (dj.1 + 1)).filter fun k => !(k == dj.2) :=
    computable_list_filter
      (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp Computable.fst))
      (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp Computable.snd
        (Computable.snd.comp Computable.fst))).to₂
  have hfac : Computable₂ fun (dj : ℕ × ℕ) (k : ℕ) =>
      scaleL (invC (subC (natC dj.2) (natC k))) [negC (natC k), one] := by
    have hcoeff : Computable fun p : (ℕ × ℕ) × ℕ =>
        invC (subC (natC p.1.2) (natC p.2)) :=
      hinv.comp (Computable₂.comp hsub (hnat.comp (Computable.snd.comp Computable.fst))
        (hnat.comp Computable.snd))
    have hlin : Computable fun p : (ℕ × ℕ) × ℕ => ([negC (natC p.2), one] : List C) :=
      Computable₂.comp Primrec.list_cons.to_comp
        (hneg.comp (hnat.comp Computable.snd))
        (Computable.const ([one] : List C))
    exact Computable₂.comp hscale hcoeff hlin
  exact hprod.comp (computable_list_map hks hfac)

theorem comp_lagrangeBasis : @Computable₂ ℕ ℕ (List E.Code) _ _ (@Primcodable.list _ E.prim)
    (lagrangeBasis E) :=
  @comp_lagrangeBasis_aux E.Code E.prim E.one (natCode E) E.sub E.neg E.inv
    (polyScale E) (polyProdList E)
    (comp_natCode E) E.comp_sub E.comp_neg E.comp_inv (comp_polyScale E) (comp_polyProdList E)

private theorem comp_lagrangeInterp_aux {C : Type} [Primcodable C]
    (zero : C) (addL : List C → List C → List C) (scaleL : C → List C → List C)
    (basisL : ℕ → ℕ → List C)
    (hadd : Computable₂ addL) (hscale : Computable₂ scaleL) (hbasis : Computable₂ basisL) :
    Computable (fun vals : List C =>
      (List.range vals.length).foldr
        (fun j acc => addL (scaleL (vals.getD j zero) (basisL (vals.length - 1) j)) acc) []) := by
  have hrange : Computable fun vals : List C => List.range vals.length :=
    Primrec.list_range.to_comp.comp Primrec.list_length.to_comp
  have hstep : Computable₂ fun (vals : List C) (p : ℕ × List C) =>
      addL (scaleL (vals.getD p.1 zero) (basisL (vals.length - 1) p.1)) p.2 := by
    have hget : Computable fun q : List C × (ℕ × List C) => q.1.getD q.2.1 zero :=
      (Primrec.list_getD zero).to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
    have hbas : Computable fun q : List C × (ℕ × List C) => basisL (q.1.length - 1) q.2.1 :=
      Computable₂.comp hbasis
        (Computable₂.comp Primrec.nat_sub.to_comp
          (Primrec.list_length.to_comp.comp Computable.fst) (Computable.const 1))
        (Computable.fst.comp Computable.snd)
    exact Computable₂.comp hadd (Computable₂.comp hscale hget hbas)
      (Computable.snd.comp Computable.snd)
  exact computable_list_foldr hrange (Computable.const ([] : List C)) hstep

theorem comp_lagrangeInterp : @Computable (List E.Code) (List E.Code)
    (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) (lagrangeInterp E) :=
  @comp_lagrangeInterp_aux E.Code E.prim E.zero (polyAdd E) (polyScale E) (lagrangeBasis E)
    (comp_polyAdd E) (comp_polyScale E) (comp_lagrangeBasis E)

end LagrangeSection

section KroneckerRat

/-! ### Kronecker Irreducibility Test and Complete Factorization in `ℚ[X]` -/

/-- Symbolic integer `(neg?, abs)` representing `± abs ∈ ℤ`. -/
abbrev SymInt : Type := Bool × ℕ

/-- Decode a `SymInt` code into `ℤ`. -/
def symIntVal (z : SymInt) : ℤ := if z.1 then -(z.2 : ℤ) else (z.2 : ℤ)

/-- Clear all denominators of a rational polynomial `p ∈ ℚ[X]` to obtain an integer polynomial
`q ∈ ℤ[X]` with `(intPolyVal q).map (algebraMap ℤ ℚ) = C (L : ℚ) * polyVal p` (`L ≥ 1`). -/
noncomputable def clearDenomRat (p : List effectiveRat.Code) : List SymInt :=
  let rs := p.map codeToSymRat
  let L := rs.foldr (fun r acc => (r.2.2 + 1) * acc) 1
  rs.map fun r => (r.1, r.2.1 * (L / (r.2.2 + 1)))

/-- Decode a coefficient list of `SymInt` codes into `ℤ[X]`. -/
noncomputable def intPolyVal (cs : List SymInt) : ℤ[X] :=
  cs.foldr (fun c acc => Polynomial.C (symIntVal c) + Polynomial.X * acc) 0

private def symIntAdd (a b : SymInt) : SymInt :=
  cond (a.1 == b.1) (a.1, a.2 + b.2)
    (if a.2 ≤ b.2 then (b.1, b.2 - a.2) else (a.1, a.2 - b.2))

private def symIntMulNat (a : SymInt) (k : ℕ) : SymInt := (a.1, a.2 * k)

private def intPolyEvalNat (q : List SymInt) (k : ℕ) : SymInt :=
  q.foldr (fun c acc => symIntAdd c (symIntMulNat acc k)) (false, 0)

private theorem symIntVal_add (a b : SymInt) :
    symIntVal (symIntAdd a b) = symIntVal a + symIntVal b := by
  rcases a with ⟨sa, na⟩; rcases b with ⟨sb, nb⟩
  cases sa <;> cases sb
  · simp [symIntAdd, symIntVal]
  · by_cases hle : na ≤ nb
    · have hbe : (false == true) = false := rfl
      simp [symIntAdd, hbe, hle, symIntVal, Int.ofNat_sub hle]; omega
    · have hlt : nb ≤ na := Nat.le_of_not_ge hle
      have hbe : (false == true) = false := rfl
      simp [symIntAdd, hbe, hle, symIntVal, Int.ofNat_sub hlt]; omega
  · by_cases hle : na ≤ nb
    · have hbe : (true == false) = false := rfl
      simp [symIntAdd, hbe, hle, symIntVal, Int.ofNat_sub hle]; omega
    · have hlt : nb ≤ na := Nat.le_of_not_ge hle
      have hbe : (true == false) = false := rfl
      simp [symIntAdd, hbe, hle, symIntVal, Int.ofNat_sub hlt]; omega
  · simp [symIntAdd, symIntVal]; omega

private theorem intPolyEvalNat_val (q : List SymInt) (k : ℕ) :
    symIntVal (intPolyEvalNat q k) = (intPolyVal q).eval (k : ℤ) := by
  induction q with
  | nil => simp [intPolyEvalNat, intPolyVal, symIntVal]
  | cons c cs ih =>
    rw [intPolyEvalNat, List.foldr_cons, symIntVal_add, ← intPolyEvalNat]
    have hmul : symIntVal (symIntMulNat (intPolyEvalNat cs k) k) =
        (k : ℤ) * symIntVal (intPolyEvalNat cs k) := by
      rcases intPolyEvalNat cs k with ⟨s, n⟩
      cases s <;> simp [symIntMulNat, symIntVal] <;> ring
    rw [hmul, ih]
    simp only [intPolyVal, List.foldr_cons, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]

private theorem clearDenomRat_spec (p : List effectiveRat.Code) :
    ∃ L : ℕ, 0 < L ∧
      (intPolyVal (clearDenomRat p)).map (algebraMap ℤ ℚ) =
        Polynomial.C (L : ℚ) * polyVal effectiveRat p := by
  let rs := p.map codeToSymRat
  let L := rs.foldr (fun r acc => (r.2.2 + 1) * acc) 1
  have hL_pos : 0 < L := by
    change 0 < rs.foldr (fun r acc => (r.2.2 + 1) * acc) 1
    induction rs with
    | nil => simp
    | cons r t ih =>
      simp only [List.foldr_cons]
      exact Nat.mul_pos (Nat.succ_pos _) ih
  have hL_dvd : ∀ r ∈ rs, (r.2.2 + 1) ∣ L := by
    change ∀ r ∈ rs, (r.2.2 + 1) ∣ rs.foldr (fun r acc => (r.2.2 + 1) * acc) 1
    induction rs with
    | nil => intro r hr; exact absurd hr List.not_mem_nil
    | cons a t ih =>
      intro r hr
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hr with rfl | ht
      · exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (ih r ht) _
  refine ⟨L, hL_pos, ?_⟩
  have hgen : ∀ (l : List effectiveRat.Code),
      (∀ c ∈ l, ((codeToSymRat c).2.2 + 1) ∣ L) →
      (intPolyVal ((l.map codeToSymRat).map fun r => (r.1, r.2.1 * (L / (r.2.2 + 1))))).map
        (algebraMap ℤ ℚ) = Polynomial.C (L : ℚ) * polyVal effectiveRat l := by
    intro l hl
    induction l with
    | nil => simp [intPolyVal, polyVal_nil]
    | cons c cs ih =>
      simp only [List.map_cons, intPolyVal, List.foldr_cons, Polynomial.map_add,
        Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, polyVal_cons, mul_add]
      rw [← intPolyVal, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
      congr 1
      · rw [← map_mul]
        congr 1
        set r := codeToSymRat c
        have hdvd : (r.2.2 + 1) ∣ L := hl c List.mem_cons_self
        have hmul_div : (r.2.2 + 1) * (L / (r.2.2 + 1)) = L := Nat.mul_div_cancel' hdvd
        have hdne : ((r.2.2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hval : effectiveRat.val c = symRatVal r := (val_codeToSymRat c).symm
        rw [hval]
        rcases r with ⟨s, n, d⟩
        have hq : (n : ℚ) * ((L / (d + 1) : ℕ) : ℚ) = (L : ℚ) * ((n : ℚ) / ((d + 1 : ℕ) : ℚ)) := by
          have h1 : ((d + 1 : ℕ) : ℚ) * ((L / (d + 1) : ℕ) : ℚ) = (L : ℚ) := by
            exact_mod_cast hmul_div
          rw [← h1]
          field_simp
        cases s
        · simp only [symIntVal, symRatVal_eq, Bool.false_eq_true, ↓reduceIte, one_mul,
            eq_intCast, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, hq]
        · simp only [symIntVal, symRatVal_eq, ↓reduceIte, neg_mul, one_mul, eq_intCast,
            Int.cast_neg, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, hq, mul_neg]
      · ring
  exact hgen p fun c hc => hL_dvd (codeToSymRat c) (List.mem_map_of_mem hc)

/-- Kronecker finite irreducibility decision procedure for `ℚ[X]`: returns `true` iff
`polyVal effectiveRat p` is irreducible in `ℚ[X]`. -/
noncomputable def isIrredRatPoly (p : List effectiveRat.Code) : Bool :=
  let n := polyDeg effectiveRat p
  if n ≤ 0 then false
  else if n == 1 then true
  else
    let q := clearDenomRat p
    let hasSmallRoot := (List.range (n + 1)).any fun k => (intPolyEvalNat q k).2 == 0
    if hasSmallRoot then false
    else
      let hasFactor := ((List.range (n / 2)).map (· + 1)).any fun d =>
        let divLists := (List.range (d + 1)).map fun k =>
          (intDivisors (intPolyEvalNat q k).2).map symRatToCode
        (listCartesianProd divLists).any fun vals =>
          let h := lagrangeInterp effectiveRat vals
          (polyDeg effectiveRat h == d) && polyDvdBool effectiveRat h p
      !hasFactor

theorem isIrredRatPoly_iff (p : List effectiveRat.Code) :
    isIrredRatPoly p = true ↔ Irreducible (polyVal effectiveRat p) := by
  unfold isIrredRatPoly
  set f := polyVal effectiveRat p
  have hdeg : polyDeg effectiveRat p = f.natDegree := polyDeg_eq_natDegree effectiveRat p
  rw [hdeg]
  by_cases h0 : f.natDegree ≤ 0
  · simp only [h0, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hirr
    have hpos := hirr.natDegree_pos
    omega
  · simp only [h0, ↓reduceIte]
    by_cases h1 : f.natDegree = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte, true_iff]
      exact Polynomial.irreducible_of_degree_eq_one (by
        rw [Polynomial.degree_eq_natDegree (by intro hz; rw [hz] at h1; simp at h1), h1]; rfl)
    · have h1f : (f.natDegree == 1) = false := beq_false_of_ne h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      have hge2 : 2 ≤ f.natDegree := by omega
      have hf0 : f ≠ 0 := by intro hz; rw [hz] at hge2; simp at hge2
      set q := clearDenomRat p
      obtain ⟨L, hL_pos, hq_map⟩ := clearDenomRat_spec p
      have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL_pos)
      have hq_ne : intPolyVal q ≠ 0 := by
        intro hz
        rw [hz, Polynomial.map_zero] at hq_map
        have hCne : (Polynomial.C (L : ℚ) : ℚ[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hL_ne
        exact mul_ne_zero hCne hf0 hq_map.symm
      by_cases hroot : ((List.range (f.natDegree + 1)).any fun k =>
          (intPolyEvalNat q k).2 == 0) = true
      · simp only [hroot, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hirr
        rw [List.any_eq_true] at hroot
        rcases hroot with ⟨k, hk, hk0⟩
        have hval0 : (intPolyVal q).eval (k : ℤ) = 0 := by
          rw [← intPolyEvalNat_val]
          have h2 : (intPolyEvalNat q k).2 = 0 := beq_iff_eq.mp hk0
          rcases hqeq : intPolyEvalNat q k with ⟨s, n⟩
          rw [hqeq] at h2
          subst h2
          cases s <;> simp [symIntVal]
        have hf_root : f.eval (k : ℚ) = 0 := by
          have hev := congrArg (Polynomial.eval (k : ℚ)) hq_map
          have hmap_ev : Polynomial.eval (k : ℚ) ((intPolyVal q).map (algebraMap ℤ ℚ)) =
              algebraMap ℤ ℚ ((intPolyVal q).eval (k : ℤ)) := by
            rw [Polynomial.eval_map, show (k : ℚ) = algebraMap ℤ ℚ (k : ℤ) by simp]
            exact (Polynomial.hom_eval₂ (intPolyVal q) (RingHom.id ℤ) (algebraMap ℤ ℚ) (k : ℤ)).symm
          rw [hmap_ev, hval0, map_zero, Polynomial.eval_mul, Polynomial.eval_C] at hev
          exact (mul_eq_zero.mp hev.symm).resolve_left hL_ne
        have hdvd : (Polynomial.X - Polynomial.C (k : ℚ)) ∣ f :=
          Polynomial.dvd_iff_isRoot.mpr hf_root
        rcases hdvd with ⟨g, hg⟩
        have hX_nu : ¬ IsUnit (Polynomial.X - Polynomial.C (k : ℚ)) :=
          (Polynomial.irreducible_X_sub_C (k : ℚ)).not_isUnit
        have hg_u : IsUnit g := (hirr.isUnit_or_isUnit hg).resolve_left hX_nu
        have hg_deg : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hg_u
        have hg0 : g ≠ 0 := hg_u.ne_zero
        have hfdeg := congrArg Polynomial.natDegree hg
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hg0,
          Polynomial.natDegree_X_sub_C, hg_deg] at hfdeg
        omega
      · have hrootf : ((List.range (f.natDegree + 1)).any fun k =>
            (intPolyEvalNat q k).2 == 0) = false := Bool.eq_false_iff.mpr hroot
        simp only [hrootf, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.eq_false_iff]
        constructor
        · intro hno
          rw [ne_eq, List.any_eq_true] at hno
          push Not at hno
          -- If `f` were reducible, Gauss's Lemma gives a primitive factor of degree `1 ≤ d ≤ n/2`
          have hprim_irred : Irreducible (intPolyVal q).primPart ↔ Irreducible f := by
            have h1 := Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)
              (Polynomial.isPrimitive_primPart (intPolyVal q))
            have hcont : intPolyVal q =
                Polynomial.C (intPolyVal q).content * (intPolyVal q).primPart :=
              Polynomial.eq_C_content_mul_primPart (intPolyVal q)
            have hcont_ne : ((intPolyVal q).content : ℚ) ≠ 0 := by
              have hc0 : (intPolyVal q).content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hq_ne
              exact_mod_cast hc0
            have hassoc : Associated ((intPolyVal q).primPart.map (algebraMap ℤ ℚ)) f := by
              have huC : IsUnit (Polynomial.C ((intPolyVal q).content / (L : ℚ))) :=
                (isUnit_iff_ne_zero.mpr (div_ne_zero hcont_ne hL_ne)).map Polynomial.C
              refine ⟨huC.unit, ?_⟩
              change (intPolyVal q).primPart.map (algebraMap ℤ ℚ) *
                Polynomial.C ((intPolyVal q).content / (L : ℚ)) = f
              have hmap_cont := congrArg (Polynomial.map (algebraMap ℤ ℚ)) hcont
              rw [hq_map, Polynomial.map_mul, Polynomial.map_C, eq_intCast] at hmap_cont
              have hC_inv : Polynomial.C (L : ℚ)⁻¹ * (Polynomial.C (L : ℚ) * f) = f := by
                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hL_ne, map_one, one_mul]
              calc (intPolyVal q).primPart.map (algebraMap ℤ ℚ) *
                    Polynomial.C ((intPolyVal q).content / (L : ℚ))
                  = Polynomial.C (L : ℚ)⁻¹ * (Polynomial.C ((intPolyVal q).content : ℚ) *
                      (intPolyVal q).primPart.map (algebraMap ℤ ℚ)) := by
                    rw [div_eq_mul_inv, map_mul]; ring
                _ = Polynomial.C (L : ℚ)⁻¹ * (Polynomial.C (L : ℚ) * f) := by rw [← hmap_cont]
                _ = f := hC_inv
            exact h1.trans hassoc.irreducible_iff
          rw [← hprim_irred]
          set P := (intPolyVal q).primPart
          have hP_ne : P ≠ 0 := Polynomial.primPart_ne_zero (intPolyVal q)
          have hP_prim : P.IsPrimitive := Polynomial.isPrimitive_primPart (intPolyVal q)
          have hP_deg : P.natDegree = f.natDegree := by
            rw [Polynomial.natDegree_primPart]
            have := congrArg Polynomial.natDegree hq_map
            rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
              Polynomial.natDegree_C_mul hL_ne] at this
            exact this
          have hP_nu : ¬ IsUnit P := by
            intro hu
            have hzd : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
            omega
          refine ⟨hP_nu, fun a b hab => ?_⟩
          by_contra hboth
          push Not at hboth
          have ha0 : a ≠ 0 := fun hz => hP_ne (by rw [hab, hz, zero_mul])
          have hb0 : b ≠ 0 := fun hz => hP_ne (by rw [hab, hz, mul_zero])
          have ha_prim : a.IsPrimitive :=
            Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr =>
              Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP_prim r
                (hab ▸ dvd_mul_of_dvd_left hr b)
          have hb_prim : b.IsPrimitive :=
            Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr =>
              Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP_prim r
                (hab ▸ dvd_mul_of_dvd_right hr a)
          have ha_pos : 0 < a.natDegree := by
            by_contra h0a
            have ha0d : a.natDegree = 0 := by omega
            have haC : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha0d
            have hcont1 : a.content = 1 := Polynomial.isPrimitive_iff_content_eq_one.mp ha_prim
            rw [haC, Polynomial.content_C] at hcont1
            have hu : IsUnit (a.coeff 0) :=
              (associated_normalize (a.coeff 0)).isUnit_iff.mpr (hcont1 ▸ isUnit_one)
            exact hboth.1 (haC ▸ hu.map Polynomial.C)
          have hb_pos : 0 < b.natDegree := by
            by_contra h0b
            have hb0d : b.natDegree = 0 := by omega
            have hbC : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb0d
            have hcont1 : b.content = 1 := Polynomial.isPrimitive_iff_content_eq_one.mp hb_prim
            rw [hbC, Polynomial.content_C] at hcont1
            have hu : IsUnit (b.coeff 0) :=
              (associated_normalize (b.coeff 0)).isUnit_iff.mpr (hcont1 ▸ isUnit_one)
            exact hboth.2 (hbC ▸ hu.map Polynomial.C)
          have hsum_deg : a.natDegree + b.natDegree = f.natDegree := by
            rw [← hP_deg, hab, Polynomial.natDegree_mul ha0 hb0]
          have hP_dvd : P ∣ intPolyVal q := Polynomial.primPart_dvd (intPolyVal q)
          -- Pick the smaller factor `g ∈ {a, b}` with `1 ≤ g.natDegree ≤ f.natDegree / 2`
          have hex_g : ∃ g : ℤ[X], g ∣ intPolyVal q ∧ 1 ≤ g.natDegree ∧
              g.natDegree ≤ f.natDegree / 2 := by
            by_cases hle : a.natDegree ≤ b.natDegree
            · exact ⟨a, dvd_trans ⟨b, hab⟩ hP_dvd, by omega, by omega⟩
            · exact ⟨b, dvd_trans ⟨a, by rw [mul_comm, hab]⟩ hP_dvd, by omega, by omega⟩
          rcases hex_g with ⟨g, hg_dvd, hg1, hg_half⟩
          set d := g.natDegree
          have hd_mem : d ∈ (List.range (f.natDegree / 2)).map (· + 1) := by
            rw [List.mem_map]
            exact ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩
          have hdiv_each : ∀ k ≤ d, ∃ c ∈ (intDivisors (intPolyEvalNat q k).2).map symRatToCode,
              effectiveRat.val c = ((g.eval (k : ℤ) : ℤ) : ℚ) := by
            intro k hk
            have hk_ne : (intPolyEvalNat q k).2 ≠ 0 := by
              intro hzk
              apply hroot
              rw [List.any_eq_true]
              exact ⟨k, List.mem_range.mpr (by omega), beq_iff_eq.mpr hzk⟩
            have hdvd_ev : g.eval (k : ℤ) ∣ (intPolyVal q).eval (k : ℤ) := by
              rcases hg_dvd with ⟨r, hr⟩
              exact ⟨r.eval (k : ℤ), by rw [hr, Polynomial.eval_mul]⟩
            have hdvd_abs : g.eval (k : ℤ) ∣ ((intPolyEvalNat q k).2 : ℤ) := by
              rw [← intPolyEvalNat_val] at hdvd_ev
              rcases hqeq : intPolyEvalNat q k with ⟨s, m⟩
              rw [hqeq] at hdvd_ev
              cases s
              · simpa [symIntVal] using hdvd_ev
              · have hneg : g.eval (k : ℤ) ∣ -(m : ℤ) := by simpa [symIntVal] using hdvd_ev
                exact dvd_neg.mp hneg
            obtain ⟨sr, hsr_mem, hsr_val⟩ := mem_intDivisors_of_dvd hk_ne hdvd_abs
            exact ⟨symRatToCode sr, List.mem_map_of_mem hsr_mem, by
              rw [val_symRatToCode, hsr_val]⟩
          let vals : List effectiveRat.Code :=
            (List.range (d + 1)).map fun k =>
              if hk : k ≤ d then (hdiv_each k hk).choose else effectiveRat.zero
          have hvals_mem : vals ∈ listCartesianProd ((List.range (d + 1)).map fun k =>
              (intDivisors (intPolyEvalNat q k).2).map symRatToCode) := by
            rw [mem_listCartesianProd]
            refine ⟨by simp [vals], fun i hi => ?_⟩
            simp only [List.length_map, List.length_range] at hi
            have hid : i ≤ d := by omega
            simp only [vals, List.getElem_map, List.getElem_range, hid, ↓reduceDIte]
            exact (hdiv_each i hid).choose_spec.1
          have hinterp_eq : polyVal effectiveRat (lagrangeInterp effectiveRat vals) =
              g.map (algebraMap ℤ ℚ) := by
            refine lagrangeInterp_unique effectiveRat (d := d) (by simp [vals]) ?_ ?_
            · exact le_of_eq
                (Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int g)
            · intro i hi
              have hmap_ev : Polynomial.eval (i : ℚ) (g.map (algebraMap ℤ ℚ)) =
                  algebraMap ℤ ℚ (g.eval (i : ℤ)) := by
                rw [Polynomial.eval_map, show (i : ℚ) = algebraMap ℤ ℚ (i : ℤ) by simp]
                exact (Polynomial.hom_eval₂ g (RingHom.id ℤ) (algebraMap ℤ ℚ) (i : ℤ)).symm
              rw [hmap_ev]
              have hlt : i < vals.length := by simp [vals]; omega
              rw [list_getD_of_lt _ _ hlt]
              simp only [vals, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
              exact ((hdiv_each i hi).choose_spec.2).symm
          have hdeg_h : polyDeg effectiveRat (lagrangeInterp effectiveRat vals) = d := by
            rw [polyDeg_eq_natDegree, hinterp_eq,
              Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]
          have hdvd_f : polyVal effectiveRat (lagrangeInterp effectiveRat vals) ∣ f := by
            rw [hinterp_eq]
            rcases hg_dvd with ⟨r, hr⟩
            have hm := congrArg (Polynomial.map (algebraMap ℤ ℚ)) hr
            rw [hq_map, Polynomial.map_mul] at hm
            refine ⟨Polynomial.C (L : ℚ)⁻¹ * r.map (algebraMap ℤ ℚ), ?_⟩
            calc f = Polynomial.C (L : ℚ)⁻¹ * (Polynomial.C (L : ℚ) * f) := by
                  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hL_ne, map_one, one_mul]
              _ = Polynomial.C (L : ℚ)⁻¹ * (g.map (algebraMap ℤ ℚ) * r.map (algebraMap ℤ ℚ)) := by
                  rw [hm]
              _ = g.map (algebraMap ℤ ℚ) * (Polynomial.C (L : ℚ)⁻¹ * r.map (algebraMap ℤ ℚ)) := by
                  ring
          have hany := hno d hd_mem
          rw [ne_eq, List.any_eq_true] at hany
          exact hany ⟨vals, hvals_mem, by
            simp [hdeg_h, (polyDvdBool_iff effectiveRat _ _).mpr hdvd_f]⟩
        · intro hirr hany
          rw [List.any_eq_true] at hany
          rcases hany with ⟨d, hd_mem, hinner⟩
          rw [List.mem_map] at hd_mem
          rcases hd_mem with ⟨d0, hd0, rfl⟩
          have hd_lt : d0 + 1 < f.natDegree := by
            have := List.mem_range.mp hd0; omega
          rw [List.any_eq_true] at hinner
          rcases hinner with ⟨vals, _, hcond⟩
          rw [Bool.and_eq_true, beq_iff_eq, polyDeg_eq_natDegree, polyDvdBool_iff] at hcond
          rcases hcond with ⟨hdeg_h, ⟨g, hg⟩⟩
          set h := polyVal effectiveRat (lagrangeInterp effectiveRat vals)
          have hh_nu : ¬ IsUnit h := fun hu => by
            have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
          have hg_u : IsUnit g := (hirr.isUnit_or_isUnit hg).resolve_left hh_nu
          have hg_deg : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hg_u
          have hh0 : h ≠ 0 := fun hz => by rw [hz, Polynomial.natDegree_zero] at hdeg_h; omega
          have hfdeg := congrArg Polynomial.natDegree hg
          change f.natDegree = (h * g).natDegree at hfdeg
          rw [Polynomial.natDegree_mul hh0 hg_u.ne_zero, hdeg_h, hg_deg] at hfdeg
          omega

theorem comp_clearDenomRat :
    @Computable (List effectiveRat.Code) (List SymInt)
      (@Primcodable.list _ effectiveRat.prim) _ clearDenomRat := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  have hrs : Computable fun p : List effectiveRat.Code => p.map codeToSymRat :=
    computable_list_map Computable.id (comp_codeToSymRat.comp Computable.snd).to₂
  have hL : Computable fun p : List effectiveRat.Code =>
      (p.map codeToSymRat).foldr (fun r acc => (r.2.2 + 1) * acc) 1 :=
    computable_list_foldr hrs (Computable.const 1)
      (Primrec.nat_mul.to_comp.comp
        (Primrec.succ.to_comp.comp (Computable.snd.comp (Computable.snd.comp
          (Computable.fst.comp Computable.snd))))
        (Computable.snd.comp Computable.snd)).to₂
  exact computable_list_map hrs
    (Computable.pair
      (Computable.fst.comp Computable.snd)
      (Primrec.nat_mul.to_comp.comp
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Primrec.nat_div.to_comp.comp
          (hL.comp Computable.fst)
          (Primrec.succ.to_comp.comp
            (Computable.snd.comp (Computable.snd.comp Computable.snd)))))).to₂

private theorem comp_symIntAdd : Computable₂ symIntAdd := by
  exact (Primrec.cond
    (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
    (Primrec.ite
      (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_sub.comp
          (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))).to_comp

private theorem comp_symIntMulNat : Computable₂ symIntMulNat :=
  Computable.pair
    (Computable.fst.comp Computable.fst)
    (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)

private theorem comp_intPolyEvalNat_aux {C : Type} [Primcodable C]
    (zero : C) (addC : C → C → C) (mulC : C → ℕ → C)
    (hadd : Computable₂ addC) (hmul : Computable₂ mulC) :
    Computable₂ (fun (q : List C) (k : ℕ) =>
      q.foldr (fun c acc => addC c (mulC acc k)) zero) :=
  computable_list_foldr Computable.fst (Computable.const zero)
    (Computable₂.comp hadd
      (Computable.fst.comp Computable.snd)
      (Computable₂.comp hmul
        (Computable.snd.comp Computable.snd)
        (Computable.snd.comp Computable.fst))).to₂

private theorem comp_intPolyEvalNat : Computable₂ intPolyEvalNat :=
  comp_intPolyEvalNat_aux ((false, 0) : SymInt) symIntAdd symIntMulNat
    comp_symIntAdd comp_symIntMulNat

theorem comp_isIrredRatPoly :
    @Computable (List effectiveRat.Code) Bool (@Primcodable.list _ effectiveRat.prim) _
      isIrredRatPoly := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  have hn : Computable (polyDeg effectiveRat) := comp_polyDeg effectiveRat
  have hsmall : Computable fun p : List effectiveRat.Code =>
      (List.range (polyDeg effectiveRat p + 1)).any fun k =>
        (intPolyEvalNat (clearDenomRat p) k).2 == 0 :=
    computable_list_any (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hn))
      (Primrec.beq.to_comp.comp
        (Computable.snd.comp (comp_intPolyEvalNat.comp (comp_clearDenomRat.comp Computable.fst)
          Computable.snd))
        (Computable.const 0)).to₂
  have hdivLists : Computable₂ fun (p : List effectiveRat.Code) (d : ℕ) =>
      (List.range (d + 1)).map fun k =>
        (intDivisors (intPolyEvalNat (clearDenomRat p) k).2).map symRatToCode :=
    computable_list_map
      (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp Computable.snd))
      (computable_list_map
        (comp_intDivisors.comp (Computable.snd.comp (comp_intPolyEvalNat.comp
          (comp_clearDenomRat.comp (Computable.fst.comp Computable.fst)) Computable.snd)))
        (comp_symRatToCode.comp Computable.snd).to₂).to₂
  have hcheckCand : Computable₂ fun (p : List effectiveRat.Code) (d : ℕ) =>
      (listCartesianProd ((List.range (d + 1)).map fun k =>
        (intDivisors (intPolyEvalNat (clearDenomRat p) k).2).map symRatToCode)).any fun vals =>
          let h := lagrangeInterp effectiveRat vals
          (polyDeg effectiveRat h == d) && polyDvdBool effectiveRat h p :=
    computable_list_any (comp_listCartesianProd.comp hdivLists)
      (Primrec.and.to_comp.comp
        (Primrec.beq.to_comp.comp
          ((comp_polyDeg effectiveRat).comp
            ((comp_lagrangeInterp effectiveRat).comp Computable.snd))
          (Computable.snd.comp Computable.fst))
        ((comp_polyDvdBool effectiveRat).comp
          ((comp_lagrangeInterp effectiveRat).comp Computable.snd)
          (Computable.fst.comp Computable.fst))).to₂
  have hhasFac : Computable fun p : List effectiveRat.Code =>
      ((List.range (polyDeg effectiveRat p / 2)).map (· + 1)).any fun d =>
        (listCartesianProd ((List.range (d + 1)).map fun k =>
          (intDivisors (intPolyEvalNat (clearDenomRat p) k).2).map symRatToCode)).any fun vals =>
            let h := lagrangeInterp effectiveRat vals
            (polyDeg effectiveRat h == d) && polyDvdBool effectiveRat h p :=
    computable_list_any
      (computable_list_map
        (Primrec.list_range.to_comp.comp
          (Primrec.nat_div.to_comp.comp hn (Computable.const 2)))
        (Primrec.succ.to_comp.comp Computable.snd).to₂)
      hcheckCand
  have hres : Computable fun p : List effectiveRat.Code =>
      cond (decide (polyDeg effectiveRat p ≤ 0)) false
        (cond (polyDeg effectiveRat p == 1) true
          (cond ((List.range (polyDeg effectiveRat p + 1)).any fun k =>
              (intPolyEvalNat (clearDenomRat p) k).2 == 0) false
            (!(((List.range (polyDeg effectiveRat p / 2)).map (· + 1)).any fun d =>
              (listCartesianProd ((List.range (d + 1)).map fun k =>
                (intDivisors (intPolyEvalNat (clearDenomRat p) k).2).map symRatToCode)).any
                fun vals =>
                  let h := lagrangeInterp effectiveRat vals
                  (polyDeg effectiveRat h == d) && polyDvdBool effectiveRat h p)))) :=
    Computable.cond (Primrec.nat_le.decide.to_comp.comp hn (Computable.const 0))
      (Computable.const false)
      (Computable.cond (Primrec.beq.to_comp.comp hn (Computable.const 1))
        (Computable.const true)
        (Computable.cond hsmall (Computable.const false)
          (Primrec.not.to_comp.comp hhasFac)))
  exact hres.of_eq fun p => by simp [isIrredRatPoly, Bool.cond_eq_ite]

/-- Helper: every nonzero polynomial over a field factors into monic irreducible polynomials. -/
theorem exists_monic_irred_factorization_comm {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    ∃ fs : List F[X], (∀ q ∈ fs, q.Monic ∧ Irreducible q) ∧
      Polynomial.C f.leadingCoeff * fs.prod = f := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases h0 : n = 0
    · refine ⟨[], fun _ h => absurd h List.not_mem_nil, ?_⟩
      have hfC := Polynomial.eq_C_of_natDegree_eq_zero (hn ▸ h0)
      rw [List.prod_nil, mul_one]
      conv_rhs => rw [hfC]
      rw [Polynomial.leadingCoeff, hn, h0]
    · have hnu : ¬ IsUnit f := fun hu => h0 (hn ▸ Polynomial.natDegree_eq_zero_of_isUnit hu)
      obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf
      have hp0 : p ≠ 0 := hp_irr.ne_zero
      let pm : F[X] := Polynomial.C p.leadingCoeff⁻¹ * p
      have hpm_M : pm.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0)]
      have hpm_irr : Irreducible pm := by
        have hcomm : pm = p * Polynomial.C p.leadingCoeff⁻¹ := mul_comm _ _
        rw [hcomm]
        exact (associated_mul_unit_left p (Polynomial.C p.leadingCoeff⁻¹)
          ((isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0))).map
            Polynomial.C)).irreducible_iff.mpr hp_irr
      have hpm_dvd : pm ∣ f := by
        rcases hp_dvd with ⟨r, hr⟩
        refine ⟨Polynomial.C p.leadingCoeff * r, ?_⟩
        calc f = p * r := hr
          _ = (Polynomial.C p.leadingCoeff⁻¹ * p) * (Polynomial.C p.leadingCoeff * r) := by
              rw [mul_comm (Polynomial.C p.leadingCoeff⁻¹) p, mul_assoc p, ← mul_assoc _ _ r,
                ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0),
                map_one, one_mul]
      rcases hpm_dvd with ⟨g, hg⟩
      have hg0 : g ≠ 0 := fun hz => hf (by rw [hg, hz, mul_zero])
      have hpm_pos : 0 < pm.natDegree := hpm_irr.natDegree_pos
      have hg_lt : g.natDegree < n := by
        have := congrArg Polynomial.natDegree hg
        rw [hn, Polynomial.natDegree_mul hpm_M.ne_zero hg0] at this
        omega
      obtain ⟨gs, hgs_all, hgs_prod⟩ := ih g.natDegree hg_lt hg0 rfl
      refine ⟨pm :: gs, fun q hq => ?_, ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hmem
        · exact ⟨hpm_M, hpm_irr⟩
        · exact hgs_all q hmem
      · have hlc : f.leadingCoeff = g.leadingCoeff := by
          rw [hg, Polynomial.leadingCoeff_mul, hpm_M.leadingCoeff, one_mul]
        rw [List.prod_cons, hlc, ← mul_assoc, mul_comm (Polynomial.C g.leadingCoeff) pm,
          mul_assoc, hgs_prod, ← hg]

private noncomputable def factorRatPolyCheck (p : List effectiveRat.Code)
    (fs : List (List effectiveRat.Code)) : Bool :=
  cond (polyIsZero effectiveRat p) (fs.isEmpty)
    (fs.all (fun q => polyIsMonic effectiveRat q && isIrredRatPoly q) &&
      polyEqb effectiveRat (polyMonicAssociate effectiveRat p) (polyProdList effectiveRat fs))

private theorem factorRatPolyCheck_dom (p : List effectiveRat.Code) :
    ∃ fs, factorRatPolyCheck p fs = true := by
  by_cases hp0 : polyIsZero effectiveRat p = true
  · exact ⟨[], by simp [factorRatPolyCheck, hp0]⟩
  · have hne : polyVal effectiveRat p ≠ 0 := fun hz =>
      hp0 ((polyIsZero_iff effectiveRat p).mpr hz)
    obtain ⟨fs, hfs_all, hfs_prod⟩ := exists_monic_irred_factorization_comm hne
    let fsC : List (List effectiveRat.Code) := fs.map fun q => (polySurj effectiveRat q).choose
    have hmap : fsC.map (polyVal effectiveRat) = fs := by
      simp only [fsC, List.map_map]
      have hcomp : polyVal effectiveRat ∘ (fun q => (polySurj effectiveRat q).choose) = id := by
        funext q; exact (polySurj effectiveRat q).choose_spec
      rw [hcomp, List.map_id]
    refine ⟨fsC, ?_⟩
    have hpf : polyIsZero effectiveRat p = false := Bool.eq_false_iff.mpr hp0
    simp only [factorRatPolyCheck, hpf, Bool.cond_false, Bool.and_eq_true, List.all_eq_true,
      polyIsMonic_iff, isIrredRatPoly_iff, polyEqb_iff, polyVal_prodList, hmap]
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [List.mem_map] at hq
      rcases hq with ⟨q0, hq0, rfl⟩
      rw [(polySurj effectiveRat q0).choose_spec]
      exact hfs_all q0 hq0
    · rw [(polyVal_monicAssociate effectiveRat hne).1]
      have hlc_ne : (polyVal effectiveRat p).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hne
      calc Polynomial.C (polyVal effectiveRat p).leadingCoeff⁻¹ * polyVal effectiveRat p
          = Polynomial.C (polyVal effectiveRat p).leadingCoeff⁻¹ *
              (Polynomial.C (polyVal effectiveRat p).leadingCoeff * fs.prod) := by
            conv_lhs => arg 2; rw [← hfs_prod]
        _ = Polynomial.C ((polyVal effectiveRat p).leadingCoeff⁻¹ *
              (polyVal effectiveRat p).leadingCoeff) * fs.prod := by rw [← mul_assoc, ← map_mul]
        _ = fs.prod := by rw [inv_mul_cancel₀ hlc_ne, map_one, one_mul]

/-- Computable complete factorization into monic irreducibles in `ℚ[X]`. -/
noncomputable def factorRatPoly (p : List effectiveRat.Code) : List (List effectiveRat.Code) :=
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  searchWitness factorRatPolyCheck factorRatPolyCheck_dom p

theorem factorRatPoly_spec {p : List effectiveRat.Code} (hp : polyVal effectiveRat p ≠ 0) :
    (∀ q ∈ factorRatPoly p,
      (polyVal effectiveRat q).Monic ∧ Irreducible (polyVal effectiveRat q)) ∧
    Polynomial.C (polyVal effectiveRat p).leadingCoeff *
        ((factorRatPoly p).map (polyVal effectiveRat)).prod = polyVal effectiveRat p := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  have hsp : factorRatPolyCheck p (factorRatPoly p) = true :=
    searchWitness_spec factorRatPolyCheck factorRatPolyCheck_dom p
  have hpf : polyIsZero effectiveRat p = false :=
    Bool.eq_false_iff.mpr fun hz => hp ((polyIsZero_iff effectiveRat p).mp hz)
  rw [factorRatPolyCheck, hpf, Bool.cond_false] at hsp
  simp only [Bool.and_eq_true, List.all_eq_true, polyIsMonic_iff, isIrredRatPoly_iff,
    polyEqb_iff, polyVal_prodList] at hsp
  refine ⟨hsp.1, ?_⟩
  rw [← hsp.2, (polyVal_monicAssociate effectiveRat hp).1, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp), map_one, one_mul]

theorem comp_factorRatPoly :
    @Computable (List effectiveRat.Code) (List (List effectiveRat.Code))
      (@Primcodable.list _ effectiveRat.prim)
      (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))
      factorRatPoly := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  refine computable_searchWitness ?_
  have hisEmpty : Computable (fun l : List (List effectiveRat.Code) => l.isEmpty) :=
    (Primrec.eq.decide.to_comp.comp Primrec.list_length.to_comp (Computable.const 0)).of_eq
      fun l => by cases l <;> rfl
  exact Computable.cond ((comp_polyIsZero effectiveRat).comp Computable.fst)
    (hisEmpty.comp Computable.snd)
    (Primrec.and.to_comp.comp
      (computable_list_all Computable.snd
        (Primrec.and.to_comp.comp
          ((comp_polyIsMonic effectiveRat).comp Computable.snd)
          (comp_isIrredRatPoly.comp Computable.snd)).to₂)
      ((comp_polyEqb effectiveRat).comp
        ((comp_polyMonicAssociate effectiveRat).comp Computable.fst)
        ((comp_polyProdList effectiveRat).comp Computable.snd)))

end KroneckerRat


end Papers.arxiv_2607_02751
