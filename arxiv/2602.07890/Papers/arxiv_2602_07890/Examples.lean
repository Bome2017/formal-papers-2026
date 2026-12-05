module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Igor
   Mikhailovich Nikonov, "A generalisation of the Burau representation and groups $G_{n}^{3}$
   for classical braids", arXiv:2602.07890, https://arxiv.org/abs/2602.07890v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07890.BigelowBurau
public import Papers.arxiv_2602_07890.Representation

/-!
# Explicit Five-Strand and Six-Strand Evaluations and Burau-Kernel Detection

This module formalizes, under standard Lean axioms, the five-strand and six-strand pure braid
evaluations and the resulting Burau-kernel detection theorems from Section 2 (together with the
Abstract and Introduction headline claims) of Vassily Olegovich Manturov and Igor Mikhailovich
Nikonov, *"A generalisation of the Burau representation and groups $G_n^3$ for classical braids"*
(`arXiv:2602.07890`).

To evaluate the pure braid representation $\rho \circ \phi_n \colon PB_n \to \mathrm{End}_R(V)$
on explicit 122-crossing words without exponential closure growth or deep call stacks during kernel
reduction, we build a verified tail-recursive state evaluator tracking the concrete strand
permutation table alongside a strictly materialized $n \times n$ integer coordinate table. Using
kernel `decide` (with zero `native_decide`), we prove:
* on $n = 5$ strands at $t_1 = -1$ and $t_2 = \dots = t_5 = s_1 = \dots = s_5 = 1$, Bigelow's
  Burau-kernel pure braid $\beta \in PB_5$ has corner matrix entry
  $\langle x_{12} \mid \rho \circ \phi_5(\beta) \mid x_{12} \rangle = -399$;
* on $n = 6$ strands at $t_1 = s_1 = -1$ and $t_2 = \dots = t_6 = s_2 = \dots = s_6 = 1$, the
  6-strand inclusion $\iota(\beta) \in PB_6$ likewise has corner matrix entry
  $\langle x_{12} \mid \rho \circ \phi_6(\iota(\beta)) \mid x_{12} \rangle = -399$;
* consequently $\beta \ne 1$ in $PB_5$ and $B_5$, $\iota(\beta) \ne 1$ in $PB_6$ and $B_6$, the
  unreduced and reduced Burau representations fail to be injective on 5 and 6 strands over every
  commutative ring, and the universal pure braid representations detect nontrivial elements in the
  kernel of the Burau representation.

## Main declarations

* `Papers.arxiv_2602_07890.g3HatRepGL_matrix_apply` and
  `Papers.arxiv_2602_07890.pureBraidRepGL_matrix_apply`: identification of matrix entries of
  `g3HatRepGL` and `pureBraidRepGL` with standard-basis coordinates of `g3HatRepEnd` and
  `pureBraidRepEnd`.
* `Papers.arxiv_2602_07890.example1T`, `Papers.arxiv_2602_07890.example1S`,
  `Papers.arxiv_2602_07890.pair12Five`, `Papers.arxiv_2602_07890.example1_end_corner_entry`,
  and `Papers.arxiv_2602_07890.example1_matrix_corner_entry`: five-strand specialization and
  verification that the $(x_{12}, x_{12})$ matrix entry on Bigelow's pure braid equals $-399$.
* `Papers.arxiv_2602_07890.example1_pureBraidRepEnd_ne_one`,
  `Papers.arxiv_2602_07890.example1_pureBraidRepGL_ne_one`,
  `Papers.arxiv_2602_07890.universalPureBraidRepGL_five_bigelow_ne_one`,
  `Papers.arxiv_2602_07890.universalG3HatRepEnd_five_bigelow_ne_one`,
  `Papers.arxiv_2602_07890.purePhiHom_five_bigelow_ne_one`,
  `Papers.arxiv_2602_07890.bigelowPureBraid_ne_one`, and
  `Papers.arxiv_2602_07890.bigelowBraid_ne_one`: non-triviality consequences on five strands.
* `Papers.arxiv_2602_07890.not_injective_burau_five`,
  `Papers.arxiv_2602_07890.not_injective_reducedBurau_four`,
  `Papers.arxiv_2602_07890.not_injective_reducedBurauCol_five`,
  `Papers.arxiv_2602_07890.exists_pureBraid_five_mem_ker_burau_not_mem_ker_universalPureBraidRep`,
  and `Papers.arxiv_2602_07890.not_ker_burau_le_ker_universalPureBraidRep_five`: non-faithfulness
  of the 5-strand Burau representation and detection of its kernel by the induced pure braid
  representation.
* `Papers.arxiv_2602_07890.example2T`, `Papers.arxiv_2602_07890.example2S`,
  `Papers.arxiv_2602_07890.pair12Six`, `Papers.arxiv_2602_07890.example2_end_corner_entry`,
  `Papers.arxiv_2602_07890.example2_matrix_corner_entry`,
  `Papers.arxiv_2602_07890.example2_pureBraidRepEnd_ne_one`,
  `Papers.arxiv_2602_07890.example2_pureBraidRepGL_ne_one`,
  `Papers.arxiv_2602_07890.universalPureBraidRepGL_six_bigelow_ne_one`,
  `Papers.arxiv_2602_07890.universalG3HatRepEnd_six_bigelow_ne_one`,
  `Papers.arxiv_2602_07890.purePhiHom_six_bigelow_ne_one`,
  `Papers.arxiv_2602_07890.bigelowPureBraidSix_ne_one`,
  `Papers.arxiv_2602_07890.bigelowBraidSix_ne_one`,
  `Papers.arxiv_2602_07890.not_injective_burau_six`,
  `Papers.arxiv_2602_07890.not_injective_reducedBurau_five`,
  `Papers.arxiv_2602_07890.not_injective_reducedBurauCol_six`, and
  `Papers.arxiv_2602_07890.not_ker_burau_le_ker_universalPureBraidRep_six`: six-strand
  specialization, corner entry $-399$, and six-strand Burau-kernel detection theorems.

## Source correspondence

* `gnk2.tex`, lines 30 and 53 (Abstract and Introduction):
  `exists_pureBraid_five_mem_ker_burau_not_mem_ker_universalPureBraidRep`,
  `not_ker_burau_le_ker_universalPureBraidRep_five`,
  `not_ker_burau_le_ker_universalPureBraidRep_six`.
* `gnk2.tex`, lines 165–175 (Example 1):
  `example1T`, `example1S`, `pair12Five`, `example1_end_corner_entry`,
  `example1_matrix_corner_entry`, `example1_pureBraidRepGL_ne_one`,
  `universalPureBraidRepGL_five_bigelow_ne_one`, `not_injective_burau_five`,
  `not_injective_reducedBurau_four`.
* `gnk2.tex`, lines 177–179 (Example 2):
  `example2T`, `example2S`, `pair12Six`, `example2_end_corner_entry`,
  `example2_matrix_corner_entry`, `example2_pureBraidRepGL_ne_one`,
  `universalPureBraidRepGL_six_bigelow_ne_one`, `not_injective_burau_six`,
  `not_injective_reducedBurau_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_07890

/-! ### Matrix entries of the $\hat{G}_n^3$ and pure braid representations -/

/-- Every matrix entry of `g3HatRepGL n t s g` in the standard ordered-strand-pair basis equals
the corresponding coordinate of `g3HatRepEnd n t s g` applied to a standard basis vector. -/
theorem g3HatRepGL_matrix_apply {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (g : G3Hat n) (p q : OrderedStrandPair n) :
    (g3HatRepGL n t s g : Matrix (OrderedStrandPair n) (OrderedStrandPair n) R) p q =
      g3HatRepEnd n t s g (strandPairBasis R q) p := by
  rw [← toMatrix'_g3HatRepEnd, LinearMap.toMatrix'_apply, ← strandPairBasis_def]

/-- Every matrix entry of `pureBraidRepGL n t s β` in the standard ordered-strand-pair basis equals
the corresponding coordinate of `pureBraidRepEnd n t s β` applied to a standard basis vector. -/
theorem pureBraidRepGL_matrix_apply {n : ℕ} {R : Type*} [CommRing R] (t s : Fin n → Rˣ)
    (β : TauCeti.BraidGroup.pureSubgroup n) (p q : OrderedStrandPair n) :
    (pureBraidRepGL n t s β : Matrix (OrderedStrandPair n) (OrderedStrandPair n) R) p q =
      pureBraidRepEnd n t s β (strandPairBasis R q) p := by
  rw [pureBraidRepGL_apply, g3HatRepGL_matrix_apply, pureBraidRepEnd_apply]

/-- Two monoid homomorphisms out of `G3Hat n` into any monoid `M` are equal if they agree on all
generators `g3HatGen u`. -/
theorem g3Hat_monoidHom_ext {n : ℕ} {M : Type*} [Monoid M] {φ ψ : G3Hat n →* M}
    (h : ∀ u : DistinctTriple n, φ (g3HatGen u) = ψ (g3HatGen u)) : φ = ψ := by
  let toUnitsHom (f : G3Hat n →* M) : G3Hat n →* Mˣ :=
    { toFun := fun g ↦
        { val := f g
          inv := f g⁻¹
          val_inv := by rw [← map_mul, mul_inv_cancel, map_one]
          inv_val := by rw [← map_mul, inv_mul_cancel, map_one] }
      map_one' := by ext; exact map_one f
      map_mul' := fun x y ↦ by ext; exact map_mul f x y }
  have heq : toUnitsHom φ = toUnitsHom ψ :=
    G3Hat.hom_ext fun u ↦ Units.ext (h u)
  ext g
  exact congrArg Units.val (DFunLike.congr_fun heq g)

/-- `universalG3HatRepEnd n` agrees with `g3HatRepEnd n (laurentT n) (laurentS n)`. -/
theorem universalG3HatRepEnd_eq (n : ℕ) :
    universalG3HatRepEnd n = g3HatRepEnd n (laurentT n) (laurentS n) :=
  g3Hat_monoidHom_ext fun u ↦ by rw [universalG3HatRepEnd_gen, g3HatRepEnd_gen]

/-! ### Strict tail-recursive table-materialized signed-word evaluator over `ℤ` -/

private def finList : (n : ℕ) → List (Fin n)
  | 0 => []
  | n + 1 => (0 : Fin (n + 1)) :: (finList n).map Fin.succ

private theorem length_finList : ∀ n : ℕ, (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp [finList, length_finList n]

private def listGetD {α : Type} : List α → ℕ → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, k + 1, d => listGetD xs k d

private theorem listGetD_map_of_lt {α β : Type} (g : α → β) :
    ∀ (l : List α) (k : ℕ) (da : α) (db : β),
      k < l.length → listGetD (l.map g) k db = g (listGetD l k da)
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, _ => rfl
  | _ :: xs, k + 1, da, db, hk =>
    listGetD_map_of_lt g xs k da db (Nat.lt_of_succ_lt_succ hk)

private theorem listGetD_finList :
    ∀ (n : ℕ) (i : Fin n) (d : Fin n), listGetD (finList n) i.1 d = i
  | 0, i, _ => i.elim0
  | n + 1, ⟨0, _⟩, _ => rfl
  | n + 1, ⟨k + 1, hi⟩, d => by
    let i' : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hi⟩
    have hk : k < (finList n).length := by
      rw [length_finList]
      exact i'.isLt
    change listGetD ((finList n).map Fin.succ) k d = Fin.succ i'
    rw [listGetD_map_of_lt Fin.succ (finList n) k i' d hk, listGetD_finList n i' i']

private def withStrictInt {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | .ofNat 0 => k (.ofNat 0)
  | .ofNat (m + 1) => k (.ofNat (m + 1))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (m + 1) => k (.negSucc (m + 1))

private theorem withStrictInt_eq {α : Type} (x : ℤ) (k : ℤ → α) :
    withStrictInt x k = k x := by
  rcases x with (_ | m) | (_ | m) <;> rfl

private def strictConsInt (x : ℤ) (xs : List ℤ) : List ℤ :=
  withStrictInt x fun y ↦
    match xs with
    | [] => [y]
    | z :: zs => y :: z :: zs

private theorem strictConsInt_eq (x : ℤ) (xs : List ℤ) :
    strictConsInt x xs = x :: xs := by
  rw [strictConsInt, withStrictInt_eq]
  cases xs <;> rfl

private def strictMapInt {α : Type} (f : α → ℤ) : List α → List ℤ
  | [] => []
  | a :: as => strictConsInt (f a) (strictMapInt f as)

private theorem strictMapInt_eq_map {α : Type} (f : α → ℤ) (l : List α) :
    strictMapInt f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a as ih => rw [strictMapInt, strictConsInt_eq, ih, List.map_cons]

private def strictConsRow (r : List ℤ) (rs : List (List ℤ)) : List (List ℤ) :=
  match r with
  | [] =>
    match rs with
    | [] => [[]]
    | s :: ss => [] :: s :: ss
  | x :: xs =>
    match rs with
    | [] => [x :: xs]
    | s :: ss => (x :: xs) :: s :: ss

private theorem strictConsRow_eq (r : List ℤ) (rs : List (List ℤ)) :
    strictConsRow r rs = r :: rs := by
  cases r <;> cases rs <;> rfl

private def strictMapRow {α : Type} (f : α → List ℤ) : List α → List (List ℤ)
  | [] => []
  | a :: as => strictConsRow (f a) (strictMapRow f as)

private theorem strictMapRow_eq_map {α : Type} (f : α → List ℤ) (l : List α) :
    strictMapRow f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a as ih => rw [strictMapRow, strictConsRow_eq, ih, List.map_cons]

private def withStrictFin {n : ℕ} {α : Type} (x : Fin n) (k : Fin n → α) : α :=
  match x with
  | ⟨0, h⟩ => k ⟨0, h⟩
  | ⟨m + 1, h⟩ => k ⟨m + 1, h⟩

private theorem withStrictFin_eq {n : ℕ} {α : Type} (x : Fin n) (k : Fin n → α) :
    withStrictFin x k = k x := by
  rcases x with ⟨_ | m, h⟩ <;> rfl

private def strictConsFin {n : ℕ} (x : Fin n) (xs : List (Fin n)) : List (Fin n) :=
  withStrictFin x fun y ↦
    match xs with
    | [] => [y]
    | z :: zs => y :: z :: zs

private theorem strictConsFin_eq {n : ℕ} (x : Fin n) (xs : List (Fin n)) :
    strictConsFin x xs = x :: xs := by
  rw [strictConsFin, withStrictFin_eq]
  cases xs <;> rfl

private def strictMapFin {n : ℕ} {α : Type} (f : α → Fin n) : List α → List (Fin n)
  | [] => []
  | a :: as => strictConsFin (f a) (strictMapFin f as)

private theorem strictMapFin_eq_map {n : ℕ} {α : Type} (f : α → Fin n) (l : List α) :
    strictMapFin f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a as ih => rw [strictMapFin, strictConsFin_eq, ih, List.map_cons]

private abbrev PermTable (n : ℕ) : Type := List (Fin n)

private abbrev VecTable : Type := List (List ℤ)

private def getPerm {n : ℕ} (tbl : PermTable n) (x : Fin n) : Fin n :=
  listGetD tbl x.1 x

private def mkPermTable {n : ℕ} (f : Fin n → Fin n) : PermTable n :=
  strictMapFin f (finList n)

private theorem getPerm_mkPermTable {n : ℕ} (f : Fin n → Fin n) (x : Fin n) :
    getPerm (mkPermTable f) x = f x := by
  have hx : x.1 < (finList n).length := by
    rw [length_finList]
    exact x.isLt
  rw [getPerm, mkPermTable, strictMapFin_eq_map,
    listGetD_map_of_lt f (finList n) x.1 x x hx, listGetD_finList]

private def initPermTable (n : ℕ) : PermTable n :=
  mkPermTable id

private def swapAdj {n : ℕ} (i : Fin (n - 1)) (m : Fin n) : Fin n :=
  if Nat.beq m.1 i.1 then ⟨i.1 + 1, by have := i.isLt; omega⟩
  else if Nat.beq m.1 (i.1 + 1) then ⟨i.1, by have := i.isLt; omega⟩
  else m

private theorem swapAdj_eq_transposition {n : ℕ} (i : Fin (n - 1)) (m : Fin n) :
    swapAdj i m = TauCeti.BraidGroup.transposition i m := by
  rw [TauCeti.BraidGroup.transposition_eq_swap]
  dsimp only [swapAdj]
  split_ifs with h1 h2
  · have h1' : m.1 = i.1 := Nat.beq_eq.mp h1
    have hm : m = TauCeti.BraidGroup.strand i := Fin.ext (by simp [h1'])
    rw [hm, Equiv.swap_apply_left]
    exact Fin.ext (by simp)
  · have h2' : m.1 = i.1 + 1 := Nat.beq_eq.mp h2
    have hm : m = TauCeti.BraidGroup.strandSucc i := Fin.ext (by simp [h2'])
    rw [hm, Equiv.swap_apply_right]
    exact Fin.ext (by simp)
  · have hm1 : m ≠ TauCeti.BraidGroup.strand i :=
      fun e ↦ h1 (Nat.beq_eq.mpr (by simp [e]))
    have hm2 : m ≠ TauCeti.BraidGroup.strandSucc i :=
      fun e ↦ h2 (Nat.beq_eq.mpr (by simp [e]))
    exact (Equiv.swap_apply_of_ne_of_ne hm1 hm2).symm

private def stepPermTable {n : ℕ} (i : Fin (n - 1)) (permTbl : PermTable n) : PermTable n :=
  mkPermTable fun m ↦ getPerm permTbl (swapAdj i m)

private def getVec {n : ℕ} (tbl : VecTable) (p q : Fin n) : ℤ :=
  listGetD (listGetD tbl p.1 []) q.1 0

private def mkVecTable {n : ℕ} (f : Fin n → Fin n → ℤ) : VecTable :=
  strictMapRow (fun p ↦ strictMapInt (fun q ↦ f p q) (finList n)) (finList n)

private theorem getVec_mkVecTable {n : ℕ} (f : Fin n → Fin n → ℤ) (p q : Fin n) :
    getVec (mkVecTable f) p q = f p q := by
  have hp : p.1 < (finList n).length := by
    rw [length_finList]
    exact p.isLt
  have hq : q.1 < (finList n).length := by
    rw [length_finList]
    exact q.isLt
  rw [getVec, mkVecTable, strictMapRow_eq_map,
    listGetD_map_of_lt _ (finList n) p.1 p [] hp, listGetD_finList,
    strictMapInt_eq_map, listGetD_map_of_lt _ (finList n) q.1 q 0 hq, listGetD_finList]

private def initBasisTable {n : ℕ} (q₀ : OrderedStrandPair n) : VecTable :=
  mkVecTable fun (p q : Fin n) ↦ if Nat.beq p.1 q₀.fst.1 && Nat.beq q.1 q₀.snd.1 then 1 else 0

private theorem natBeq_and_iff_fin_eq {n : ℕ} (p a q b : Fin n) :
    (Nat.beq p.1 a.1 && Nat.beq q.1 b.1) = true ↔ (p = a ∧ q = b) := by
  simp [Nat.beq_eq, Fin.ext_iff]

private theorem getVec_initBasisTable {n : ℕ} (q₀ ab : OrderedStrandPair n) :
    getVec (initBasisTable q₀) ab.fst ab.snd = strandPairBasis ℤ q₀ ab := by
  simp only [initBasisTable, getVec_mkVecTable, strandPairBasis_apply,
    natBeq_and_iff_fin_eq, OrderedStrandPair.ext_iff]

private def stepTriplePure {n : ℕ} (tVal tInv sVal sInv : Fin n → ℤ)
    (a b c : Fin n) (tbl : VecTable) : VecTable :=
  let ta : ℤ := tVal a
  let tcInv : ℤ := tInv c
  let sb : ℤ := sVal b
  let sbInv : ℤ := sInv b
  let v_ab : ℤ := getVec tbl a b
  let v_cb : ℤ := getVec tbl c b
  mkVecTable fun (p q : Fin n) ↦
    if Nat.beq p.1 a.1 && Nat.beq q.1 b.1 then Int.mul ta (getVec tbl p q)
    else if Nat.beq p.1 a.1 && Nat.beq q.1 c.1 then
      Int.add (getVec tbl p q) (Int.mul (Int.sub 1 ta) v_ab)
    else if Nat.beq p.1 c.1 && Nat.beq q.1 b.1 then Int.mul tcInv (getVec tbl p q)
    else if Nat.beq p.1 c.1 && Nat.beq q.1 a.1 then
      Int.add (getVec tbl p q) (Int.mul (Int.sub 1 tcInv) v_cb)
    else if Nat.beq p.1 b.1 && Nat.beq q.1 c.1 then Int.mul sb (getVec tbl p q)
    else if Nat.beq p.1 b.1 && Nat.beq q.1 a.1 then Int.mul sbInv (getVec tbl p q)
    else getVec tbl p q

private theorem getVec_stepTriplePure {n : ℕ} (t s : Fin n → ℤˣ)
    {tVal tInv sVal sInv : Fin n → ℤ}
    (ht : ∀ i, tVal i = (t i : ℤ))
    (htInv : ∀ i, tInv i = (((t i)⁻¹ : ℤˣ) : ℤ))
    (hs : ∀ i, sVal i = (s i : ℤ))
    (hsInv : ∀ i, sInv i = (((s i)⁻¹ : ℤˣ) : ℤ))
    (u : DistinctTriple n) {tbl : VecTable} {v : OrderedStrandPair n → ℤ}
    (htbl : ∀ ab : OrderedStrandPair n, getVec tbl ab.fst ab.snd = v ab)
    (pq : OrderedStrandPair n) :
    getVec (stepTriplePure tVal tInv sVal sInv u.fst u.snd u.trd tbl) pq.fst pq.snd =
      rhoEnd t s u v pq := by
  have hadd (x y : ℤ) : Int.add x y = x + y := rfl
  have hsub (x y : ℤ) : Int.sub x y = x - y := rfl
  have hmul (x y : ℤ) : Int.mul x y = x * y := rfl
  have hpq : getVec tbl pq.fst pq.snd = v pq := htbl pq
  have hij : getVec tbl u.fst u.snd =
      v (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd) :=
    htbl (OrderedStrandPair.mk' u.fst u.snd u.fst_ne_snd)
  have hkj : getVec tbl u.trd u.snd =
      v (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd) :=
    htbl (OrderedStrandPair.mk' u.trd u.snd u.trd_ne_snd)
  rw [stepTriplePure, getVec_mkVecTable, rhoEnd_apply]
  simp only [natBeq_and_iff_fin_eq, hadd, hsub, hmul,
    ht u.fst, htInv u.trd, hs u.snd, hsInv u.snd, hpq, hij, hkj]
  rfl

private def forceApplyVecTable (next : VecTable) (k : VecTable → VecTable) : VecTable :=
  match next with
  | [] => k []
  | r :: rs => k (r :: rs)

private theorem forceApplyVecTable_eq (next : VecTable) (k : VecTable → VecTable) :
    forceApplyVecTable next k = k next := by
  cases next <;> rfl

private def runCoordTriplesLoop {n : ℕ} (tVal tInv sVal sInv : Fin n → ℤ) :
    List (Fin n × Fin n × Fin n) → VecTable → VecTable
  | [], tbl => tbl
  | (a, b, c) :: rest, tbl =>
    forceApplyVecTable (stepTriplePure tVal tInv sVal sInv a b c tbl) fun tbl' ↦
      runCoordTriplesLoop tVal tInv sVal sInv rest tbl'

private theorem runCoordTriplesLoop_append {n : ℕ} (tVal tInv sVal sInv : Fin n → ℤ)
    (l₁ l₂ : List (Fin n × Fin n × Fin n)) (tbl : VecTable) :
    runCoordTriplesLoop tVal tInv sVal sInv (l₁ ++ l₂) tbl =
      runCoordTriplesLoop tVal tInv sVal sInv l₂
        (runCoordTriplesLoop tVal tInv sVal sInv l₁ tbl) := by
  induction l₁ generalizing tbl with
  | nil => rfl
  | cons u l₁' ih =>
    rcases u with ⟨a, b, c⟩
    simp only [List.cons_append, runCoordTriplesLoop, forceApplyVecTable_eq]
    exact ih _

private def tripleCoords {n : ℕ} (u : DistinctTriple n) : Fin n × Fin n × Fin n :=
  (u.fst, u.snd, u.trd)

private theorem getVec_runCoordTriplesLoop_reverse {n : ℕ} (t s : Fin n → ℤˣ)
    {tVal tInv sVal sInv : Fin n → ℤ}
    (ht : ∀ i, tVal i = (t i : ℤ))
    (htInv : ∀ i, tInv i = (((t i)⁻¹ : ℤˣ) : ℤ))
    (hs : ∀ i, sVal i = (s i : ℤ))
    (hsInv : ∀ i, sInv i = (((s i)⁻¹ : ℤˣ) : ℤ))
    {permTbl : PermTable n} {τ : Equiv.Perm (Fin n)}
    (hperm : ∀ x : Fin n, getPerm permTbl x = τ x)
    (us : List (DistinctTriple n)) {tbl : VecTable} {v : OrderedStrandPair n → ℤ}
    (htbl : ∀ ab : OrderedStrandPair n, getVec tbl ab.fst ab.snd = v ab)
    (pq : OrderedStrandPair n) :
    getVec
        (runCoordTriplesLoop tVal tInv sVal sInv
          ((us.map fun u ↦
            (getPerm permTbl u.fst, getPerm permTbl u.snd, getPerm permTbl u.trd)).reverse)
          tbl)
        pq.fst pq.snd =
      g3HatRepEnd n t s (g3HatPermAut n τ ((us.map g3HatGen).prod)) v pq := by
  induction us generalizing pq with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, runCoordTriplesLoop, List.prod_nil,
      map_one, one_apply_eq_self]
    exact htbl pq
  | cons u us' ih =>
    simp only [List.map_cons, List.reverse_cons, runCoordTriplesLoop_append,
      runCoordTriplesLoop, forceApplyVecTable_eq, List.prod_cons, map_mul,
      g3HatPermAut_apply_gen, g3HatRepEnd_gen, mul_apply_eq_comp,
      hperm u.fst, hperm u.snd, hperm u.trd]
    exact getVec_stepTriplePure t s ht htInv hs hsInv (u.perm τ) (fun ab ↦ ih ab) pq

private def crossingCoordTriples (n : ℕ) (c : SignedCrossing (n - 1)) :
    List (Fin n × Fin n × Fin n) :=
  if c.2 then
    (phiGenTriples n c.1).map tripleCoords
  else
    (phiGenTriples n c.1).reverse.map fun u ↦
      (swapAdj c.1 u.trd, swapAdj c.1 u.snd, swapAdj c.1 u.fst)

private def crossingTriples (n : ℕ) (c : SignedCrossing (n - 1)) : List (DistinctTriple n) :=
  if c.2 then phiGenTriples n c.1 else phiInvGenTriples n c.1

private theorem crossingCoordTriples_eq_map {n : ℕ} (c : SignedCrossing (n - 1)) :
    crossingCoordTriples n c = (crossingTriples n c).map tripleCoords := by
  rcases c with ⟨i, (_ | _)⟩
  · simp only [crossingCoordTriples, crossingTriples, Bool.false_eq_true, ↓reduceIte,
      phiInvGenTriples_eq, List.map_map]
    refine List.map_congr_left fun u _ ↦ ?_
    simp [tripleCoords, swapAdj_eq_transposition]
  · rfl

private theorem unop_perm_phiHom_evalSignedCrossing {n : ℕ} (c : SignedCrossing (n - 1)) :
    MulOpposite.unop (phiHom n (evalSignedCrossing c)).perm =
      TauCeti.BraidGroup.transposition c.1 := by
  rcases c with ⟨i, (_ | _)⟩
  · rw [evalSignedCrossing_false, phiHom_sigma_inv, MulOpposite.unop_op]
  · rw [evalSignedCrossing_true, phiHom_sigma, MulOpposite.unop_op]

private theorem word_phiHom_evalSignedCrossing {n : ℕ} (c : SignedCrossing (n - 1)) :
    (phiHom n (evalSignedCrossing c)).word = ((crossingTriples n c).map g3HatGen).prod := by
  rcases c with ⟨i, (_ | _)⟩
  · rw [evalSignedCrossing_false, word_phiHom_sigma_inv, crossingTriples]
    rfl
  · rw [evalSignedCrossing_true, word_phiHom_sigma, phiGenWord_def, crossingTriples]
    rfl

private def forcePairState {n : ℕ} (st : PermTable n × VecTable)
    (k : PermTable n → VecTable → PermTable n × VecTable) : PermTable n × VecTable :=
  match st with
  | (pTbl, vTbl) =>
    match pTbl with
    | [] =>
      match vTbl with
      | [] => k [] []
      | r :: rs => k [] (r :: rs)
    | x :: xs =>
      match vTbl with
      | [] => k (x :: xs) []
      | r :: rs => k (x :: xs) (r :: rs)

private theorem forcePairState_eq {n : ℕ} (st : PermTable n × VecTable)
    (k : PermTable n → VecTable → PermTable n × VecTable) :
    forcePairState st k = k st.1 st.2 := by
  rcases st with ⟨_ | _, _ | _⟩ <;> rfl

private def runWordLoop {n : ℕ} (tVal tInv sVal sInv : Fin n → ℤ) :
    List (SignedCrossing (n - 1)) → PermTable n → VecTable → PermTable n × VecTable
  | [], permTbl, vecTbl => (permTbl, vecTbl)
  | c :: cs, permTbl, vecTbl =>
    let permTbl' := stepPermTable c.1 permTbl
    let coords := ((crossingCoordTriples n c).map fun x ↦
      (getPerm permTbl x.1, getPerm permTbl x.2.1, getPerm permTbl x.2.2)).reverse
    let vecTbl' := runCoordTriplesLoop tVal tInv sVal sInv coords vecTbl
    forcePairState (permTbl', vecTbl') fun pTbl vTbl ↦
      runWordLoop tVal tInv sVal sInv cs pTbl vTbl

private theorem runWordLoop_append {n : ℕ} (tVal tInv sVal sInv : Fin n → ℤ)
    (w₁ w₂ : List (SignedCrossing (n - 1))) (permTbl : PermTable n) (vecTbl : VecTable) :
    runWordLoop tVal tInv sVal sInv (w₁ ++ w₂) permTbl vecTbl =
      let st := runWordLoop tVal tInv sVal sInv w₁ permTbl vecTbl
      runWordLoop tVal tInv sVal sInv w₂ st.1 st.2 := by
  induction w₁ generalizing permTbl vecTbl with
  | nil => rfl
  | cons c w₁' ih =>
    simp only [List.cons_append, runWordLoop, forcePairState_eq]
    exact ih _ _

private theorem getPerm_runWordLoop_reverse {n : ℕ} (tVal tInv sVal sInv : Fin n → ℤ)
    (w : List (SignedCrossing (n - 1))) (initTbl : VecTable) (x : Fin n) :
    getPerm (runWordLoop tVal tInv sVal sInv w.reverse (initPermTable n) initTbl).1 x =
      MulOpposite.unop (phiHom n (evalSignedWord w)).perm x := by
  induction w generalizing x with
  | nil =>
    rw [List.reverse_nil, runWordLoop, evalSignedWord_nil, map_one,
      PermSemidirectG3Hat.one_perm, MulOpposite.unop_one, Equiv.Perm.one_apply,
      initPermTable, getPerm_mkPermTable]
    rfl
  | cons c cs ih =>
    simp only [List.reverse_cons, runWordLoop_append, runWordLoop, forcePairState_eq]
    rw [stepPermTable, getPerm_mkPermTable, ih (swapAdj c.1 x), swapAdj_eq_transposition,
      evalSignedWord_cons, map_mul, PermSemidirectG3Hat.mul_perm, MulOpposite.unop_mul,
      unop_perm_phiHom_evalSignedCrossing, Equiv.Perm.mul_apply]

private theorem getVec_runWordLoop_reverse {n : ℕ} (t s : Fin n → ℤˣ)
    {tVal tInv sVal sInv : Fin n → ℤ}
    (ht : ∀ i, tVal i = (t i : ℤ))
    (htInv : ∀ i, tInv i = (((t i)⁻¹ : ℤˣ) : ℤ))
    (hs : ∀ i, sVal i = (s i : ℤ))
    (hsInv : ∀ i, sInv i = (((s i)⁻¹ : ℤˣ) : ℤ))
    (w : List (SignedCrossing (n - 1))) {initTbl : VecTable} {v₀ : OrderedStrandPair n → ℤ}
    (hinit : ∀ ab : OrderedStrandPair n, getVec initTbl ab.fst ab.snd = v₀ ab)
    (pq : OrderedStrandPair n) :
    getVec (runWordLoop tVal tInv sVal sInv w.reverse (initPermTable n) initTbl).2
        pq.fst pq.snd =
      g3HatRepEnd n t s (phiHom n (evalSignedWord w)).word v₀ pq := by
  induction w generalizing pq with
  | nil =>
    rw [List.reverse_nil, runWordLoop, evalSignedWord_nil, map_one,
      PermSemidirectG3Hat.one_word, map_one, one_apply_eq_self]
    exact hinit pq
  | cons c cs ih =>
    simp only [List.reverse_cons, runWordLoop_append, runWordLoop, forcePairState_eq,
      crossingCoordTriples_eq_map, List.map_map]
    rw [evalSignedWord_cons, map_mul, PermSemidirectG3Hat.mul_word, map_mul,
      mul_apply_eq_comp, word_phiHom_evalSignedCrossing]
    exact getVec_runCoordTriplesLoop_reverse t s ht htInv hs hsInv
      (getPerm_runWordLoop_reverse tVal tInv sVal sInv cs initTbl)
      (crossingTriples n c) (fun ab ↦ ih ab) pq

private def evalPureWordBasisEntry {n : ℕ} (tVal tInv sVal sInv : Fin n → ℤ)
    (w : List (SignedCrossing (n - 1))) (q₀ p₀ : OrderedStrandPair n) : ℤ :=
  getVec (runWordLoop tVal tInv sVal sInv w.reverse (initPermTable n) (initBasisTable q₀)).2
    p₀.fst p₀.snd

private theorem pureBraidRepEnd_basis_eq_evalPureWordBasisEntry {n : ℕ}
    (t s : Fin n → ℤˣ) {tVal tInv sVal sInv : Fin n → ℤ}
    (ht : ∀ i, tVal i = (t i : ℤ))
    (htInv : ∀ i, tInv i = (((t i)⁻¹ : ℤˣ) : ℤ))
    (hs : ∀ i, sVal i = (s i : ℤ))
    (hsInv : ∀ i, sInv i = (((s i)⁻¹ : ℤˣ) : ℤ))
    (β : TauCeti.BraidGroup.pureSubgroup n)
    (w : List (SignedCrossing (n - 1)))
    (hw : evalSignedWord w = (β : TauCeti.BraidGroup n))
    (q₀ p₀ : OrderedStrandPair n) :
    pureBraidRepEnd n t s β (strandPairBasis ℤ q₀) p₀ =
      evalPureWordBasisEntry tVal tInv sVal sInv w q₀ p₀ := by
  rw [evalPureWordBasisEntry,
    getVec_runWordLoop_reverse t s ht htInv hs hsInv w (getVec_initBasisTable q₀) p₀,
    hw, word_phiHom_coe, pureBraidRepEnd_apply]

/-! ### Five-strand specialization, corner entry `-399`, and Burau-kernel detection -/

/-- Five-strand unit parameter `t` setting $t_1 = -1$ and $t_2 = t_3 = t_4 = t_5 = 1$ (zero-indexed
on `Fin 5`). -/
def example1T : Fin 5 → ℤˣ :=
  fun i ↦ if i = 0 then -1 else 1

/-- Defining formula for `example1T`. -/
theorem example1T_def (i : Fin 5) :
    example1T i = if i = 0 then -1 else 1 := (rfl)

/-- At strand index `0`, `example1T` equals `-1`. -/
@[simp, grind =]
theorem example1T_zero : example1T 0 = -1 := (rfl)

/-- At any nonzero strand index in `Fin 5`, `example1T` equals `1`. -/
theorem example1T_of_ne_zero {i : Fin 5} (hi : i ≠ 0) : example1T i = 1 :=
  ite_eq_right hi

/-- Five-strand unit parameter `s` setting $s_1 = s_2 = s_3 = s_4 = s_5 = 1$. -/
def example1S : Fin 5 → ℤˣ :=
  fun _ ↦ 1

/-- Defining formula for `example1S`. -/
theorem example1S_def (i : Fin 5) : example1S i = 1 := (rfl)

/-- Every coordinate of `example1S` equals `1`. -/
@[simp, grind =]
theorem example1S_apply (i : Fin 5) : example1S i = 1 := (rfl)

/-- The ordered strand pair `(0, 1)` in `Fin 5` corresponding to the corner basis element
$x_{12}$. -/
def pair12Five : OrderedStrandPair 5 :=
  OrderedStrandPair.mk' 0 1 (by decide)

/-- Defining formula for `pair12Five`. -/
theorem pair12Five_def : pair12Five = OrderedStrandPair.mk' 0 1 (by decide) := (rfl)

/-- First strand index of `pair12Five`. -/
@[simp, grind =]
theorem pair12Five_fst : pair12Five.fst = 0 := (rfl)

/-- Second strand index of `pair12Five`. -/
@[simp, grind =]
theorem pair12Five_snd : pair12Five.snd = 1 := (rfl)

private def example1TVal (i : Fin 5) : ℤ :=
  if Nat.beq i.1 0 then -1 else 1

private def example1SVal (_ : Fin 5) : ℤ := 1

private theorem example1TVal_eq (i : Fin 5) : example1TVal i = (example1T i : ℤ) := by
  by_cases hi : i = 0
  · subst hi; rfl
  · have h0 : Nat.beq i.1 0 = false :=
      Bool.eq_false_iff.mpr fun h ↦ hi (Fin.ext (Nat.beq_eq.mp h))
    simp [example1TVal, example1T, hi, h0]

private theorem example1TVal_inv_eq (i : Fin 5) :
    example1TVal i = (((example1T i)⁻¹ : ℤˣ) : ℤ) := by
  by_cases hi : i = 0
  · subst hi; rfl
  · have h0 : Nat.beq i.1 0 = false :=
      Bool.eq_false_iff.mpr fun h ↦ hi (Fin.ext (Nat.beq_eq.mp h))
    simp [example1TVal, example1T, hi, h0]

private theorem example1SVal_eq (i : Fin 5) : example1SVal i = (example1S i : ℤ) := rfl

private theorem example1SVal_inv_eq (i : Fin 5) :
    example1SVal i = (((example1S i)⁻¹ : ℤˣ) : ℤ) := rfl

/-- Under the five-strand specialization $t_1 = -1$ and $t_2 = \dots = t_5 = s_1 = \dots = s_5 = 1$,
applying `pureBraidRepEnd 5` on Bigelow's pure braid to $x_{12}$ yields $-399$ at coordinate
$x_{12}$. -/
theorem example1_end_corner_entry :
    pureBraidRepEnd 5 example1T example1S bigelowPureBraid
      (strandPairBasis ℤ pair12Five) pair12Five = -399 := by
  rw [pureBraidRepEnd_basis_eq_evalPureWordBasisEntry example1T example1S
    example1TVal_eq example1TVal_inv_eq example1SVal_eq example1SVal_inv_eq
    bigelowPureBraid bigelowBraidWord
    (evalSignedWord_bigelowBraidWord.trans coe_bigelowPureBraid.symm)
    pair12Five pair12Five]
  decide

/-- Under the five-strand specialization $t_1 = -1$ and $t_2 = \dots = t_5 = s_1 = \dots = s_5 = 1$,
the $(x_{12}, x_{12})$ corner entry of the $20 \times 20$ integer matrix representing Bigelow's
pure braid is $-399$. -/
theorem example1_matrix_corner_entry :
    (pureBraidRepGL 5 example1T example1S bigelowPureBraid :
      Matrix (OrderedStrandPair 5) (OrderedStrandPair 5) ℤ) pair12Five pair12Five = -399 := by
  rw [pureBraidRepGL_matrix_apply, example1_end_corner_entry]

/-- The specialized 5-strand endomorphism representation is nontrivial on Bigelow's pure braid. -/
theorem example1_pureBraidRepEnd_ne_one :
    pureBraidRepEnd 5 example1T example1S bigelowPureBraid ≠ 1 := by
  intro h
  have hentry := example1_end_corner_entry
  rw [h, one_apply_eq_self, strandPairBasis_apply, ite_eq_left rfl] at hentry
  omega

/-- The specialized 5-strand matrix representation is nontrivial on Bigelow's pure braid. -/
theorem example1_pureBraidRepGL_ne_one :
    pureBraidRepGL 5 example1T example1S bigelowPureBraid ≠ 1 := by
  intro h
  have hentry := example1_matrix_corner_entry
  rw [h, Units.val_one, Matrix.one_apply_eq] at hentry
  omega

/-- Over the universal Laurent polynomial ring $A_5$, the matrix pure braid representation
`universalPureBraidRepGL 5` sends Bigelow's pure braid to a non-identity matrix in
$\mathrm{GL}_{20}(A_5)$. -/
theorem universalPureBraidRepGL_five_bigelow_ne_one :
    universalPureBraidRepGL 5 bigelowPureBraid ≠ 1 := by
  intro h
  have hspec := congrArg (fun M ↦ M pair12Five pair12Five)
    (map_universalPureBraidRepGL example1T example1S bigelowPureBraid)
  rw [h, Units.val_one, Matrix.map_apply, Matrix.one_apply_eq, map_one,
    example1_matrix_corner_entry] at hspec
  omega

private theorem universalG3HatRepEnd_ne_one_of_pureBraidRepGL_ne_one {n : ℕ} {R : Type*}
    [CommRing R] (t s : Fin n → Rˣ) (β : TauCeti.BraidGroup.pureSubgroup n)
    (hne : pureBraidRepGL n t s β ≠ 1) :
    universalG3HatRepEnd n (purePhiHom n β) ≠ 1 := by
  intro h
  apply hne
  have hmat := toMatrix'_g3HatRepEnd (laurentT n) (laurentS n) (purePhiHom n β)
  rw [← universalG3HatRepEnd_eq n, h, LinearMap.toMatrix'_one] at hmat
  have hg3 : g3HatRepGL n (laurentT n) (laurentS n) (purePhiHom n β) = 1 :=
    Units.ext hmat.symm
  have hg3_eq : universalG3HatRepGL n = g3HatRepGL n (laurentT n) (laurentS n) :=
    G3Hat.hom_ext (φ := universalG3HatRepGL n)
      (ψ := g3HatRepGL n (laurentT n) (laurentS n))
      fun u ↦ by rw [universalG3HatRepGL_gen, g3HatRepGL_gen]
  have hm := mapGL_universalG3HatRepGL t s (purePhiHom n β)
  rw [hg3_eq, hg3, map_one, ← pureBraidRepGL_apply] at hm
  exact hm.symm

/-- Over the universal Laurent polynomial ring $A_5$, the linear-endomorphism representation
`universalG3HatRepEnd 5` composed with `purePhiHom 5` sends Bigelow's pure braid to a non-identity
endomorphism of $V_5$. -/
theorem universalG3HatRepEnd_five_bigelow_ne_one :
    universalG3HatRepEnd 5 (purePhiHom 5 bigelowPureBraid) ≠ 1 :=
  universalG3HatRepEnd_ne_one_of_pureBraidRepGL_ne_one example1T example1S bigelowPureBraid
    example1_pureBraidRepGL_ne_one

/-- Over the universal Laurent polynomial ring $A_5$, the pure braid representation
`universalPureBraidRepEnd 5` sends Bigelow's pure braid to a non-identity endomorphism of $V_5$. -/
theorem universalPureBraidRepEnd_five_bigelow_ne_one :
    universalPureBraidRepEnd 5 bigelowPureBraid ≠ 1 := by
  rw [universalPureBraidRepEnd_apply]
  exact universalG3HatRepEnd_five_bigelow_ne_one

/-- The pure braid homomorphism $\phi_5 \colon PB_5 \to \hat{G}_5^3$ sends Bigelow's pure braid to
a nontrivial element of $\hat{G}_5^3$. -/
theorem purePhiHom_five_bigelow_ne_one :
    purePhiHom 5 bigelowPureBraid ≠ 1 := by
  intro h
  apply example1_pureBraidRepGL_ne_one
  rw [pureBraidRepGL_apply, h, map_one]

/-- Bigelow's 5-strand pure braid is nontrivial in `TauCeti.BraidGroup.pureSubgroup 5`. -/
theorem bigelowPureBraid_ne_one :
    bigelowPureBraid ≠ 1 := by
  intro h
  apply purePhiHom_five_bigelow_ne_one
  rw [h, map_one]

/-- Bigelow's 5-strand braid is nontrivial in `TauCeti.BraidGroup 5`. -/
theorem bigelowBraid_ne_one :
    bigelowBraid ≠ 1 := by
  intro h
  apply bigelowPureBraid_ne_one
  apply Subtype.ext
  rw [coe_bigelowPureBraid, h, Subgroup.coe_one]

/-- For every commutative ring `R` and unit `t : Rˣ`, the unreduced 5-strand Burau representation
is not injective. -/
theorem not_injective_burau_five {R : Type*} [CommRing R] (t : Rˣ) :
    ¬ Function.Injective (TauCeti.KnotTheory.burau 5 t) := by
  intro hinj
  apply bigelowBraid_ne_one
  apply hinj
  rw [burau_five_bigelowBraid t, map_one]

/-- For every commutative ring `R` and unit `t : Rˣ`, the reduced 5-strand Burau representation in
tail coordinates is not injective. -/
theorem not_injective_reducedBurau_four {R : Type*} [CommRing R] (t : Rˣ) :
    ¬ Function.Injective (TauCeti.KnotTheory.reducedBurau 4 t) := by
  intro hinj
  apply bigelowBraid_ne_one
  apply hinj
  rw [reducedBurau_four_bigelowBraid t, map_one]

/-- For every commutative ring `R` and unit `t : Rˣ`, the reduced 5-strand Burau matrix
homomorphism in the Burau-column basis is not injective. -/
theorem not_injective_reducedBurauCol_five {R : Type*} [CommRing R] (t : Rˣ) :
    ¬ Function.Injective (TauCeti.KnotTheory.reducedBurauCol 5 t) := by
  intro hinj
  apply bigelowBraid_ne_one
  apply hinj
  rw [reducedBurauCol_five_bigelowBraid t, map_one]

/-- There exists a pure 5-strand braid lying in the kernel of the unreduced and reduced Burau
representations over every commutative ring and unit parameter, while having non-identity image
under the universal $\hat{G}_5^3$-induced pure braid representation. -/
theorem exists_pureBraid_five_mem_ker_burau_not_mem_ker_universalPureBraidRep :
    ∃ β : TauCeti.BraidGroup.pureSubgroup 5,
      (∀ {R : Type*} [CommRing R] (t : Rˣ),
        TauCeti.KnotTheory.burau 5 t (β : TauCeti.BraidGroup 5) = 1 ∧
          TauCeti.KnotTheory.reducedBurau 4 t (β : TauCeti.BraidGroup 5) = 1 ∧
          TauCeti.KnotTheory.reducedBurauCol 5 t (β : TauCeti.BraidGroup 5) = 1) ∧
      universalPureBraidRepEnd 5 β ≠ 1 ∧
      universalPureBraidRepGL 5 β ≠ 1 := by
  refine ⟨bigelowPureBraid, fun t ↦ ?_,
    universalPureBraidRepEnd_five_bigelow_ne_one, universalPureBraidRepGL_five_bigelow_ne_one⟩
  rw [coe_bigelowPureBraid]
  exact ⟨burau_five_bigelowBraid t,
    reducedBurau_four_bigelowBraid t,
    reducedBurauCol_five_bigelowBraid t⟩

/-- On 5-strand pure braids, the kernel of the Burau representation is not contained in the kernel
of `universalPureBraidRepGL 5` over any commutative ring `R` and unit `t : Rˣ`: the constructed
representation is not weaker than the Burau representation. -/
theorem not_ker_burau_le_ker_universalPureBraidRep_five {R : Type*} [CommRing R] (t : Rˣ) :
    ¬ (((TauCeti.KnotTheory.burau 5 t).comp
        (Subgroup.subtype (TauCeti.BraidGroup.pureSubgroup 5))).ker ≤
      (universalPureBraidRepGL 5).ker) := by
  intro hle
  have hmem :
      bigelowPureBraid ∈
        ((TauCeti.KnotTheory.burau 5 t).comp
          (Subgroup.subtype (TauCeti.BraidGroup.pureSubgroup 5))).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.subtype_apply, coe_bigelowPureBraid]
    exact burau_five_bigelowBraid t
  exact universalPureBraidRepGL_five_bigelow_ne_one (MonoidHom.mem_ker.mp (hle hmem))

/-! ### Six-strand specialization, corner entry `-399`, and Burau-kernel detection -/

/-- Six-strand unit parameter `t` setting $t_1 = -1$ and $t_2 = \dots = t_6 = 1$ (zero-indexed on
`Fin 6`). -/
def example2T : Fin 6 → ℤˣ :=
  fun i ↦ if i = 0 then -1 else 1

/-- Defining formula for `example2T`. -/
theorem example2T_def (i : Fin 6) :
    example2T i = if i = 0 then -1 else 1 := (rfl)

/-- At strand index `0`, `example2T` equals `-1`. -/
@[simp, grind =]
theorem example2T_zero : example2T 0 = -1 := (rfl)

/-- At any nonzero strand index in `Fin 6`, `example2T` equals `1`. -/
theorem example2T_of_ne_zero {i : Fin 6} (hi : i ≠ 0) : example2T i = 1 :=
  ite_eq_right hi

/-- Six-strand unit parameter `s` setting $s_1 = -1$ and $s_2 = \dots = s_6 = 1$ (zero-indexed on
`Fin 6`). -/
def example2S : Fin 6 → ℤˣ :=
  fun i ↦ if i = 0 then -1 else 1

/-- Defining formula for `example2S`. -/
theorem example2S_def (i : Fin 6) :
    example2S i = if i = 0 then -1 else 1 := (rfl)

/-- At strand index `0`, `example2S` equals `-1`. -/
@[simp, grind =]
theorem example2S_zero : example2S 0 = -1 := (rfl)

/-- At any nonzero strand index in `Fin 6`, `example2S` equals `1`. -/
theorem example2S_of_ne_zero {i : Fin 6} (hi : i ≠ 0) : example2S i = 1 :=
  ite_eq_right hi

/-- The ordered strand pair `(0, 1)` in `Fin 6` corresponding to the corner basis element
$x_{12}$. -/
def pair12Six : OrderedStrandPair 6 :=
  OrderedStrandPair.mk' 0 1 (by decide)

/-- Defining formula for `pair12Six`. -/
theorem pair12Six_def : pair12Six = OrderedStrandPair.mk' 0 1 (by decide) := (rfl)

/-- First strand index of `pair12Six`. -/
@[simp, grind =]
theorem pair12Six_fst : pair12Six.fst = 0 := (rfl)

/-- Second strand index of `pair12Six`. -/
@[simp, grind =]
theorem pair12Six_snd : pair12Six.snd = 1 := (rfl)

private def example2TSVal (i : Fin 6) : ℤ :=
  if Nat.beq i.1 0 then -1 else 1

private theorem example2TVal_eq (i : Fin 6) : example2TSVal i = (example2T i : ℤ) := by
  by_cases hi : i = 0
  · subst hi; rfl
  · have h0 : Nat.beq i.1 0 = false :=
      Bool.eq_false_iff.mpr fun h ↦ hi (Fin.ext (Nat.beq_eq.mp h))
    simp [example2TSVal, example2T, hi, h0]

private theorem example2TVal_inv_eq (i : Fin 6) :
    example2TSVal i = (((example2T i)⁻¹ : ℤˣ) : ℤ) := by
  by_cases hi : i = 0
  · subst hi; rfl
  · have h0 : Nat.beq i.1 0 = false :=
      Bool.eq_false_iff.mpr fun h ↦ hi (Fin.ext (Nat.beq_eq.mp h))
    simp [example2TSVal, example2T, hi, h0]

private theorem example2SVal_eq (i : Fin 6) : example2TSVal i = (example2S i : ℤ) := by
  by_cases hi : i = 0
  · subst hi; rfl
  · have h0 : Nat.beq i.1 0 = false :=
      Bool.eq_false_iff.mpr fun h ↦ hi (Fin.ext (Nat.beq_eq.mp h))
    simp [example2TSVal, example2S, hi, h0]

private theorem example2SVal_inv_eq (i : Fin 6) :
    example2TSVal i = (((example2S i)⁻¹ : ℤˣ) : ℤ) := by
  by_cases hi : i = 0
  · subst hi; rfl
  · have h0 : Nat.beq i.1 0 = false :=
      Bool.eq_false_iff.mpr fun h ↦ hi (Fin.ext (Nat.beq_eq.mp h))
    simp [example2TSVal, example2S, hi, h0]

/-- Under the six-strand specialization $t_1 = s_1 = -1$ and
$t_2 = \dots = t_6 = s_2 = \dots = s_6 = 1$, applying `pureBraidRepEnd 6` on the 6-strand
inclusion of Bigelow's pure braid to $x_{12}$ yields $-399$ at coordinate $x_{12}$. -/
theorem example2_end_corner_entry :
    pureBraidRepEnd 6 example2T example2S bigelowPureBraidSix
      (strandPairBasis ℤ pair12Six) pair12Six = -399 := by
  rw [pureBraidRepEnd_basis_eq_evalPureWordBasisEntry example2T example2S
    example2TVal_eq example2TVal_inv_eq example2SVal_eq example2SVal_inv_eq
    bigelowPureBraidSix bigelowBraidSixWord
    (evalSignedWord_bigelowBraidSixWord.trans coe_bigelowPureBraidSix.symm)
    pair12Six pair12Six]
  decide

/-- Under the six-strand specialization $t_1 = s_1 = -1$ and
$t_2 = \dots = t_6 = s_2 = \dots = s_6 = 1$, the $(x_{12}, x_{12})$ corner entry of the
$30 \times 30$ integer matrix representing the 6-strand inclusion of Bigelow's pure braid is
$-399$. -/
theorem example2_matrix_corner_entry :
    (pureBraidRepGL 6 example2T example2S bigelowPureBraidSix :
      Matrix (OrderedStrandPair 6) (OrderedStrandPair 6) ℤ) pair12Six pair12Six = -399 := by
  rw [pureBraidRepGL_matrix_apply, example2_end_corner_entry]

/-- The specialized 6-strand endomorphism representation is nontrivial on `bigelowPureBraidSix`. -/
theorem example2_pureBraidRepEnd_ne_one :
    pureBraidRepEnd 6 example2T example2S bigelowPureBraidSix ≠ 1 := by
  intro h
  have hentry := example2_end_corner_entry
  rw [h, one_apply_eq_self, strandPairBasis_apply, ite_eq_left rfl] at hentry
  omega

/-- The specialized 6-strand matrix representation is nontrivial on `bigelowPureBraidSix`. -/
theorem example2_pureBraidRepGL_ne_one :
    pureBraidRepGL 6 example2T example2S bigelowPureBraidSix ≠ 1 := by
  intro h
  have hentry := example2_matrix_corner_entry
  rw [h, Units.val_one, Matrix.one_apply_eq] at hentry
  omega

/-- Over the universal Laurent polynomial ring $A_6$, the matrix pure braid representation
`universalPureBraidRepGL 6` sends `bigelowPureBraidSix` to a non-identity matrix in
$\mathrm{GL}_{30}(A_6)$. -/
theorem universalPureBraidRepGL_six_bigelow_ne_one :
    universalPureBraidRepGL 6 bigelowPureBraidSix ≠ 1 := by
  intro h
  have hspec := congrArg (fun M ↦ M pair12Six pair12Six)
    (map_universalPureBraidRepGL example2T example2S bigelowPureBraidSix)
  rw [h, Units.val_one, Matrix.map_apply, Matrix.one_apply_eq, map_one,
    example2_matrix_corner_entry] at hspec
  omega

/-- Over the universal Laurent polynomial ring $A_6$, the linear-endomorphism representation
`universalG3HatRepEnd 6` composed with `purePhiHom 6` sends `bigelowPureBraidSix` to a
non-identity endomorphism of $V_6$. -/
theorem universalG3HatRepEnd_six_bigelow_ne_one :
    universalG3HatRepEnd 6 (purePhiHom 6 bigelowPureBraidSix) ≠ 1 :=
  universalG3HatRepEnd_ne_one_of_pureBraidRepGL_ne_one example2T example2S bigelowPureBraidSix
    example2_pureBraidRepGL_ne_one

/-- Over the universal Laurent polynomial ring $A_6$, the pure braid representation
`universalPureBraidRepEnd 6` sends `bigelowPureBraidSix` to a non-identity endomorphism of $V_6$. -/
theorem universalPureBraidRepEnd_six_bigelow_ne_one :
    universalPureBraidRepEnd 6 bigelowPureBraidSix ≠ 1 := by
  rw [universalPureBraidRepEnd_apply]
  exact universalG3HatRepEnd_six_bigelow_ne_one

/-- The pure braid homomorphism $\phi_6 \colon PB_6 \to \hat{G}_6^3$ sends `bigelowPureBraidSix`
to a nontrivial element of $\hat{G}_6^3$. -/
theorem purePhiHom_six_bigelow_ne_one :
    purePhiHom 6 bigelowPureBraidSix ≠ 1 := by
  intro h
  apply example2_pureBraidRepGL_ne_one
  rw [pureBraidRepGL_apply, h, map_one]

/-- The 6-strand inclusion `bigelowPureBraidSix` is nontrivial in
`TauCeti.BraidGroup.pureSubgroup 6`. -/
theorem bigelowPureBraidSix_ne_one :
    bigelowPureBraidSix ≠ 1 := by
  intro h
  apply purePhiHom_six_bigelow_ne_one
  rw [h, map_one]

/-- The 6-strand inclusion `bigelowBraidSix` is nontrivial in `TauCeti.BraidGroup 6`. -/
theorem bigelowBraidSix_ne_one :
    bigelowBraidSix ≠ 1 := by
  intro h
  apply bigelowPureBraidSix_ne_one
  apply Subtype.ext
  rw [coe_bigelowPureBraidSix, h, Subgroup.coe_one]

/-- For every commutative ring `R` and unit `t : Rˣ`, the unreduced 6-strand Burau representation
is not injective. -/
theorem not_injective_burau_six {R : Type*} [CommRing R] (t : Rˣ) :
    ¬ Function.Injective (TauCeti.KnotTheory.burau 6 t) := by
  intro hinj
  apply bigelowBraidSix_ne_one
  apply hinj
  rw [burau_six_bigelowBraidSix t, map_one]

/-- For every commutative ring `R` and unit `t : Rˣ`, the reduced 6-strand Burau representation in
tail coordinates is not injective. -/
theorem not_injective_reducedBurau_five {R : Type*} [CommRing R] (t : Rˣ) :
    ¬ Function.Injective (TauCeti.KnotTheory.reducedBurau 5 t) := by
  intro hinj
  apply bigelowBraidSix_ne_one
  apply hinj
  rw [reducedBurau_five_bigelowBraidSix t, map_one]

/-- For every commutative ring `R` and unit `t : Rˣ`, the reduced 6-strand Burau matrix
homomorphism in the Burau-column basis is not injective. -/
theorem not_injective_reducedBurauCol_six {R : Type*} [CommRing R] (t : Rˣ) :
    ¬ Function.Injective (TauCeti.KnotTheory.reducedBurauCol 6 t) := by
  intro hinj
  apply bigelowBraidSix_ne_one
  apply hinj
  rw [reducedBurauCol_six_bigelowBraidSix t, map_one]

/-- There exists a pure 6-strand braid lying in the kernel of the unreduced and reduced 6-strand
Burau representations over every commutative ring and unit parameter, while having non-identity
image under the universal $\hat{G}_6^3$-induced pure braid representation. -/
theorem exists_pureBraid_six_mem_ker_burau_not_mem_ker_universalPureBraidRep :
    ∃ β : TauCeti.BraidGroup.pureSubgroup 6,
      (∀ {R : Type*} [CommRing R] (t : Rˣ),
        TauCeti.KnotTheory.burau 6 t (β : TauCeti.BraidGroup 6) = 1 ∧
          TauCeti.KnotTheory.reducedBurau 5 t (β : TauCeti.BraidGroup 6) = 1 ∧
          TauCeti.KnotTheory.reducedBurauCol 6 t (β : TauCeti.BraidGroup 6) = 1) ∧
      universalPureBraidRepEnd 6 β ≠ 1 ∧
      universalPureBraidRepGL 6 β ≠ 1 := by
  refine ⟨bigelowPureBraidSix, fun t ↦ ?_,
    universalPureBraidRepEnd_six_bigelow_ne_one, universalPureBraidRepGL_six_bigelow_ne_one⟩
  rw [coe_bigelowPureBraidSix]
  exact ⟨burau_six_bigelowBraidSix t,
    reducedBurau_five_bigelowBraidSix t,
    reducedBurauCol_six_bigelowBraidSix t⟩

/-- On 6-strand pure braids, the kernel of the Burau representation is not contained in the kernel
of `universalPureBraidRepGL 6` over any commutative ring `R` and unit `t : Rˣ`. -/
theorem not_ker_burau_le_ker_universalPureBraidRep_six {R : Type*} [CommRing R] (t : Rˣ) :
    ¬ (((TauCeti.KnotTheory.burau 6 t).comp
        (Subgroup.subtype (TauCeti.BraidGroup.pureSubgroup 6))).ker ≤
      (universalPureBraidRepGL 6).ker) := by
  intro hle
  have hmem :
      bigelowPureBraidSix ∈
        ((TauCeti.KnotTheory.burau 6 t).comp
          (Subgroup.subtype (TauCeti.BraidGroup.pureSubgroup 6))).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.subtype_apply, coe_bigelowPureBraidSix]
    exact burau_six_bigelowBraidSix t
  exact universalPureBraidRepGL_six_bigelow_ne_one (MonoidHom.mem_ker.mp (hle hmem))

end Papers.arxiv_2602_07890
