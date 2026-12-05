module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kochrekar, A. S. Garge, "Matrices
   over non-commutative rings as sums of fifth and seventh powers", arXiv:2609.14064,
   https://arxiv.org/abs/2609.14064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14064.Defs
public import Papers.arxiv_2609_14064.MatrixTracePowers
public import Papers.arxiv_2609_14064.KatreWadikar
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NoncommRing

/-!
# Katre–Krishnamurthi Characterization of Matrix Trace Power Sums

Formalization of `[KK, Theorem 1]` (`waring-noncomm-final.tex`, lines 70–81),
including Vaserstein's theorem (`[V, Theorem 1]`, part (vii)), over an arbitrary associative ring
`R` with unity under standard Lean axioms.

For a prime `p` and matrix order `n ≥ p`, we characterize `T_{p, n} = tracePowerSubmonoid R n p`
and `IsSumOfPowers p A` on `Matrix (Fin n) (Fin n) R`:
* Part (i): cyclic sums `cyclicSum a`, integer multiples `p • r`, `p`-th powers `a ^ p`, and
  commutators `x * y - y * x` belong to `tracePowerSubmonoid R n p`.
* Parts (ii)–(iii): `T_{p, n}` consists of finite sums of cyclic sums plus finite sums of `p`-th
  powers (equivalently, a single `p`-th power).
* Parts (iv)–(v): `T_{p, n}` consists of finite sums of commutators plus finite sums of `p`-th
  powers (equivalently, a single `p`-th power) modulo `pR`.
* Part (vi): `A : Matrix (Fin n) (Fin n) R` is a sum of `p`-th powers iff `A.trace` is a sum of
  commutators and `p`-th powers (equivalently, a single `p`-th power) modulo `pR`.
* Part (vii) (`[V, Theorem 1]`): for `2 ≤ n`, `A` is a sum of squares iff `A.trace` is a sum of
  squares modulo `2R`.

## Main declarations
* `cyclicSum_mem_tracePowerSubmonoid`, `nsmul_mem_tracePowerSubmonoid`,
  `pow_mem_tracePowerSubmonoid`, `commutator_mem_tracePowerSubmonoid`, `thm_t1_i` — part (i)
  and commutator membership in `T_{p, n}`.
* `thm_t1_ii`, `thm_t1_iii`, `thm_t1_iv`, `thm_t1_v` — parts (ii)–(v).
* `thm_t1_vi`, `thm_t1_vi_single` — part (vi).
* `thm_t1_vii`, `thm_t1_vii_isSumOfPowers` — part (vii) (Vaserstein `[V, Theorem 1]`).
* `thm_t1` — combined statement of `[KK, Theorem 1]`.

## Source correspondence
* `waring-noncomm-final.tex` Theorem `\label{t1}` (lines 70–81).
-/

namespace Papers.arxiv_2609_14064

open scoped Matrix

public section

section Helpers

private theorem map_nonUnital_pow {A B : Type*} [Semiring A] [Semiring B] (f : A →ₙ+* B)
    (x : A) : ∀ k : ℕ, k ≠ 0 → f (x ^ k) = f x ^ k
  | 0, hk => (hk rfl).elim
  | 1, _ => by simp
  | k + 2, _ => by
      rw [pow_succ, map_mul, map_nonUnital_pow f x (k + 1) (Nat.succ_ne_zero k), ← pow_succ]

private theorem list_prod_map_one_nonone {α R : Type*} [Monoid R] (l : List α) (hl : l.Nodup)
    (f : α → R) (idx : α) (hmem : idx ∈ l) (hrest : ∀ z ∈ l, z ≠ idx → f z = 1) :
    (l.map f).prod = f idx := by
  induction l with
  | nil => simp at hmem
  | cons a t ih =>
      rcases List.nodup_cons.mp hl with ⟨hat, ht⟩
      rw [List.map_cons, List.prod_cons]
      by_cases ha : a = idx
      · subst ha
        have h1 : (t.map f).prod = 1 := by
          apply List.prod_eq_one
          intro x hx
          rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
          exact hrest z (List.mem_cons_of_mem a hz) fun hza ↦ hat (hza ▸ hz)
        rw [h1, mul_one]
      · have hfa : f a = 1 := hrest a List.mem_cons_self ha
        have hmem_t : idx ∈ t := (List.mem_cons.mp hmem).resolve_left (Ne.symm ha)
        rw [hfa, one_mul]
        exact ih ht hmem_t fun z hz ↦ hrest z (List.mem_cons_of_mem a hz)

private theorem list_prod_map_two_ones {α R : Type*} [Monoid R] (l : List α) (hl : l.Nodup)
    (f : α → R) (a b : α) (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l)
    (hrest : ∀ z ∈ l, z ≠ a → z ≠ b → f z = 1)
    (hord : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i] = a → l[j] = b → i < j) :
    (l.map f).prod = f a * f b := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
      rcases List.nodup_cons.mp hl with ⟨hxt, ht⟩
      rw [List.map_cons, List.prod_cons]
      by_cases hxb : x = b
      · subst hxb
        rcases List.mem_cons.mp ha with rfl | hat
        · exact (hab rfl).elim
        · rcases List.mem_iff_getElem.mp hat with ⟨i, hi, hti⟩
          have hlt := hord (i + 1) 0 (by simp; omega) (by simp) (by simpa using hti) rfl
          omega
      · by_cases hxa : x = a
        · subst hxa
          have hb_t : b ∈ t := (List.mem_cons.mp hb).resolve_left (fun h ↦ hxb h.symm)
          rw [list_prod_map_one_nonone t ht f b hb_t fun z hz hzb ↦
            hrest z (List.mem_cons_of_mem x hz) (fun hzx ↦ hxt (hzx ▸ hz)) hzb]
        · have hfx : f x = 1 := hrest x List.mem_cons_self hxa hxb
          have ha_t : a ∈ t := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
          have hb_t : b ∈ t := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
          rw [hfx, one_mul]
          refine ih ht ha_t hb_t (fun z hz ↦ hrest z (List.mem_cons_of_mem x hz)) ?_
          intro i j hi hj hia hjb
          have hlt := hord (i + 1) (j + 1) (by simp; omega) (by simp; omega)
            (by simpa using hia) (by simpa using hjb)
          omega

private theorem cyclicSum_update_one_eq_nsmul {R : Type*} [Semiring R] {p : ℕ} [NeZero p]
    (r : R) : cyclicSum (Function.update (fun _ : Fin p ↦ (1 : R)) 0 r) = p • r := by
  rw [cyclicSum_def]
  have hprod : ∀ j : Fin p,
      cyclicProd (Function.update (fun _ : Fin p ↦ (1 : R)) 0 r) j = r := by
    intro j
    rw [cyclicProd_def]
    have h1 := list_prod_map_one_nonone (List.finRange p) (List.nodup_finRange p)
      (fun i ↦ Function.update (fun _ : Fin p ↦ (1 : R)) 0 r (i + j)) (-j)
      (List.mem_finRange (-j)) fun z _ hz ↦ by
        have hne : z + j ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
        simp [Function.update_of_ne hne]
    simpa [neg_add_cancel] using h1
  simp_rw [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private theorem cyclicSum_two_entry_sub {R : Type*} [Ring R] {p : ℕ} [NeZero p]
    (hp2 : 2 ≤ p) (x y : R) :
    cyclicSum (Function.update (fun _ : Fin p ↦ 1) 0 (x * y)) -
      cyclicSum (fun i : Fin p ↦ if i = 0 then x else if i = 1 then y else 1) =
        x * y - y * x := by
  let u : Fin p → R := Function.update (fun _ ↦ 1) 0 (x * y)
  let v : Fin p → R := fun i ↦ if i = 0 then x else if i = 1 then y else 1
  change cyclicSum u - cyclicSum v = x * y - y * x
  have h1val : (1 : Fin p).1 = 1 := by
    simp [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have h01 : (0 : Fin p) ≠ 1 := by
    intro h
    have hval := congrArg Fin.val h
    rw [Fin.val_zero, h1val] at hval
    omega
  have hv1 : cyclicProd v 1 = y * x := by
    rw [cyclicProd_def]
    let last : Fin p := ⟨p - 1, by omega⟩
    have h0last : (0 : Fin p) ≠ last := by
      intro h
      have hval := congrArg Fin.val h
      dsimp [last] at hval
      omega
    have hlast1 : last + 1 = 0 := by
      ext
      simp only [Fin.val_add, Fin.val_zero, last]
      rw [h1val, show p - 1 + 1 = p by omega, Nat.mod_self]
    have h1 := list_prod_map_two_ones (List.finRange p) (List.nodup_finRange p)
      (fun i ↦ v (i + 1)) 0 last h0last (List.mem_finRange 0) (List.mem_finRange last)
      (fun z _ hz0 hzlast ↦ by
        have hz1 : z + 1 ≠ 0 := by
          intro h
          apply hzlast
          calc
            z = z + 1 - 1 := (add_sub_cancel_right z 1).symm
            _ = 0 - 1 := by rw [h]
            _ = last := (eq_sub_of_add_eq hlast1).symm
        have hz2 : z + 1 ≠ 1 := fun h ↦ hz0 (by simpa using h)
        simp [v, hz1, hz2])
      (fun i j hi hj hia hjb ↦ by
        simp only [List.getElem_finRange, Fin.cast_mk] at hia hjb
        have hi0 : i = 0 := congrArg Fin.val hia
        have hjlast : j = p - 1 := congrArg Fin.val hjb
        omega)
    simpa [v, h01.symm, hlast1] using h1
  have hv_ne : ∀ j : Fin p, j ≠ 1 → cyclicProd v j = x * y := by
    intro j hj1
    rw [cyclicProd_def]
    have hlt : (-j).1 < (-j + 1).1 := by
      by_cases hj0 : j = 0
      · subst hj0
        simp only [neg_zero, zero_add, Fin.val_zero]
        rw [h1val]
        omega
      · have hj_ge : 2 ≤ j.1 := by
          have hj_ne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hj_ne1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext (by rw [h, h1val]))
          omega
        have hneg_val : (-j).1 = p - j.1 := by
          rw [Fin.val_neg]
          simp [hj0]
        have hsucc_val : (-j + 1).1 = p - j.1 + 1 := by
          simp only [Fin.val_add, hneg_val, h1val]
          rw [Nat.mod_eq_of_lt (by omega)]
        omega
    have hne : -j ≠ -j + 1 := fun h ↦ by
      have hval := congrArg Fin.val h
      omega
    have h1 := list_prod_map_two_ones (List.finRange p) (List.nodup_finRange p)
      (fun i ↦ v (i + j)) (-j) (-j + 1) hne (List.mem_finRange (-j))
      (List.mem_finRange (-j + 1))
      (fun z _ hza hzb ↦ by
        have hz0 : z + j ≠ 0 := fun h ↦ hza (eq_neg_of_add_eq_zero_left h)
        have hz1 : z + j ≠ 1 := by
          intro h
          apply hzb
          calc
            z = (z + j) - j := (add_sub_cancel_right z j).symm
            _ = 1 - j := by rw [h]
            _ = -j + 1 := sub_eq_neg_add 1 j
        simp [v, hz0, hz1])
      (fun i₁ i₂ hi₁ hi₂ hia hib ↦ by
        simp only [List.getElem_finRange, Fin.cast_mk] at hia hib
        have h1 : i₁ = (-j).1 := congrArg Fin.val hia
        have h2 : i₂ = (-j + 1).1 := congrArg Fin.val hib
        omega)
    have hadd1 : (-j + 1) + j = 1 := by abel
    simpa [v, neg_add_cancel, hadd1, h01.symm] using h1
  have hv_sum : cyclicSum v = (p - 1) • (x * y) + y * x := by
    rw [cyclicSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Fin p)), hv1]
    have hrest :
        (∑ j ∈ Finset.univ.erase (1 : Fin p), cyclicProd v j) = (p - 1) • (x * y) := by
      rw [Finset.sum_congr rfl fun j hj ↦ hv_ne j (Finset.mem_erase.mp hj).1]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (1 : Fin p)),
        Finset.card_univ, Fintype.card_fin]
    rw [hrest, add_comm]
  have hu_sum : cyclicSum u = p • (x * y) := cyclicSum_update_one_eq_nsmul (p := p) (x * y)
  rw [hu_sum, hv_sum]
  have hp_decomp : p • (x * y) = (p - 1) • (x * y) + x * y := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, add_nsmul, one_nsmul]
  rw [hp_decomp]
  abel

private theorem cyclicSum_sum_finset_eq_finset_sum {R : Type*} [Semiring R] {p : ℕ}
    (hp : 1 ≤ p) :
    ∀ {m : ℕ} (S_f : Fin m → Finset (Fin p → R)),
      ∃ S : Finset (Fin p → R),
        (∑ k : Fin m, ∑ t ∈ S_f k, cyclicSum t) = ∑ t ∈ S, cyclicSum t
  | 0, _ => ⟨∅, by simp⟩
  | m + 1, S_f => by
      rcases cyclicSum_sum_finset_eq_finset_sum hp (fun k : Fin m ↦ S_f k.castSucc) with
        ⟨S₁, hS₁⟩
      rcases cyclicSum_add_finset_eq_finset_sum hp S₁ (S_f (Fin.last m)) with ⟨S, hS⟩
      refine ⟨S, ?_⟩
      rw [Fin.sum_univ_castSucc, hS₁, hS]

private theorem fin_matrix_single_pow {R : Type*} [Semiring R] {n : ℕ} (i₀ : Fin n) (a : R) :
    ∀ k : ℕ, 1 ≤ k → (Matrix.single i₀ i₀ a) ^ k = Matrix.single i₀ i₀ (a ^ k)
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      rw [pow_succ, fin_matrix_single_pow i₀ a (k + 1) (by omega),
        Matrix.single_mul_single_same, ← pow_succ]

end Helpers

section KatreKrishnamurthi

/-- Part (i) of `[KK, Theorem 1]`: for a prime `p ≤ n`, every cyclic sum
`cyclicSum a` of length `p` belongs to `T_{p, n} = tracePowerSubmonoid R n p`. -/
theorem cyclicSum_mem_tracePowerSubmonoid {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p)
    (hn : p ≤ n) (a : Fin p → R) : cyclicSum a ∈ tracePowerSubmonoid R n p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let M : Matrix (Fin p) (Fin p) R := Matrix.of fun i j ↦ if j = i + 1 then a i else 0
  let shift : Fin p → (Fin p → Fin p) := fun s i ↦ i + s
  have hshift_inj : Function.Injective shift := fun s₁ s₂ h ↦ by
    simpa [shift] using congrFun h 0
  have hwalk_shift : ∀ s : Fin p, walkProd M (shift s) = cyclicProd a s := by
    intro s
    rw [walkProd_def, cyclicProd_def]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    have hnext : shift s (i + 1) = shift s i + 1 := by
      simp only [shift]
      abel
    simp [M, hnext, shift]
  have hwalk_nonshift :
      ∀ w : Fin p → Fin p, w ∉ Finset.univ.image shift → walkProd M w = 0 := by
    intro w hw
    have hex : ∃ i : Fin p, w (i + 1) ≠ w i + 1 := by
      by_contra hfor
      push Not at hfor
      have hsucc : ∀ k : ℕ, ∀ hk : k < p, w ⟨k, hk⟩ = ⟨k, hk⟩ + w 0 := by
        intro k
        induction k with
        | zero => intro hk; simp
        | succ k ih =>
            intro hk
            have hk' : k < p := by omega
            have hidx : (⟨k + 1, hk⟩ : Fin p) = ⟨k, hk'⟩ + 1 := by
              ext
              simp only [Fin.val_add, Fin.coe_ofNat_eq_mod]
              rw [Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt hk]
            rw [hidx, hfor ⟨k, hk'⟩, ih hk']
            abel
      apply hw
      refine Finset.mem_image.mpr ⟨w 0, Finset.mem_univ _, ?_⟩
      funext i
      exact (hsucc i.1 i.isLt).symm
    rcases hex with ⟨i, hi⟩
    rw [walkProd_def]
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
    simp [M, hi]
  have htrace : (M ^ p).trace = cyclicSum a := by
    rw [trace_pow_eq_sum_fin_walks hp.one_le M]
    have hsub :
        (∑ w : Fin p → Fin p, walkProd M w) =
          ∑ w ∈ Finset.univ.image shift, walkProd M w := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ hwalk_nonshift w hw
    rw [hsub, Finset.sum_image (fun s₁ _ s₂ _ hs ↦ hshift_inj hs), cyclicSum_def]
    exact Finset.sum_congr rfl fun s _ ↦ hwalk_shift s
  have hmem_emb : ((embedTopLeft hn M) ^ p).trace = cyclicSum a := by
    rw [← map_nonUnital_pow (embedTopLeft hn) M p hp.ne_zero, embedTopLeft_trace hn, htrace]
  rw [← hmem_emb]
  exact trace_pow_mem_tracePowerSubmonoid n p (embedTopLeft hn M)

/-- Part (i) of `[KK, Theorem 1]`: for a prime `p ≤ n` and `r : R`,
`p • r ∈ tracePowerSubmonoid R n p`. -/
theorem nsmul_mem_tracePowerSubmonoid {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p)
    (hn : p ≤ n) (r : R) : p • r ∈ tracePowerSubmonoid R n p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← cyclicSum_update_one_eq_nsmul r]
  exact cyclicSum_mem_tracePowerSubmonoid hp hn _

/-- Part (i) of `[KK, Theorem 1]`: for a prime `p ≤ n` and `a : R`,
`a ^ p ∈ tracePowerSubmonoid R n p`. -/
theorem pow_mem_tracePowerSubmonoid {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p)
    (hn : p ≤ n) (a : R) : a ^ p ∈ tracePowerSubmonoid R n p := by
  have hn1 : 1 ≤ n := le_trans hp.one_le hn
  let i₀ : Fin n := ⟨0, by omega⟩
  have htr : ((Matrix.single i₀ i₀ a) ^ p).trace = a ^ p := by
    rw [fin_matrix_single_pow i₀ a p hp.one_le, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro hi0
      exact (hi0 (Finset.mem_univ i₀)).elim
  rw [← htr]
  exact trace_pow_mem_tracePowerSubmonoid n p (Matrix.single i₀ i₀ a)

/-- Commutators lie in `T_{p, n} = tracePowerSubmonoid R n p` whenever `p` is prime and `p ≤ n`. -/
theorem commutator_mem_tracePowerSubmonoid {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p)
    (hn : p ≤ n) (x y : R) : x * y - y * x ∈ tracePowerSubmonoid R n p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let u : Fin p → R := Function.update (fun _ ↦ 1) 0 (x * y)
  let v : Fin p → R := fun i ↦ if i = 0 then x else if i = 1 then y else 1
  have hsub : cyclicSum u - cyclicSum v = x * y - y * x :=
    cyclicSum_two_entry_sub hp.two_le x y
  have hu : cyclicSum u ∈ tracePowerSubmonoid R n p :=
    cyclicSum_mem_tracePowerSubmonoid hp hn u
  have hv : cyclicSum v ∈ tracePowerSubmonoid R n p :=
    cyclicSum_mem_tracePowerSubmonoid hp hn v
  have hn2 : 2 ≤ n := le_trans hp.two_le hn
  have hneg : -(cyclicSum v) ∈ tracePowerSubmonoid R n p :=
    (lem_subgrouplem hp (Or.inr hn2)).1 (cyclicSum v) hv
  rw [← hsub, sub_eq_add_neg]
  exact (tracePowerSubmonoid R n p).add_mem hu hneg

/-- Part (i) of `[KK, Theorem 1]`: for a prime `p ≤ n`, `cyclicSum a`, `p • r`,
and `r ^ p` all belong to `tracePowerSubmonoid R n p`. -/
theorem thm_t1_i {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p) (hn : p ≤ n)
    (a : Fin p → R) (r : R) :
    cyclicSum a ∈ tracePowerSubmonoid R n p ∧
      p • r ∈ tracePowerSubmonoid R n p ∧
      r ^ p ∈ tracePowerSubmonoid R n p :=
  ⟨cyclicSum_mem_tracePowerSubmonoid hp hn a,
    nsmul_mem_tracePowerSubmonoid hp hn r,
    pow_mem_tracePowerSubmonoid hp hn r⟩

/-- Part (ii) of `[KK, Theorem 1]`: `T_{p, n}` is the set of sums of a finite
family of cyclic sums and at least one `p`-th power. -/
theorem thm_t1_ii {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p) (hn : p ≤ n) {r : R} :
    r ∈ tracePowerSubmonoid R n p ↔
      ∃ (S : Finset (Fin p → R)) (l : ℕ) (c : Fin l → R),
        1 ≤ l ∧ r = (∑ t ∈ S, cyclicSum t) + ∑ j, c j ^ p := by
  constructor
  · intro hr
    rcases (mem_tracePowerSubmonoid_iff_exists_sum hp.ne_zero).mp hr with
      ⟨m, f, hm, rfl⟩
    choose S_f hS_f using fun k : Fin m ↦ prop_p3 hp (f k)
    rcases cyclicSum_sum_finset_eq_finset_sum hp.one_le S_f with ⟨S, hS⟩
    let c : Fin (m * n) → R := fun j ↦
      let p_idx := finProdFinEquiv.symm j
      f p_idx.1 p_idx.2 p_idx.2
    have hc_sum :
        (∑ k : Fin m, ∑ i : Fin n, (f k) i i ^ p) = ∑ j : Fin (m * n), c j ^ p := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv finProdFinEquiv _ _ fun x ↦ by
        dsimp [c]
        rw [finProdFinEquiv.symm_apply_apply]
    have hmn : 1 ≤ m * n := Nat.mul_pos hm (lt_of_lt_of_le hp.pos hn)
    refine ⟨S, m * n, c, hmn, ?_⟩
    calc
      ∑ k : Fin m, ((f k) ^ p).trace
        = ∑ k : Fin m, ((∑ i : Fin n, (f k) i i ^ p) + ∑ t ∈ S_f k, cyclicSum t) :=
          Finset.sum_congr rfl fun k _ ↦ hS_f k
      _ = (∑ k : Fin m, ∑ i : Fin n, (f k) i i ^ p) +
          ∑ k : Fin m, ∑ t ∈ S_f k, cyclicSum t := Finset.sum_add_distrib
      _ = (∑ t ∈ S, cyclicSum t) + ∑ j : Fin (m * n), c j ^ p := by
          rw [hc_sum, hS, add_comm]
  · rintro ⟨S, l, c, _, rfl⟩
    refine (tracePowerSubmonoid R n p).add_mem ?_ ?_
    · exact (tracePowerSubmonoid R n p).sum_mem fun t _ ↦
        cyclicSum_mem_tracePowerSubmonoid hp hn t
    · exact (tracePowerSubmonoid R n p).sum_mem fun j _ ↦
        pow_mem_tracePowerSubmonoid hp hn (c j)

/-- Part (iii) of `[KK, Theorem 1]`: `T_{p, n}` is the set of sums of a finite
family of cyclic sums and a single `p`-th power. -/
theorem thm_t1_iii {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p) (hn : p ≤ n) {r : R} :
    r ∈ tracePowerSubmonoid R n p ↔
      ∃ (S : Finset (Fin p → R)) (c : R), r = (∑ t ∈ S, cyclicSum t) + c ^ p := by
  constructor
  · intro hr
    rcases (thm_t1_ii hp hn).mp hr with ⟨S₁, l, c, hl, rfl⟩
    rcases finset_sum_pow_prime_eq_single_pow hp hl c with ⟨S₂, hS₂⟩
    rcases cyclicSum_add_finset_eq_finset_sum hp.one_le S₁ S₂ with ⟨S, hS⟩
    refine ⟨S, ∑ j, c j, ?_⟩
    rw [hS₂, add_comm ((∑ j, c j) ^ p), ← add_assoc, hS]
  · rintro ⟨S, c, rfl⟩
    exact (thm_t1_ii hp hn).mpr ⟨S, 1, fun _ ↦ c, le_rfl, by simp⟩

/-- Part (iv) of `[KK, Theorem 1]`: `T_{p, n}` is the set of sums of commutators
and `p`-th powers modulo `pR`. -/
theorem thm_t1_iv {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p) (hn : p ≤ n) {r : R} :
    r ∈ tracePowerSubmonoid R n p ↔
      ∃ (q l : ℕ) (a b : Fin q → R) (c : Fin l → R) (s : R),
        1 ≤ q ∧ 1 ≤ l ∧
        r = (∑ j, (a j * b j - b j * a j)) + (∑ j, c j ^ p) + p • s := by
  constructor
  · intro hr
    rcases (thm_t1_ii hp hn).mp hr with ⟨S, l, c, hl, rfl⟩
    choose u_t hu_mem hu_eq using fun t : Fin p → R ↦ cyclicSum_eq_sum_commutators_add_nsmul t
    have hsum_comm : (∑ t ∈ S, u_t t) ∈ commutatorSubgroup R :=
      (commutatorSubgroup R).sum_mem fun t _ ↦ hu_mem t
    rcases mem_commutatorSubgroup_iff_exists_sum.mp hsum_comm with ⟨q, a, b, hq, hcomm⟩
    refine ⟨q, l, a, b, c, ∑ t ∈ S, ((List.finRange p).map t).prod, hq, hl, ?_⟩
    have hS_eq :
        (∑ t ∈ S, cyclicSum t) =
          (∑ j, (a j * b j - b j * a j)) + p • ∑ t ∈ S, ((List.finRange p).map t).prod := by
      calc
        ∑ t ∈ S, cyclicSum t
          = ∑ t ∈ S, (u_t t + p • ((List.finRange p).map t).prod) :=
            Finset.sum_congr rfl fun t _ ↦ hu_eq t
        _ = (∑ t ∈ S, u_t t) + ∑ t ∈ S, p • ((List.finRange p).map t).prod :=
            Finset.sum_add_distrib
        _ = (∑ j, (a j * b j - b j * a j)) + p • ∑ t ∈ S, ((List.finRange p).map t).prod := by
            rw [hcomm, Finset.smul_sum]
    rw [hS_eq]
    abel
  · rintro ⟨q, l, a, b, c, s, _, _, rfl⟩
    refine (tracePowerSubmonoid R n p).add_mem ?_ (nsmul_mem_tracePowerSubmonoid hp hn s)
    refine (tracePowerSubmonoid R n p).add_mem ?_ ?_
    · exact (tracePowerSubmonoid R n p).sum_mem fun j _ ↦
        commutator_mem_tracePowerSubmonoid hp hn (a j) (b j)
    · exact (tracePowerSubmonoid R n p).sum_mem fun j _ ↦
        pow_mem_tracePowerSubmonoid hp hn (c j)

/-- Part (v) of `[KK, Theorem 1]`: `T_{p, n}` is the set of sums of commutators
and a single `p`-th power modulo `pR`. -/
theorem thm_t1_v {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p) (hn : p ≤ n) {r : R} :
    r ∈ tracePowerSubmonoid R n p ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ r = (∑ j, (a j * b j - b j * a j)) + c ^ p + p • s := by
  constructor
  · intro hr
    rcases (thm_t1_iii hp hn).mp hr with ⟨S, c, rfl⟩
    choose u_t hu_mem hu_eq using fun t : Fin p → R ↦ cyclicSum_eq_sum_commutators_add_nsmul t
    have hsum_comm : (∑ t ∈ S, u_t t) ∈ commutatorSubgroup R :=
      (commutatorSubgroup R).sum_mem fun t _ ↦ hu_mem t
    rcases mem_commutatorSubgroup_iff_exists_sum.mp hsum_comm with ⟨q, a, b, hq, hcomm⟩
    refine ⟨q, a, b, c, ∑ t ∈ S, ((List.finRange p).map t).prod, hq, ?_⟩
    have hS_eq :
        (∑ t ∈ S, cyclicSum t) =
          (∑ j, (a j * b j - b j * a j)) + p • ∑ t ∈ S, ((List.finRange p).map t).prod := by
      calc
        ∑ t ∈ S, cyclicSum t
          = ∑ t ∈ S, (u_t t + p • ((List.finRange p).map t).prod) :=
            Finset.sum_congr rfl fun t _ ↦ hu_eq t
        _ = (∑ t ∈ S, u_t t) + ∑ t ∈ S, p • ((List.finRange p).map t).prod :=
            Finset.sum_add_distrib
        _ = (∑ j, (a j * b j - b j * a j)) + p • ∑ t ∈ S, ((List.finRange p).map t).prod := by
            rw [hcomm, Finset.smul_sum]
    rw [hS_eq]
    abel
  · rintro ⟨q, a, b, c, s, hq, rfl⟩
    exact (thm_t1_iv hp hn).mpr ⟨q, 1, a, b, fun _ ↦ c, s, hq, le_rfl, by simp⟩

/-- Part (vi) of `[KK, Theorem 1]`: for a prime `p ≤ n`, `A : M_n(R)` is a sum of
`p`-th powers iff `A.trace` is a sum of commutators and `p`-th powers modulo `pR`. -/
theorem thm_t1_vi {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p) (hn : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    IsSumOfPowers p A ↔
      ∃ (q l : ℕ) (a b : Fin q → R) (c : Fin l → R) (s : R),
        1 ≤ q ∧ 1 ≤ l ∧
        A.trace = (∑ j, (a j * b j - b j * a j)) + (∑ j, c j ^ p) + p • s :=
  (thm_t2 (le_trans hp.two_le hn) hp.two_le A).trans (thm_t1_iv hp hn)

/-- Single-power form of part (vi) of `[KK, Theorem 1]`: for a prime `p ≤ n`,
`A : M_n(R)` is a sum of `p`-th powers iff `A.trace` is a sum of commutators and a single `p`-th
power modulo `pR`. -/
theorem thm_t1_vi_single {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p) (hn : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    IsSumOfPowers p A ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ A.trace = (∑ j, (a j * b j - b j * a j)) + c ^ p + p • s :=
  (thm_t2 (le_trans hp.two_le hn) hp.two_le A).trans (thm_t1_v hp hn)

/-- Vaserstein's theorem (`[V, Theorem 1]`, part (vii) of `[KK, Theorem 1]`): for `2 ≤ n`,
`A : M_n(R)` is a sum of squares iff `A.trace` equals a sum of squares modulo `2R`. -/
theorem thm_t1_vii_isSumOfPowers {R : Type*} [Ring R] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    IsSumOfPowers 2 A ↔ ∃ y r : R, IsSumOfPowers 2 y ∧ A.trace = y + 2 • r := by
  constructor
  · intro hA
    rcases (thm_t1_vi Nat.prime_two hn A).mp hA with ⟨q, l, a, b, c, s, _, _, htr⟩
    have hcomm : ∀ j : Fin q,
        a j * b j - b j * a j =
          ((a j + b j) ^ 2 + a j ^ 2 + b j ^ 2) + 2 • (-(a j ^ 2 + b j ^ 2 + b j * a j)) := by
      intro j
      rw [two_nsmul, pow_two, pow_two, pow_two]
      noncomm_ring
    let y : R := (∑ j : Fin q, ((a j + b j) ^ 2 + a j ^ 2 + b j ^ 2)) + ∑ j : Fin l, c j ^ 2
    let r : R := (∑ j : Fin q, -(a j ^ 2 + b j ^ 2 + b j * a j)) + s
    have hy : IsSumOfPowers 2 y := by
      refine IsSumOfPowers.add ?_ ?_
      · rw [isSumOfPowers_def]
        refine (sumOfPowersSubmonoid R 2).sum_mem fun j _ ↦ ?_
        rw [← isSumOfPowers_def]
        exact ((pow_isSumOfPowers 2 (a j + b j)).add (pow_isSumOfPowers 2 (a j))).add
          (pow_isSumOfPowers 2 (b j))
      · rw [isSumOfPowers_def]
        exact (sumOfPowersSubmonoid R 2).sum_mem fun j _ ↦
          (isSumOfPowers_def 2 (c j ^ 2)).mp (pow_isSumOfPowers 2 (c j))
    refine ⟨y, r, hy, ?_⟩
    have hsum_comm :
        (∑ j : Fin q, (a j * b j - b j * a j)) =
          (∑ j : Fin q, ((a j + b j) ^ 2 + a j ^ 2 + b j ^ 2)) +
            2 • ∑ j : Fin q, -(a j ^ 2 + b j ^ 2 + b j * a j) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hcomm j, Finset.sum_add_distrib, Finset.smul_sum]
    rw [htr, hsum_comm]
    simp only [y, r, smul_add]
    abel
  · rintro ⟨y, r, hy, htr⟩
    rcases (isSumOfPowers_iff_exists_finset_sum (by decide : 2 ≠ 0)).mp hy with
      ⟨l, c, _, rfl⟩
    have hmem : A.trace ∈ tracePowerSubmonoid R n 2 := by
      rw [htr]
      refine (tracePowerSubmonoid R n 2).add_mem ?_
        (nsmul_mem_tracePowerSubmonoid Nat.prime_two hn r)
      exact (tracePowerSubmonoid R n 2).sum_mem fun j _ ↦
        pow_mem_tracePowerSubmonoid Nat.prime_two hn (c j)
    exact (thm_t2 hn (le_refl 2) A).mpr hmem

/-- Vaserstein's theorem (`[V, Theorem 1]`, part (vii) of `[KK, Theorem 1]`): for `2 ≤ n`,
`A : M_n(R)` is a sum of squares iff `A.trace = ∑ j, c j ^ 2 + 2 • r` for `1 ≤ l`. -/
theorem thm_t1_vii {R : Type*} [Ring R] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    IsSumOfPowers 2 A ↔
      ∃ (l : ℕ) (c : Fin l → R) (r : R), 1 ≤ l ∧ A.trace = (∑ j, c j ^ 2) + 2 • r := by
  rw [thm_t1_vii_isSumOfPowers hn A]
  constructor
  · rintro ⟨y, r, hy, htr⟩
    rcases (isSumOfPowers_iff_exists_finset_sum (by decide : 2 ≠ 0)).mp hy with
      ⟨l, c, hl, rfl⟩
    exact ⟨l, c, r, hl, htr⟩
  · rintro ⟨l, c, r, hl, htr⟩
    have hy : IsSumOfPowers 2 (∑ j : Fin l, c j ^ 2) :=
      (isSumOfPowers_iff_exists_finset_sum (by decide : 2 ≠ 0)).mpr ⟨l, c, hl, rfl⟩
    exact ⟨∑ j : Fin l, c j ^ 2, r, hy, htr⟩

/-- Combined statement of `[KK, Theorem 1]` parts (i)–(vii) for prime `p ≤ n`. -/
theorem thm_t1 {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p) (hn : p ≤ n) :
    (∀ (a : Fin p → R) (r : R),
      cyclicSum a ∈ tracePowerSubmonoid R n p ∧
        p • r ∈ tracePowerSubmonoid R n p ∧
        r ^ p ∈ tracePowerSubmonoid R n p) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n p ↔
      ∃ (S : Finset (Fin p → R)) (l : ℕ) (c : Fin l → R),
        1 ≤ l ∧ r = (∑ t ∈ S, cyclicSum t) + ∑ j, c j ^ p) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n p ↔
      ∃ (S : Finset (Fin p → R)) (c : R), r = (∑ t ∈ S, cyclicSum t) + c ^ p) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n p ↔
      ∃ (q l : ℕ) (a b : Fin q → R) (c : Fin l → R) (s : R),
        1 ≤ q ∧ 1 ≤ l ∧
        r = (∑ j, (a j * b j - b j * a j)) + (∑ j, c j ^ p) + p • s) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n p ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ r = (∑ j, (a j * b j - b j * a j)) + c ^ p + p • s) ∧
    (∀ A : Matrix (Fin n) (Fin n) R,
      (IsSumOfPowers p A ↔
        ∃ (q l : ℕ) (a b : Fin q → R) (c : Fin l → R) (s : R),
          1 ≤ q ∧ 1 ≤ l ∧
          A.trace = (∑ j, (a j * b j - b j * a j)) + (∑ j, c j ^ p) + p • s) ∧
      (IsSumOfPowers p A ↔
        ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
          1 ≤ q ∧ A.trace = (∑ j, (a j * b j - b j * a j)) + c ^ p + p • s)) ∧
    (∀ A : Matrix (Fin n) (Fin n) R,
      IsSumOfPowers 2 A ↔
        ∃ (l : ℕ) (c : Fin l → R) (r : R), 1 ≤ l ∧ A.trace = (∑ j, c j ^ 2) + 2 • r) :=
  ⟨fun a r ↦ thm_t1_i hp hn a r,
   fun _ ↦ thm_t1_ii hp hn,
   fun _ ↦ thm_t1_iii hp hn,
   fun _ ↦ thm_t1_iv hp hn,
   fun _ ↦ thm_t1_v hp hn,
   fun A ↦ ⟨thm_t1_vi hp hn A, thm_t1_vi_single hp hn A⟩,
   fun A ↦ thm_t1_vii (le_trans hp.two_le hn) A⟩

end KatreKrishnamurthi

end

end Papers.arxiv_2609_14064
