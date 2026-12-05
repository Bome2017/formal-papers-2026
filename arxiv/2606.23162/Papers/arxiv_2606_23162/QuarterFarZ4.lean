module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp `1 / 4`-Farness Bounds for Introduction Theorems 1.3 and 1.4

Proves sharp `1 / 4` Hamming distance lower bounds via finite abelian Fourier analysis and
Bessel's inequality, supporting Introduction Theorems 1.3 and 1.4 (`ε < 1 / 4`, `main.tex:92-99`):

1. `z4Pow_vs_z4Pow_mul_z2Sq_quarter_far`: `dist(ℤ_4^m, ℤ_4^{m-1} × ℤ_2^2) ≥ 1 / 4` for all `m ≥ 1`.
## Main results

* `fourier_agreement_bound`: shared finite abelian Fourier / Bessel agreement upper bound.
* `z4Pow_vs_z4Pow_mul_z2Sq_quarter_far`: `1 / 4`-farness for `ℤ_4^m` vs `ℤ_4^{m-1} × ℤ_2^2`.
-/

public section

namespace Papers.arxiv_2606_23162

open Finset

/-! ### Shared Finite Abelian Fourier / Bessel Agreement Bound -/

/-- Additive character `χ_v(u) = (-1) ^ (∑ j, (v j).val * (u j).val)` on `Fin k → ZMod 2`. -/
private def z2Char {k : ℕ} (v u : Fin k → ZMod 2) : ℝ :=
  (-1 : ℝ) ^ (∑ j : Fin k, (v j).val * (u j).val)

private theorem z2Char_sq {k : ℕ} (v u : Fin k → ZMod 2) : z2Char v u * z2Char v u = 1 := by
  unfold z2Char
  rw [← mul_pow]
  norm_num

private theorem z2Char_sym {k : ℕ} (v u : Fin k → ZMod 2) : z2Char v u = z2Char u v := by
  unfold z2Char
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem z2Char_add {k : ℕ} (v u₁ u₂ : Fin k → ZMod 2) :
    z2Char v (u₁ + u₂) = z2Char v u₁ * z2Char v u₂ := by
  have hm2 : ∀ n : ℕ, (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n % 2) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [pow_add, pow_mul]; norm_num
  unfold z2Char
  rw [← pow_add, hm2, hm2 (_ + _)]
  congr 1
  rw [← Finset.sum_add_distrib]
  have hcast : ((∑ j : Fin k, (v j).val * ((u₁ + u₂) j).val : ℕ) : ZMod 2) =
      ((∑ j : Fin k, ((v j).val * (u₁ j).val + (v j).val * (u₂ j).val) : ℕ) : ZMod 2) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, ZMod.natCast_zmod_val]
    ring
  have hval := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast] using hval

/-- Partitioning a finset by a predicate and its negation preserves total cardinality. -/
private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private theorem complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum Complex.reAddGroupHom f s

private theorem z2Char_sum_orthog {k : ℕ} (u : Fin k → ZMod 2) :
    (∑ v : Fin k → ZMod 2, z2Char v u) = if u = 0 then (2 ^ k : ℝ) else 0 := by
  have hprod : (∑ v : Fin k → ZMod 2, z2Char v u) =
      ∏ j : Fin k, ∑ c : ZMod 2, (-1 : ℝ) ^ (c.val * (u j).val) := by
    have h1 : ∀ v : Fin k → ZMod 2, z2Char v u =
        ∏ j : Fin k, (-1 : ℝ) ^ ((v j).val * (u j).val) :=
      fun v => by unfold z2Char; rw [Finset.prod_pow_eq_pow_sum]
    simp_rw [h1]
    exact (Fintype.prod_sum fun (j : Fin k) (c : ZMod 2) => (-1 : ℝ) ^ (c.val * (u j).val)).symm
  rw [hprod]
  by_cases hu : u = 0
  · subst hu
    simp only [ite_true, Pi.zero_apply, ZMod.val_zero, mul_zero, pow_zero, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Finset.prod_const, Fintype.card_fin]
    norm_cast
  · simp only [hu, ↓reduceIte]
    have hex : ∃ j : Fin k, u j ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    have hval1 : (u j₀).val = 1 := by
      have hlt : (u j₀).val < 2 := ZMod.val_lt _
      have hne0 : (u j₀).val ≠ 0 := fun h => hj₀ ((ZMod.val_eq_zero _).mp h)
      omega
    have hfin : (∑ c : ZMod 2, (-1 : ℝ) ^ (c.val * (u j₀).val)) =
        ∑ c : Fin 2, (-1 : ℝ) ^ (c.val * (u j₀).val) := by
      have hval : ∀ c : Fin 2, ((ZMod.finEquiv 2).toEquiv c).val = c.val := by decide
      rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv]
      refine Finset.sum_congr rfl fun c _ => by rw [hval c]
    rw [hfin, Fin.sum_univ_two, hval1]
    norm_num

/-- **General Fourier/Bessel Agreement Bound**: Let `A` be a finite additive abelian group of size
`N > 0` with symmetric orthonormal character table `ψ : A → A → ℂ`, let `Φ : A → (Fin k → ZMod 2)`
have uniform fiber size `L` (`L * 2^k = N`), and suppose `S ⊆ A` and `c ∈ [0, 1]` satisfy
`∑ x, |(ψ a x).re| ≤ c * N` for all `a ∉ S`. Then the additive agreement count of `Φ` is at most
`(c + (1 - c) * |S| / 2^k) * N²`. -/
theorem fourier_agreement_bound
    {A : Type*} [Fintype A] [DecidableEq A] [AddCommGroup A]
    (ψ : A → A → ℂ)
    (hψ_add : ∀ a x y : A, ψ a (x + y) = ψ a x * ψ a y)
    (hψ_sym : ∀ a x : A, ψ a x = ψ x a)
    (hψ_conj : ∀ a x : A, starRingEnd ℂ (ψ a x) = ψ (-a) x)
    (hψ_normSq : ∀ a x : A, Complex.normSq (ψ a x) = 1)
    (hψ_orthog : ∀ a : A, (∑ x : A, ψ a x) = if a = 0 then (Fintype.card A : ℂ) else 0)
    {k L : ℕ} (Φ : A → (Fin k → ZMod 2))
    (hΦ_fiber : ∀ z : Fin k → ZMod 2, (Finset.univ.filter fun x => Φ x = z).card = L)
    (hLN : L * 2 ^ k = Fintype.card A)
    (S : Finset A) {c : ℝ} (hc_le : c ≤ 1)
    (hbound : ∀ a : A, a ∉ S → (∑ x : A, |(ψ a x).re|) ≤ c * (Fintype.card A : ℝ)) :
    ((Finset.univ.filter fun p : A × A => Φ (p.1 + p.2) = Φ p.1 + Φ p.2).card : ℝ) ≤
      (c + (1 - c) * ((S.card : ℝ) / (2 ^ k : ℝ))) * (Fintype.card A : ℝ) ^ 2 := by
  classical
  set N : ℕ := Fintype.card A with hN_def
  set M : ℕ := 2 ^ k with hM_def
  have hN_pos_nat : 0 < N := Fintype.card_pos_iff.mpr ⟨0⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos_nat)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let F (v : Fin k → ZMod 2) (x : A) : ℝ := z2Char v (Φ x)
  let chat (v : Fin k → ZMod 2) (a : A) : ℂ :=
    ((1 : ℂ) / (N : ℂ)) * ∑ x : A, (F v x : ℂ) * starRingEnd ℂ (ψ a x)
  -- Express M * agree(Φ) via z2Char.
  have hagree_char :
      (M : ℝ) * ((Finset.univ.filter fun p : A × A => Φ (p.1 + p.2) = Φ p.1 + Φ p.2).card : ℝ) =
        ∑ v : Fin k → ZMod 2, ∑ x : A, ∑ y : A, F v (x + y) * F v x * F v y := by
    have hinner : ∀ x y : A,
        (∑ v : Fin k → ZMod 2, F v (x + y) * F v x * F v y) =
          if Φ (x + y) = Φ x + Φ y then (M : ℝ) else 0 := by
      intro x y
      have hprod_v : ∀ v, F v (x + y) * F v x * F v y = z2Char v (Φ (x + y) + (Φ x + Φ y)) := by
        intro v; simp only [F, z2Char_add]; ring
      simp_rw [hprod_v, z2Char_sum_orthog]
      have hiff : Φ (x + y) + (Φ x + Φ y) = 0 ↔ Φ (x + y) = Φ x + Φ y := by
        constructor
        · intro h; ext j
          have hj := congrFun h j; simp only [Pi.add_apply, Pi.zero_apply] at hj
          exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hj
        · intro h; rw [h]; ext j
          simp only [Pi.add_apply, Pi.zero_apply]
          exact (by decide : ∀ a : ZMod 2, a + a = 0) _
      simp only [hiff, hM_def, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_comm]
    have hswap : (∑ x : A, ∑ v : Fin k → ZMod 2, ∑ y : A, F v (x + y) * F v x * F v y) =
        ∑ x : A, ∑ y : A, ∑ v : Fin k → ZMod 2, F v (x + y) * F v x * F v y :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Fourier triple-sum identity.
  have hconj_chat : ∀ (v : Fin k → ZMod 2) (a : A),
      starRingEnd ℂ (chat v a) = ((1 : ℂ) / (N : ℂ)) * ∑ x : A, (F v x : ℂ) * ψ a x := by
    intro v a
    simp only [chat, map_mul, map_div₀, map_one, map_natCast, map_sum, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by rw [starRingEnd_self_apply]
  have htriple : ∀ v : Fin k → ZMod 2,
      (∑ x : A, ∑ y : A, F v (x + y) * F v x * F v y) =
        (N : ℝ) ^ 2 * ∑ a : A, Complex.normSq (chat v a) * (chat v a).re := by
    intro v
    have hC : (∑ x : A, ∑ y : A, (F v (x + y) : ℂ) * (F v x : ℂ) * (F v y : ℂ)) =
        (N : ℂ) ^ 2 * ∑ a : A, chat v a * starRingEnd ℂ (chat v a) * starRingEnd ℂ (chat v a) := by
      have hrhs : (N : ℂ) ^ 2 *
            ∑ a : A, chat v a * starRingEnd ℂ (chat v a) * starRingEnd ℂ (chat v a) =
          ((1 : ℂ) / (N : ℂ)) * ∑ z : A, ∑ x : A, ∑ y : A,
            (F v z : ℂ) * (F v x : ℂ) * (F v y : ℂ) * ∑ a : A, ψ a (x + y - z) := by
        simp_rw [hconj_chat, chat]
        have hpull : ∀ a : A,
            (((1 : ℂ) / (N : ℂ)) * ∑ z : A, (F v z : ℂ) * starRingEnd ℂ (ψ a z)) *
            (((1 : ℂ) / (N : ℂ)) * ∑ x : A, (F v x : ℂ) * ψ a x) *
            (((1 : ℂ) / (N : ℂ)) * ∑ y : A, (F v y : ℂ) * ψ a y) =
            ((1 : ℂ) / ((N : ℂ) ^ 3)) *
              ∑ z : A, ∑ x : A, ∑ y : A,
                (F v z : ℂ) * (F v x : ℂ) * (F v y : ℂ) * ψ a (x + y - z) := by
          intro a
          have hcoeff : ((1 : ℂ) / (N : ℂ)) * ((1 : ℂ) / (N : ℂ)) * ((1 : ℂ) / (N : ℂ)) =
              (1 : ℂ) / ((N : ℂ) ^ 3) := by ring
          calc _ = (((1 : ℂ) / (N : ℂ)) * ((1 : ℂ) / (N : ℂ)) * ((1 : ℂ) / (N : ℂ))) *
                ((∑ z : A, (F v z : ℂ) * starRingEnd ℂ (ψ a z)) *
                 (∑ x : A, (F v x : ℂ) * ψ a x) *
                 (∑ y : A, (F v y : ℂ) * ψ a y)) := by ring
            _ = ((1 : ℂ) / ((N : ℂ) ^ 3)) *
                ∑ z : A, ∑ x : A, ∑ y : A, ((F v z : ℂ) * starRingEnd ℂ (ψ a z)) *
                  ((F v x : ℂ) * ψ a x) * ((F v y : ℂ) * ψ a y) := by
                rw [hcoeff]; congr 1
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Finset.mul_sum (a := (F v z : ℂ) * starRingEnd ℂ (ψ a z)), Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
            _ = _ := by
                congr 1
                refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ =>
                  Finset.sum_congr rfl fun y _ => ?_
                have hchar : starRingEnd ℂ (ψ a z) * ψ a x * ψ a y = ψ a (x + y - z) := by
                  have hneg : ψ a (-z) = starRingEnd ℂ (ψ a z) := by
                    rw [hψ_sym a (-z), ← hψ_conj, hψ_sym z a]
                  rw [sub_eq_add_neg, hψ_add, hψ_add, hneg]; ring
                rw [← hchar]; ring
        simp_rw [hpull, ← Finset.mul_sum]
        rw [← mul_assoc]
        have hN23 : (N : ℂ) ^ 2 * ((1 : ℂ) / ((N : ℂ) ^ 3)) = (1 : ℂ) / (N : ℂ) := by field_simp
        rw [hN23]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      rw [hrhs]
      have horth : ∀ z x y : A,
          (∑ a : A, ψ a (x + y - z)) = if z = x + y then (N : ℂ) else 0 := by
        intro z x y
        simp_rw [hψ_sym _ (x + y - z), hψ_orthog]
        have hiff : x + y - z = 0 ↔ z = x + y := by
          constructor
          · intro h; exact (sub_eq_zero.mp h).symm
          · intro h; rw [h, sub_self]
        simp only [hiff, hN_def]
      simp_rw [horth]
      have hswap2 : (∑ z : A, ∑ x : A, ∑ y : A,
            (F v z : ℂ) * (F v x : ℂ) * (F v y : ℂ) * (if z = x + y then (N : ℂ) else 0)) =
          ∑ x : A, ∑ y : A, ∑ z : A,
            (F v z : ℂ) * (F v x : ℂ) * (F v y : ℂ) * (if z = x + y then (N : ℂ) else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap2]
      have hcollapse : ∀ x y : A,
          (∑ z : A,
            (F v z : ℂ) * (F v x : ℂ) * (F v y : ℂ) * (if z = x + y then (N : ℂ) else 0)) =
            (F v (x + y) : ℂ) * (F v x : ℂ) * (F v y : ℂ) * (N : ℂ) := by
        intro x y
        rw [Finset.sum_eq_single (x + y)]
        · simp
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcollapse, ← Finset.sum_mul]
      field_simp
    have hC' : (∑ x : A, ∑ y : A, (F v (x + y) : ℂ) * (F v x : ℂ) * (F v y : ℂ)) =
        (N : ℂ) ^ 2 * ∑ a : A, (Complex.normSq (chat v a) : ℂ) * starRingEnd ℂ (chat v a) := by
      simpa only [Complex.mul_conj] using hC
    have hRe := congrArg Complex.re hC'
    have hNsq : ((N : ℂ) ^ 2).re = (N : ℝ) ^ 2 ∧ ((N : ℂ) ^ 2).im = 0 := by
      rw [← Nat.cast_pow, Complex.natCast_re, Complex.natCast_im, Nat.cast_pow]
      exact ⟨rfl, rfl⟩
    have hlhs : (∑ x : A, ∑ y : A, (F v (x + y) : ℂ) * (F v x : ℂ) * (F v y : ℂ)).re =
        ∑ x : A, ∑ y : A, F v (x + y) * F v x * F v y := by
      simp only [complex_re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    have hrhs_re :
        ((N : ℂ) ^ 2 * ∑ a : A, (Complex.normSq (chat v a) : ℂ) * starRingEnd ℂ (chat v a)).re =
        (N : ℝ) ^ 2 * ∑ a : A, Complex.normSq (chat v a) * (chat v a).re := by
      rw [Complex.mul_re, hNsq.1, hNsq.2, zero_mul, sub_zero, complex_re_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re]
    rw [← hlhs, hRe, hrhs_re]
  -- Parseval for each v.
  have hparseval : ∀ v : Fin k → ZMod 2, (∑ a : A, Complex.normSq (chat v a)) = 1 := by
    intro v
    have hC : (∑ a : A, chat v a * starRingEnd ℂ (chat v a)) = 1 := by
      simp_rw [hconj_chat, chat]
      have hpull : ∀ a : A,
          (((1 : ℂ) / (N : ℂ)) * ∑ x : A, (F v x : ℂ) * starRingEnd ℂ (ψ a x)) *
          (((1 : ℂ) / (N : ℂ)) * ∑ y : A, (F v y : ℂ) * ψ a y) =
          ((1 : ℂ) / ((N : ℂ) ^ 2)) *
            ∑ x : A, ∑ y : A, (F v x : ℂ) * (F v y : ℂ) * ψ a (y - x) := by
        intro a
        have hcoeff : ((1 : ℂ) / (N : ℂ)) * ((1 : ℂ) / (N : ℂ)) = (1 : ℂ) / ((N : ℂ) ^ 2) := by
          ring
        calc _ = (((1 : ℂ) / (N : ℂ)) * ((1 : ℂ) / (N : ℂ))) *
              ((∑ x : A, (F v x : ℂ) * starRingEnd ℂ (ψ a x)) *
               (∑ y : A, (F v y : ℂ) * ψ a y)) := by ring
          _ = ((1 : ℂ) / ((N : ℂ) ^ 2)) *
              ∑ x : A, ∑ y : A, ((F v x : ℂ) * starRingEnd ℂ (ψ a x)) *
                ((F v y : ℂ) * ψ a y) := by
              rw [hcoeff]; congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          _ = _ := by
              congr 1
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              have hchar : starRingEnd ℂ (ψ a x) * ψ a y = ψ a (y - x) := by
                have hneg : ψ a (-x) = starRingEnd ℂ (ψ a x) := by
                  rw [hψ_sym a (-x), ← hψ_conj, hψ_sym x a]
                rw [sub_eq_add_neg, hψ_add, hneg, mul_comm]
              rw [← hchar]; ring
      simp_rw [hpull, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : (∑ x : A, ∑ a : A, ∑ y : A, (F v x : ℂ) * (F v y : ℂ) * ψ a (y - x)) =
          ∑ x : A, ∑ y : A, (F v x : ℂ) * (F v y : ℂ) * ∑ a : A, ψ a (y - x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      rw [hswap]
      have horth : ∀ x y : A, (∑ a : A, ψ a (y - x)) = if y = x then (N : ℂ) else 0 := by
        intro x y
        simp_rw [hψ_sym _ (y - x), hψ_orthog]
        simp only [sub_eq_zero, hN_def]
      simp_rw [horth]
      have hcol : ∀ x : A,
          (∑ y : A, (F v x : ℂ) * (F v y : ℂ) * (if y = x then (N : ℂ) else 0)) = (N : ℂ) := by
        intro x
        rw [Finset.sum_eq_single x]
        · simp only [ite_true]
          have hsq : (F v x : ℂ) * (F v x : ℂ) = 1 := by exact_mod_cast z2Char_sq v (Φ x)
          rw [hsq, one_mul]
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hN_def]
      field_simp
    have hRe := congrArg Complex.re hC
    simp only [complex_re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at hRe
    exact hRe
  -- Bounds on (chat v a).re.
  have hre_le_one : ∀ v a, (chat v a).re ≤ 1 := by
    intro v a
    have hnorm : Complex.normSq (chat v a) ≤ 1 := by
      have hsum := hparseval v
      have hle : Complex.normSq (chat v a) ≤ ∑ b : A, Complex.normSq (chat v b) :=
        Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
      linarith
    have hsq : (chat v a).re ^ 2 ≤ Complex.normSq (chat v a) := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg (chat v a).im]
    nlinarith
  have hre_le_c : ∀ v a, a ∉ S → (chat v a).re ≤ c := by
    intro v a ha
    have hchat_re : (chat v a).re = (1 / (N : ℝ)) * ∑ x : A, F v x * (ψ a x).re := by
      unfold chat
      have h1N : ((1 : ℂ) / (N : ℂ)) = ((1 / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1N, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        complex_re_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re]
    rw [hchat_re]
    have habs_sum : ∑ x : A, F v x * (ψ a x).re ≤ ∑ x : A, |(ψ a x).re| := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hF1 : |F v x| = 1 := by
        have hsq := z2Char_sq v (Φ x)
        have h1 : F v x = 1 ∨ F v x = -1 := by
          have : (F v x - 1) * (F v x + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
        rcases h1 with h | h <;> simp [h]
      calc F v x * (ψ a x).re ≤ |F v x * (ψ a x).re| := le_abs_self _
        _ = |F v x| * |(ψ a x).re| := abs_mul _ _
        _ = |(ψ a x).re| := by rw [hF1, one_mul]
    have hmul : (1 / (N : ℝ)) * ∑ x : A, F v x * (ψ a x).re ≤
        (1 / (N : ℝ)) * (c * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (habs_sum.trans (hbound a ha)) (by positivity)
    have hcancel : (1 / (N : ℝ)) * (c * (N : ℝ)) = c := by field_simp
    linarith
  -- Bessel's inequality for the orthonormal family {F v} in L²(A).
  have hbessel : ∀ a : A, (∑ v : Fin k → ZMod 2, Complex.normSq (chat v a)) ≤ 1 := by
    intro a
    have hortho : ∀ v₁ v₂ : Fin k → ZMod 2,
        (∑ x : A, F v₁ x * F v₂ x) = if v₁ = v₂ then (N : ℝ) else 0 := by
      intro v₁ v₂
      have hgroup : (∑ x : A, F v₁ x * F v₂ x) =
          ∑ z : Fin k → ZMod 2,
            ((Finset.univ.filter fun x => Φ x = z).card : ℝ) * (z2Char v₁ z * z2Char v₂ z) := by
        have hpart : (Finset.univ : Finset A) =
            Finset.univ.biUnion fun z : Fin k → ZMod 2 => Finset.univ.filter fun x => Φ x = z := by
          ext x; simp
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k → ZMod 2)) : Set _)
            (fun z => Finset.univ.filter fun x => Φ x = z) := by
          intro z₁ _ z₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hcongr : ∀ x ∈ Finset.univ.filter (fun x => Φ x = z),
            F v₁ x * F v₂ x = z2Char v₁ z * z2Char v₂ z := by
          intro x hx; simp only [F, (Finset.mem_filter.mp hx).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hgroup]
      simp_rw [hΦ_fiber, ← Finset.mul_sum]
      have hadd_v : ∀ z : Fin k → ZMod 2, z2Char v₁ z * z2Char v₂ z = z2Char (v₁ + v₂) z := by
        intro z; rw [z2Char_sym v₁ z, z2Char_sym v₂ z, z2Char_sym (v₁ + v₂) z, ← z2Char_add]
      simp_rw [hadd_v, z2Char_sym (v₁ + v₂), z2Char_sum_orthog]
      have hiff : v₁ + v₂ = 0 ↔ v₁ = v₂ := by
        constructor
        · intro h; ext j
          have hj := congrFun h j; simp only [Pi.add_apply, Pi.zero_apply] at hj
          exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hj
        · intro h; rw [h]; ext j
          simp only [Pi.add_apply, Pi.zero_apply]
          exact (by decide : ∀ a : ZMod 2, a + a = 0) _
      simp only [hiff]
      split_ifs
      · have hLN_R : (L : ℝ) * (2 : ℝ) ^ k = (N : ℝ) := by exact_mod_cast hLN
        exact hLN_R
      · simp
    have hnonneg : (0 : ℝ) ≤ ∑ x : A,
        Complex.normSq (ψ a x - ∑ v : Fin k → ZMod 2, starRingEnd ℂ (chat v a) * (F v x : ℂ)) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hexpand : (∑ x : A,
        Complex.normSq (ψ a x - ∑ v : Fin k → ZMod 2, starRingEnd ℂ (chat v a) * (F v x : ℂ))) =
        (N : ℝ) - (N : ℝ) * ∑ v : Fin k → ZMod 2, Complex.normSq (chat v a) := by
      have hC_exp : (∑ x : A,
          (ψ a x - ∑ v : Fin k → ZMod 2, starRingEnd ℂ (chat v a) * (F v x : ℂ)) *
          starRingEnd ℂ (ψ a x - ∑ v : Fin k → ZMod 2,
            starRingEnd ℂ (chat v a) * (F v x : ℂ))) =
          (N : ℂ) - (N : ℂ) * ∑ v : Fin k → ZMod 2, chat v a * starRingEnd ℂ (chat v a) := by
        have hterm : ∀ x : A,
            (ψ a x - ∑ v, starRingEnd ℂ (chat v a) * (F v x : ℂ)) *
            starRingEnd ℂ (ψ a x - ∑ v, starRingEnd ℂ (chat v a) * (F v x : ℂ)) =
            1 - (∑ v, chat v a * ((F v x : ℂ) * ψ a x))
              - (∑ v, starRingEnd ℂ (chat v a) * ((F v x : ℂ) * starRingEnd ℂ (ψ a x)))
              + (∑ v₁, ∑ v₂, starRingEnd ℂ (chat v₁ a) * chat v₂ a *
                  ((F v₁ x : ℂ) * (F v₂ x : ℂ))) := by
          intro x
          have h1 : ψ a x * starRingEnd ℂ (ψ a x) = 1 := by
            rw [Complex.mul_conj, hψ_normSq, Complex.ofReal_one]
          simp only [map_sub, map_sum, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
          rw [sub_mul, mul_sub, mul_sub, h1]
          have hs1 : ψ a x * ∑ v, chat v a * (F v x : ℂ) =
              ∑ v, chat v a * ((F v x : ℂ) * ψ a x) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          have hs2 : (∑ v, starRingEnd ℂ (chat v a) * (F v x : ℂ)) * starRingEnd ℂ (ψ a x) =
              ∑ v, starRingEnd ℂ (chat v a) * ((F v x : ℂ) * starRingEnd ℂ (ψ a x)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
          have hs3 : (∑ v₁, starRingEnd ℂ (chat v₁ a) * (F v₁ x : ℂ)) *
              (∑ v₂, chat v₂ a * (F v₂ x : ℂ)) =
              ∑ v₁, ∑ v₂, starRingEnd ℂ (chat v₁ a) * chat v₂ a *
                ((F v₁ x : ℂ) * (F v₂ x : ℂ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hs1, hs2, hs3]; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hS0 : (∑ _x : A, (1 : ℂ)) = (N : ℂ) := by simp [hN_def]
        have hS1 : (∑ x : A, ∑ v, chat v a * ((F v x : ℂ) * ψ a x)) =
            (N : ℂ) * ∑ v, chat v a * starRingEnd ℂ (chat v a) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.mul_sum]
          have hcc : ∑ x : A, (F v x : ℂ) * ψ a x = (N : ℂ) * starRingEnd ℂ (chat v a) := by
            rw [hconj_chat]; field_simp
          rw [hcc]; ring
        have hS2 : (∑ x : A,
              ∑ v, starRingEnd ℂ (chat v a) * ((F v x : ℂ) * starRingEnd ℂ (ψ a x))) =
            (N : ℂ) * ∑ v, chat v a * starRingEnd ℂ (chat v a) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.mul_sum]
          have hc : ∑ x : A, (F v x : ℂ) * starRingEnd ℂ (ψ a x) = (N : ℂ) * chat v a := by
            simp only [chat]; field_simp
          rw [hc]; ring
        have hS3 : (∑ x : A, ∑ v₁, ∑ v₂,
              starRingEnd ℂ (chat v₁ a) * chat v₂ a * ((F v₁ x : ℂ) * (F v₂ x : ℂ))) =
            (N : ℂ) * ∑ v, chat v a * starRingEnd ℂ (chat v a) := by
          rw [Finset.sum_comm]
          have hsw : (∑ v₁, ∑ x : A, ∑ v₂,
                starRingEnd ℂ (chat v₁ a) * chat v₂ a * ((F v₁ x : ℂ) * (F v₂ x : ℂ))) =
              ∑ v₁, ∑ v₂, starRingEnd ℂ (chat v₁ a) * chat v₂ a *
                ∑ x : A, (F v₁ x : ℂ) * (F v₂ x : ℂ) := by
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v₂ _ => (Finset.mul_sum _ _ _).symm
          rw [hsw, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          have horthoC : ∀ v₂, (∑ x : A, (F v₁ x : ℂ) * (F v₂ x : ℂ)) =
              if v₁ = v₂ then (N : ℂ) else 0 := by
            intro v₂
            have hC' : (∑ x : A, (F v₁ x : ℂ) * (F v₂ x : ℂ)) =
                ((∑ x : A, F v₁ x * F v₂ x : ℝ) : ℂ) := by
              rw [show ((∑ x : A, F v₁ x * F v₂ x : ℝ) : ℂ) =
                  Complex.ofRealHom (∑ x : A, F v₁ x * F v₂ x) from rfl, map_sum]
              exact Finset.sum_congr rfl fun _ _ => (Complex.ofReal_mul _ _).symm
            rw [hC', hortho v₁ v₂]; split_ifs <;> simp
          simp_rw [horthoC]
          rw [Finset.sum_eq_single v₁]
          · simp; ring
          · intro v₂ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hS0, hS1, hS2, hS3]; ring
      have hRe := congrArg Complex.re hC_exp
      simp only [complex_re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.sub_re,
        Complex.natCast_re, Complex.mul_re, Complex.natCast_im, zero_mul, sub_zero] at hRe
      exact hRe
    rw [hexpand] at hnonneg
    nlinarith
  -- Combine per-v bound and sum over all M = 2^k characters v.
  have hsum_v : ∀ v : Fin k → ZMod 2,
      (∑ a : A, Complex.normSq (chat v a) * (chat v a).re) ≤
        c + (1 - c) * ∑ a ∈ S, Complex.normSq (chat v a) := by
    intro v
    have hsplit : (∑ a : A, Complex.normSq (chat v a) * (chat v a).re) =
        (∑ a ∈ S, Complex.normSq (chat v a) * (chat v a).re) +
        (∑ a ∈ Finset.univ \ S, Complex.normSq (chat v a) * (chat v a).re) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext a; simp
    rw [hsplit]
    have h1 : (∑ a ∈ S, Complex.normSq (chat v a) * (chat v a).re) ≤
        ∑ a ∈ S, Complex.normSq (chat v a) :=
      Finset.sum_le_sum fun a _ => by nlinarith [Complex.normSq_nonneg (chat v a), hre_le_one v a]
    have h2 : (∑ a ∈ Finset.univ \ S, Complex.normSq (chat v a) * (chat v a).re) ≤
        c * ∑ a ∈ Finset.univ \ S, Complex.normSq (chat v a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have hnot : a ∉ S := (Finset.mem_sdiff.mp ha).2
      nlinarith [Complex.normSq_nonneg (chat v a), hre_le_c v a hnot]
    have hpars_split : (∑ a ∈ S, Complex.normSq (chat v a)) +
        (∑ a ∈ Finset.univ \ S, Complex.normSq (chat v a)) = 1 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      have hu : S ∪ (Finset.univ \ S) = Finset.univ := by ext a; simp
      rw [hu, hparseval v]
    nlinarith
  have hsum_all : (∑ v : Fin k → ZMod 2, ∑ a : A, Complex.normSq (chat v a) * (chat v a).re) ≤
      (c + (1 - c) * ((S.card : ℝ) / (M : ℝ))) * (M : ℝ) := by
    have h1mc : 0 ≤ 1 - c := by linarith
    calc _ ≤ ∑ v : Fin k → ZMod 2, (c + (1 - c) * ∑ a ∈ S, Complex.normSq (chat v a)) :=
          Finset.sum_le_sum fun v _ => hsum_v v
      _ = (M : ℝ) * c + (1 - c) * ∑ a ∈ S, ∑ v : Fin k → ZMod 2, Complex.normSq (chat v a) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const,
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
      _ ≤ (M : ℝ) * c + (1 - c) * (S.card : ℝ) := by
          have hle : (∑ a ∈ S, ∑ v : Fin k → ZMod 2, Complex.normSq (chat v a)) ≤
              ∑ _a ∈ S, (1 : ℝ) := Finset.sum_le_sum fun a _ => hbessel a
          rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
          nlinarith
      _ = (c + (1 - c) * ((S.card : ℝ) / (M : ℝ))) * (M : ℝ) := by
          field_simp
  have htotal : (M : ℝ) * ((Finset.univ.filter fun p : A × A =>
        Φ (p.1 + p.2) = Φ p.1 + Φ p.2).card : ℝ) ≤
      (M : ℝ) * ((c + (1 - c) * ((S.card : ℝ) / (M : ℝ))) * (N : ℝ) ^ 2) := by
    rw [hagree_char]
    simp_rw [htriple, ← Finset.mul_sum]
    have hsq_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hres := le_of_mul_le_mul_left htotal hM_pos
  simpa only [hM_def, Nat.cast_pow, Nat.cast_ofNat, hN_def] using hres

/-! ### Sharp `1 / 4`-Farness for `ℤ_4^m` vs `ℤ_4^{m-1} × ℤ_2^2` (Intro Theorem 1.3) -/

/-- Additive character `ψ_a(x) = I ^ (∑ j, (a j).val * (x j).val)` on `Fin m → ZMod 4`. -/
private noncomputable def z4Char {m : ℕ} (a x : Fin m → ZMod 4) : ℂ :=
  Complex.I ^ (∑ j : Fin m, (a j).val * (x j).val)

private theorem z4Char_sym {m : ℕ} (a x : Fin m → ZMod 4) : z4Char a x = z4Char x a := by
  unfold z4Char; congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem z4Char_add {m : ℕ} (a x y : Fin m → ZMod 4) :
    z4Char a (x + y) = z4Char a x * z4Char a y := by
  have hI4 : ∀ k : ℕ, Complex.I ^ k = Complex.I ^ (k % 4) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 4]
    rw [pow_add, pow_mul, show Complex.I ^ 4 = 1 by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; ring, one_pow, one_mul]
  unfold z4Char
  rw [← pow_add, hI4, hI4 (_ + _)]
  congr 1
  rw [← Finset.sum_add_distrib]
  have hcast : ((∑ j : Fin m, (a j).val * ((x + y) j).val : ℕ) : ZMod 4) =
      ((∑ j : Fin m, ((a j).val * (x j).val + (a j).val * (y j).val) : ℕ) : ZMod 4) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, ZMod.natCast_zmod_val]; ring
  have hval := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast] using hval

private theorem z4Char_conj {m : ℕ} (a x : Fin m → ZMod 4) :
    starRingEnd ℂ (z4Char a x) = z4Char (-a) x := by
  have h1 : z4Char a x * z4Char (-a) x = 1 := by
    rw [z4Char_sym a x, z4Char_sym (-a) x, ← z4Char_add, add_neg_cancel]
    simp [z4Char]
  have hmul : z4Char a x * starRingEnd ℂ (z4Char a x) = 1 := by
    rw [Complex.mul_conj]; simp [z4Char]
  have hne : z4Char a x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans h1.symm)

private theorem z4Char_sum_orthog {m : ℕ} (a : Fin m → ZMod 4) :
    (∑ x : Fin m → ZMod 4, z4Char a x) =
      if a = 0 then (Fintype.card (Fin m → ZMod 4) : ℂ) else 0 := by
  have hprod : (∑ x : Fin m → ZMod 4, z4Char a x) =
      ∏ j : Fin m, ∑ c : ZMod 4, Complex.I ^ ((a j).val * c.val) := by
    have h1 : ∀ x : Fin m → ZMod 4, z4Char a x =
        ∏ j : Fin m, Complex.I ^ ((a j).val * (x j).val) :=
      fun x => by unfold z4Char; rw [Finset.prod_pow_eq_pow_sum]
    simp_rw [h1]
    exact (Fintype.prod_sum fun (j : Fin m) (c : ZMod 4) =>
      Complex.I ^ ((a j).val * c.val)).symm
  rw [hprod]
  by_cases ha : a = 0
  · subst ha
    simp only [ite_true, Pi.zero_apply, ZMod.val_zero, zero_mul, pow_zero, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Finset.prod_const, Fintype.card_fin,
      Fintype.card_fun]
    norm_cast
  · simp only [ha, ↓reduceIte]
    have hex : ∃ j : Fin m, a j ≠ 0 := by
      by_contra hall; push Not at hall; exact ha (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    have hfin : (∑ c : ZMod 4, Complex.I ^ ((a j₀).val * c.val)) =
        ∑ c : Fin 4, Complex.I ^ ((a j₀).val * c.val) := by
      have hval : ∀ c : Fin 4, ((ZMod.finEquiv 4).toEquiv c).val = c.val := by decide
      rw [← Equiv.sum_comp (ZMod.finEquiv 4).toEquiv]
      refine Finset.sum_congr rfl fun c _ => by rw [hval c]
    rw [hfin, Fin.sum_univ_four]
    have hv : (a j₀).val = 1 ∨ (a j₀).val = 2 ∨ (a j₀).val = 3 := by
      have hlt : (a j₀).val < 4 := ZMod.val_lt _
      have hne0 : (a j₀).val ≠ 0 := fun h => hj₀ ((ZMod.val_eq_zero _).mp h)
      omega
    rcases hv with h | h | h <;> rw [h] <;> simp [pow_succ]

private theorem z4Char_real_abs_sum_of_odd {m : ℕ} (a : Fin m → ZMod 4)
    {j₀ : Fin m} (hodd : (a j₀).val = 1 ∨ (a j₀).val = 3) :
    (∑ x : Fin m → ZMod 4, |(z4Char a x).re|) = (4 ^ m : ℝ) / 2 := by
  let e := Equiv.piSplitAt j₀ (fun _ : Fin m => ZMod 4)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner : ∀ rest : {i : Fin m // i ≠ j₀} → ZMod 4,
      (∑ c : ZMod 4, |(z4Char a (e.symm (c, rest))).re|) = 2 := by
    intro rest
    let restSum : ℕ := ∑ i ∈ (Finset.univ : Finset (Fin m)).erase j₀,
      (a i).val * (e.symm (0, rest) i).val
    have hval_c : ∀ c : ZMod 4,
        z4Char a (e.symm (c, rest)) = Complex.I ^ restSum * Complex.I ^ ((a j₀).val * c.val) := by
      intro c
      unfold z4Char
      rw [← pow_add]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
        have hEq : e.symm (c, rest) i = e.symm (0, rest) i := by simp [e, Equiv.piSplitAt, hne]
        rw [hEq]
      · simp [e, Equiv.piSplitAt]
    simp_rw [hval_c]
    have hfin4 : (∑ c : ZMod 4, |(Complex.I ^ restSum * Complex.I ^ ((a j₀).val * c.val)).re|) =
        ∑ c : Fin 4, |(Complex.I ^ restSum * Complex.I ^ ((a j₀).val * c.val)).re| := by
      have hval : ∀ c : Fin 4, ((ZMod.finEquiv 4).toEquiv c).val = c.val := by decide
      rw [← Equiv.sum_comp (ZMod.finEquiv 4).toEquiv]
      refine Finset.sum_congr rfl fun c _ => by rw [hval c]
    rw [hfin4, Fin.sum_univ_four]
    have hI4 : ∀ k : ℕ, Complex.I ^ k = Complex.I ^ (k % 4) := by
      intro k
      conv_lhs => rw [← Nat.div_add_mod k 4]
      rw [pow_add, pow_mul, show Complex.I ^ 4 = 1 by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; ring, one_pow, one_mul]
    rw [hI4 restSum]
    have hrm : restSum % 4 = 0 ∨ restSum % 4 = 1 ∨ restSum % 4 = 2 ∨ restSum % 4 = 3 := by omega
    rcases hodd with ha | ha <;> rcases hrm with hr | hr | hr | hr <;>
      rw [ha, hr] <;> simp [pow_succ] <;> norm_num
  rw [Finset.sum_comm]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card]
  have hcard_sub : Fintype.card {i : Fin m // i ≠ j₀} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {i : Fin m // i = j₀} = 1 := Fintype.card_unique
    omega
  rw [hcard_sub, nsmul_eq_mul]
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 j₀
  have hpow : (4 : ℝ) ^ m = 4 ^ (m - 1) * 4 := by
    conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
  rw [hpow]
  norm_num [Nat.cast_pow]
  ring

/-- **Sharp `1 / 4`-Farness for `ℤ_4^m` vs `ℤ_4^{m-1} × ℤ_2^2`** (supporting Intro Theorem 1.3
for all `ε < 1 / 4`, `main.tex:93`): for every `m ≥ 1` and every bijection
`f : (Fin m → ZMod 4) ≃ (Fin (m - 1) → ZMod 4) × (Fin 2 → ZMod 2)`, at least
`(1 / 4) * (4^m)²` pairs `(x, y)` satisfy `f (x + y) ≠ f x + f y`. -/
theorem z4Pow_vs_z4Pow_mul_z2Sq_quarter_far {m : ℕ} (hm : 1 ≤ m)
    (f : (Fin m → ZMod 4) ≃ (Fin (m - 1) → ZMod 4) × (Fin 2 → ZMod 2)) :
    (1 / 4 : ℝ) * ((4 ^ m : ℕ) : ℝ) ^ 2 ≤
      ((Finset.univ.filter fun p : (Fin m → ZMod 4) × (Fin m → ZMod 4) =>
          f (p.1 + p.2) ≠ f p.1 + f p.2).card : ℝ) := by
  classical
  let π : (Fin (m - 1) → ZMod 4) × (Fin 2 → ZMod 2) → (Fin (m + 1) → ZMod 2) :=
    fun wb j =>
      if hj : j.val < m - 1 then ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (wb.1 ⟨j.val, hj⟩)
      else wb.2 ⟨j.val - (m - 1), by omega⟩
  have hπ_add : ∀ u v, π (u + v) = π u + π v := by
    intro u v; ext j; simp only [π, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> simp [map_add]
  have hπ_fiber : ∀ z : Fin (m + 1) → ZMod 2,
      (Finset.univ.filter fun wb => π wb = z).card = 2 ^ (m - 1) := by
    intro z
    have hbij : (Finset.univ.filter fun wb => π wb = z).card =
        Fintype.card (Fin (m - 1) → Fin 2) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun wb _ => fun i : Fin (m - 1) =>
          ⟨(wb.1 i).val / 2, by have := ZMod.val_lt (wb.1 i); omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro wb₁ h₁ wb₂ h₂ hEq
        have hπ₁ : π wb₁ = z := (Finset.mem_filter.mp h₁).2
        have hπ₂ : π wb₂ = z := (Finset.mem_filter.mp h₂).2
        ext i
        · have hq : (wb₁.1 i).val / 2 = (wb₂.1 i).val / 2 :=
            congrArg Fin.val (congrFun hEq i)
          have hr_eq := congrFun (hπ₁.trans hπ₂.symm) ⟨i.val, by omega⟩
          simp only [π, i.isLt, ↓reduceDIte] at hr_eq
          have hmod : ∀ x : ZMod 4,
              (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x).val = x.val % 2 := by
            intro x
            have hc : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x = (x.val : ZMod 2) := by
              rw [← map_natCast (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)), ZMod.natCast_zmod_val]
            rw [hc, ZMod.val_natCast]
          have hrem : (wb₁.1 i).val % 2 = (wb₂.1 i).val % 2 := by
            rw [← hmod, ← hmod, hr_eq]
          exact (ZMod.val_injective 4) (by omega)
        · have hb_eq := congrFun (hπ₁.trans hπ₂.symm) ⟨(m - 1) + i.val, by omega⟩
          have hnot : ¬ ((m - 1) + i.val < m - 1) := by omega
          simp only [π, hnot, ↓reduceDIte] at hb_eq
          have hfi : (⟨(m - 1) + i.val - (m - 1), by omega⟩ : Fin 2) = i :=
            Fin.ext (show (m - 1) + i.val - (m - 1) = i.val by omega)
          rwa [hfi] at hb_eq
      · intro bits _
        let wb : (Fin (m - 1) → ZMod 4) × (Fin 2 → ZMod 2) :=
          (fun i => ((2 * (bits i).val + (z ⟨i.val, by omega⟩).val : ℕ) : ZMod 4),
           fun i => z ⟨(m - 1) + i.val, by omega⟩)
        refine ⟨wb, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          ext j; simp only [π, wb]
          by_cases hj : j.val < m - 1
          · simp only [hj, ↓reduceDIte, map_natCast]; push_cast
            have h2 : (2 : ZMod 2) = 0 := by decide
            rw [h2, zero_mul, zero_add, ZMod.natCast_zmod_val]
          · simp only [hj, ↓reduceDIte]
            congr 1; apply Fin.ext; change (m - 1) + (j.val - (m - 1)) = j.val; omega
        · ext i
          have h2 := ZMod.val_lt (z ⟨i.val, by omega⟩)
          have hlt : 2 * (bits i).val + (z ⟨i.val, by omega⟩).val < 4 := by
            have := (bits i).isLt; omega
          change ((((2 * (bits i).val + (z ⟨i.val, by omega⟩).val : ℕ) : ZMod 4).val) / 2) =
            (bits i).val
          rw [ZMod.val_natCast_of_lt hlt]; omega
    rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let Φ : (Fin m → ZMod 4) → (Fin (m + 1) → ZMod 2) := fun x => π (f x)
  have hΦ_fiber : ∀ z : Fin (m + 1) → ZMod 2,
      (Finset.univ.filter fun x => Φ x = z).card = 2 ^ (m - 1) := by
    intro z
    rw [← hπ_fiber z]
    refine Finset.card_bij (fun x _ => f x) (fun x hx => by simpa [Φ] using hx)
      (fun _ _ _ _ h => f.injective h)
      (fun wb hwb => ⟨f.symm wb, by simpa [Φ] using hwb, f.apply_symm_apply wb⟩)
  let evenSet : Finset (Fin m → ZMod 4) :=
    Finset.univ.filter fun a => ∀ j : Fin m, (a j).val = 0 ∨ (a j).val = 2
  have heven_card : evenSet.card = 2 ^ m := by
    have hbij : evenSet.card = Fintype.card (Fin m → Fin 2) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun a _ => fun j => ⟨(a j).val / 2, by have := ZMod.val_lt (a j); omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a₁ h₁ a₂ h₂ hEq
        have he₁ := (Finset.mem_filter.mp h₁).2
        have he₂ := (Finset.mem_filter.mp h₂).2
        ext j
        have hq : (a₁ j).val / 2 = (a₂ j).val / 2 := congrArg Fin.val (congrFun hEq j)
        exact ZMod.val_injective 4
          (by rcases he₁ j with h | h <;> rcases he₂ j with h' | h' <;> omega)
      · intro bits _
        refine ⟨fun j => ((2 * (bits j).val : ℕ) : ZMod 4), ?_, ?_⟩
        · simp only [evenSet, mem_filter, mem_univ, true_and]
          intro j
          have hlt : 2 * (bits j).val < 4 := by have := (bits j).isLt; omega
          rw [ZMod.val_natCast_of_lt hlt]
          have := (bits j).isLt; omega
        · ext j
          have hlt : 2 * (bits j).val < 4 := by have := (bits j).isLt; omega
          change (((2 * (bits j).val : ℕ) : ZMod 4).val / 2) = (bits j).val
          rw [ZMod.val_natCast_of_lt hlt]; omega
    rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hLN : 2 ^ (m - 1) * 2 ^ (m + 1) = Fintype.card (Fin m → ZMod 4) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add,
      show m - 1 + (m + 1) = 2 * m by omega, pow_mul]
    norm_num
  have hbound : ∀ a : Fin m → ZMod 4, a ∉ evenSet →
      (∑ x : Fin m → ZMod 4, |(z4Char a x).re|) ≤
        (1 / 2 : ℝ) * (Fintype.card (Fin m → ZMod 4) : ℝ) := by
    intro a ha
    have hodd : ∃ j₀ : Fin m, (a j₀).val = 1 ∨ (a j₀).val = 3 := by
      simp only [evenSet, mem_filter, mem_univ, true_and, not_forall] at ha
      obtain ⟨j₀, hj₀⟩ := ha
      have hlt := ZMod.val_lt (a j₀)
      exact ⟨j₀, by omega⟩
    obtain ⟨j₀, hj₀⟩ := hodd
    rw [z4Char_real_abs_sum_of_odd a hj₀, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast; linarith
  have hΦ_agree := fourier_agreement_bound z4Char z4Char_add z4Char_sym z4Char_conj
    (fun a x => by simp [z4Char, map_pow, Complex.normSq_I]) z4Char_sum_orthog Φ hΦ_fiber hLN
    evenSet (by norm_num : (1 / 2 : ℝ) ≤ 1) hbound
  rw [heven_card, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hΦ_agree
  have hcoef : (1 / 2 : ℝ) + (1 - 1 / 2) * (((2 ^ m : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ)) = 3 / 4 := by
    push_cast
    rw [pow_succ]
    have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp; ring
  rw [hcoef] at hΦ_agree
  have hagree_le :
      (Finset.univ.filter fun p : (Fin m → ZMod 4) × (Fin m → ZMod 4) =>
          f (p.1 + p.2) = f p.1 + f p.2).card ≤
      (Finset.univ.filter fun p : (Fin m → ZMod 4) × (Fin m → ZMod 4) =>
          Φ (p.1 + p.2) = Φ p.1 + Φ p.2).card :=
    Finset.card_le_card fun p hp => by
      simp only [mem_filter, mem_univ, true_and, Φ] at hp ⊢; rw [hp, hπ_add]
  have hagree_f :
      ((Finset.univ.filter fun p : (Fin m → ZMod 4) × (Fin m → ZMod 4) =>
          f (p.1 + p.2) = f p.1 + f p.2).card : ℝ) ≤ (3 / 4 : ℝ) * ((4 ^ m : ℕ) : ℝ) ^ 2 :=
    le_trans (by exact_mod_cast hagree_le) hΦ_agree
  have hpart :
      (Finset.univ.filter fun p : (Fin m → ZMod 4) × (Fin m → ZMod 4) =>
          f (p.1 + p.2) = f p.1 + f p.2).card +
      (Finset.univ.filter fun p : (Fin m → ZMod 4) × (Fin m → ZMod 4) =>
          f (p.1 + p.2) ≠ f p.1 + f p.2).card = (4 ^ m) ^ 2 := by
    rw [card_filter_add_not, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, sq]
  have hpartR :
      ((Finset.univ.filter fun p : (Fin m → ZMod 4) × (Fin m → ZMod 4) =>
          f (p.1 + p.2) = f p.1 + f p.2).card : ℝ) +
      ((Finset.univ.filter fun p : (Fin m → ZMod 4) × (Fin m → ZMod 4) =>
          f (p.1 + p.2) ≠ f p.1 + f p.2).card : ℝ) = ((4 ^ m : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hpart
  linarith


end Papers.arxiv_2606_23162
