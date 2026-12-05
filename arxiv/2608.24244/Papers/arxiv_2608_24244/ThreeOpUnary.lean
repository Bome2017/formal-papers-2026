module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kutrib, Matthias Wendlandt,
   "Subregular Expressions and Their Expressive Power", arXiv:2608.24244,
   https://arxiv.org/abs/2608.24244, DOI: https://doi.org/10.4204/EPTCS.451.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24244.TwoOpUnary

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Three-Operation Subregular Languages (Theorems 10–16 and Corollary 11)

This module formalizes Section 4 (`main.tex:843-1017`) of Martin Kutrib and Matthias Wendlandt,
*Subregular Expressions and Their Expressive Power* (`arXiv:2608.24244`).

## Main definitions

* `stretch`: the unary length-stretching operator `L_(m) = { a^(m*n) | a^n ∈ L }`
  (`main.tex:949-954`).
* `ufam`: the family `𝓤` of unary languages that are either finite or obtained by stretching a
  cofinite language containing `λ` by some `m ≥ 1` (`main.tex:955-957`).
* `gammaUnionUfam`: the finite-union closure `Γ_∪(𝓤)` (`main.tex:957-963`).
* `Ukf`: the Boolean closure `UKF` of `𝓤` (`main.tex:1003-1008`).

## Main results

* `unary_concatStarInter_periodic`, `singleton_a_union_mult_notMem_concatStarInter_unary`,
  `singleton_a_union_mult_notMem_concatStarInter`: **Theorem 10** (`main.tex:884-890`).
* `unary_isRegular_ultimatelyPeriodic`, `unary_isRegular_mem_concatStarCompl`: Werner's theorem
  that every unary regular language lies in `ℒ_{(·, *, ᶜ)}` (`main.tex:900-901`).
* `unary_concatStarInter_ssubset_concatStarCompl`: **Corollary 11** (`main.tex:903-906`).
* `empty_union_sameEndLang_bool_eq`, `empty_union_sameEndLang_notMem_concatStarCompl`,
  `concatStarCompl_ssubset_regular`: **Theorem 12** (`main.tex:913-926`).
* `unary_kstar_mem_ufam`: Schur's theorem for unary submonoids (`L∗ ∈ 𝓤` for every unary `L`).
* `mem_unionStarInter_unary_iff`: **Theorem 13** (`main.tex:975-978`).
* `residue_union_empty_notMem_unionStarInter`: **Theorem 14** (`main.tex:984-990`).
* `unary_unionStarInter_ssubset_unionStarCompl`: **Theorem 15** (`main.tex:998-1001`).
* `mem_ukf_iff_dnf`, `mem_unionStarCompl_unary_iff`: **Theorem 16** (`main.tex:1003-1014`).
-/

namespace Papers.arxiv_2608_24244

open scoped Computability

public section

variable {α : Type*}

/-! ### Theorem 10 (`main.tex:884-890`): `ℒ_{(·, *, ∩)}` on unary languages -/

private theorem replicate_add_mul_period [Unique α] {L : Language α} {d : ℕ}
    (hper : ∀ n : ℕ, List.replicate n (default : α) ∈ L → List.replicate (n + d) default ∈ L) :
    ∀ (k n : ℕ), List.replicate n (default : α) ∈ L → List.replicate (n + k * d) default ∈ L := by
  intro k
  induction k with
  | zero => intro n hn; simpa using hn
  | succ m ih =>
    intro n hn
    have h1 : n + (m + 1) * d = (n + m * d) + d := by ring
    rw [h1]
    exact hper _ (ih n hn)

/-- Every unary language in `ℒ_{(·, *, ∩)}` is either finite or admits a positive additive
period `d > 0` (`a^n ∈ L → a^(n + d) ∈ L`). -/
theorem unary_concatStarInter_periodic [Unique α] {L : Language α}
    (hL : L ∈ langClass α {Op.concat, Op.star, Op.inter}) :
    Set.Finite (L : Set (List α)) ∨
      ∃ d : ℕ, 0 < d ∧
        ∀ n : ℕ, List.replicate n (default : α) ∈ L → List.replicate (n + d) default ∈ L := by
  refine langClass_induction
    (P := fun K => Set.Finite (K : Set (List α)) ∨
      ∃ d : ℕ, 0 < d ∧
        ∀ n : ℕ, List.replicate n (default : α) ∈ K → List.replicate (n + d) default ∈ K)
    (fun _ hF => Or.inl hF)
    (fun h => by simp at h)
    (fun _ A B ihA ihB => by
      rcases ihA with hA | ⟨d₁, hd₁, h1⟩
      · exact Or.inl (hA.subset fun _ hw => hw.1)
      · rcases ihB with hB | ⟨d₂, hd₂, h2⟩
        · exact Or.inl (hB.subset fun _ hw => hw.2)
        · refine Or.inr ⟨d₁ * d₂, Nat.mul_pos hd₁ hd₂, fun n hn => ⟨?_, ?_⟩⟩
          · rw [mul_comm d₁ d₂]
            exact replicate_add_mul_period h1 d₂ n hn.1
          · exact replicate_add_mul_period h2 d₁ n hn.2)
    (fun h => by simp at h)
    (fun _ A B ihA ihB => by
      rcases ihA with hA | ⟨d, hd, hper⟩
      · rcases ihB with hB | ⟨d, hd, hper⟩
        · left
          have hsub : Set.Subset ((A * B : Language α) : Set (List α))
              ((fun p : List α × List α => p.1 ++ p.2) ''
                Set.prod (A : Set (List α)) (B : Set (List α))) := by
            rintro w ⟨u, hu, v, hv, rfl⟩; exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
          exact ((hA.prod hB).image _).subset hsub
        · right
          refine ⟨d, hd, fun n hn => ?_⟩
          obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp hn
          have hlen : u.length + v.length = n := by
            have := congrArg List.length huv
            simpa only [List.length_append, List.length_replicate] using this
          have hv' : List.replicate v.length (default : α) ∈ B := unary_eq_replicate v ▸ hv
          have hvd : List.replicate (v.length + d) (default : α) ∈ B := hper v.length hv'
          have hrep : u ++ List.replicate (v.length + d) (default : α) =
              List.replicate (n + d) default := by
            rw [unary_eq_replicate u, ← List.replicate_add]
            congr 1; omega
          exact hrep ▸ Language.append_mem_mul hu hvd
      · right
        refine ⟨d, hd, fun n hn => ?_⟩
        obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp hn
        have hlen : u.length + v.length = n := by
          have := congrArg List.length huv
          simpa only [List.length_append, List.length_replicate] using this
        have hu' : List.replicate u.length (default : α) ∈ A := unary_eq_replicate u ▸ hu
        have hud : List.replicate (u.length + d) (default : α) ∈ A := hper u.length hu'
        have hrep : List.replicate (u.length + d) (default : α) ++ v =
            List.replicate (n + d) default := by
          rw [unary_eq_replicate v, ← List.replicate_add]
          congr 1; omega
        exact hrep ▸ Language.append_mem_mul hud hv)
    (fun _ A _ => by
      by_cases hpos : ∃ d : ℕ, 0 < d ∧ List.replicate d (default : α) ∈ A
      · obtain ⟨d, hd, hdA⟩ := hpos
        right
        refine ⟨d, hd, fun n hn => ?_⟩
        rw [List.replicate_add]
        exact (kstar_eq_self_iff.mp (kstar_idem A)).2 _ hn _ (mem_kstar_of_mem hdA)
      · left
        push Not at hpos
        refine (Set.finite_singleton ([] : List α)).subset fun w hw => ?_
        obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
        clear hw
        change S.flatten = []
        induction S with
        | nil => rfl
        | cons y ys ih =>
          have hy0 : y = [] := by
            cases hyl : y.length with
            | zero => exact List.length_eq_zero_iff.mp hyl
            | succ k =>
              have hy_eq : y = List.replicate (k + 1) default := by rw [unary_eq_replicate y, hyl]
              exact absurd (hy_eq ▸ hS y (List.mem_cons_self ..)) (hpos (k + 1) (Nat.succ_pos k))
          rw [List.flatten_cons, hy0, List.nil_append]
          exact ih fun z hz => hS z (List.mem_cons_of_mem y hz))
    hL

/-- **Theorem 10 (`main.tex:884-890`)**: for every integer `x ≥ 2`, the unary language
`{a} ∪ {a^n | n ≡ 0 (mod x)}` does not belong to `ℒ_{(·, *, ∩)}`. -/
theorem singleton_a_union_mult_notMem_concatStarInter_unary [Unique α] {x : ℕ} (hx : 2 ≤ x) :
    ({ w : List α | w.length = 1 ∨ x ∣ w.length } : Language α) ∉
      langClass α {Op.concat, Op.star, Op.inter} := by
  let L : Language α := { w : List α | w.length = 1 ∨ x ∣ w.length }
  intro hL
  rcases unary_concatStarInter_periodic hL with hfin | ⟨d, hd_pos, hper⟩
  · have hinj : Function.Injective (fun n : ℕ => List.replicate (x * n) (default : α)) := by
      intro m n h
      have := congrArg List.length h
      simp only [List.length_replicate] at this
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩
    change (List.replicate (x * n) (default : α)).length = 1 ∨
      x ∣ (List.replicate (x * n) (default : α)).length
    right
    rw [List.length_replicate]
    exact dvd_mul_right x n
  · have h0 : List.replicate 0 (default : α) ∈ L := Or.inr (dvd_zero x)
    have hd_mem : List.replicate d (default : α) ∈ L := by
      simpa only [Nat.zero_add] using hper 0 h0
    change (List.replicate d (default : α)).length = 1 ∨
      x ∣ (List.replicate d (default : α)).length at hd_mem
    rw [List.length_replicate] at hd_mem
    rcases hd_mem with rfl | hdvd
    · have hx_mem : List.replicate x (default : α) ∈ L := Or.inr (by simp)
      have hx1 : List.replicate (x + 1) (default : α) ∈ L := hper x hx_mem
      change (List.replicate (x + 1) (default : α)).length = 1 ∨
        x ∣ (List.replicate (x + 1) (default : α)).length at hx1
      rw [List.length_replicate] at hx1
      rcases hx1 with h1 | hd1
      · omega
      · have h1dvd : x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).mp hd1
        have := Nat.le_of_dvd Nat.one_pos h1dvd
        omega
    · have h1_mem : List.replicate 1 (default : α) ∈ L := Or.inl (by simp)
      have h1d : List.replicate (1 + d) (default : α) ∈ L := hper 1 h1_mem
      change (List.replicate (1 + d) (default : α)).length = 1 ∨
        x ∣ (List.replicate (1 + d) (default : α)).length at h1d
      rw [List.length_replicate] at h1d
      rcases h1d with h1 | hd1
      · omega
      · have h1dvd : x ∣ 1 := (Nat.dvd_add_left hdvd).mp hd1
        have := Nat.le_of_dvd Nat.one_pos h1dvd
        omega

/-- General-alphabet form of **Theorem 10**: for any alphabet `α`, symbol `a : α`, and `x ≥ 2`,
`{a} ∪ {a^(x * n) | n ≥ 0} ∉ ℒ_{(·, *, ∩)}`. -/
theorem singleton_a_union_mult_notMem_concatStarInter (a : α) {x : ℕ} (hx : 2 ≤ x) :
    ({ w : List α | w = [a] ∨ ∃ n : ℕ, w = List.replicate (x * n) a } : Language α) ∉
      langClass α {Op.concat, Op.star, Op.inter} := by
  let L : Language α := { w : List α | w = [a] ∨ ∃ n : ℕ, w = List.replicate (x * n) a }
  let U : Language Unit := { w : List Unit | w.length = 1 ∨ x ∣ w.length }
  intro hL
  let f : Unit → α := fun _ => a
  have hpb : pullback f L ∈ langClass Unit {Op.concat, Op.star, Op.inter} :=
    pullback_mem_langClass (f := f) (fun _ _ _ => rfl) hL
  have hEq : pullback f L = U := by
    ext w
    rw [mem_pullback]
    change List.map f w = [a] ∨ (∃ n, List.map f w = List.replicate (x * n) a) ↔
      w.length = 1 ∨ x ∣ w.length
    have hmap : List.map f w = List.replicate w.length a := by
      conv_lhs => rw [unary_eq_replicate w]
      rw [List.map_replicate]
    rw [hmap]
    constructor
    · rintro (h1 | ⟨n, hn⟩)
      · left; have := congrArg List.length h1; simpa using this
      · right; have := congrArg List.length hn; simp only [List.length_replicate] at this
        exact ⟨n, this⟩
    · rintro (h1 | ⟨n, hn⟩)
      · left; rw [h1]; rfl
      · right; exact ⟨n, by rw [hn]⟩
  rw [hEq] at hpb
  exact singleton_a_union_mult_notMem_concatStarInter_unary hx hpb

/-! ### Werner (2013) and Corollary 11 (`main.tex:900-906`) -/

/-- Every unary regular language is ultimately periodic: there exist `N` and `p > 0` such that
`a^n ∈ L ↔ a^(n + p) ∈ L` for all `n ≥ N`. -/
theorem unary_isRegular_ultimatelyPeriodic [Unique α] {L : Language α} (hreg : L.IsRegular) :
    ∃ N p : ℕ, 0 < p ∧
      ∀ n : ℕ, N ≤ n →
        (List.replicate n (default : α) ∈ L ↔ List.replicate (n + p) default ∈ L) := by
  obtain ⟨σ, hfin, M, rfl⟩ := hreg
  let f : Fin (Fintype.card σ + 1) → σ := fun k => M.eval (List.replicate k.1 default)
  have hlt : Fintype.card σ < Fintype.card (Fin (Fintype.card σ + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hordered : ∃ a b : ℕ, a < b ∧
      M.eval (List.replicate a (default : α)) = M.eval (List.replicate b default) := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
    · exact ⟨i.1, j.1, hlt', hfeq⟩
    · exact ⟨j.1, i.1, hgt', hfeq.symm⟩
  obtain ⟨N, b, hNb, heval⟩ := hordered
  refine ⟨N, b - N, by omega, fun n hn => ?_⟩
  change M.evalFrom M.start (List.replicate n default) ∈ M.accept ↔
    M.evalFrom M.start (List.replicate (n + (b - N)) default) ∈ M.accept
  have hn1 : List.replicate n (default : α) =
      List.replicate N default ++ List.replicate (n - N) default := by
    rw [← List.replicate_add]; congr 1; omega
  have hn2 : List.replicate (n + (b - N)) (default : α) =
      List.replicate b default ++ List.replicate (n - N) default := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hn1, hn2, DFA.evalFrom_of_append, DFA.evalFrom_of_append]
  have heval' : M.evalFrom M.start (List.replicate N default) =
      M.evalFrom M.start (List.replicate b default) := heval
  rw [heval']

private theorem unary_ultimatelyPeriodic_mem_concatStarCompl [Unique α] {p : ℕ} (hp : 0 < p) :
    ∀ (N : ℕ) (L : Language α),
      (∀ n : ℕ, N ≤ n →
        (List.replicate n (default : α) ∈ L ↔ List.replicate (n + p) default ∈ L)) →
      L ∈ langClass α {Op.concat, Op.star, Op.compl} := by
  intro N
  induction N with
  | zero =>
    intro L hper
    have hmul_per : ∀ (q r : ℕ),
        List.replicate r (default : α) ∈ L ↔ List.replicate (r + p * q) default ∈ L := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ k ih =>
        intro r
        have h1 : r + p * (k + 1) = (r + p * k) + p := by ring
        rw [h1]
        exact (ih r).trans (hper (r + p * k) (Nat.zero_le _))
    let F : Language α := { w : List α | w.length < p ∧ w ∈ L }
    have hF_fin : Set.Finite (F : Set (List α)) := by
      have hsub : Set.Subset (F : Set (List α))
          ((fun n => List.replicate n (default : α)) '' Set.Iio p) := by
        intro w hw
        exact ⟨w.length, hw.1, (unary_eq_replicate w).symm⟩
      exact ((Set.finite_Iio p).image _).subset hsub
    have hEq : L = F * {List.replicate p default}∗ := by
      ext w
      rw [Language.mem_mul]
      constructor
      · intro hw
        let r := w.length % p
        let q := w.length / p
        have hdiv : w.length = r + p * q := (Nat.mod_add_div w.length p).symm
        have hr_lt : r < p := Nat.mod_lt w.length hp
        have hw_rep : List.replicate (r + p * q) (default : α) ∈ L := by
          rw [← hdiv, ← unary_eq_replicate w]; exact hw
        have hr_mem : List.replicate r (default : α) ∈ L := (hmul_per q r).mpr hw_rep
        refine ⟨List.replicate r default, ⟨by simp [hr_lt], hr_mem⟩,
          List.replicate (p * q) default, ?_, ?_⟩
        · rw [replicate_mul_eq_flatten_replicate]
          exact flatten_replicate_mem_kstar rfl q
        · rw [← List.replicate_add, ← hdiv, ← unary_eq_replicate w]
      · rintro ⟨u, hu, v, hv, rfl⟩
        obtain ⟨S, hS_eq, hS_mem⟩ := Language.mem_kstar.mp hv
        have hv_len : ∃ q : ℕ, v.length = p * q := by
          refine ⟨S.length, ?_⟩
          rw [hS_eq]
          clear hS_eq
          induction S with
          | nil => simp
          | cons y ys ih =>
            have hy' : y = List.replicate p default := hS_mem y (List.mem_cons_self ..)
            rw [List.flatten_cons, List.length_append, hy', List.length_replicate,
              List.length_cons, ih fun z hz => hS_mem z (List.mem_cons_of_mem y hz)]
            ring
        obtain ⟨q, hq⟩ := hv_len
        have huv : u ++ v = List.replicate (u.length + p * q) default := by
          rw [unary_eq_replicate (u ++ v), List.length_append, hq]
        rw [huv]
        exact (hmul_per q u.length).mp (unary_eq_replicate u ▸ hu.2)
    rw [hEq]
    exact mem_langClass_concat (by simp) (mem_langClass_of_finite hF_fin)
      (mem_langClass_star (by simp) (singleton_mem_langClass _))
  | succ N ih =>
    intro L hper
    by_cases hnil : [] ∈ L
    · let L' : Language α := { w : List α | (default : α) :: w ∈ Lᶜ }
      have hL'_per : ∀ n : ℕ, N ≤ n →
          (List.replicate n (default : α) ∈ L' ↔ List.replicate (n + p) default ∈ L') := by
        intro n hn
        change (default : α) :: List.replicate n default ∈ Lᶜ ↔
          (default : α) :: List.replicate (n + p) default ∈ Lᶜ
        rw [mem_lang_compl, mem_lang_compl, ← List.replicate_succ, ← List.replicate_succ,
          show n + p + 1 = (n + 1) + p by omega]
        exact not_congr (hper (n + 1) (by omega))
      have hL'_mem : L' ∈ langClass α {Op.concat, Op.star, Op.compl} := ih L' hL'_per
      have hEq : L = ({[default]} * L')ᶜ := by
        ext w
        rw [mem_lang_compl, Language.mem_mul]
        cases w with
        | nil =>
          simp only [hnil, true_iff]
          rintro ⟨u, hu, _, _, huv⟩
          have hu' : u = [default] := hu
          rw [hu'] at huv
          simp at huv
        | cons c cs =>
          have hc : c = default := Subsingleton.elim c default
          subst hc
          constructor
          · intro hw ⟨u, hu, v, hv, huv⟩
            have hu' : u = [default] := hu
            rw [hu'] at huv
            simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at huv
            rw [← huv] at hw
            exact hv hw
          · intro hnot
            by_contra hnotL
            exact hnot ⟨[default], rfl, cs, hnotL, rfl⟩
      rw [hEq]
      exact mem_langClass_compl (by simp)
        (mem_langClass_concat (by simp) (singleton_mem_langClass [default]) hL'_mem)
    · let L' : Language α := { w : List α | (default : α) :: w ∈ L }
      have hL'_per : ∀ n : ℕ, N ≤ n →
          (List.replicate n (default : α) ∈ L' ↔ List.replicate (n + p) default ∈ L') := by
        intro n hn
        change (default : α) :: List.replicate n default ∈ L ↔
          (default : α) :: List.replicate (n + p) default ∈ L
        rw [← List.replicate_succ, ← List.replicate_succ, show n + p + 1 = (n + 1) + p by omega]
        exact hper (n + 1) (by omega)
      have hL'_mem : L' ∈ langClass α {Op.concat, Op.star, Op.compl} := ih L' hL'_per
      have hEq : L = {[default]} * L' := by
        ext w
        rw [Language.mem_mul]
        cases w with
        | nil =>
          simp only [hnil, false_iff]
          rintro ⟨u, hu, _, _, huv⟩
          have hu' : u = [default] := hu
          rw [hu'] at huv
          simp at huv
        | cons c cs =>
          have hc : c = default := Subsingleton.elim c default
          subst hc
          constructor
          · intro hw; exact ⟨[default], rfl, cs, hw, rfl⟩
          · rintro ⟨u, hu, v, hv, huv⟩
            have hu' : u = [default] := hu
            rw [hu'] at huv
            simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at huv
            exact huv ▸ hv
      rw [hEq]
      exact mem_langClass_concat (by simp) (singleton_mem_langClass [default]) hL'_mem

/-- **Werner (2013) (`main.tex:900-901`)**: every unary regular language belongs to
`ℒ_{(·, *, ᶜ)}`. -/
theorem unary_isRegular_mem_concatStarCompl [Unique α] {L : Language α} (hreg : L.IsRegular) :
    L ∈ langClass α {Op.concat, Op.star, Op.compl} := by
  obtain ⟨N, p, hp, hper⟩ := unary_isRegular_ultimatelyPeriodic hreg
  exact unary_ultimatelyPeriodic_mem_concatStarCompl hp N L hper

/-- **Corollary 11 (`main.tex:903-906`)**: for unary languages,
`ℒ_{(·, *, ∩)} ⊂ ℒ_{(·, *, ᶜ)}`. -/
theorem unary_concatStarInter_ssubset_concatStarCompl [Unique α] :
    langClass α {Op.concat, Op.star, Op.inter} ⊂
      langClass α {Op.concat, Op.star, Op.compl} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun L hL =>
    unary_isRegular_mem_concatStarCompl (mem_langClass_isRegular hL), fun hEq => ?_⟩
  let L : Language α := { w : List α | w.length = 1 ∨ 2 ∣ w.length }
  have hL_eq : L = {[default]} + {List.replicate 2 default}∗ := by
    ext w
    change (w.length = 1 ∨ 2 ∣ w.length) ↔ w ∈ ({[default]} : Language α) ∨
      w ∈ ({List.replicate 2 default}∗ : Language α)
    constructor
    · rintro (h1 | ⟨k, hk⟩)
      · left; rw [unary_eq_replicate w, h1]; rfl
      · right; rw [unary_eq_replicate w, hk, replicate_mul_eq_flatten_replicate]
        exact flatten_replicate_mem_kstar rfl k
    · rintro (h1 | hk)
      · left; have h1' : w = [default] := h1; rw [h1']; rfl
      · right
        obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hk
        clear hk
        induction S with
        | nil => simp
        | cons y ys ih =>
          have hy' : y = List.replicate 2 default := hS y (List.mem_cons_self ..)
          rw [List.flatten_cons, List.length_append, hy', List.length_replicate]
          exact dvd_add (dvd_refl 2) (ih fun z hz => hS z (List.mem_cons_of_mem y hz))
  have hL_reg : L.IsRegular := by
    rw [hL_eq]
    exact mem_langClass_isRegular
      (mem_langClass_union (Φ := {Op.union, Op.star}) (by simp) (singleton_mem_langClass [default])
        (mem_langClass_star (by simp) (singleton_mem_langClass _)))
  have hL_csc : L ∈ langClass α {Op.concat, Op.star, Op.compl} :=
    unary_isRegular_mem_concatStarCompl hL_reg
  rw [← hEq] at hL_csc
  exact singleton_a_union_mult_notMem_concatStarInter_unary (by omega) hL_csc

/-! ### Theorem 12 (`main.tex:913-926`): `{λ} ∪ sameEndLang ∉ ℒ_{(·, *, ᶜ)}` -/

/-- Explicit binary specialization of `1 + sameEndLang Bool` matching `main.tex:916-918`:
`{λ} ∪ {a w a | w ∈ {a, b}*} ∪ {b w b | w ∈ {a, b}*}`. -/
theorem empty_union_sameEndLang_bool_eq :
    (1 + sameEndLang Bool : Language Bool) =
      1 + ({[false]} * ⊤ * {[false]} + {[true]} * ⊤ * {[true]}) := by
  rw [sameEndLang_bool_eq]

private theorem empty_union_sameEndLang_mul_trivial [Nontrivial α] {A B : Language α}
    (h : A * B = 1 + sameEndLang α) : A = 1 ∨ B = 1 := by
  have hnil : [] ∈ A * B := h.symm ▸ Or.inl rfl
  obtain ⟨u0, hu0, v0, hv0, huv0⟩ := Language.mem_mul.mp hnil
  have hu0' : u0 = [] := (List.append_eq_nil_iff.mp huv0).1
  have hv0' : v0 = [] := (List.append_eq_nil_iff.mp huv0).2
  have hA0 : [] ∈ A := hu0' ▸ hu0
  have hB0 : [] ∈ B := hv0' ▸ hv0
  have hA_sub : ∀ u ∈ A, u ∈ (1 + sameEndLang α : Language α) := fun u hu =>
    h ▸ (List.append_nil u ▸ Language.append_mem_mul hu hB0)
  have hB_sub : ∀ v ∈ B, v ∈ (1 + sameEndLang α : Language α) := fun v hv =>
    h ▸ (List.nil_append v ▸ Language.append_mem_mul hA0 hv)
  by_contra hne
  push Not at hne
  have hexA : ∃ u ∈ A, u ≠ [] := by
    by_contra hall
    push Not at hall
    apply hne.1
    ext w
    rw [Language.mem_one]
    exact ⟨fun hw => hall w hw, fun hw => hw ▸ hA0⟩
  have hexB : ∃ v ∈ B, v ≠ [] := by
    by_contra hall
    push Not at hall
    apply hne.2
    ext w
    rw [Language.mem_one]
    exact ⟨fun hw => hall w hw, fun hw => hw ▸ hB0⟩
  obtain ⟨u, huA, hune⟩ := hexA
  obtain ⟨v, hvB, hvne⟩ := hexB
  rcases hA_sub u huA with hu1 | hu_se
  · exact hune hu1
  rcases hB_sub v hvB with hv1 | hv_se
  · exact hvne hv1
  obtain ⟨c, u', rfl⟩ := mem_sameEndLang.mp hu_se
  obtain ⟨d, v', rfl⟩ := mem_sameEndLang.mp hv_se
  have huv_in : (c :: (u' ++ [c])) ++ (d :: (v' ++ [d])) ∈ (1 + sameEndLang α : Language α) :=
    h ▸ Language.append_mem_mul huA hvB
  have hcd : c = d := by
    rcases huv_in with huv1 | huv_se
    · change _ = [] at huv1; simp at huv1
    · obtain ⟨e, w', hw'⟩ := mem_sameEndLang.mp huv_se
      have hhead := congrArg List.head? hw'
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      have hlast := congrArg List.getLast? hw'
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        getLast?_cons_append_singleton, getLast?_cons_append_singleton, Option.some.injEq] at hlast
      exact hhead.trans hlast.symm
  subst hcd
  obtain ⟨e, hec⟩ := exists_ne c
  have hee_in : [e, e] ∈ A * B := h.symm ▸ Or.inr (mem_sameEndLang.mpr ⟨e, [], rfl⟩)
  obtain ⟨x, hxA, y, hyB, hxy⟩ := Language.mem_mul.mp hee_in
  have hx_or_y : x = [e, e] ∨ y = [e, e] := by
    cases x with
    | nil => right; simpa using hxy
    | cons x0 xs =>
      cases xs with
      | nil =>
        rcases hA_sub [x0] hxA with h1 | hse
        · change [x0] = [] at h1; simp at h1
        · obtain ⟨_, w', hw'⟩ := mem_sameEndLang.mp hse
          have := congrArg List.length hw'
          simp at this
      | cons x1 xs' =>
        have hlen := congrArg List.length hxy
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hxs' : xs' = [] := List.length_eq_zero_iff.mp (by omega)
        have hy0 : y = [] := List.length_eq_zero_iff.mp (by omega)
        left
        simpa only [hxs', hy0, List.append_nil] using hxy
  rcases hx_or_y with rfl | rfl
  · have hxv : [e, e] ++ (c :: (v' ++ [c])) ∈ (1 + sameEndLang α : Language α) :=
      h ▸ Language.append_mem_mul hxA hvB
    rcases hxv with h1 | hse
    · change _ = [] at h1; simp at h1
    · obtain ⟨q, w', hw'⟩ := mem_sameEndLang.mp hse
      have hhead := congrArg List.head? hw'
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      have hlast := congrArg List.getLast? hw'
      have hL : ([e, e] ++ (c :: (v' ++ [c]))).getLast? = some c := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          getLast?_cons_append_singleton]
      rw [hL, getLast?_cons_append_singleton, Option.some.injEq] at hlast
      exact hec (hhead.trans hlast.symm)
  · have huy : (c :: (u' ++ [c])) ++ [e, e] ∈ (1 + sameEndLang α : Language α) :=
      h ▸ Language.append_mem_mul huA hyB
    rcases huy with h1 | hse
    · change _ = [] at h1; simp at h1
    · obtain ⟨q, w', hw'⟩ := mem_sameEndLang.mp hse
      have hhead := congrArg List.head? hw'
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      have hlast := congrArg List.getLast? hw'
      have hL : ((c :: (u' ++ [c])) ++ [e, e]).getLast? = some e := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      rw [hL, getLast?_cons_append_singleton, Option.some.injEq] at hlast
      exact hec (hlast.trans hhead.symm)

private theorem compl_empty_union_sameEndLang_mul_trivial [Nontrivial α] {A B : Language α}
    (h : A * B = (1 + sameEndLang α)ᶜ) : A = 1 ∨ B = 1 := by
  have hnil : [] ∉ A * B := by
    rw [h, mem_lang_compl, not_not]
    exact Or.inl rfl
  have hnotboth : ¬ ([] ∈ A ∧ [] ∈ B) := fun ⟨hA, hB⟩ =>
    hnil (List.nil_append [] ▸ Language.append_mem_mul hA hB)
  have hsing_in : ∀ c : α, [c] ∈ A * B := by
    intro c
    rw [h, mem_lang_compl]
    rintro (h1 | hse)
    · change [c] = [] at h1; simp at h1
    · obtain ⟨_, _, hw⟩ := mem_sameEndLang.mp hse
      have := congrArg List.length hw
      simp at this
  by_cases hA0 : [] ∈ A
  · have hB0 : [] ∉ B := fun hB => hnotboth ⟨hA0, hB⟩
    have hsingB : ∀ c : α, [c] ∈ B := by
      intro c
      obtain ⟨u, _, v, hv, huv⟩ := Language.mem_mul.mp (hsing_in c)
      cases v with
      | nil => exact absurd hv hB0
      | cons d ds =>
        have hlen := congrArg List.length huv
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hu0 : u = [] := List.length_eq_zero_iff.mp (by omega)
        rw [hu0, List.nil_append] at huv
        exact huv ▸ hv
    left
    ext w
    rw [Language.mem_one]
    refine ⟨fun hw => ?_, fun hw => hw ▸ hA0⟩
    cases w with
    | nil => rfl
    | cons c cs =>
      exfalso
      have hbad : (c :: cs) ++ [c] ∈ (1 + sameEndLang α)ᶜ :=
        h ▸ Language.append_mem_mul hw (hsingB c)
      exact hbad (Or.inr (mem_sameEndLang.mpr ⟨c, cs, rfl⟩))
  · by_cases hB0 : [] ∈ B
    · have hsingA : ∀ c : α, [c] ∈ A := by
        intro c
        obtain ⟨u, hu, v, _, huv⟩ := Language.mem_mul.mp (hsing_in c)
        cases u with
        | nil => exact absurd hu hA0
        | cons d ds =>
          have hlen := congrArg List.length huv
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          have hv0 : v = [] := List.length_eq_zero_iff.mp (by omega)
          rw [hv0, List.append_nil] at huv
          exact huv ▸ hu
      right
      ext w
      rw [Language.mem_one]
      refine ⟨fun hw => ?_, fun hw => hw ▸ hB0⟩
      cases w with
      | nil => rfl
      | cons d ds =>
        exfalso
        have hne : d :: ds ≠ [] := List.cons_ne_nil d ds
        let c := (d :: ds).getLast hne
        have hbad : [c] ++ (d :: ds) ∈ (1 + sameEndLang α)ᶜ :=
          h ▸ Language.append_mem_mul (hsingA c) hw
        apply hbad
        right
        refine mem_sameEndLang.mpr ⟨c, (d :: ds).dropLast, ?_⟩
        rw [List.cons_append, List.nil_append]
        congr 1
        exact (List.dropLast_append_getLast hne).symm
    · exfalso
      obtain ⟨a, _, _⟩ := exists_pair_ne α
      obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp (hsing_in a)
      cases u with
      | nil => exact hA0 hu
      | cons _ _ =>
        cases v with
        | nil => exact hB0 hv
        | cons _ _ =>
          have := congrArg List.length huv
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          omega

/-- **Theorem 12 (`main.tex:913-921`)**: over any alphabet with at least two symbols,
`L = {λ} ∪ sameEndLang α` (which for `Bool` is `{λ} ∪ a {a, b}* a ∪ b {a, b}* b`) does not
belong to `ℒ_{(·, *, ᶜ)}`. -/
theorem empty_union_sameEndLang_notMem_concatStarCompl [Nontrivial α] :
    (1 + sameEndLang α : Language α) ∉ langClass α {Op.concat, Op.star, Op.compl} := by
  let L : Language α := 1 + sameEndLang α
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hL_inf : ¬ Set.Finite (L : Set (List α)) := by
    intro hfin
    have hinj : Function.Injective (fun n : ℕ => List.replicate (n + 2) a) := by
      intro m n h; have := congrArg List.length h; simp only [List.length_replicate] at this; omega
    refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩
    dsimp only
    change List.replicate (n + 2) a ∈ L
    right
    refine mem_sameEndLang.mpr ⟨a, List.replicate n a, ?_⟩
    rw [show n + 2 = 1 + (n + 1) by omega, List.replicate_add, List.replicate_add]
    simp
  have hLc_inf : ¬ Set.Finite ((Lᶜ : Language α) : Set (List α)) := by
    intro hfin
    have hinj : Function.Injective (fun n : ℕ => a :: List.replicate n a ++ [b]) := by
      intro m n h
      have := congrArg List.length h
      simp only [List.cons_append, List.length_cons, List.length_append, List.length_replicate,
        List.length_nil] at this
      omega
    refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩
    dsimp only
    change a :: List.replicate n a ++ [b] ∉ L
    rintro (h1 | hse)
    · change _ = [] at h1; simp at h1
    · obtain ⟨c, u, hu⟩ := mem_sameEndLang.mp hse
      have hhead := congrArg List.head? hu
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      have hlast := congrArg List.getLast? hu
      rw [List.cons_append, getLast?_cons_append_singleton, getLast?_cons_append_singleton,
        Option.some.injEq] at hlast
      exact hab (hhead.trans hlast.symm)
  have hL_not_star : ∀ S : Language α, S∗ ≠ L := by
    intro S hS
    have haa : [a, a] ∈ S∗ := hS.symm ▸ Or.inr (mem_sameEndLang.mpr ⟨a, [], rfl⟩)
    have hbb : [b, b] ∈ S∗ := hS.symm ▸ Or.inr (mem_sameEndLang.mpr ⟨b, [], rfl⟩)
    have habb : [a, a, b, b] ∈ L :=
      hS ▸ (kstar_eq_self_iff.mp (kstar_idem S)).2 [a, a] haa [b, b] hbb
    rcases habb with h1 | hse
    · change [a, a, b, b] = [] at h1; simp at h1
    · obtain ⟨c, u, hu⟩ := mem_sameEndLang.mp hse
      have hhead := congrArg List.head? hu
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have hlast := congrArg List.getLast? hu
      rw [getLast?_cons_append_singleton] at hlast
      have hL4 : ([a, a, b, b] : List α).getLast? = some b := rfl
      rw [hL4, Option.some.injEq] at hlast
      exact hab (hhead.trans hlast.symm)
  have hLc_not_star : ∀ S : Language α, S∗ ≠ Lᶜ := by
    intro S hS
    have hnil : [] ∈ Lᶜ := hS ▸ Language.nil_mem_kstar S
    exact hnil (Or.inl rfl)
  intro hmem
  have hboth : L ∉ langClass α {Op.concat, Op.star, Op.compl} ∧
      Lᶜ ∉ langClass α {Op.concat, Op.star, Op.compl} := by
    have hind : ∀ K ∈ langClass α {Op.concat, Op.star, Op.compl}, K ≠ L ∧ K ≠ Lᶜ := by
      intro K hK
      refine langClass_induction (P := fun M => M ≠ L ∧ M ≠ Lᶜ)
        (fun F hF => ⟨fun h => hL_inf (h ▸ hF), fun h => hLc_inf (h ▸ hF)⟩)
        (fun h => by simp at h)
        (fun h => by simp at h)
        (fun _ A ih => ⟨fun h => ih.2 (by rw [← h, compl_compl]),
          fun h => ih.1 (compl_inj_iff.mp h)⟩)
        (fun _ A B ihA ihB => ⟨fun h => by
          rcases empty_union_sameEndLang_mul_trivial h with rfl | rfl
          · exact ihB.1 (by simpa using h)
          · exact ihA.1 (by simpa using h),
          fun h => by
          rcases compl_empty_union_sameEndLang_mul_trivial h with rfl | rfl
          · exact ihB.2 (by simpa using h)
          · exact ihA.2 (by simpa using h)⟩)
        (fun _ A _ => ⟨hL_not_star A, hLc_not_star A⟩)
        hK
    exact ⟨fun h => (hind L h).1 rfl, fun h => (hind Lᶜ h).2 rfl⟩
  exact hboth.1 hmem

/-- **Consequence of Theorem 12 (`main.tex:926`)**: over any finite alphabet with at least two
symbols, `ℒ_{(·, *, ᶜ)} ⊂ REG`. -/
theorem concatStarCompl_ssubset_regular [Finite α] [Nontrivial α] :
    langClass α {Op.concat, Op.star, Op.compl} ⊂ { L : Language α | L.IsRegular } := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ h => mem_langClass_isRegular h, fun hEq => ?_⟩
  have hreg : (1 + sameEndLang α : Language α).IsRegular :=
    (Cslib.Language.IsStarFree.one.add sameEndLang_mem_starFree).isRegular
  have hmem : (1 + sameEndLang α : Language α) ∈ langClass α {Op.concat, Op.star, Op.compl} := by
    rw [hEq]; exact hreg
  exact empty_union_sameEndLang_notMem_concatStarCompl hmem

/-! ### Unary concatenation-free characterizations: `stretch`, `𝓤`, `Γ_∪(𝓤)`, `UKF` -/

/-- The unary length-stretching operator `L_(m) = { a^(m * n) | a^n ∈ L }` (`main.tex:949-954`). -/
def stretch [Unique α] (m : ℕ) (L : Language α) : Language α :=
  { w : List α | ∃ n : ℕ, w = List.replicate (m * n) default ∧ List.replicate n default ∈ L }

/-- Membership characterization of `stretch`. -/
theorem mem_stretch [Unique α] {m : ℕ} {L : Language α} {w : List α} :
    w ∈ stretch m L ↔
      ∃ n : ℕ, w = List.replicate (m * n) default ∧ List.replicate n default ∈ L := by
  rfl

/-- The family `𝓤` of unary languages that are either finite or obtained by stretching a cofinite
unary language containing `λ` by some `m ≥ 1` (`main.tex:955-957`). -/
def ufam (α : Type*) [Unique α] : Set (Language α) :=
  finLangs α ∪
    { L : Language α | ∃ m : ℕ, 1 ≤ m ∧ ∃ K ∈ cofinLangs α, [] ∈ K ∧ L = stretch m K }

/-- Membership characterization of `ufam`. -/
theorem mem_ufam_iff [Unique α] {L : Language α} :
    L ∈ ufam α ↔ Set.Finite (L : Set (List α)) ∨
      ∃ m : ℕ, 1 ≤ m ∧ ∃ K : Language α, Set.Finite ((Kᶜ : Language α) : Set (List α)) ∧
        [] ∈ K ∧ L = stretch m K := by
  simp only [ufam, Set.mem_union, mem_finLangs_iff, Set.mem_ofPred_eq, mem_cofinLangs_iff]
  rfl

/-- The finite-union closure `Γ_∪(𝓤)` of `𝓤` (`main.tex:957-963`). -/
def gammaUnionUfam (α : Type*) [Unique α] : Set (Language α) :=
  { L : Language α | ∃ (k : ℕ) (U : Fin k → Language α), (∀ i, U i ∈ ufam α) ∧ L = ⨆ i, U i }

/-- Membership characterization of `gammaUnionUfam`. -/
theorem mem_gammaUnionUfam_iff [Unique α] {L : Language α} :
    L ∈ gammaUnionUfam α ↔
      ∃ (k : ℕ) (U : Fin k → Language α), (∀ i, U i ∈ ufam α) ∧ L = ⨆ i, U i := by
  rfl

/-- The least family `UKF` of unary languages containing `𝓤` and closed under union and
complementation (`main.tex:1003-1008`). -/
inductive Ukf (α : Type*) [Unique α] : Language α → Prop where
  /-- Every language in `𝓤` lies in `UKF`. -/
  | of_ufam {L : Language α} (h : L ∈ ufam α) : Ukf α L
  /-- `UKF` is closed under binary union. -/
  | union {L₁ L₂ : Language α} (h₁ : Ukf α L₁) (h₂ : Ukf α L₂) : Ukf α (L₁ + L₂)
  /-- `UKF` is closed under complementation. -/
  | compl {L : Language α} (h : Ukf α L) : Ukf α Lᶜ

/-! ### Schur's theorem for unary submonoids (`L∗ ∈ 𝓤`) -/

private def listGcd : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.gcd x (listGcd xs)

private theorem listGcd_dvd : ∀ {L : List ℕ} {x : ℕ}, x ∈ L → listGcd L ∣ x
  | [], _, h => absurd h (List.not_mem_nil)
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | hx
    · exact Nat.gcd_dvd_left x (listGcd ys)
    · exact dvd_trans (Nat.gcd_dvd_right y (listGcd ys)) (listGcd_dvd hx)

private theorem dvd_listGcd : ∀ {L : List ℕ} {d : ℕ}, (∀ x ∈ L, d ∣ x) → d ∣ listGcd L
  | [], _, _ => dvd_zero _
  | y :: _, _, h =>
    Nat.dvd_gcd (h y (List.mem_cons_self ..))
      (dvd_listGcd fun z hz => h z (List.mem_cons_of_mem y hz))

private theorem nat_mul_mem_submonoid {S : Set ℕ} (h0 : 0 ∈ S)
    (hadd : ∀ a b, a ∈ S → b ∈ S → a + b ∈ S) {x : ℕ} (hx : x ∈ S) :
    ∀ k : ℕ, k * x ∈ S := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ m ih =>
    rw [Nat.add_mul, one_mul]
    exact hadd _ _ ih hx

private theorem nat_submonoid_bezout {S : Set ℕ} (h0 : 0 ∈ S)
    (hadd : ∀ a b, a ∈ S → b ∈ S → a + b ∈ S) :
    ∀ (L : List ℕ), (∀ x ∈ L, x ∈ S) → ∃ b ∈ S, b + listGcd L ∈ S := by
  intro L
  induction L with
  | nil => intro _; exact ⟨0, h0, by simpa [listGcd] using h0⟩
  | cons x xs ih =>
    intro hmem
    have hx : x ∈ S := hmem x (List.mem_cons_self ..)
    obtain ⟨b, hb, hbd⟩ := ih fun z hz => hmem z (List.mem_cons_of_mem x hz)
    let d := listGcd xs
    let u := Nat.gcdA x d
    let v := Nat.gcdB x d
    have hbez : (Nat.gcd x d : ℤ) = (x : ℤ) * u + (d : ℤ) * v := Nat.gcd_eq_gcd_ab x d
    let up : ℕ := u.toNat
    let um : ℕ := (-u).toNat
    let vp : ℕ := v.toNat
    let vm : ℕ := (-v).toNat
    have hu_eq : u = (up : ℤ) - (um : ℤ) := by
      dsimp only [up, um]; omega
    have hv_eq : v = (vp : ℤ) - (vm : ℤ) := by
      dsimp only [vp, vm]; omega
    let B : ℕ := um * x + vp * b + vm * (b + d)
    let A : ℕ := up * x + vp * (b + d) + vm * b
    have hB_mem : B ∈ S :=
      hadd _ _
        (hadd _ _ (nat_mul_mem_submonoid h0 hadd hx um) (nat_mul_mem_submonoid h0 hadd hb vp))
        (nat_mul_mem_submonoid h0 hadd hbd vm)
    have hA_mem : A ∈ S :=
      hadd _ _
        (hadd _ _ (nat_mul_mem_submonoid h0 hadd hx up) (nat_mul_mem_submonoid h0 hadd hbd vp))
        (nat_mul_mem_submonoid h0 hadd hb vm)
    have hAB : B + Nat.gcd x d = A := by
      zify
      have hsub : (A : ℤ) - (B : ℤ) = (Nat.gcd x d : ℤ) := by
        rw [hbez, hu_eq, hv_eq]
        dsimp only [A, B]
        push_cast
        ring
      omega
    exact ⟨B, hB_mem, hAB ▸ hA_mem⟩

private theorem nat_submonoid_cofinite_of_listGcd_one {S : Set ℕ} (h0 : 0 ∈ S)
    (hadd : ∀ a b, a ∈ S → b ∈ S → a + b ∈ S) {L : List ℕ}
    (hL : ∀ x ∈ L, x ∈ S) (hgcd : listGcd L = 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ∈ S := by
  obtain ⟨b, hb, hb1⟩ := nat_submonoid_bezout h0 hadd L hL
  rw [hgcd] at hb1
  cases b with
  | zero =>
    refine ⟨0, fun n _ => ?_⟩
    simpa only [zero_add, mul_one] using nat_mul_mem_submonoid h0 hadd hb1 n
  | succ k =>
    let B := k + 1
    refine ⟨B * B, fun n hn => ?_⟩
    let q := n / B
    let r := n % B
    have hB_pos : 0 < B := Nat.succ_pos k
    have hr_lt : r < B := Nat.mod_lt n hB_pos
    have hdiv : B * q + r = n := Nat.div_add_mod n B
    have hle : r ≤ q := by
      have hBq : B * B ≤ B * q + r := by omega
      have hqB : B ≤ q := by nlinarith
      omega
    have hdecomp : (q - r) * B + r * (B + 1) = n := by
      have h1 : (q - r) * B + r * B = q * B := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle]
      nlinarith
    rw [← hdecomp]
    exact hadd _ _ (nat_mul_mem_submonoid h0 hadd hb (q - r))
      (nat_mul_mem_submonoid h0 hadd hb1 r)

/-- **Schur's theorem for unary submonoids (`main.tex:969-970`)**: for every unary language `L`,
its Kleene star `L∗` belongs to `𝓤`. -/
theorem unary_kstar_mem_ufam [Unique α] (L : Language α) : L∗ ∈ ufam α := by
  classical
  obtain ⟨F, hF_fin, hF_eq⟩ := unary_submonoid_finitely_generated (kstar_idem L)
  let G : List ℕ := (hF_fin.toFinset.image List.length).toList.filter (· ≠ 0)
  by_cases hG : G = []
  · rw [mem_ufam_iff]
    left
    refine (Set.finite_singleton ([] : List α)).subset fun w hw => ?_
    rw [hF_eq] at hw
    obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
    clear hw
    change S.flatten = []
    induction S with
    | nil => rfl
    | cons y ys ih =>
      have hy0 : y = [] := by
        by_contra hyne
        have hlen_ne : y.length ≠ 0 := by intro h0; exact hyne (List.length_eq_zero_iff.mp h0)
        have hmem_G : y.length ∈ G := by
          rw [List.mem_filter]
          refine ⟨Finset.mem_toList.mpr (Finset.mem_image.mpr
            ⟨y, hF_fin.mem_toFinset.mpr (hS y (List.mem_cons_self ..)), rfl⟩),
            decide_eq_true hlen_ne⟩
        rw [hG] at hmem_G
        exact List.not_mem_nil hmem_G
      rw [List.flatten_cons, hy0, List.nil_append]
      exact ih fun z hz => hS z (List.mem_cons_of_mem y hz)
  · let m := listGcd G
    have hm_pos : 1 ≤ m := by
      cases hG' : G with
      | nil => exact absurd hG' hG
      | cons g gs =>
        have hg_memG : g ∈ G := hG' ▸ List.mem_cons_self ..
        have hg_ne : g ≠ 0 := of_decide_eq_true (List.mem_filter.mp hg_memG).2
        have hm_dvd_g : m ∣ g := listGcd_dvd hg_memG
        have hm_ne : m ≠ 0 := fun h0 => hg_ne (zero_dvd_iff.mp (h0 ▸ hm_dvd_g))
        omega
    have hm_dvd_L : ∀ w ∈ L∗, m ∣ w.length := by
      intro w hw
      rw [hF_eq] at hw
      obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
      clear hw
      induction S with
      | nil => exact dvd_zero m
      | cons y ys ih =>
        rw [List.flatten_cons, List.length_append]
        have hy_dvd : m ∣ y.length := by
          by_cases hy0 : y.length = 0
          · rw [hy0]; exact dvd_zero m
          · refine listGcd_dvd ?_
            rw [List.mem_filter]
            exact ⟨Finset.mem_toList.mpr (Finset.mem_image.mpr
              ⟨y, hF_fin.mem_toFinset.mpr (hS y (List.mem_cons_self ..)), rfl⟩),
              decide_eq_true hy0⟩
        exact dvd_add hy_dvd (ih fun z hz => hS z (List.mem_cons_of_mem y hz))
    let G' : List ℕ := G.map (· / m)
    have hG'_gcd : listGcd G' = 1 := by
      let d := listGcd G'
      have hmd : m * d ∣ m := by
        refine dvd_listGcd fun g hg => ?_
        have hmg : m ∣ g := listGcd_dvd hg
        have hdg : d ∣ g / m := listGcd_dvd (List.mem_map.mpr ⟨g, hg, rfl⟩)
        obtain ⟨q, hq⟩ := hdg
        refine ⟨q, ?_⟩
        have hmul : m * (g / m) = g := Nat.mul_div_cancel' hmg
        rw [mul_assoc, ← hq, hmul]
      have hd1 : d ∣ 1 := by
        obtain ⟨k, hk⟩ := hmd
        have : d * k = 1 := by nlinarith
        exact ⟨k, this.symm⟩
      exact Nat.dvd_one.mp hd1
    let S : Set ℕ := { n : ℕ | List.replicate (m * n) (default : α) ∈ L∗ }
    have hS0 : 0 ∈ S := by
      change List.replicate (m * 0) (default : α) ∈ L∗
      simpa only [mul_zero, List.replicate_zero] using Language.nil_mem_kstar L
    have hSadd : ∀ a b, a ∈ S → b ∈ S → a + b ∈ S := by
      intro a b ha hb
      change List.replicate (m * (a + b)) (default : α) ∈ L∗
      rw [Nat.mul_add, List.replicate_add]
      exact (kstar_eq_self_iff.mp (kstar_idem L)).2 _ ha _ hb
    have hG'_sub : ∀ g' ∈ G', g' ∈ S := by
      intro g' hg'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      have hmg : m ∣ g := listGcd_dvd hg
      have hg_img := Finset.mem_toList.mp (List.mem_filter.mp hg).1
      obtain ⟨y, hyF, hylen⟩ := Finset.mem_image.mp hg_img
      change List.replicate (m * (g / m)) (default : α) ∈ L∗
      rw [Nat.mul_div_cancel' hmg, ← hylen, ← unary_eq_replicate y, hF_eq]
      exact mem_kstar_of_mem (hF_fin.mem_toFinset.mp hyF)
    obtain ⟨N, hN⟩ := nat_submonoid_cofinite_of_listGcd_one hS0 hSadd hG'_sub hG'_gcd
    let K : Language α := { w : List α | List.replicate (m * w.length) (default : α) ∈ L∗ }
    rw [mem_ufam_iff]
    right
    refine ⟨m, hm_pos, K, ?_, hS0, ?_⟩
    · have hsub : Set.Subset ((Kᶜ : Language α) : Set (List α))
          ((fun n => List.replicate n (default : α)) '' Set.Iio N) := by
        intro w hw
        have hnot : ¬ List.replicate (m * w.length) (default : α) ∈ L∗ := hw
        have hlt : w.length < N := by
          by_contra hge
          exact hnot (hN w.length (by omega))
        exact ⟨w.length, hlt, (unary_eq_replicate w).symm⟩
      exact ((Set.finite_Iio N).image _).subset hsub
    · ext w
      rw [mem_stretch]
      constructor
      · intro hw
        obtain ⟨n, hn⟩ := hm_dvd_L w hw
        refine ⟨n, by rw [unary_eq_replicate w, hn], ?_⟩
        change List.replicate (m * (List.replicate n (default : α)).length) default ∈ L∗
        rw [List.length_replicate, ← hn, ← unary_eq_replicate w]
        exact hw
      · rintro ⟨n, rfl, hK⟩
        change List.replicate (m * (List.replicate n (default : α)).length) default ∈ L∗ at hK
        rwa [List.length_replicate] at hK

/-! ### Theorem 13 (`main.tex:975-978`): `ℒ_{(∪, *, ∩)} = Γ_∪(𝓤)` on unary languages -/

private theorem ufam_inter_mem_ufam [Unique α] {U₁ U₂ : Language α}
    (h₁ : U₁ ∈ ufam α) (h₂ : U₂ ∈ ufam α) : U₁ ⊓ U₂ ∈ ufam α := by
  rw [mem_ufam_iff] at h₁ h₂ ⊢
  rcases h₁ with hfin₁ | ⟨m₁, hm₁, K₁, hK₁, hnil₁, rfl⟩
  · exact Or.inl (hfin₁.subset fun _ hw => hw.1)
  · rcases h₂ with hfin₂ | ⟨m₂, hm₂, K₂, hK₂, hnil₂, rfl⟩
    · exact Or.inl (hfin₂.subset fun _ hw => hw.2)
    · right
      let m := Nat.lcm m₁ m₂
      have hm1_dvd : m₁ ∣ m := Nat.dvd_lcm_left m₁ m₂
      have hm2_dvd : m₂ ∣ m := Nat.dvd_lcm_right m₁ m₂
      have hm_pos : 1 ≤ m := by
        have : m ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
        omega
      let q₁ := m / m₁
      let q₂ := m / m₂
      have hq1_mul : m₁ * q₁ = m := Nat.mul_div_cancel' hm1_dvd
      have hq2_mul : m₂ * q₂ = m := Nat.mul_div_cancel' hm2_dvd
      have hq1_pos : 1 ≤ q₁ := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hq1_mul; omega
      have hq2_pos : 1 ≤ q₂ := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hq2_mul; omega
      obtain ⟨N₁, hN₁⟩ := unary_cofinite_iff.mp hK₁
      obtain ⟨N₂, hN₂⟩ := unary_cofinite_iff.mp hK₂
      let K : Language α :=
        { w : List α | List.replicate (q₁ * w.length) default ∈ K₁ ∧
          List.replicate (q₂ * w.length) default ∈ K₂ }
      refine ⟨m, hm_pos, K, ?_, ⟨by simpa using hnil₁, by simpa using hnil₂⟩, ?_⟩
      · refine unary_cofinite_iff.mpr ⟨max N₁ N₂, fun n hn => ⟨?_, ?_⟩⟩
        · rw [List.length_replicate]
          exact hN₁ (q₁ * n) (by nlinarith [le_max_left N₁ N₂])
        · rw [List.length_replicate]
          exact hN₂ (q₂ * n) (by nlinarith [le_max_right N₁ N₂])
      · ext w
        rw [mem_stretch]
        constructor
        · rintro ⟨hw₁, hw₂⟩
          obtain ⟨n₁, hn₁, hK1⟩ := mem_stretch.mp hw₁
          obtain ⟨n₂, hn₂, hK2⟩ := mem_stretch.mp hw₂
          have hlen1 : w.length = m₁ * n₁ := by
            have := congrArg List.length hn₁; simpa using this
          have hlen2 : w.length = m₂ * n₂ := by
            have := congrArg List.length hn₂; simpa using this
          have hm_dvd : m ∣ w.length :=
            Nat.lcm_dvd ⟨n₁, hlen1⟩ ⟨n₂, hlen2⟩
          obtain ⟨n, hn⟩ := hm_dvd
          have hn1_eq : n₁ = q₁ * n := by
            have : m₁ * n₁ = m₁ * (q₁ * n) := by rw [← mul_assoc, hq1_mul, ← hn, hlen1]
            exact Nat.eq_of_mul_eq_mul_left (by omega) this
          have hn2_eq : n₂ = q₂ * n := by
            have : m₂ * n₂ = m₂ * (q₂ * n) := by rw [← mul_assoc, hq2_mul, ← hn, hlen2]
            exact Nat.eq_of_mul_eq_mul_left (by omega) this
          refine ⟨n, by rw [unary_eq_replicate w, hn], ?_⟩
          change List.replicate (q₁ * (List.replicate n (default : α)).length) default ∈ K₁ ∧
            List.replicate (q₂ * (List.replicate n (default : α)).length) default ∈ K₂
          rw [List.length_replicate, ← hn1_eq, ← hn2_eq]
          exact ⟨hK1, hK2⟩
        · rintro ⟨n, rfl, hKn⟩
          change List.replicate (q₁ * (List.replicate n (default : α)).length) default ∈ K₁ ∧
            List.replicate (q₂ * (List.replicate n (default : α)).length) default ∈ K₂ at hKn
          rw [List.length_replicate] at hKn
          refine ⟨mem_stretch.mpr ⟨q₁ * n, by rw [← mul_assoc, hq1_mul], hKn.1⟩,
            mem_stretch.mpr ⟨q₂ * n, by rw [← mul_assoc, hq2_mul], hKn.2⟩⟩

private theorem ufam_subset_unionStar [Unique α] {L : Language α} (hL : L ∈ ufam α) :
    L ∈ langClass α {Op.union, Op.star} := by
  rw [mem_ufam_iff] at hL
  rcases hL with hfin | ⟨m, hm, K, hK_cofin, hnil, rfl⟩
  · exact mem_langClass_of_finite hfin
  · obtain ⟨N₀, hN₀⟩ := unary_cofinite_iff.mp hK_cofin
    let N := max N₀ 1
    have hN_pos : 1 ≤ N := le_max_right N₀ 1
    have hN : ∀ q : ℕ, N ≤ q → List.replicate q (default : α) ∈ K :=
      fun q hq => hN₀ q (le_trans (le_max_left N₀ 1) hq)
    let F₀ : Language α := { w : List α | w ∈ stretch m K ∧ w.length < m * N }
    let B : Language α :=
      { w : List α | ∃ q : ℕ, N ≤ q ∧ q < 2 * N ∧ w = List.replicate (m * q) default }
    have hF₀_fin : Set.Finite (F₀ : Set (List α)) := by
      have hsub : Set.Subset (F₀ : Set (List α))
          ((fun n => List.replicate n (default : α)) '' Set.Iio (m * N)) := by
        intro w hw; exact ⟨w.length, hw.2, (unary_eq_replicate w).symm⟩
      exact ((Set.finite_Iio (m * N)).image _).subset hsub
    have hB_fin : Set.Finite (B : Set (List α)) := by
      have hsub : Set.Subset (B : Set (List α))
          ((fun q => List.replicate (m * q) (default : α)) '' Set.Iio (2 * N)) := by
        rintro _ ⟨q, _, hq2, rfl⟩; exact ⟨q, hq2, rfl⟩
      exact ((Set.finite_Iio (2 * N)).image _).subset hsub
    have hEq : stretch m K = F₀ + B∗ := by
      apply le_antisymm
      · intro w hw
        obtain ⟨q, rfl, hKq⟩ := mem_stretch.mp hw
        by_cases hlt : q < N
        · exact Or.inl ⟨hw, by
            rw [List.length_replicate]
            exact Nat.mul_lt_mul_of_pos_left hlt (by omega)⟩
        · right
          have hge : N ≤ q := by omega
          clear hlt hKq hw
          induction q using Nat.strong_induction_on with
          | _ r ih =>
            by_cases h2 : r < 2 * N
            · exact mem_kstar_of_mem ⟨r, hge, h2, rfl⟩
            · have hr1 : List.replicate (m * (r - N)) (default : α) ∈ B∗ :=
                ih (r - N) (by omega) (by omega)
              have hr2 : List.replicate (m * N) (default : α) ∈ B∗ :=
                mem_kstar_of_mem ⟨N, le_refl N, by omega, rfl⟩
              have hsplit : List.replicate (m * r) (default : α) =
                  List.replicate (m * (r - N)) default ++ List.replicate (m * N) default := by
                rw [← List.replicate_add, ← Nat.mul_add]
                congr 2; omega
              rw [hsplit]
              exact (kstar_eq_self_iff.mp (kstar_idem B)).2 _ hr1 _ hr2
      · intro w hw
        rcases hw with hw0 | hwB
        · exact hw0.1
        · obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hwB
          cases S with
          | nil =>
            rw [List.flatten_nil]
            exact mem_stretch.mpr ⟨0, by simp, hnil⟩
          | cons y ys =>
            have hsum : ∃ Q : ℕ, N ≤ Q ∧ (y :: ys).flatten = List.replicate (m * Q) default := by
              obtain ⟨qy, hqyN, _, hy_eq⟩ := hS y (List.mem_cons_self ..)
              have hys_sum : ∀ T : List (List α), (∀ z ∈ T, z ∈ B) →
                  ∃ Qs : ℕ, T.flatten = List.replicate (m * Qs) default := by
                intro T
                induction T with
                | nil => intro _; exact ⟨0, by simp⟩
                | cons z zs ihz =>
                  intro hT
                  obtain ⟨qz, _, _, hz_eq⟩ := hT z (List.mem_cons_self ..)
                  obtain ⟨Qzs, hQzs⟩ := ihz fun t ht => hT t (List.mem_cons_of_mem z ht)
                  exact ⟨qz + Qzs, by rw [List.flatten_cons, hz_eq, hQzs, ← List.replicate_add,
                    Nat.mul_add]⟩
              obtain ⟨Qs, hQs⟩ := hys_sum ys fun z hz => hS z (List.mem_cons_of_mem y hz)
              refine ⟨qy + Qs, by omega, ?_⟩
              rw [List.flatten_cons, hy_eq, hQs, ← List.replicate_add, Nat.mul_add]
            obtain ⟨Q, hQN, hQeq⟩ := hsum
            exact mem_stretch.mpr ⟨Q, hQeq, hN Q hQN⟩
    rw [hEq]
    exact mem_langClass_union (by simp) (mem_langClass_of_finite hF₀_fin)
      (mem_langClass_star (by simp) (mem_langClass_of_finite hB_fin))

/-- **Theorem 13 (`main.tex:975-978`)**: a unary language belongs to `ℒ_{(∪, *, ∩)}` if and only
if it belongs to `Γ_∪(𝓤)`. -/
theorem mem_unionStarInter_unary_iff [Unique α] {L : Language α} :
    L ∈ langClass α {Op.union, Op.star, Op.inter} ↔ L ∈ gammaUnionUfam α := by
  constructor
  · intro hL
    refine langClass_induction (P := fun K => K ∈ gammaUnionUfam α)
      (fun F hF => ⟨1, fun _ => F, fun _ => mem_ufam_iff.mpr (Or.inl hF), by
        ext w; simp only [Language.mem_iSup, Fin.exists_fin_one]⟩)
      (fun _ A B ihA ihB => by
        obtain ⟨k₁, U₁, hU₁, rfl⟩ := mem_gammaUnionUfam_iff.mp ihA
        obtain ⟨k₂, U₂, hU₂, rfl⟩ := mem_gammaUnionUfam_iff.mp ihB
        let U : Fin (k₁ + k₂) → Language α := Fin.addCases U₁ U₂
        refine ⟨k₁ + k₂, U, fun i => ?_, ?_⟩
        · refine Fin.addCases (motive := fun idx => U idx ∈ ufam α)
            (fun a => by simpa only [U, Fin.addCases_left] using hU₁ a)
            (fun b => by simpa only [U, Fin.addCases_right] using hU₂ b) i
        · ext w
          simp only [Language.mem_add, Language.mem_iSup]
          constructor
          · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
            · exact ⟨Fin.castAdd k₂ i, by simpa only [U, Fin.addCases_left] using hi⟩
            · exact ⟨Fin.natAdd k₁ j, by simpa only [U, Fin.addCases_right] using hj⟩
          · rintro ⟨i, hi⟩
            refine Fin.addCases
              (motive := fun idx => w ∈ U idx → (∃ a, w ∈ U₁ a) ∨ (∃ b, w ∈ U₂ b))
              (fun a ha => Or.inl ⟨a, by simpa only [U, Fin.addCases_left] using ha⟩)
              (fun b hb => Or.inr ⟨b, by simpa only [U, Fin.addCases_right] using hb⟩) i hi)
      (fun _ A B ihA ihB => by
        obtain ⟨k₁, U₁, hU₁, rfl⟩ := mem_gammaUnionUfam_iff.mp ihA
        obtain ⟨k₂, U₂, hU₂, rfl⟩ := mem_gammaUnionUfam_iff.mp ihB
        let e := Fintype.equivFin (Fin k₁ × Fin k₂)
        refine ⟨Fintype.card (Fin k₁ × Fin k₂),
          fun idx => U₁ (e.symm idx).1 ⊓ U₂ (e.symm idx).2,
          fun idx => ufam_inter_mem_ufam (hU₁ _) (hU₂ _), ?_⟩
        ext w
        simp only [Language.mem_iSup]
        change (w ∈ ⨆ i, U₁ i) ∧ (w ∈ ⨆ j, U₂ j) ↔ _
        simp only [Language.mem_iSup]
        constructor
        · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          refine ⟨e (i, j), ?_⟩
          rw [Equiv.symm_apply_apply]
          exact ⟨hi, hj⟩
        · rintro ⟨idx, h1, h2⟩
          exact ⟨⟨(e.symm idx).1, h1⟩, ⟨(e.symm idx).2, h2⟩⟩)
      (fun h => by simp at h)
      (fun h => by simp at h)
      (fun _ A _ => ⟨1, fun _ => A∗, fun _ => unary_kstar_mem_ufam A, by
        ext w; simp only [Language.mem_iSup, Fin.exists_fin_one]⟩)
      hL
  · intro hG
    obtain ⟨k, U, hU, rfl⟩ := mem_gammaUnionUfam_iff.mp hG
    clear hG
    induction k with
    | zero =>
      have h0 : (⨆ i : Fin 0, U i) = 0 := by
        ext w; simp only [Language.mem_iSup, IsEmpty.exists_iff, Language.notMem_zero]
      rw [h0]
      exact mem_langClass_of_finite Set.finite_empty
    | succ m ih =>
      have hsplit : (⨆ i : Fin (m + 1), U i) = U 0 + ⨆ j : Fin m, U j.succ := by
        ext w
        simp only [Language.mem_add, Language.mem_iSup, Fin.exists_fin_succ]
      rw [hsplit]
      exact mem_langClass_union (by simp)
        (langClass_mono (by intro x hx; simp at hx ⊢; tauto) (ufam_subset_unionStar (hU 0)))
        (ih (fun j => U j.succ) (fun j => hU j.succ))

/-! ### Theorems 14, 15, and 16 (`main.tex:984-1014`) -/

/-- **Theorem 14 (`main.tex:984-990`)**: for integers `1 ≤ x < y`, the unary language
`{ a^n | n ≡ x (mod y) } ∪ {λ}` does not belong to `ℒ_{(∪, *, ∩)}`. -/
theorem residue_union_empty_notMem_unionStarInter [Unique α] {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) :
    ({ w : List α | w.length % y = x ∨ w = [] } : Language α) ∉
      langClass α {Op.union, Op.star, Op.inter} := by
  let L : Language α := { w : List α | w.length % y = x ∨ w = [] }
  intro hL
  obtain ⟨k, U, hU, hEq⟩ := mem_gammaUnionUfam_iff.mp (mem_unionStarInter_unary_iff.mp hL)
  -- Some summand `U i` must be infinite (since `L` is infinite), hence `stretch m K`.
  have hinf_L : ¬ Set.Finite (L : Set (List α)) := by
    intro hfin
    have hinj : Function.Injective (fun n : ℕ => List.replicate (y * n + x) (default : α)) := by
      intro m n h
      have := congrArg List.length h
      simp only [List.length_replicate] at this
      have : y * m = y * n := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩
    dsimp only
    change (List.replicate (y * n + x) (default : α)).length % y = x ∨ _
    left
    rw [List.length_replicate, Nat.mul_add_mod, Nat.mod_eq_of_lt hxy]
  have hex_inf : ∃ i : Fin k, ¬ Set.Finite ((U i : Language α) : Set (List α)) := by
    by_contra hall
    push Not at hall
    apply hinf_L
    change Set.Finite (({ w : List α | w.length % y = x ∨ w = [] } : Language α) : Set (List α))
    rw [hEq]
    have hEqSet : ((⨆ i : Fin k, U i : Language α) : Set (List α)) =
        ⋃ i : Fin k, (U i : Set (List α)) := by
      ext w
      exact (Set.mem_iUnion.trans Language.mem_iSup.symm).symm
    rw [hEqSet]
    exact Set.finite_iUnion hall
  obtain ⟨i, hi_inf⟩ := hex_inf
  rcases mem_ufam_iff.mp (hU i) with hfin | ⟨m, hm, K, hK_cofin, _, hUi_eq⟩
  · exact hi_inf hfin
  · obtain ⟨N, hN⟩ := unary_cofinite_iff.mp hK_cofin
    let q := max N 1 * y
    have hy_pos : 1 ≤ y := by omega
    have hq_ge : N ≤ q := by dsimp only [q]; nlinarith [le_max_left N 1, le_max_right N 1]
    have hw_Ui : List.replicate (m * q) (default : α) ∈ U i := by
      rw [hUi_eq]
      exact mem_stretch.mpr ⟨q, rfl, hN q hq_ge⟩
    have hw_L : List.replicate (m * q) (default : α) ∈ L := by
      change List.replicate (m * q) (default : α) ∈
        ({ w : List α | w.length % y = x ∨ w = [] } : Language α)
      rw [hEq]
      exact Language.mem_iSup.mpr ⟨i, hw_Ui⟩
    rcases hw_L with hmod | hnil
    · change (List.replicate (m * q) (default : α)).length % y = x at hmod
      rw [List.length_replicate] at hmod
      have hdvd : y ∣ m * q := ⟨m * max N 1, by dsimp only [q]; ring⟩
      rw [Nat.mod_eq_zero_of_dvd hdvd] at hmod
      omega
    · have hlen := congrArg List.length hnil
      simp only [List.length_replicate, List.length_nil] at hlen
      have hq_pos : 1 ≤ q := by dsimp only [q]; nlinarith [le_max_right N 1]
      nlinarith

/-- **Theorem 15 (`main.tex:998-1001`)**: for unary languages,
`ℒ_{(∪, *, ∩)} ⊂ ℒ_{(∪, *, ᶜ)}`. -/
theorem unary_unionStarInter_ssubset_unionStarCompl [Unique α] :
    langClass α {Op.union, Op.star, Op.inter} ⊂
      langClass α {Op.union, Op.star, Op.compl} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq => ?_⟩
  · intro L hL
    refine langClass_induction
      (P := fun K => K ∈ langClass α {Op.union, Op.star, Op.compl})
      (fun _ hF => mem_langClass_of_finite hF)
      (fun _ _ _ ih₁ ih₂ => mem_langClass_union (by simp) ih₁ ih₂)
      (fun _ A B ihA ihB => by
        have hdm : A ⊓ B = (Aᶜ + Bᶜ)ᶜ := by
          ext w
          change (w ∈ A ∧ w ∈ B) ↔ w ∈ (Aᶜ + Bᶜ)ᶜ
          rw [mem_lang_compl, Language.mem_add, mem_lang_compl, mem_lang_compl]
          tauto
        rw [hdm]
        exact mem_langClass_compl (by simp)
          (mem_langClass_union (by simp)
            (mem_langClass_compl (by simp) ihA)
            (mem_langClass_compl (by simp) ihB)))
      (fun h => by simp at h)
      (fun h => by simp at h)
      (fun _ _ ih => mem_langClass_star (by simp) ih)
      hL
  · let L : Language α := { w : List α | w.length % 2 = 1 ∨ w = [] }
    have hL_eq : L = ({List.replicate 2 default}∗)ᶜ + 1 := by
      ext w
      rw [Language.mem_add, Language.mem_one]
      change (w.length % 2 = 1 ∨ w = []) ↔
        w ∈ (({List.replicate 2 default}∗)ᶜ : Language α) ∨ w = []
      refine or_congr_left ?_
      rw [mem_lang_compl]
      constructor
      · intro hodd hstar
        obtain ⟨S, hS_eq, hS_mem⟩ := Language.mem_kstar.mp hstar
        have hev : Even S.flatten.length := by
          clear hS_eq
          induction S with
          | nil => simp
          | cons y ys ih =>
            have hy' : y = List.replicate 2 default := hS_mem y (List.mem_cons_self ..)
            rw [List.flatten_cons, List.length_append, hy', List.length_replicate]
            exact even_two.add (ih fun z hz => hS_mem z (List.mem_cons_of_mem y hz))
        rw [← hS_eq] at hev
        obtain ⟨r, hr⟩ := hev
        omega
      · intro hnot
        by_contra heven
        have h2 : 2 ∣ w.length := by omega
        obtain ⟨k, hk⟩ := h2
        apply hnot
        rw [unary_eq_replicate w, hk, replicate_mul_eq_flatten_replicate]
        exact flatten_replicate_mem_kstar rfl k
    have hL_mem : L ∈ langClass α {Op.union, Op.star, Op.compl} := by
      rw [hL_eq]
      exact mem_langClass_union (by simp)
        (mem_langClass_compl (by simp)
          (mem_langClass_star (by simp) (singleton_mem_langClass _)))
        one_mem_langClass
    rw [← hEq] at hL_mem
    exact residue_union_empty_notMem_unionStarInter (x := 1) (y := 2) (by omega) (by omega) hL_mem

/-- DNF representation of `UKF` (`main.tex:1004-1008`): a unary language belongs to `UKF` iff it is
a finite union of finite intersections of languages from `𝓤 ∪ { Kᶜ | K ∈ 𝓤 }`. -/
theorem mem_ukf_iff_dnf [Unique α] {L : Language α} :
    Ukf α L ↔
      ∃ (k : ℕ) (l : Fin k → ℕ) (M : (i : Fin k) → Fin (l i) → Language α),
        (∀ i j, M i j ∈ ufam α ∨ (M i j)ᶜ ∈ ufam α) ∧
        L = ⨆ i : Fin k, ⨅ j : Fin (l i), M i j := by
  constructor
  · intro hL
    induction hL with
    | @of_ufam K hK =>
      refine ⟨1, fun _ => 1, fun _ _ => K, fun _ _ => Or.inl hK, ?_⟩
      ext w
      simp only [Language.mem_iSup, mem_lang_iInf, Fin.exists_fin_one, Fin.forall_fin_one]
    | @union L₁ L₂ _ _ ih₁ ih₂ =>
      obtain ⟨k₁, l₁, M₁, hM₁, rfl⟩ := ih₁
      obtain ⟨k₂, l₂, M₂, hM₂, rfl⟩ := ih₂
      let l : Fin (k₁ + k₂) → ℕ := fun i =>
        if h : i.1 < k₁ then l₁ ⟨i.1, h⟩ else l₂ ⟨i.1 - k₁, by omega⟩
      let M : (i : Fin (k₁ + k₂)) → Fin (l i) → Language α := fun i =>
        if h : i.1 < k₁ then
          fun j => M₁ ⟨i.1, h⟩ (Fin.cast (by simp [l, h]) j)
        else
          fun j => M₂ ⟨i.1 - k₁, by omega⟩ (Fin.cast (by simp [l, h]) j)
      refine ⟨k₁ + k₂, l, M, fun i j => ?_, ?_⟩
      · by_cases h : i.1 < k₁
        · simp only [M, h, ↓reduceDIte]; exact hM₁ _ _
        · simp only [M, h, ↓reduceDIte]; exact hM₂ _ _
      · ext w
        simp only [Language.mem_add, Language.mem_iSup, mem_lang_iInf]
        constructor
        · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
          · refine ⟨⟨i.1, by omega⟩, fun j => ?_⟩
            simp only [M, i.2, ↓reduceDIte]
            exact hi _
          · refine ⟨⟨k₁ + i.1, by omega⟩, fun j => ?_⟩
            have hnot : ¬ (k₁ + i.1 < k₁) := by omega
            simp only [M, hnot, ↓reduceDIte]
            have hidx : ∀ (i' : Fin k₂) (_ : i' = i) (j' : Fin (l₂ i')), w ∈ M₂ i' j' := by
              intro i' hii j'; subst hii; exact hi j'
            exact hidx ⟨k₁ + i.1 - k₁, by omega⟩ (Fin.ext (by simp)) _
        · rintro ⟨i, hi⟩
          by_cases h : i.1 < k₁
          · left
            refine ⟨⟨i.1, h⟩, fun j => ?_⟩
            have hj := hi (Fin.cast (by simp [l, h]) j)
            simp only [M, h, ↓reduceDIte] at hj
            have hcast : ∀ (e₁ : l₁ ⟨i.1, h⟩ = l i) (e₂ : l i = l₁ ⟨i.1, h⟩),
                Fin.cast e₂ (Fin.cast e₁ j) = j := fun _ _ => Fin.ext rfl
            exact hcast _ _ ▸ hj
          · right
            refine ⟨⟨i.1 - k₁, by omega⟩, fun j => ?_⟩
            have hj := hi (Fin.cast (by simp [l, h]) j)
            simp only [M, h, ↓reduceDIte] at hj
            have hcast : ∀ (e₁ : l₂ ⟨i.1 - k₁, by omega⟩ = l i)
                (e₂ : l i = l₂ ⟨i.1 - k₁, by omega⟩),
                Fin.cast e₂ (Fin.cast e₁ j) = j := fun _ _ => Fin.ext rfl
            exact hcast _ _ ▸ hj
    | @compl K _ ih =>
      obtain ⟨k, l, M, hM, rfl⟩ := ih
      let Choice := (i : Fin k) → Fin (l i)
      let e := Fintype.equivFin Choice
      refine ⟨Fintype.card Choice, fun _ => k, fun idx i => (M i ((e.symm idx) i))ᶜ,
        fun idx i => by
          rcases hM i ((e.symm idx) i) with h | h
          · exact Or.inr (by simpa only [compl_compl] using h)
          · exact Or.inl h, ?_⟩
      ext w
      rw [mem_lang_compl]
      simp only [Language.mem_iSup, mem_lang_iInf, mem_lang_compl]
      constructor
      · intro hnot
        push Not at hnot
        have hex : ∀ i : Fin k, ∃ j : Fin (l i), w ∉ M i j := hnot
        choose f hf using hex
        exact ⟨e f, fun i => by simpa only [Equiv.symm_apply_apply] using hf i⟩
      · rintro ⟨idx, hidx⟩ ⟨i, hi⟩
        exact hidx i (hi ((e.symm idx) i))
  · rintro ⟨k, l, M, hM, rfl⟩
    have hukf_iInf : ∀ (n : ℕ) (A : Fin n → Language α),
        (∀ j, Ukf α (A j)) → Ukf α (⨅ j, A j) := by
      intro n
      induction n with
      | zero =>
        intro A _
        have htop : (⨅ j : Fin 0, A j) = (0 : Language α)ᶜ := by
          ext w
          rw [mem_lang_iInf, mem_lang_compl]
          simp only [IsEmpty.forall_iff, Language.notMem_zero, not_false_eq_true]
        rw [htop]
        exact Ukf.compl (Ukf.of_ufam (mem_ufam_iff.mpr (Or.inl Set.finite_empty)))
      | succ m ih =>
        intro A hA
        have hsplit : (⨅ j : Fin (m + 1), A j) = ((A 0)ᶜ + (⨅ j : Fin m, A j.succ)ᶜ)ᶜ := by
          ext w
          rw [mem_lang_compl, Language.mem_add, mem_lang_compl, mem_lang_compl,
            mem_lang_iInf, mem_lang_iInf]
          simp only [Fin.forall_fin_succ]
          tauto
        rw [hsplit]
        exact Ukf.compl (Ukf.union (Ukf.compl (hA 0))
          (Ukf.compl (ih (fun j => A j.succ) (fun j => hA j.succ))))
    have hukf_iSup : ∀ (n : ℕ) (B : Fin n → Language α),
        (∀ i, Ukf α (B i)) → Ukf α (⨆ i, B i) := by
      intro n
      induction n with
      | zero =>
        intro B _
        have h0 : (⨆ i : Fin 0, B i) = 0 := by
          ext w; simp only [Language.mem_iSup, IsEmpty.exists_iff, Language.notMem_zero]
        rw [h0]
        exact Ukf.of_ufam (mem_ufam_iff.mpr (Or.inl Set.finite_empty))
      | succ m ih =>
        intro B hB
        have hsplit : (⨆ i : Fin (m + 1), B i) = B 0 + ⨆ i : Fin m, B i.succ := by
          ext w; simp only [Language.mem_add, Language.mem_iSup, Fin.exists_fin_succ]
        rw [hsplit]
        exact Ukf.union (hB 0) (ih (fun i => B i.succ) (fun i => hB i.succ))
    refine hukf_iSup k (fun i => ⨅ j : Fin (l i), M i j) fun i => hukf_iInf (l i) (M i) fun j => ?_
    rcases hM i j with h | h
    · exact Ukf.of_ufam h
    · have hcc : M i j = ((M i j)ᶜ)ᶜ := (compl_compl _).symm
      rw [hcc]
      exact Ukf.compl (Ukf.of_ufam h)

/-- **Theorem 16 (`main.tex:1012-1014`)**: a unary language belongs to
`ℒ_{(∪, *, ᶜ)}` if and only if it belongs to `UKF` (the Boolean closure of `𝓤`). -/
theorem mem_unionStarCompl_unary_iff [Unique α] {L : Language α} :
    L ∈ langClass α {Op.union, Op.star, Op.compl} ↔ Ukf α L := by
  constructor
  · intro hL
    refine langClass_induction (P := fun K => Ukf α K)
      (fun _ hF => Ukf.of_ufam (mem_ufam_iff.mpr (Or.inl hF)))
      (fun _ _ _ ih₁ ih₂ => Ukf.union ih₁ ih₂)
      (fun h => by simp at h)
      (fun _ _ ih => Ukf.compl ih)
      (fun h => by simp at h)
      (fun _ A _ => Ukf.of_ufam (unary_kstar_mem_ufam A))
      hL
  · intro hU
    induction hU with
    | of_ufam h =>
      exact langClass_mono (by intro x hx; simp at hx ⊢; tauto) (ufam_subset_unionStar h)
    | union _ _ ih₁ ih₂ => exact mem_langClass_union (by simp) ih₁ ih₂
    | compl _ ih => exact mem_langClass_compl (by simp) ih

end

end Papers.arxiv_2608_24244
