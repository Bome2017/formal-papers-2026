module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2604_15042.Parameters
public import Papers.arxiv_2604_15042.SieveMeasure

import PaperLib.Analysis.Calculus.GevreyBump.FourierDecay
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Multinomial
import Papers.arxiv_2604_15042.MomentBounds
import Papers.arxiv_2604_15042.SieveAsymptotics
import Papers.arxiv_2604_15042.StirlingMoments

/-!
# Prime-Power High-Moment Bounds and Unified `lem:moment_medium_large`

This module proves the prime-power multiplicity indicator identities, the uniform high-moment
bound `(4.10)` (`\eqref{eqn:moment_power_primes_medium}`) for prime powers $p^j \mid n \pm k$ with
$j \ge 2$ and $w(x) < p \le T(x, A, k)$, and the unified Lemma `\label{lem:moment_medium_large}`
in Section 4 of `main__1_.tex` (v3).

## Main declarations

- `Papers.arxiv_2604_15042.factorization_sub_one_eq_tsum_dvd`: identity
  `m.factorization p - 1 = ∑'_{j ≥ 2} 1_{p^j ∣ m}` for `m ≥ 1` and prime `p`.
- `Papers.arxiv_2604_15042.factorization_sub_one_eq_sum_Icc_dvd`: truncated identity
  `m.factorization p - 1 = ∑_{2 ≤ j ≤ ⌊log (3 * x) / log w⌋₊} 1_{p^j ∣ m}` for `1 ≤ m ≤ 3 * x`
  and prime `p > w(x) ≥ 2`.
- `Papers.arxiv_2604_15042.eventually_moment_power_primes_medium_le`: uniform $s_3$-th moment
  bound $\le (D_3 s_3)^{s_3}$ with absolute constant $D_3 \ge 1$
  (`\eqref{eqn:moment_power_primes_medium}`).
- `Papers.arxiv_2604_15042.eventually_moment_medium_large`: unified statement of Lemma
  `\label{lem:moment_medium_large}` for $A \ge A_0$, both signs `σ : Bool`, and all admissible
  $k, s_1, s_2, s_3, \mathcal{P}, h$.

## Source correspondence

- `main__1_.tex` (v3), Lemma `\label{lem:moment_medium_large}`:
  `Papers.arxiv_2604_15042.eventually_moment_power_primes_medium_le` and
  `Papers.arxiv_2604_15042.eventually_moment_medium_large`.
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

open Gevrey

/-! ### 1. Prime-Power Factorization Indicator Identities -/

section FactorizationIdentities

private lemma sum_Icc_two_const_one (v : ℕ) :
    ∑ _j ∈ Finset.Icc 2 v, (1 : ℝ) = ((v - 1 : ℕ) : ℝ) := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  exact_mod_cast (by omega : v + 1 - 2 = v - 1)

/-- For `1 ≤ m` and prime `p`, the excess multiplicity `m.factorization p - 1` equals the
infinite indicator sum `∑'_{j ≥ 2} 1_{p^j ∣ m}`. -/
theorem factorization_sub_one_eq_tsum_dvd {m p : ℕ} (hm1 : 1 ≤ m) (hp : p.Prime) :
    ((m.factorization p - 1 : ℕ) : ℝ) =
      ∑' j : ℕ, if 2 ≤ j ∧ p ^ j ∣ m then (1 : ℝ) else 0 := by
  let v : ℕ := m.factorization p
  have hm_ne : m ≠ 0 := by omega
  have hsupp : ∀ j : ℕ, j ∉ Finset.Icc 2 v →
      (if 2 ≤ j ∧ p ^ j ∣ m then (1 : ℝ) else 0) = 0 := fun j hj ↦ by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    refine ite_eq_right fun ⟨hj2, hjdvd⟩ ↦ ?_
    rcases hj with hjlt | hvlt
    · omega
    · exact absurd ((hp.pow_dvd_iff_le_factorization hm_ne).mp hjdvd) (not_le_of_gt hvlt)
  rw [tsum_eq_sum hsupp]
  calc ((v - 1 : ℕ) : ℝ)
      = ∑ _j ∈ Finset.Icc 2 v, (1 : ℝ) := (sum_Icc_two_const_one v).symm
    _ = ∑ j ∈ Finset.Icc 2 v, if 2 ≤ j ∧ p ^ j ∣ m then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rcases Finset.mem_Icc.mp hj with ⟨hj2, hjv⟩
        exact (ite_eq_left ⟨hj2, (hp.pow_dvd_iff_le_factorization hm_ne).mpr hjv⟩).symm

/-- For `1 ≤ x`, `2 ≤ wParam x`, `1 ≤ m ≤ 3 * x`, and prime `p > wParam x`, the excess
multiplicity `m.factorization p - 1` equals
`∑_{2 ≤ j ≤ ⌊log (3 * x) / log (wParam x)⌋₊} 1_{p^j ∣ m}`. -/
theorem factorization_sub_one_eq_sum_Icc_dvd {x : ℝ} {m p : ℕ} (hx : 1 ≤ x)
    (hw : 2 ≤ wParam x) (hm1 : 1 ≤ m) (hm3x : (m : ℝ) ≤ 3 * x) (hp : p.Prime)
    (hpw : wParam x < (p : ℝ)) :
    ((m.factorization p - 1 : ℕ) : ℝ) =
      ∑ j ∈ Finset.Icc 2 ⌊Real.log (3 * x) / Real.log (wParam x)⌋₊,
        if p ^ j ∣ m then (1 : ℝ) else 0 := by
  let v : ℕ := m.factorization p
  let J : ℕ := ⌊Real.log (3 * x) / Real.log (wParam x)⌋₊
  have hm_ne : m ≠ 0 := by omega
  have hvJ : v ≤ J := by
    have hpv_dvd : p ^ v ∣ m := Nat.ordProj_dvd m p
    have hpv_le : (p : ℝ) ^ v ≤ 3 * x := by
      have h1 : (p ^ v : ℕ) ≤ m := Nat.le_of_dvd hm1 hpv_dvd
      have h2 : (p : ℝ) ^ v ≤ (m : ℝ) := by exact_mod_cast h1
      exact h2.trans hm3x
    have hwv_le : (wParam x) ^ v ≤ 3 * x :=
      (pow_le_pow_left₀ (by linarith) hpw.le v).trans hpv_le
    have hw_pos : 0 < wParam x := by linarith
    have hwv_pos : 0 < (wParam x) ^ v := pow_pos hw_pos v
    have hlog_le : (v : ℝ) * Real.log (wParam x) ≤ Real.log (3 * x) := by
      have h := Real.log_le_log hwv_pos hwv_le
      rwa [Real.log_pow] at h
    have hlogw_pos : 0 < Real.log (wParam x) := Real.log_pos (by linarith)
    have hlog3x_nn : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
    exact (Nat.le_floor_iff (div_nonneg hlog3x_nn hlogw_pos.le)).mpr
      ((le_div_iff₀ hlogw_pos).mpr hlog_le)
  have hsub : Finset.Icc 2 v ⊆ Finset.Icc 2 J :=
    Finset.Icc_subset_Icc_right hvJ
  have hzero : ∀ j ∈ Finset.Icc 2 J, j ∉ Finset.Icc 2 v →
      (if p ^ j ∣ m then (1 : ℝ) else 0) = 0 := fun j hj hnot ↦ by
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
    refine ite_eq_right fun hdvd ↦ ?_
    rcases hnot with hlt | hgt
    · omega
    · exact absurd ((hp.pow_dvd_iff_le_factorization hm_ne).mp hdvd) (not_le_of_gt hgt)
  calc ((v - 1 : ℕ) : ℝ)
      = ∑ _j ∈ Finset.Icc 2 v, (1 : ℝ) := (sum_Icc_two_const_one v).symm
    _ = ∑ j ∈ Finset.Icc 2 v, if p ^ j ∣ m then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact (ite_eq_left ((hp.pow_dvd_iff_le_factorization hm_ne).mpr
          (Finset.mem_Icc.mp hj).2)).symm
    _ = ∑ j ∈ Finset.Icc 2 J, if p ^ j ∣ m then (1 : ℝ) else 0 :=
        Finset.sum_subset hsub hzero

end FactorizationIdentities

/-! ### 2. Combinatorial, Series, and Sieve Helpers -/

section PowerMomentHelpers

private lemma integral_indicator_dvd_eq_measureReal {σ : Bool} {x A : ℝ}
    (hm_pos : 0 < sieveMass σ x A) (kStar d : ℕ) :
    ∫ n, (if d ∣ signedShift σ n kStar then (1 : ℝ) else 0) ∂(sieveMeasure σ x A) =
      (sieveMeasure σ x A).real {n : ℕ | d ∣ signedShift σ n kStar} := by
  rw [integral_sieveMeasure hm_pos, sieveMeasure_real_dvd_eq hm_pos, sieveSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> simp

private lemma integral_finset_sum_sieveMeasure {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (σ : Bool) (x A : ℝ) :
    ∫ n, (∑ a ∈ s, f a n) ∂(sieveMeasure σ x A) =
      ∑ a ∈ s, ∫ n, f a n ∂(sieveMeasure σ x A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (integrable_sieveMeasure _ σ x A) (integrable_sieveMeasure _ σ x A), ih]

private lemma squarefree_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha : a.Prime := hP a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp ↦
        (Nat.coprime_primes ha (hs p hp)).mpr fun h ↦ has (h ▸ hp)
    rw [Finset.prod_insert has]
    exact (Nat.squarefree_mul hcop).mpr ⟨ha.squarefree, ih hs⟩

private lemma primeFactors_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).primeFactors = P := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha : a.Prime := hP a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have hs_ne : (∏ p ∈ s, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hs p hp).ne_zero
    rw [Finset.prod_insert has, Nat.primeFactors_mul ha.ne_zero hs_ne, ha.primeFactors, ih hs]
    ext q; simp

private lemma card_filter_injective_piFinset (S : Finset ℕ) (r : ℕ) :
    ((Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective).card =
      S.card.descFactorial r := by
  classical
  have hbij :
      ((Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective).card =
        (Finset.univ : Finset (Fin r ↪ S)).card := by
    refine Finset.card_bij
      (fun pvec hp ↦
        ⟨fun i ↦ ⟨pvec i, Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1 i⟩,
          fun i j h ↦ (Finset.mem_filter.mp hp).2 (congrArg Subtype.val h)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ _ p₂ _ h ↦ funext fun i ↦
        congrArg Subtype.val (DFunLike.congr_fun h i))
      (fun f _ ↦ ⟨fun i ↦ (f i).1,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ (f i).2,
          fun i j h ↦ f.injective (Subtype.ext h)⟩,
        by ext i; rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]

private lemma sum_comp_multinomial_descFactorial_eq (m s : ℕ) (hs : 1 ≤ s) :
    ∑ r ∈ Finset.Icc 1 s,
        ((r.factorial : ℝ)⁻¹ *
          ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s).filter
              (fun b ↦ ∑ i : Fin r, b i = s),
            ((s.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ))) *
          (m.descFactorial r : ℝ) =
      (m : ℝ) ^ s := by
  classical
  let A : Finset (ℕ → ℕ) := Finset.piAntidiag (Finset.range m) s
  let supp : (ℕ → ℕ) → Finset ℕ := fun k ↦ (Finset.range m).filter (fun j ↦ k j ≠ 0)
  let U : Finset (Finset ℕ) :=
    (Finset.range m).powerset.filter (fun T ↦ 1 ≤ T.card ∧ T.card ≤ s)
  have hmaps_U : ∀ k ∈ A, supp k ∈ U := fun k hk ↦ by
    have hanti := Finset.mem_piAntidiag.mp hk
    have hsub : supp k ⊆ Finset.range m := Finset.filter_subset _ _
    have hcard_pos : 1 ≤ (supp k).card := by
      by_contra! h0
      have hemp : supp k = ∅ := Finset.card_eq_zero.mp (by omega)
      have hsum0 : ∑ j ∈ Finset.range m, k j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        by_contra hne
        exact Finset.notMem_empty j (hemp ▸ Finset.mem_filter.mpr ⟨hj, hne⟩)
      have hsum_s : ∑ j ∈ Finset.range m, k j = s := hanti.1
      omega
    have hcard_le : (supp k).card ≤ s := by
      calc (supp k).card
          = ∑ _j ∈ supp k, 1 := by simp
        _ ≤ ∑ j ∈ supp k, k j :=
            Finset.sum_le_sum fun j hj ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j ∈ Finset.range m, k j := Finset.sum_le_sum_of_subset hsub
        _ = s := hanti.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcard_pos, hcard_le⟩
  have hmaps_Icc : ∀ T ∈ U, T.card ∈ Finset.Icc 1 s := fun T hT ↦
    Finset.mem_Icc.mpr (Finset.mem_filter.mp hT).2
  have hpow_eq : (m : ℝ) ^ s = ∑ k ∈ A, (Nat.multinomial (Finset.range m) k : ℝ) := by
    have hsp := Finset.sum_pow_eq_sum_piAntidiag (Finset.range m) (fun _ ↦ (1 : ℝ)) s
    simpa [A, nsmul_eq_mul] using hsp
  have hfib_T : ∀ r ∈ Finset.Icc 1 s, ∀ T ∈ U.filter (fun T ↦ T.card = r),
      ∑ k ∈ A.filter (fun k ↦ supp k = T), (Nat.multinomial (Finset.range m) k : ℝ) =
        ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s).filter
            (fun b ↦ ∑ i : Fin r, b i = s),
          ((s.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) := by
    intro r _ T hT
    have hTsub : T ⊆ Finset.range m :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
    have hTcard : T.card = r := (Finset.mem_filter.mp hT).2
    let e : Fin r ≃ T := (T.equivFinOfCardEq hTcard).symm
    refine Finset.sum_bij (fun k _ i ↦ k (e i).1) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkA, hsuppT⟩
      have hk_sum : ∑ j ∈ Finset.range m, k j = s := (Finset.mem_piAntidiag.mp hkA).1
      have hsub_sum : ∑ i : Fin r, k (e i).1 = s := by
        rw [Fintype.sum_equiv e _ (fun x : T ↦ k x.1) (fun _ ↦ rfl),
          Finset.sum_coe_sort T k, ← hk_sum]
        refine Finset.sum_subset hTsub fun j hj hjT ↦ ?_
        by_contra hne
        exact hjT (hsuppT ▸ Finset.mem_filter.mpr ⟨hj, hne⟩)
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        hsub_sum⟩
      · have he_mem : (e i).1 ∈ supp k := hsuppT.symm ▸ (e i).2
        exact Nat.pos_of_ne_zero (Finset.mem_filter.mp he_mem).2
      · rw [← hk_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hTsub (e i).2)
    · intro k₁ hk₁ k₂ hk₂ heq
      rcases Finset.mem_filter.mp hk₁ with ⟨hk₁A, hsupp₁⟩
      rcases Finset.mem_filter.mp hk₂ with ⟨hk₂A, hsupp₂⟩
      ext j
      by_cases hjT : j ∈ T
      · have he_val := congrFun heq (e.symm ⟨j, hjT⟩)
        simpa using he_val
      · have hj₁ : k₁ j = 0 := by
          by_cases hjm : j ∈ Finset.range m
          · by_contra hne
            exact hjT (hsupp₁ ▸ Finset.mem_filter.mpr ⟨hjm, hne⟩)
          · by_contra hne
            exact hjm ((Finset.mem_piAntidiag.mp hk₁A).2 j hne)
        have hj₂ : k₂ j = 0 := by
          by_cases hjm : j ∈ Finset.range m
          · by_contra hne
            exact hjT (hsupp₂ ▸ Finset.mem_filter.mpr ⟨hjm, hne⟩)
          · by_contra hne
            exact hjm ((Finset.mem_piAntidiag.mp hk₂A).2 j hne)
        rw [hj₁, hj₂]
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hb_pi, hb_sum⟩
      let k : ℕ → ℕ := fun j ↦ if hj : j ∈ T then b (e.symm ⟨j, hj⟩) else 0
      have hk_out : ∀ j : ℕ, k j ≠ 0 → j ∈ Finset.range m := fun j hne ↦ by
        by_contra hj
        have hjT : j ∉ T := fun h ↦ hj (hTsub h)
        exact hne (dite_eq_right hjT)
      have hk_sum : ∑ j ∈ Finset.range m, k j = s := by
        rw [← Finset.sum_subset hTsub (fun j _ hjT ↦ dite_eq_right hjT),
          ← Finset.sum_coe_sort T k,
          ← Fintype.sum_equiv e (fun i ↦ k (e i).1) (fun x : T ↦ k x.1) (fun _ ↦ rfl)]
        calc ∑ i : Fin r, k (e i).1
            = ∑ i : Fin r, b i := Finset.sum_congr rfl fun i _ ↦ by
                dsimp only [k]; rw [dite_eq_left (e i).2]; simp
          _ = s := hb_sum
      have hsupp_k : supp k = T := by
        ext j
        simp only [supp, Finset.mem_filter]
        constructor
        · rintro ⟨_, hne⟩
          by_contra hjT
          exact hne (dite_eq_right hjT)
        · intro hjT
          have hb1 := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb_pi (e.symm ⟨j, hjT⟩))).1
          refine ⟨hTsub hjT, ?_⟩
          dsimp only [k]
          rw [dite_eq_left hjT]
          omega
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨hk_sum, hk_out⟩, hsupp_k⟩,
        funext fun i ↦ ?_⟩
      dsimp only [k]; rw [dite_eq_left (e i).2]; simp
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkA, hsuppT⟩
      have hk_sum : ∑ j ∈ Finset.range m, k j = s := (Finset.mem_piAntidiag.mp hkA).1
      have hprod_fac :
          ∏ j ∈ Finset.range m, (k j).factorial = ∏ i : Fin r, (k (e i).1).factorial := by
        rw [← Finset.prod_subset hTsub (fun j hj hjT ↦ by
            have h0 : k j = 0 := by
              by_contra hne
              exact hjT (hsuppT ▸ Finset.mem_filter.mpr ⟨hj, hne⟩)
            rw [h0, Nat.factorial_zero]),
          ← Finset.prod_coe_sort T (fun j ↦ (k j).factorial)]
        exact (Fintype.prod_equiv e _ (fun x : T ↦ (k x.1).factorial) (fun _ ↦ rfl)).symm
      have hspec : (∏ i : Fin r, ((k (e i).1).factorial : ℝ)) *
          (Nat.multinomial (Finset.range m) k : ℝ) = (s.factorial : ℝ) := by
        have hnat := Nat.multinomial_spec (Finset.range m) k
        rw [hprod_fac, hk_sum] at hnat
        exact_mod_cast hnat
      have hfac_ne : (∏ i : Fin r, ((k (e i).1).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
          exact_mod_cast Nat.factorial_ne_zero (k (e i).1)
      exact (eq_div_iff_mul_eq hfac_ne).mpr (by linarith)
  have hfilt_eq : ∀ r ∈ Finset.Icc 1 s,
      U.filter (fun T ↦ T.card = r) = (Finset.range m).powersetCard r := fun r hr ↦ by
    ext T
    simp only [U, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    have hrI := Finset.mem_Icc.mp hr
    exact ⟨fun ⟨⟨hsub, _⟩, hcard⟩ ↦ ⟨hsub, hcard⟩,
      fun ⟨hsub, hcard⟩ ↦ ⟨⟨hsub, hcard ▸ hrI.1, hcard ▸ hrI.2⟩, hcard⟩⟩
  rw [hpow_eq, ← Finset.sum_fiberwise_of_maps_to hmaps_U,
    ← Finset.sum_fiberwise_of_maps_to hmaps_Icc]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hinner := Finset.sum_congr rfl (hfib_T r hr)
  rw [hinner, Finset.sum_const, hfilt_eq r hr, Finset.card_powersetCard, Finset.card_range,
    nsmul_eq_mul]
  have hr_fac_ne : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hdesc : (m.descFactorial r : ℝ) = (r.factorial : ℝ) * (m.choose r : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m r
  rw [hdesc]
  field_simp [hr_fac_ne]

private lemma sum_inv_sq_Icc_gt_le {a : ℕ} (ha : 1 ≤ a) (N : ℕ) :
    ∑ m ∈ Finset.Icc (a + 1) N, ((m : ℝ) ^ 2)⁻¹ ≤ (a : ℝ)⁻¹ := by
  by_cases hN : a ≤ N
  · have htele : ∀ M : ℕ, a ≤ M →
        ∑ m ∈ Finset.Icc (a + 1) M, ((m : ℝ) ^ 2)⁻¹ ≤ (a : ℝ)⁻¹ - (M : ℝ)⁻¹ := fun M hM ↦ by
      induction M, hM using Nat.le_induction with
      | base =>
        have hemp : Finset.Icc (a + 1) a = ∅ := by
          ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty, sub_self]
      | succ r hr ihr =>
        have hsplit : Finset.Icc (a + 1) (r + 1) = insert (r + 1) (Finset.Icc (a + 1) r) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
        have hineq : (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (r : ℝ)⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast
          rw [inv_sub_inv hr_pos.ne' hr1_pos.ne', inv_eq_one_div,
            div_le_div_iff₀ (sq_pos_of_pos hr1_pos) (mul_pos hr_pos hr1_pos)]
          nlinarith
        linarith
    have h1 := htele N hN
    have hpos : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    linarith
  · have hemp : Finset.Icc (a + 1) N = ∅ := by
      ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity

private lemma sum_Icc_one_pow_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, t ^ j ≤ 2 * t := by
  have hmul : (1 - t) * ∑ j ∈ Finset.Icc 1 N, t ^ j = t - t ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), mul_add, ih]
      ring
  have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 N, t ^ j := Finset.sum_nonneg fun _ _ ↦ pow_nonneg ht0 _
  have hpow_nn : 0 ≤ t ^ (N + 1) := pow_nonneg ht0 _
  nlinarith

private lemma hasSum_pow_succ_div_factorial_succ {c : ℝ} (hc : 0 ≤ c) :
    HasSum (fun m : ℕ ↦ c ^ (m + 1) / ((m + 1).factorial : ℝ)) (Real.exp c - 1) := by
  have hexp : HasSum (fun q : ℕ ↦ c ^ q / (q.factorial : ℝ)) (Real.exp c) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) c
  have hf_nn : ∀ q : ℕ, 0 ≤ c ^ q / (q.factorial : ℝ) := fun q ↦ by positivity
  have htend := (hasSum_iff_tendsto_nat_of_nonneg hf_nn (Real.exp c)).mp hexp
  have htend1 := (htend.comp (tendsto_add_atTop_nat 1)).sub_const (1 : ℝ)
  have htend_eq :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, c ^ (m + 1) / ((m + 1).factorial : ℝ))
        atTop (𝓝 (Real.exp c - 1)) := by
    refine htend1.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    rw [Finset.sum_range_succ']
    norm_num
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ by positivity) (Real.exp c - 1)).mpr htend_eq

private lemma medium_power_error_le_one {x A : ℝ} (hx3 : 3 ≤ x) (hw14 : Real.exp 14 ≤ wParam x)
    (hA : 1 ≤ A) {kStar s₃ J : ℕ} (hk2 : 2 ≤ kStar) (hs1 : 1 ≤ s₃)
    (hs_le : (s₃ : ℝ) ≤ A * Real.log kStar)
    (hJ_eq : J = ⌊Real.log (3 * x) / Real.log (wParam x)⌋₊)
    {S : Finset ℕ} (hS_ne : S.Nonempty)
    (hS_sub : S ⊆ Finset.Icc 1 ⌊TParam x A kStar⌋₊)
    (hS_gt : ∀ p ∈ S, wParam x < (p : ℝ)) :
    (∑ r ∈ Finset.Icc 1 s₃,
      ((r.factorial : ℝ)⁻¹ *
        ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
            (fun b ↦ ∑ i : Fin r, b i = s₃),
          ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
            ∑ _pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
              ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
                (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ)))) ≤ 1 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hT_nn : 0 ≤ TParam x A kStar := (TParam_pos hx0 kStar).le
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog3x : Real.log (3 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith [Real.log_le_log (by norm_num) hx3]
  have hw_pos : 0 < wParam x := (Real.exp_pos 14).trans_le hw14
  have hlogw_ge14 : (14 : ℝ) ≤ Real.log (wParam x) := (Real.le_log_iff_exp_le hw_pos).mpr hw14
  obtain ⟨p₀, hp₀⟩ := hS_ne
  have hp₀_gt : wParam x < (p₀ : ℝ) := hS_gt p₀ hp₀
  have hp₀_T : (p₀ : ℝ) ≤ TParam x A kStar :=
    (Nat.le_floor_iff hT_nn).mp (Finset.mem_Icc.mp (hS_sub hp₀)).2
  have hw_lt_T : wParam x < TParam x A kStar := hp₀_gt.trans_le hp₀_T
  have hJ_le_T : (J : ℝ) ≤ TParam x A kStar := by
    have hlog3x_nn : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
    have hJ_le_div : (J : ℝ) ≤ Real.log (3 * x) / Real.log (wParam x) := by
      rw [hJ_eq]
      exact Nat.floor_le (div_nonneg hlog3x_nn (by linarith))
    have hdiv_le : Real.log (3 * x) / Real.log (wParam x) ≤ wParam x := by
      calc Real.log (3 * x) / Real.log (wParam x)
          ≤ (2 * Real.log x) / 14 := div_le_div₀ (by linarith) hlog3x (by norm_num) hlogw_ge14
        _ ≤ (3 / 20 : ℝ) * Real.log x := by linarith
        _ = wParam x := (wParam_def x).symm
    exact hJ_le_div.trans (hdiv_le.trans hw_lt_T.le)
  have hS_le_T : (S.card : ℝ) ≤ TParam x A kStar := by
    have hc : S.card ≤ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).card := Finset.card_le_card hS_sub
    rw [Nat.card_Icc] at hc
    exact (Nat.cast_le.mpr (hc.trans (by omega))).trans (Nat.floor_le hT_nn)
  have hj_prod_le : ∀ (r : ℕ), 1 ≤ r → r ≤ s₃ →
      ∀ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
          (fun b ↦ ∑ i : Fin r, b i = s₃),
        ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
          (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) ≤ (J : ℝ) ^ (2 * s₃) := by
    intro r hr1 hrs b hb
    have hterm : ∀ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
        (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) ≤ (J : ℝ) ^ s₃ := fun jvec hjvec ↦ by
      calc ∏ i : Fin r, ((jvec i : ℝ) ^ (b i))
          ≤ ∏ i : Fin r, ((J : ℝ) ^ (b i)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
              pow_le_pow_left₀ (Nat.cast_nonneg _)
                (Nat.cast_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hjvec i)).2) _
        _ = (J : ℝ) ^ (∑ i : Fin r, b i) := (Finset.prod_pow_eq_pow_sum _ _ _).trans rfl
        _ = (J : ℝ) ^ s₃ := by rw [(Finset.mem_filter.mp hb).2]
    have hcard : (Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J)).card ≤ J ^ r := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.card_Icc]
      exact Nat.pow_le_pow_left (by omega) r
    have hpow_le : (J : ℝ) ^ s₃ * (J : ℝ) ^ r ≤ (J : ℝ) ^ (2 * s₃) := by
      rcases Nat.eq_zero_or_pos J with rfl | hJ_pos
      · have hs_ne : s₃ ≠ 0 := by omega
        have hr_ne : r ≠ 0 := by omega
        have h2s_ne : 2 * s₃ ≠ 0 := by omega
        simp [hs_ne, hr_ne, h2s_ne]
      · have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_pos
        calc (J : ℝ) ^ s₃ * (J : ℝ) ^ r
            ≤ (J : ℝ) ^ s₃ * (J : ℝ) ^ s₃ :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 hrs) (by positivity)
          _ = (J : ℝ) ^ (2 * s₃) := by rw [← pow_add, two_mul]
    calc ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
            (∏ i : Fin r, ((jvec i : ℝ) ^ (b i)))
        ≤ ∑ _jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J), (J : ℝ) ^ s₃ :=
          Finset.sum_le_sum hterm
      _ = ((Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J)).card : ℝ) * (J : ℝ) ^ s₃ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (J : ℝ) ^ r * (J : ℝ) ^ s₃ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (J : ℝ) ^ s₃ * (J : ℝ) ^ r := mul_comm _ _
      _ ≤ (J : ℝ) ^ (2 * s₃) := hpow_le
  have hsum_step :
      (∑ r ∈ Finset.Icc 1 s₃,
        ((r.factorial : ℝ)⁻¹ *
          ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
              (fun b ↦ ∑ i : Fin r, b i = s₃),
            ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
              ∑ _pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
                ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
                  (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ)))) ≤
        (S.card : ℝ) ^ s₃ * ((J : ℝ) ^ (2 * s₃) * x ^ (-(3 / 10 : ℝ))) := by
    have hrew : ∀ r ∈ Finset.Icc 1 s₃,
        ((r.factorial : ℝ)⁻¹ *
          ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
              (fun b ↦ ∑ i : Fin r, b i = s₃),
            ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
              ∑ _pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
                ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
                  (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ))) ≤
          ((r.factorial : ℝ)⁻¹ *
            ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
                (fun b ↦ ∑ i : Fin r, b i = s₃),
              ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ))) *
            (S.card.descFactorial r : ℝ) * ((J : ℝ) ^ (2 * s₃) * x ^ (-(3 / 10 : ℝ))) := by
      intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrs⟩
      have hb_le : ∀ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
            (fun b ↦ ∑ i : Fin r, b i = s₃),
          ∑ _pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
            ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
              (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ)) ≤
            (S.card.descFactorial r : ℝ) * ((J : ℝ) ^ (2 * s₃) * x ^ (-(3 / 10 : ℝ))) := by
        intro b hb
        have h1 :
            ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
                (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ)) ≤
              (J : ℝ) ^ (2 * s₃) * x ^ (-(3 / 10 : ℝ)) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hj_prod_le r hr1 hrs b hb) (by positivity)
        calc ∑ _pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
                ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
                  (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ))
            ≤ ∑ _pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
                ((J : ℝ) ^ (2 * s₃) * x ^ (-(3 / 10 : ℝ))) := Finset.sum_le_sum fun _ _ ↦ h1
          _ = (((Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective).card : ℝ) *
                ((J : ℝ) ^ (2 * s₃) * x ^ (-(3 / 10 : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (S.card.descFactorial r : ℝ) * ((J : ℝ) ^ (2 * s₃) * x ^ (-(3 / 10 : ℝ))) := by
              rw [card_filter_injective_piFinset]
      calc ((r.factorial : ℝ)⁻¹ *
              ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
                  (fun b ↦ ∑ i : Fin r, b i = s₃),
                ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
                  ∑ _pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
                    ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
                      (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ)))
          ≤ (r.factorial : ℝ)⁻¹ *
              ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
                  (fun b ↦ ∑ i : Fin r, b i = s₃),
                ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
                  ((S.card.descFactorial r : ℝ) *
                    ((J : ℝ) ^ (2 * s₃) * x ^ (-(3 / 10 : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb ↦
              mul_le_mul_of_nonneg_left (hb_le b hb) (by positivity)) (by positivity)
        _ = ((r.factorial : ℝ)⁻¹ *
              ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
                  (fun b ↦ ∑ i : Fin r, b i = s₃),
                ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ))) *
              (S.card.descFactorial r : ℝ) * ((J : ℝ) ^ (2 * s₃) * x ^ (-(3 / 10 : ℝ))) := by
            rw [← Finset.sum_mul, mul_assoc, mul_assoc]
    calc ∑ r ∈ Finset.Icc 1 s₃, _
        ≤ ∑ r ∈ Finset.Icc 1 s₃,
            ((r.factorial : ℝ)⁻¹ *
              ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
                  (fun b ↦ ∑ i : Fin r, b i = s₃),
                ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ))) *
              (S.card.descFactorial r : ℝ) * ((J : ℝ) ^ (2 * s₃) * x ^ (-(3 / 10 : ℝ))) :=
          Finset.sum_le_sum hrew
      _ = (∑ r ∈ Finset.Icc 1 s₃,
            ((r.factorial : ℝ)⁻¹ *
              ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
                  (fun b ↦ ∑ i : Fin r, b i = s₃),
                ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ))) *
              (S.card.descFactorial r : ℝ)) * ((J : ℝ) ^ (2 * s₃) * x ^ (-(3 / 10 : ℝ))) :=
          (Finset.sum_mul _ _ _).symm
      _ = (S.card : ℝ) ^ s₃ * ((J : ℝ) ^ (2 * s₃) * x ^ (-(3 / 10 : ℝ))) := by
          rw [sum_comp_multinomial_descFactorial_eq S.card s₃ hs1]
  have hTs_le : (TParam x A kStar) ^ s₃ ≤ x ^ (1 / 10 : ℝ) := by
    rw [TParam_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    have hlogk_pos : 0 < Real.log (kStar : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < kStar))
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hSJ_le : (S.card : ℝ) ^ s₃ * (J : ℝ) ^ (2 * s₃) ≤ x ^ (3 / 10 : ℝ) := by
    calc (S.card : ℝ) ^ s₃ * (J : ℝ) ^ (2 * s₃)
        ≤ (TParam x A kStar) ^ s₃ * (TParam x A kStar) ^ (2 * s₃) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hS_le_T _)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ_le_T _)
            (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hT_nn _)
      _ = ((TParam x A kStar) ^ s₃) ^ 3 := by rw [two_mul, pow_add]; ring
      _ ≤ (x ^ (1 / 10 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (pow_nonneg hT_nn _) hTs_le 3
      _ = x ^ (3 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; norm_num
  calc ∑ r ∈ Finset.Icc 1 s₃, _
      ≤ (S.card : ℝ) ^ s₃ * ((J : ℝ) ^ (2 * s₃) * x ^ (-(3 / 10 : ℝ))) := hsum_step
    _ = ((S.card : ℝ) ^ s₃ * (J : ℝ) ^ (2 * s₃)) * x ^ (-(3 / 10 : ℝ)) := by ring
    _ ≤ x ^ (3 / 10 : ℝ) * x ^ (-(3 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_right hSJ_le (by positivity)
    _ = 1 := by rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]

private lemma medium_power_pointwise_le {σ : Bool} {x A : ℝ} (hx1 : 1 ≤ x)
    (hA : 1 ≤ A) {kStar s₃ J r : ℕ} (hk2 : 2 ≤ kStar)
    (hs_le : (s₃ : ℝ) ≤ A * Real.log kStar) (hrs : r ≤ s₃) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.Icc 1 ⌊TParam x A kStar⌋₊)
    (hS_pr : ∀ p ∈ S, p.Prime ∧ wParam x < (p : ℝ))
    (hdvd : ∀ dStar : ℕ, 1 ≤ dStar → Squarefree dStar →
      (∀ p ∈ dStar.primeFactors, wParam x < (p : ℝ)) → (dStar : ℝ) ≤ x ^ (1 / 5 : ℝ) →
      (sieveMeasure σ x A).real {n : ℕ | dStar ∣ signedShift σ n kStar} ≤
        6 * ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)))
    (hcancel : ∀ (P : Finset ℕ) (a : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ wParam x < (p : ℝ) ∧ 2 ≤ a p) →
      |(sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p ^ a p) ∣ signedShift σ n kStar} -
        (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar} /
          ((∏ p ∈ P, p ^ (a p - 1) : ℕ) : ℝ)| ≤ x ^ (-(3 / 10 : ℝ)))
    {pvec : Fin r →
      ℕ} (hpvec : pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective)
    {jvec : Fin r → ℕ} (hjvec : jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J)) :
    (sieveMeasure σ x A).real
        {n : ℕ | (∏ i : Fin r, (pvec i) ^ (jvec i)) ∣ signedShift σ n kStar} ≤
      6 * (8 : ℝ) ^ s₃ * (∏ i : Fin r, (pvec i : ℝ)⁻¹ ^ (jvec i)) + x ^ (-(3 / 10 : ℝ)) := by
  classical
  have hx0 : 0 < x := by linarith
  have hlogk_pos : 0 < Real.log (kStar : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < kStar))
  have hT1 : 1 ≤ TParam x A kStar := by
    rw [TParam_def]; exact Real.one_le_rpow hx1 (by positivity)
  have hTs_le : (TParam x A kStar) ^ s₃ ≤ x ^ (1 / 5 : ℝ) := by
    rw [TParam_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rcases Finset.mem_filter.mp hpvec with ⟨hpS, hp_inj⟩
  let P : Finset ℕ := Finset.univ.image pvec
  let a : ℕ → ℕ := fun p ↦ ∑ i : Fin r, if pvec i = p then jvec i else 0
  have ha_apply : ∀ i : Fin r, a (pvec i) = jvec i := fun i ↦ by
    dsimp only [a]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ ite_eq_right fun h ↦ hki (hp_inj h))
      (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left rfl]
  have hP_sub : P ⊆ S := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Fintype.mem_piFinset.mp hpS i
  have hP_spec : ∀ p ∈ P, p.Prime ∧ wParam x < (p : ℝ) ∧ 2 ≤ a p := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    have hj2 := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hjvec i)).1
    exact ⟨(hS_pr _ (hP_sub hp)).1, (hS_pr _ (hP_sub hp)).2, (ha_apply i).symm ▸ hj2⟩
  have hprod_pa : ∏ p ∈ P, p ^ a p = ∏ i : Fin r, (pvec i) ^ (jvec i) := by
    rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ hp_inj h)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [ha_apply i]
  have hprod_p : ∏ p ∈ P, p = ∏ i : Fin r, pvec i :=
    Finset.prod_image (fun i₁ _ i₂ _ h ↦ hp_inj h)
  have hprod_am1 : ∏ p ∈ P, p ^ (a p - 1) = ∏ i : Fin r, (pvec i) ^ (jvec i - 1) := by
    rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ hp_inj h)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [ha_apply i]
  have hc_bd := (abs_le.mp (hcancel P a hP_spec)).2
  rw [hprod_pa, hprod_p, hprod_am1] at hc_bd
  let dStar : ℕ := ∏ i : Fin r, pvec i
  have hd1 : 1 ≤ dStar :=
    Finset.one_le_prod fun i _ ↦ (hS_pr _ (Fintype.mem_piFinset.mp hpS i)).1.one_le
  have hdsf : Squarefree dStar := by
    rw [show dStar = ∏ p ∈ P, p from hprod_p.symm]
    exact squarefree_prod_primes fun p hp ↦ (hP_spec p hp).1
  have hdpf : dStar.primeFactors = P := by
    rw [show dStar = ∏ p ∈ P, p from hprod_p.symm]
    exact primeFactors_prod_primes fun p hp ↦ (hP_spec p hp).1
  have hd_gt : ∀ p ∈ dStar.primeFactors, wParam x < (p : ℝ) := fun p hp ↦ by
    rw [hdpf] at hp
    exact (hP_spec p hp).2.1
  have hd_le : (dStar : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
    have h1 : (dStar : ℝ) ≤ (TParam x A kStar) ^ r := by
      dsimp only [dStar]; push_cast
      calc ∏ i : Fin r, (pvec i : ℝ)
          ≤ ∏ _i : Fin r, TParam x A kStar :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦
              (Nat.le_floor_iff (TParam_pos hx0 kStar).le).mp
                (Finset.mem_Icc.mp (hS_sub (Fintype.mem_piFinset.mp hpS i))).2
        _ = (TParam x A kStar) ^ r := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact h1.trans ((pow_le_pow_right₀ hT1 hrs).trans hTs_le)
  have hdvd_bd := hdvd dStar hd1 hdsf hd_gt hd_le
  have hcard_P : dStar.primeFactors.card ≤ s₃ := by
    rw [hdpf, Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
    exact hrs
  have h8_le : (8 : ℝ) ^ dStar.primeFactors.card ≤ (8 : ℝ) ^ s₃ :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hcard_P
  have hden_pos : (0 : ℝ) < ((∏ i : Fin r, (pvec i) ^ (jvec i - 1) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ ↦
      pow_pos (hS_pr _ (Fintype.mem_piFinset.mp hpS i)).1.pos _
  have hdiv_le :
      (sieveMeasure σ x A).real {n : ℕ | (∏ i : Fin r, pvec i) ∣ signedShift σ n kStar} /
          ((∏ i : Fin r, (pvec i) ^ (jvec i - 1) : ℕ) : ℝ) ≤
        6 * (8 : ℝ) ^ s₃ * (∏ i : Fin r, (pvec i : ℝ)⁻¹ ^ (jvec i)) := by
    have h1 := div_le_div_of_nonneg_right hdvd_bd hden_pos.le
    have h2 : 6 * ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)) /
          ((∏ i : Fin r, (pvec i) ^ (jvec i - 1) : ℕ) : ℝ) ≤
        6 * (8 : ℝ) ^ s₃ * (∏ i : Fin r, (pvec i : ℝ)⁻¹ ^ (jvec i)) := by
      have hprod_mul :
          (dStar : ℝ) * ((∏ i : Fin r, (pvec i) ^ (jvec i - 1) : ℕ) : ℝ) =
            ∏ i : Fin r, (pvec i : ℝ) ^ (jvec i) := by
        dsimp only [dStar]; push_cast
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hj2 := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hjvec i)).1
        rw [← pow_succ', show (jvec i - 1) + 1 = jvec i by omega]
      rw [mul_div_assoc', div_div, hprod_mul, div_eq_mul_inv]
      have hinv : (∏ i : Fin r, (pvec i : ℝ) ^ (jvec i))⁻¹ =
          ∏ i : Fin r, (pvec i : ℝ)⁻¹ ^ (jvec i) := by
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ (inv_pow _ _).symm
      rw [hinv]
      gcongr
    exact h1.trans h2
  linarith

private lemma medium_power_sum_drop_le (S : Finset ℕ) (J r : ℕ) (b : Fin r → ℕ) :
    ∑ pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
      ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
        (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
          (∏ i : Fin r, (pvec i : ℝ)⁻¹ ^ (jvec i)) ≤
      ∏ i : Fin r,
        (∑ p ∈ S, ∑ j ∈ Finset.Icc 2 J, (j : ℝ) ^ (b i) * (p : ℝ)⁻¹ ^ j) := by
  have hle_all :
      ∑ pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
        ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
          (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
            (∏ i : Fin r, (pvec i : ℝ)⁻¹ ^ (jvec i)) ≤
      ∑ pvec ∈ Fintype.piFinset (fun _ : Fin r ↦ S),
        ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
          (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
            (∏ i : Fin r, (pvec i : ℝ)⁻¹ ^ (jvec i)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity
  have hj_eq : ∀ pvec : Fin r → ℕ,
      (∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
        (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
          (∏ i : Fin r, (pvec i : ℝ)⁻¹ ^ (jvec i))) =
        ∏ i : Fin r, ∑ j ∈ Finset.Icc 2 J, (j : ℝ) ^ (b i) * (pvec i : ℝ)⁻¹ ^ j := by
    intro pvec
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun jvec _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  refine hle_all.trans_eq ?_
  simp_rw [hj_eq]
  rw [Finset.prod_univ_sum]

private lemma medium_power_series_le {x T : ℝ} (hw20 : 20 ≤ wParam x) (J : ℕ)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 ⌊T⌋₊) (hS_pr : ∀ p ∈ S, wParam x < (p : ℝ)) :
    let W : ℕ → ℝ := fun m ↦ ∑ p ∈ S, ∑ j ∈ Finset.Icc 2 J, (j : ℝ) ^ m * (p : ℝ)⁻¹ ^ j
    Summable (fun m : ℕ ↦ W (m + 1) * (1 / 4 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) ∧
    ∑' m : ℕ, W (m + 1) * (1 / 4 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ 1 := by
  intro W
  have hhas :
      HasSum (fun m : ℕ ↦ W (m + 1) * (1 / 4 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))
        (∑ p ∈ S, ∑ j ∈ Finset.Icc 2 J,
          (p : ℝ)⁻¹ ^ j * (Real.exp ((j : ℝ) / 4) - 1)) := by
    have hinner : ∀ p ∈ S, ∀ j ∈ Finset.Icc 2 J,
        HasSum (fun m : ℕ ↦ (p : ℝ)⁻¹ ^ j * (((j : ℝ) / 4) ^ (m + 1) / ((m + 1).factorial : ℝ)))
          ((p : ℝ)⁻¹ ^ j * (Real.exp ((j : ℝ) / 4) - 1)) := fun p _ j _ ↦
      (hasSum_pow_succ_div_factorial_succ (by positivity)).mul_left ((p : ℝ)⁻¹ ^ j)
    have hsum_pj := hasSum_sum fun p hp ↦ hasSum_sum fun j hj ↦ hinner p hp j hj
    refine hsum_pj.congr_fun fun m ↦ ?_
    dsimp only [W]
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [div_pow, one_div, inv_pow]
    ring
  let a : ℕ := ⌊wParam x⌋₊
  have ha20 : 20 ≤ a := Nat.le_floor hw20
  have ha1 : 1 ≤ a := by omega
  let N : ℕ := ⌊T⌋₊
  have hS_Icc : S ⊆ Finset.Icc (a + 1) N := fun p hp ↦ by
    have hp_gt : wParam x < (p : ℝ) := hS_pr p hp
    have hap : a + 1 ≤ p := by
      have ha_lt : (a : ℝ) < (p : ℝ) := (Nat.floor_le (by linarith)).trans_lt hp_gt
      exact_mod_cast ha_lt
    exact Finset.mem_Icc.mpr ⟨hap, (Finset.mem_Icc.mp (hS_sub hp)).2⟩
  have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 < (2 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    exact (lt_of_pow_lt_pow_left₀ 4 (by norm_num) h4).le
  refine ⟨hhas.summable, ?_⟩
  rw [hhas.tsum_eq, Finset.sum_comm]
  have hsum_j : ∀ j ∈ Finset.Icc 2 J,
      (∑ p ∈ S, (p : ℝ)⁻¹ ^ j * (Real.exp ((j : ℝ) / 4) - 1)) ≤
        2 * (1 / 10 : ℝ) ^ (j - 1) := fun j hj ↦ by
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hS_pow : ∑ p ∈ S, (p : ℝ)⁻¹ ^ j ≤ (20 : ℝ)⁻¹ ^ (j - 1) := by
      have hpt_j : ∀ p ∈ S, (p : ℝ)⁻¹ ^ j ≤ ((p : ℝ) ^ 2)⁻¹ * (20 : ℝ)⁻¹ ^ (j - 2) := fun p hp ↦ by
        have hp20 : (20 : ℝ) ≤ (p : ℝ) := by have := hS_pr p hp; linarith
        have hp_inv : (p : ℝ)⁻¹ ≤ (20 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp20
        have hj_eq : j = 2 + (j - 2) := by omega
        conv_lhs => rw [hj_eq, pow_add, inv_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp_inv _)
          (by positivity)
      calc ∑ p ∈ S, (p : ℝ)⁻¹ ^ j
          ≤ ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ * (20 : ℝ)⁻¹ ^ (j - 2) := Finset.sum_le_sum hpt_j
        _ = (20 : ℝ)⁻¹ ^ (j - 2) * ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (20 : ℝ)⁻¹ ^ (j - 2) * ∑ m ∈ Finset.Icc (a + 1) N, ((m : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hS_Icc fun _ _ _ ↦ by positivity)
              (by positivity)
        _ ≤ (20 : ℝ)⁻¹ ^ (j - 2) * (a : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_gt_le ha1 N) (by positivity)
        _ ≤ (20 : ℝ)⁻¹ ^ (j - 2) * (20 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by exact_mod_cast ha20))
              (by positivity)
        _ = (20 : ℝ)⁻¹ ^ (j - 1) := by
            rw [← pow_succ, show (j - 2) + 1 = j - 1 by omega]
    have hexp_j : Real.exp ((j : ℝ) / 4) - 1 ≤ (2 : ℝ) ^ j := by
      have h1 : Real.exp ((j : ℝ) / 4) = (Real.exp (1 / 4 : ℝ)) ^ j := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h2 : (Real.exp (1 / 4 : ℝ)) ^ j ≤ (2 : ℝ) ^ j :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_quarter j
      linarith
    calc ∑ p ∈ S, (p : ℝ)⁻¹ ^ j * (Real.exp ((j : ℝ) / 4) - 1)
        = (Real.exp ((j : ℝ) / 4) - 1) * ∑ p ∈ S, (p : ℝ)⁻¹ ^ j := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (2 : ℝ) ^ j * (20 : ℝ)⁻¹ ^ (j - 1) :=
          mul_le_mul hexp_j hS_pow (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 2 * (1 / 10 : ℝ) ^ (j - 1) := by
          rw [show (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) by
              rw [← pow_succ', show (j - 1) + 1 = j by omega],
            mul_assoc, ← mul_pow]
          norm_num
  calc ∑ j ∈ Finset.Icc 2 J, ∑ p ∈ S, (p : ℝ)⁻¹ ^ j * (Real.exp ((j : ℝ) / 4) - 1)
      ≤ ∑ j ∈ Finset.Icc 2 J, 2 * (1 / 10 : ℝ) ^ (j - 1) := Finset.sum_le_sum hsum_j
    _ = 2 * ∑ j ∈ Finset.Icc 2 J, (1 / 10 : ℝ) ^ (j - 1) := (Finset.mul_sum _ _ _).symm
    _ = 2 * ∑ m ∈ Finset.Icc 1 (J - 1), (1 / 10 : ℝ) ^ m := by
        congr 1
        refine Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ by
            rcases Finset.mem_Icc.mp hj with ⟨hj2, hjJ⟩
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have h1 := (Finset.mem_Icc.mp hj₁).1
            have h2 := (Finset.mem_Icc.mp hj₂).1
            omega)
          (fun m hm ↦ by
            rcases Finset.mem_Icc.mp hm with ⟨hm1, hmJ⟩
            exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ ↦ rfl)
    _ ≤ 2 * (2 * (1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_one_pow_le_two_mul (by norm_num) (by norm_num) _)
          (by norm_num)
    _ ≤ 1 := by norm_num

private lemma medium_power_main_le {σ : Bool} {x A : ℝ} (hx1 : 1 ≤ x) (hw20 : 20 ≤ wParam x)
    (hA : 1 ≤ A) {kStar s₃ J : ℕ} (hk2 : 2 ≤ kStar)
    (hs1 : 1 ≤ s₃) (hs_le : (s₃ : ℝ) ≤ A * Real.log kStar) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.Icc 1 ⌊TParam x A kStar⌋₊)
    (hS_pr : ∀ p ∈ S, p.Prime ∧ wParam x < (p : ℝ))
    (hdvd : ∀ dStar : ℕ, 1 ≤ dStar → Squarefree dStar →
      (∀ p ∈ dStar.primeFactors, wParam x < (p : ℝ)) → (dStar : ℝ) ≤ x ^ (1 / 5 : ℝ) →
      (sieveMeasure σ x A).real {n : ℕ | dStar ∣ signedShift σ n kStar} ≤
        6 * ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)))
    (hcancel : ∀ (P : Finset ℕ) (a : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ wParam x < (p : ℝ) ∧ 2 ≤ a p) →
      |(sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p ^ a p) ∣ signedShift σ n kStar} -
        (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ P, p) ∣ signedShift σ n kStar} /
          ((∏ p ∈ P, p ^ (a p - 1) : ℕ) : ℝ)| ≤ x ^ (-(3 / 10 : ℝ))) :
    (∑ r ∈ Finset.Icc 1 s₃,
      ((r.factorial : ℝ)⁻¹ *
        ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
            (fun b ↦ ∑ i : Fin r, b i = s₃),
          ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
            ∑ pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
              ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
                (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
                  (sieveMeasure σ x A).real
                    {n : ℕ | (∏ i : Fin r, (pvec i) ^ (jvec i)) ∣ signedShift σ n kStar})) ≤
      6 * (8 : ℝ) ^ s₃ * ((s₃.factorial : ℝ) / (1 / 4 : ℝ) ^ s₃ * Real.exp 1) +
        (∑ r ∈ Finset.Icc 1 s₃,
          ((r.factorial : ℝ)⁻¹ *
            ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
                (fun b ↦ ∑ i : Fin r, b i = s₃),
              ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
                ∑ _pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
                  ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
                    (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ)))) := by
  let W : ℕ → ℝ := fun m ↦ ∑ p ∈ S, ∑ j ∈ Finset.Icc 2 J, (j : ℝ) ^ m * (p : ℝ)⁻¹ ^ j
  have hW_nn : ∀ m, 0 ≤ W m := fun m ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  obtain ⟨hsumm, hB1⟩ := medium_power_series_le hw20 J hS_sub (fun p hp ↦ (hS_pr p hp).2)
  have hpart := sum_partition_weight_le hs1 hW_nn (z := (1 / 4 : ℝ)) (B := 1) (by norm_num)
    hsumm hB1
  let B_r : ∀ r : ℕ, Finset (Fin r → ℕ) := fun r ↦
    (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter (fun b ↦ ∑ i : Fin r, b i = s₃)
  let P_r : ∀ r : ℕ, Finset (Fin r → ℕ) := fun r ↦
    (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective
  let J_r : ∀ r : ℕ, Finset (Fin r → ℕ) := fun r ↦
    Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J)
  have hinner_b : ∀ r ∈ Finset.Icc 1 s₃, ∀ b ∈ B_r r,
      ∑ pvec ∈ P_r r, ∑ jvec ∈ J_r r,
        (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
          (sieveMeasure σ x A).real
            {n : ℕ | (∏ i : Fin r, (pvec i) ^ (jvec i)) ∣ signedShift σ n kStar} ≤
      6 * (8 : ℝ) ^ s₃ * (∏ i : Fin r, W (b i)) +
      ∑ _pvec ∈ P_r r, ∑ jvec ∈ J_r r,
        (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ)) := by
    intro r hr b _
    have hrs : r ≤ s₃ := (Finset.mem_Icc.mp hr).2
    have hsum_le :
        ∑ pvec ∈ P_r r, ∑ jvec ∈ J_r r,
          (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
            (sieveMeasure σ x A).real
              {n : ℕ | (∏ i : Fin r, (pvec i) ^ (jvec i)) ∣ signedShift σ n kStar} ≤
        ∑ pvec ∈ P_r r, ∑ jvec ∈ J_r r,
          ((∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
            (6 * (8 : ℝ) ^ s₃ * (∏ i : Fin r, (pvec i : ℝ)⁻¹ ^ (jvec i))) +
          (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ))) := by
      refine Finset.sum_le_sum fun pvec hpvec ↦ Finset.sum_le_sum fun jvec hjvec ↦ ?_
      have hpt := medium_power_pointwise_le hx1 hA hk2 hs_le hrs hS_sub hS_pr hdvd hcancel
        hpvec hjvec
      have hprod_nn : 0 ≤ ∏ i : Fin r, ((jvec i : ℝ) ^ (b i)) :=
        Finset.prod_nonneg fun _ _ ↦ by positivity
      exact (mul_le_mul_of_nonneg_left hpt hprod_nn).trans_eq (mul_add _ _ _)
    have hsplit_inner :
        (∑ pvec ∈ P_r r, ∑ jvec ∈ J_r r,
          ((∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
            (6 * (8 : ℝ) ^ s₃ * (∏ i : Fin r, (pvec i : ℝ)⁻¹ ^ (jvec i))) +
          (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ)))) =
        6 * (8 : ℝ) ^ s₃ *
          (∑ pvec ∈ P_r r, ∑ jvec ∈ J_r r,
            (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
              (∏ i : Fin r, (pvec i : ℝ)⁻¹ ^ (jvec i))) +
        ∑ _pvec ∈ P_r r, ∑ jvec ∈ J_r r,
          (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ)) := by
      simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdrop := mul_le_mul_of_nonneg_left (medium_power_sum_drop_le S J r b)
      (by positivity : (0 : ℝ) ≤ 6 * (8 : ℝ) ^ s₃)
    exact (hsum_le.trans_eq hsplit_inner).trans (add_le_add hdrop le_rfl)
  have hsum_r : ∀ r ∈ Finset.Icc 1 s₃,
      ((r.factorial : ℝ)⁻¹ *
        ∑ b ∈ B_r r, ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
          ∑ pvec ∈ P_r r, ∑ jvec ∈ J_r r,
            (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
              (sieveMeasure σ x A).real
                {n : ℕ | (∏ i : Fin r, (pvec i) ^ (jvec i)) ∣ signedShift σ n kStar}) ≤
      6 * (8 : ℝ) ^ s₃ *
        ((r.factorial : ℝ)⁻¹ *
          ∑ b ∈ B_r r, ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
            ∏ i : Fin r, W (b i)) +
      ((r.factorial : ℝ)⁻¹ *
        ∑ b ∈ B_r r, ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
          ∑ _pvec ∈ P_r r, ∑ jvec ∈ J_r r,
            (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ))) := fun r hr ↦ by
    have h1 :
        ∑ b ∈ B_r r, ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
            ∑ pvec ∈ P_r r, ∑ jvec ∈ J_r r,
              (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
                (sieveMeasure σ x A).real
                  {n : ℕ | (∏ i : Fin r, (pvec i) ^ (jvec i)) ∣ signedShift σ n kStar} ≤
        6 * (8 : ℝ) ^ s₃ *
          ∑ b ∈ B_r r, ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
            ∏ i : Fin r, W (b i) +
        ∑ b ∈ B_r r, ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
          ∑ _pvec ∈ P_r r, ∑ jvec ∈ J_r r,
            (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ)) := by
      calc ∑ b ∈ B_r r, _
          ≤ ∑ b ∈ B_r r, ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
              (6 * (8 : ℝ) ^ s₃ * (∏ i : Fin r, W (b i)) +
                ∑ _pvec ∈ P_r r, ∑ jvec ∈ J_r r,
                  (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) * x ^ (-(3 / 10 : ℝ))) :=
            Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hinner_b r hr b hb)
              (by positivity)
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (r.factorial : ℝ)⁻¹)
    refine h2.trans_eq ?_
    ring
  have htot := (Finset.sum_le_sum hsum_r).trans_eq (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum])
  exact htot.trans (add_le_add (mul_le_mul_of_nonneg_left hpart (by positivity)) le_rfl)

end PowerMomentHelpers

/-! ### 3. Medium/Large-Prime Power Moment Bound (`(4.10)`) -/

section MediumPowerMoment

/-- Uniform $s_3$-th moment bound for prime powers $p^j \mid n \pm k$ with $j \ge 2$ and
$w(x) < p \le T(x, A, k)$ (`\eqref{eqn:moment_power_primes_medium}` in Lemma
`\label{lem:moment_medium_large}`): there exists an absolute constant `D₃ ≥ 1` (specifically
`D₃ = 96`) such that for every `A ≥ 1`, eventually as `x → ∞`, for both signs `σ : Bool`,
`2 ≤ kStar ≤ K₊(x)`, and `3 ≤ s₃ ≤ A * log kStar`,
`𝔼 |∑_{w < p ≤ T} ∑_{j ≥ 2} 1_{p^j ∣ n ± k}| ^ s₃ ≤ (D₃ * s₃) ^ s₃`. -/
theorem eventually_moment_power_primes_medium_le :
    ∃ D₃ : ℝ, 1 ≤ D₃ ∧ ∀ {A : ℝ}, 1 ≤ A →
      ∀ᶠ x : ℝ in Filter.atTop, ∀ (σ : Bool) (kStar s₃ : ℕ),
        2 ≤ kStar → (kStar : ℝ) ≤ KPlusParam x →
        3 ≤ s₃ → (s₃ : ℝ) ≤ A * Real.log kStar →
        ∫ n, |∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
            ∑' j : ℕ, if 2 ≤ j ∧ p ^ j ∣ signedShift σ n kStar then (1 : ℝ) else 0| ^ s₃
          ∂(sieveMeasure σ x A) ≤
          (D₃ * (s₃ : ℝ)) ^ s₃ := by
  refine ⟨96, by norm_num, fun {A} hA ↦ ?_⟩
  have hA0 : 0 ≤ A := by linarith
  have hw14_ev : ∀ᶠ x : ℝ in atTop, Real.exp 14 ≤ wParam x := by
    have htw : Tendsto wParam atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 20) Real.tendsto_log_atTop
    exact htw.eventually (eventually_ge_atTop (Real.exp 14))
  have hw20_ev : ∀ᶠ x : ℝ in atTop, 20 ≤ wParam x := by
    filter_upwards [hw14_ev] with x hx
    have h20 : (20 : ℝ) ≤ Real.exp 14 := by
      have h14 : (20 : ℝ) ≤ 2 ^ 14 := by norm_num
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (20 : ℝ)
          ≤ (2 : ℝ) ^ 14 := h14
        _ ≤ (Real.exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) h2e 14
        _ = Real.exp 14 := by rw [← Real.exp_nat_mul]; norm_num
    exact h20.trans hx
  filter_upwards [eventually_ge_atTop (3 : ℝ), hw14_ev, hw20_ev,
    eventually_sieveMass_asymp hA0, eventually_sieveMeasure_squarefree_dvd_le hA0,
    eventually_sieveMeasure_primePow_cancel hA0] with
    x hx3 hw14 hw20 ⟨_, hmass⟩ hdvd hcancel σ kStar s₃ hk2 hkPlus hs3 hs_le
  have hx1 : 1 ≤ x := by linarith
  have hw2 : 2 ≤ wParam x := by linarith
  have hs1 : 1 ≤ s₃ := by omega
  obtain ⟨_, _, _, _, hm_pos⟩ := hmass σ
  let J : ℕ := ⌊Real.log (3 * x) / Real.log (wParam x)⌋₊
  let S : Finset ℕ := (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
  have hS_sub : S ⊆ Finset.Icc 1 ⌊TParam x A kStar⌋₊ := Finset.filter_subset _ _
  have hS_pr : ∀ p ∈ S, p.Prime ∧ wParam x < (p : ℝ) := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hKPlus_lt : KPlusParam x < x := by
    rw [KPlusParam_def]
    calc x ^ (1 / 100 : ℝ) < x ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      _ = x := Real.rpow_one x
  have hae_eq :
      (fun n : ℕ ↦ |∑ p ∈ S, ∑' j : ℕ, if 2 ≤ j ∧
        p ^ j ∣ signedShift σ n kStar then (1 : ℝ) else 0| ^ s₃)
        =ᵐ[sieveMeasure σ x A]
      (fun n : ℕ ↦
        (∑ p ∈ S, ∑ j ∈ Finset.Icc 2 J,
          if p ^ j ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₃) := by
    filter_upwards [ae_sieveMeasure_support hx1 hm_pos] with n ⟨hnx, hn2x, _, _⟩
    have hkn : kStar < n := by exact_mod_cast (hkPlus.trans_lt hKPlus_lt).trans_le hnx
    have hn0 : 0 < n := by omega
    let m : ℕ := signedShift σ n kStar
    have hm1 : 1 ≤ m := signedShift_pos hn0 fun _ ↦ hkn
    have hm3x : (m : ℝ) ≤ 3 * x := by
      have h1 : (m : ℝ) ≤ (n : ℝ) + (kStar : ℝ) := by exact_mod_cast signedShift_le_add σ n kStar
      linarith [hkPlus.trans_lt hKPlus_lt]
    have hsum_eq :
        (∑ p ∈ S, ∑' j : ℕ, if 2 ≤ j ∧ p ^ j ∣ m then (1 : ℝ) else 0) =
          ∑ p ∈ S, ∑ j ∈ Finset.Icc 2 J, if p ^ j ∣ m then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← factorization_sub_one_eq_tsum_dvd hm1 (hS_pr p hp).1,
        factorization_sub_one_eq_sum_Icc_dvd hx1 hw2 hm1 hm3x (hS_pr p hp).1 (hS_pr p hp).2]
    have hnn : 0 ≤ ∑ p ∈ S, ∑ j ∈ Finset.Icc 2 J, if p ^ j ∣ m then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    rw [hsum_eq, abs_of_nonneg hnn]
  rw [integral_congr_ae hae_eq]
  by_cases hS_ne : S.Nonempty
  · have hint_mono :
        ∫ n, (∑ p ∈ S, ∑ j ∈ Finset.Icc 2 J,
            if p ^ j ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₃ ∂(sieveMeasure σ x A) ≤
          ∑ r ∈ Finset.Icc 1 s₃,
            ((r.factorial : ℝ)⁻¹ *
              ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s₃).filter
                  (fun b ↦ ∑ i : Fin r, b i = s₃),
                ((s₃.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
                  ∑ pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
                    ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
                      (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
                        (sieveMeasure σ x A).real
                          {n : ℕ | (∏ i : Fin r,
                            (pvec i) ^ (jvec i)) ∣ signedShift σ n kStar}) := by
      have hmono := integral_mono (integrable_sieveMeasure _ σ x A)
        (integrable_sieveMeasure _ σ x A)
        fun n ↦ pow_sum_primePow_indicator_le (fun p hp ↦ (hS_pr p hp).1) hs1
          (J := J) (m := signedShift σ n kStar)
      refine hmono.trans_eq ?_
      simp only [integral_finset_sum_sieveMeasure, integral_const_mul,
        integral_indicator_dvd_eq_measureReal hm_pos]
    have hmain := medium_power_main_le (J := J) hx1 hw20 hA hk2 hs1 hs_le hS_sub hS_pr
      (fun dStar hd1 hdsf hd_gt hd_le ↦ hdvd σ kStar dStar (by omega) hkPlus hd1 hdsf hd_gt hd_le)
      (fun P a hP ↦ hcancel σ kStar (by omega) hkPlus P a hP)
    have herr := medium_power_error_le_one hx3 hw14 hA hk2 hs1 hs_le rfl hS_ne hS_sub
      fun p hp ↦ (hS_pr p hp).2
    have hfac_le : (s₃.factorial : ℝ) ≤ (s₃ : ℝ) ^ s₃ := by
      exact_mod_cast Nat.factorial_le_pow s₃
    have hexp_17 : 6 * Real.exp 1 ≤ 17 := by linarith [Real.exp_one_lt_d9]
    have hmain_num :
        6 * (8 : ℝ) ^ s₃ * ((s₃.factorial : ℝ) / (1 / 4 : ℝ) ^ s₃ * Real.exp 1) ≤
          17 * (32 * (s₃ : ℝ)) ^ s₃ := by
      calc 6 * (8 : ℝ) ^ s₃ * ((s₃.factorial : ℝ) / (1 / 4 : ℝ) ^ s₃ * Real.exp 1)
          = (6 * Real.exp 1) * ((8 : ℝ) ^ s₃ * (4 : ℝ) ^ s₃ * (s₃.factorial : ℝ)) := by
            rw [div_eq_mul_inv, ← inv_pow, show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]; ring
        _ ≤ 17 * ((8 : ℝ) ^ s₃ * (4 : ℝ) ^ s₃ * (s₃ : ℝ) ^ s₃) := by gcongr
        _ = 17 * (32 * (s₃ : ℝ)) ^ s₃ := by
            rw [show (32 : ℝ) = 8 * 4 by norm_num, mul_pow, mul_pow]
    have h1_le : (1 : ℝ) ≤ (32 * (s₃ : ℝ)) ^ s₃ := by
      refine one_le_pow₀ ?_
      have hs3R : (3 : ℝ) ≤ (s₃ : ℝ) := by exact_mod_cast hs3
      linarith
    have h3_pow : (18 : ℝ) ≤ (3 : ℝ) ^ s₃ := by
      have hnat : 3 ^ 3 ≤ 3 ^ s₃ := Nat.pow_le_pow_right (by norm_num) hs3
      have hreal : (27 : ℝ) ≤ (3 : ℝ) ^ s₃ := by exact_mod_cast hnat
      linarith
    calc ∫ n, (∑ p ∈ S, ∑ j ∈ Finset.Icc 2 J,
              if p ^ j ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₃ ∂(sieveMeasure σ x A)
        ≤ 6 * (8 : ℝ) ^ s₃ * ((s₃.factorial : ℝ) / (1 / 4 : ℝ) ^ s₃ * Real.exp 1) + 1 :=
          hint_mono.trans (hmain.trans (add_le_add le_rfl herr))
      _ ≤ 17 * (32 * (s₃ : ℝ)) ^ s₃ + 1 := add_le_add hmain_num le_rfl
      _ ≤ 18 * (32 * (s₃ : ℝ)) ^ s₃ := by linarith
      _ ≤ (3 : ℝ) ^ s₃ * (32 * (s₃ : ℝ)) ^ s₃ :=
          mul_le_mul_of_nonneg_right h3_pow (by positivity)
      _ = (96 * (s₃ : ℝ)) ^ s₃ := by
          rw [show (96 : ℝ) = 3 * 32 by norm_num]
          simp only [mul_pow]
          ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hS_ne
    have h0 : ∀ n : ℕ, (∑ p ∈ S, ∑ j ∈ Finset.Icc 2 J,
        if p ^ j ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₃ = 0 := fun n ↦ by
      rw [hS_ne, Finset.sum_empty, zero_pow (by omega)]
    simp_rw [h0, integral_zero]
    positivity

end MediumPowerMoment

/-! ### 4. Unified Lemma `lem:moment_medium_large` -/

/-- Unified statement of Lemma `\label{lem:moment_medium_large}`
(`main__1_.tex` v3, equations `\eqref{eqn:moment_medium_primes}`,
`\eqref{eqn:moment_large_primes}`, `\eqref{eqn:moment_power_primes_medium}`,
and `\eqref{eqn:mainpropE}`): there exist absolute constants `A₀, D₁, D₂, D₃ ≥ 1` such that for
every `A ≥ A₀`, eventually as `x → ∞`, for both signs `σ : Bool`, `sieveMeasure σ x A` concentrates
`n ∈ [x, 2x]` divisible by `p^4` for every prime `p ≤ w(x)`, and all four bounds hold
simultaneously for all `2 ≤ kStar ≤ K₊(x)`, `3 ≤ s₁, s₂, s₃ ≤ A * log kStar`, and
`P ⊆ {p ≤ w(x) : p^4 ∣ kStar}`, `1 ≤ h p`. -/
theorem eventually_moment_medium_large :
    ∃ A₀ D₁ D₂ D₃ : ℝ, 1 ≤ A₀ ∧ 1 ≤ D₁ ∧ 1 ≤ D₂ ∧ 1 ≤ D₃ ∧
      ∀ {A : ℝ}, A₀ ≤ A →
        ∀ᶠ x : ℝ in Filter.atTop, ∀ σ : Bool,
          (sieveMeasure σ x A {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧
            ∀ p : ℕ, p.Prime → (p : ℝ) ≤ wParam x → p ^ 4 ∣ n} = 1 ∧
           ∀ᵐ (n : ℕ) ∂(sieveMeasure σ x A),
             x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧
             ∀ p : ℕ, p.Prime → (p : ℝ) ≤ wParam x → p ^ 4 ∣ n) ∧
          (∀ kStar : ℕ, 2 ≤ kStar → (kStar : ℝ) ≤ KPlusParam x →
            (∀ s₁ : ℕ, 3 ≤ s₁ → (s₁ : ℝ) ≤ A * Real.log kStar →
              ∫ n, |∑ p ∈ (Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter
                  (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
                if p ∣ signedShift σ n kStar then (1 : ℝ) else 0| ^ s₁
                ∂(sieveMeasure σ x A) ≤
              (D₁ * (s₁ : ℝ)) ^ s₁) ∧
            (∀ s₂ : ℕ, 3 ≤ s₂ → (s₂ : ℝ) ≤ A * Real.log kStar →
              ∫ n, |∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
                  (fun p : ℕ ↦ p.Prime ∧ RParam x A kStar < (p : ℝ)),
                ((if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) - (p : ℝ)⁻¹)| ^ (2 * s₂)
                ∂(sieveMeasure σ x A) ≤
              (D₂ * A * Real.log kStar) ^ (2 * s₂)) ∧
            (∀ s₃ : ℕ, 3 ≤ s₃ → (s₃ : ℝ) ≤ A * Real.log kStar →
              ∫ n, |∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
                    (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
                  ∑' j : ℕ, if 2 ≤ j ∧ p ^ j ∣ signedShift σ n kStar then (1 : ℝ) else 0| ^ s₃
                ∂(sieveMeasure σ x A) ≤
              (D₃ * (s₃ : ℝ)) ^ s₃) ∧
            (∀ (P : Finset ℕ) (h : ℕ → ℕ),
              (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ wParam x ∧ p ^ 4 ∣ kStar ∧ 1 ≤ h p) →
              (sieveMeasure σ x A).real
                  {n : ℕ | ∀ p ∈ P,
                    padicValNat p (signedShift σ n kStar) - padicValNat p kStar ≥ h p} ≤
                (∏ p ∈ P, ((p : ℝ) ^ h p)⁻¹) + x ^ (-(3 / 10 : ℝ)))) := by
  obtain ⟨C₃, hC₃, C_M, hC_M, hmed⟩ := eventually_moment_medium_primes_le
  obtain ⟨D₃, hD₃, hpm⟩ := eventually_moment_power_primes_medium_le
  let K₁ : ℕ := ⌈C_M⌉₊ + 1
  let D₁ : ℝ := (K₁ : ℝ) * (2 * C₃)
  have hK₁_ge1 : (1 : ℝ) ≤ (K₁ : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ K₁)
  have hD₁_ge1 : 1 ≤ D₁ := by
    dsimp only [D₁]; nlinarith
  refine ⟨334, D₁, 440, D₃, by norm_num, hD₁_ge1, by norm_num, hD₃, fun {A} hA ↦ ?_⟩
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_sieveMass_asymp hA0,
    hmed hA1, eventually_moment_large_primes_le hA, hpm hA1,
    eventually_sieveMeasure_tiny_valuation_le hA0] with
    x hx1 ⟨_, hmass⟩ hm_med hm_large hm_pow hm_tiny σ
  obtain ⟨_, _, _, _, hm_pos⟩ := hmass σ
  refine ⟨⟨?_, ?_⟩, fun kStar hk2 hkPlus ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have h1 := sieveMeasure_support_eq_one (by linarith : 0 ≤ x) hm_pos
    have hsub : {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧ modulusW x ∣ n} ⊆
        {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ wParam x → p ^ 4 ∣ n} := fun n ⟨hx, h2x, hW⟩ ↦
      ⟨hx, h2x, fun p hp hpw ↦ (prime_pow_four_dvd_modulusW_of_le (wParam_nonneg hx1) hp hpw).trans
        hW⟩
    exact le_antisymm (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ)
      (h1.symm.trans_le (measure_mono hsub))
  · filter_upwards [ae_sieveMeasure_support hx1 hm_pos] with n hn
    exact ⟨hn.1, hn.2.1, hn.2.2.2⟩
  · intro s₁ hs₁ hle
    have hC_le_K : C_M ≤ (K₁ : ℝ) :=
      (Nat.le_ceil C_M).trans (by exact_mod_cast (by omega : ⌈C_M⌉₊ ≤ K₁))
    have hK_pow : C_M ≤ (K₁ : ℝ) ^ s₁ := hC_le_K.trans (le_self_pow₀ hK₁_ge1 (by omega))
    calc ∫ n, |∑ p ∈ (Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
            if p ∣ signedShift σ n kStar then (1 : ℝ) else 0| ^ s₁ ∂(sieveMeasure σ x A)
        ≤ C_M * (2 * C₃ * (s₁ : ℝ)) ^ s₁ := hm_med σ kStar s₁ hk2 hkPlus hs₁ hle
      _ ≤ (K₁ : ℝ) ^ s₁ * (2 * C₃ * (s₁ : ℝ)) ^ s₁ :=
          mul_le_mul_of_nonneg_right hK_pow (by positivity)
      _ = (D₁ * (s₁ : ℝ)) ^ s₁ := by
          dsimp only [D₁]; rw [mul_pow, mul_pow]; ring
  · intro s₂ hs₂ hle
    have h6_le : (6 : ℝ) ≤ (2 : ℝ) ^ (2 * s₂) := by
      have hnat : 2 ^ 3 ≤ 2 ^ (2 * s₂) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hreal : (8 : ℝ) ≤ (2 : ℝ) ^ (2 * s₂) := by exact_mod_cast hnat
      linarith
    calc ∫ n, |∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ RParam x A kStar < (p : ℝ)),
            ((if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) - (p : ℝ)⁻¹)| ^ (2 * s₂)
            ∂(sieveMeasure σ x A)
        ≤ 6 * (220 * A * Real.log kStar) ^ (2 * s₂) :=
          hm_large σ kStar s₂ hk2 hkPlus hs₂ hle
      _ ≤ (2 : ℝ) ^ (2 * s₂) * (220 * A * Real.log kStar) ^ (2 * s₂) :=
          mul_le_mul_of_nonneg_right h6_le (by positivity)
      _ = (440 * A * Real.log kStar) ^ (2 * s₂) := by
          rw [show (440 : ℝ) = 2 * 220 by norm_num]
          simp only [mul_pow]
          ring
  · intro s₃ hs₃ hle
    exact hm_pow σ kStar s₃ hk2 hkPlus hs₃ hle
  · intro P h hP
    exact hm_tiny σ kStar (by omega) hkPlus P h hP

end Papers.arxiv_2604_15042
