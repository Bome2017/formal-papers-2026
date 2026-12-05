module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07214.Numerics
public import Papers.arxiv_2610_07214.Structure
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Papers.arxiv_2610_07214.Basic
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer-Argument Sieve and Euler-Product Foundations for `arXiv:2610.07214`

This module formalizes the residue characterization, Chinese Remainder Theorem sieve counting,
Chebyshev prime-square cutoff bound, prime-square tail estimate, and truncated-to-infinite Euler
product limit for Section 4 (`thm:integer`) of Shen Harman and Dana Paquin, *"The One-Power Erdős
Conjecture for Primes $p \equiv 7 \pmod{36}$"* (`arXiv:2610.07214`). Standard axioms only.

## Main declarations

- `not_squarefree_fourFormZ_iff`: prime-square (`q ≥ 5`) characterization of non-squarefreeness.
- `card_Icc_filter_zmod_mem_sub_le`: uniform discrepancy bound on `[1, N]` for `R ⊆ ZMod M`.
- `sieve_count_approx`: CRT sieve main term with error `≤ 2 * Q_z`.
- `prod_primes_sq_le_rpow_log_two`: Chebyshev bound `Q_z ≤ X ^ (Real.log 2)`.
- `sieve_tail_sub_le`: prime-square tail bound between small-prime sieve and squarefree counts.
- `tendsto_prod_primesLE_dFactor`: truncated prime products converge to `dFactor j`.
- `card_base_mod_six_approx`, `tendsto_one_div_floor_quarter_log`: base count and cutoff limit.
-/

namespace Papers.arxiv_2610_07214

public section

/-! ### 1. Residue Classes Modulo Prime Squares and Squarefreeness -/

private def intFormRes (q : ℕ) (i : Fin 4) : ZMod (q ^ 2) :=
  match i with
  | 0 => 0
  | 1 => (6 : ZMod (q ^ 2))⁻¹
  | 2 => (2 : ZMod (q ^ 2))⁻¹
  | 3 => 7 * (6 : ZMod (q ^ 2))⁻¹

private lemma coprime_prime_six {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    Nat.Coprime 2 (q ^ 2) ∧ Nat.Coprime 6 (q ^ 2) := by
  have hc2 : Nat.Coprime 2 q :=
    (hq.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega).symm
  have hc3 : Nat.Coprime 3 q :=
    (hq.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega).symm
  have hc6 : Nat.Coprime 6 q := by rw [show (6 : ℕ) = 2 * 3 by norm_num]; exact hc2.mul_left hc3
  exact ⟨hc2.pow_right 2, hc6.pow_right 2⟩

private lemma zmod_affine_eq_zero_iff {M : ℕ} {a b x : ZMod M} (ha : IsUnit a) :
    a * x - b = 0 ↔ x = b * a⁻¹ := by
  have hm : a * a⁻¹ = 1 := ZMod.mul_inv_of_unit a ha
  refine ⟨fun h ↦ ?_, fun hx ↦ by rw [hx, mul_left_comm, hm, mul_one, sub_self]⟩
  calc x = a⁻¹ * (a * x) := by rw [← mul_assoc, mul_comm a⁻¹ a, hm, one_mul]
    _ = b * a⁻¹ := by rw [sub_eq_zero.mp h, mul_comm]

private lemma intFormZ_sq_dvd_iff_zmod (x : ℤ) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (i : Fin 4) :
    (q : ℤ) ^ 2 ∣ fourFormZ x i ↔ (x : ZMod (q ^ 2)) = intFormRes q i := by
  have hcast : ((q ^ 2 : ℕ) : ℤ) = (q : ℤ) ^ 2 := by push_cast; rfl
  rw [← hcast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨hc2, hc6⟩ := coprime_prime_six hq hq5
  have hu2 : IsUnit (2 : ZMod (q ^ 2)) := (ZMod.isUnit_iff_coprime 2 (q ^ 2)).mpr hc2
  have hu6 : IsUnit (6 : ZMod (q ^ 2)) := (ZMod.isUnit_iff_coprime 6 (q ^ 2)).mpr hc6
  fin_cases i
  · change ((fourFormZ x 0 : ℤ) : ZMod (q ^ 2)) = 0 ↔ _; simp [intFormRes]
  · change ((fourFormZ x 1 : ℤ) : ZMod (q ^ 2)) = 0 ↔ _; rw [fourFormZ_one]; push_cast
    simpa [intFormRes] using zmod_affine_eq_zero_iff hu6 (b := 1) (x := (x : ZMod (q ^ 2)))
  · change ((fourFormZ x 2 : ℤ) : ZMod (q ^ 2)) = 0 ↔ _; rw [fourFormZ_two]; push_cast
    simpa [intFormRes] using zmod_affine_eq_zero_iff hu2 (b := 1) (x := (x : ZMod (q ^ 2)))
  · change ((fourFormZ x 3 : ℤ) : ZMod (q ^ 2)) = 0 ↔ _; rw [fourFormZ_three]; push_cast
    simpa [intFormRes] using zmod_affine_eq_zero_iff hu6 (b := 7) (x := (x : ZMod (q ^ 2)))

private lemma intFormRes_inj {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    Function.Injective (intFormRes q) := by
  intro i j hij
  by_contra hne
  let cr := Nat.chineseRemainder (coprime_prime_six hq hq5).2 1 (intFormRes q i).val
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, cr.1 = 6 * k + 1 :=
    ⟨cr.1 / 6, by have := cr.2.1; rw [Nat.ModEq] at this; omega⟩
  have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  have hx_cast : ((6 * (k : ℤ) + 1 : ℤ) : ZMod (q ^ 2)) = intFormRes q i := by
    have hnat : ((cr.1 : ℕ) : ZMod (q ^ 2)) = intFormRes q i := by
      simpa [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr cr.2.2
    have hcast : ((cr.1 : ℕ) : ℤ) = 6 * (k : ℤ) + 1 := by exact_mod_cast hk_eq
    simpa [← hcast] using hnat
  exact strong_separation_int_pairwise (k : ℤ) hq hq5 hne
    ⟨(intFormZ_sq_dvd_iff_zmod _ hq hq5 i).mpr hx_cast,
     (intFormZ_sq_dvd_iff_zmod _ hq hq5 j).mpr (hx_cast.trans hij)⟩

private lemma not_prime_lt_five_dvd_fourFormZ {x : ℤ} (hx : x ≡ 1 [ZMOD 6]) {q : ℕ}
    (hq : q.Prime) (hq5 : q < 5) (i : Fin 4) : ¬ (q : ℤ) ∣ fourFormZ x i := by
  rw [Int.ModEq] at hx; rw [fourFormZ_def]
  have hq23 : q = 2 ∨ q = 3 := by
    have := hq.two_le
    interval_cases q <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hq (by decide)
  fin_cases i <;> rcases hq23 with rfl | rfl <;> dsimp <;> omega

/-- When `x ≡ 1 [ZMOD 6]`, `fourFormZ x i` fails to be squarefree if and only if it is
divisible by the square of some prime `q ≥ 5`. -/
theorem not_squarefree_fourFormZ_iff {x : ℤ} (hx : x ≡ 1 [ZMOD 6]) (i : Fin 4) :
    ¬ Squarefree (fourFormZ x i) ↔
      ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ (q : ℤ) ^ 2 ∣ fourFormZ x i := by
  rw [int_not_squarefree_iff_exists_prime_sq_dvd]
  refine ⟨fun ⟨q, hq, hdvd⟩ ↦ ?_, fun ⟨q, hq, _, hdvd⟩ ↦ ⟨q, hq, hdvd⟩⟩
  by_contra hnot; push Not at hnot
  have hq5 : q < 5 := by by_contra hge; exact hnot q hq (by omega) hdvd
  exact not_prime_lt_five_dvd_fourFormZ hx hq hq5 i
    (dvd_trans (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)) hdvd)

private lemma sq_le_six_mul_of_dvd_fourFormZ {x N : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N)
    (hx6 : x ≡ 1 [MOD 6]) {q : ℕ} (_hq : q.Prime) (i : Fin 4)
    (hdvd : (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i) : q ^ 2 ≤ 6 * N := by
  have hne : fourFormZ (x : ℤ) i ≠ 0 := fun h0 ↦
    not_prime_lt_five_dvd_fourFormZ (Int.natCast_modEq_iff.mpr hx6) Nat.prime_two (by decide) i
      (h0 ▸ dvd_zero 2)
  have hleZ : (q : ℤ) ^ 2 ≤ |fourFormZ (x : ℤ) i| := by
    have h := Int.le_of_dvd (Int.natCast_pos.mpr (Int.natAbs_pos.mpr hne)) (Int.dvd_natAbs.mpr hdvd)
    rwa [Int.natCast_natAbs] at h
  have habsZ : |fourFormZ (x : ℤ) i| ≤ 6 * (N : ℤ) := by
    fin_cases i
    · change |fourFormZ (x : ℤ) 0| ≤ _; rw [fourFormZ_zero, abs_le]; constructor <;> omega
    · change |fourFormZ (x : ℤ) 1| ≤ _; rw [fourFormZ_one, abs_le]; constructor <;> omega
    · change |fourFormZ (x : ℤ) 2| ≤ _; rw [fourFormZ_two, abs_le]; constructor <;> omega
    · change |fourFormZ (x : ℤ) 3| ≤ _; rw [fourFormZ_three, abs_le]; constructor <;> omega
  exact_mod_cast le_trans hleZ habsZ

/-! ### 2. CRT Sieve, Chebyshev Cutoff, and Tail Estimate -/

private lemma card_filter_congr' {α : Type*} (s : Finset α) (p q : α → Prop)
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x ∈ s, p x ↔ q x) :
    (@Finset.filter α p dp s).card = (@Finset.filter α q dq s).card :=
  Finset.card_bij (fun x _ ↦ x)
    (fun x hx ↦ by
      rw [@Finset.mem_filter] at hx
      exact (@Finset.mem_filter α q dq s x).mpr ⟨hx.1, (h x hx.1).mp hx.2⟩)
    (fun _ _ _ _ hxy ↦ hxy)
    (fun x hx ↦ by
      rw [@Finset.mem_filter] at hx
      exact ⟨x, (@Finset.mem_filter α p dp s x).mpr ⟨hx.1, (h x hx.1).mpr hx.2⟩, rfl⟩)

private lemma mem_filter_iff' {α : Type*} {s : Finset α} {p : α → Prop}
    {d : DecidablePred p} {x : α} :
    x ∈ @Finset.filter α p d s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p d s x

private lemma exists_crt_allowed_finset (T : Finset (Fin 4)) :
    ∀ P : Finset ℕ, (∀ q ∈ P, q.Prime ∧ 5 ≤ q) →
      ∃ R : Finset (ZMod (6 * ∏ q ∈ P, q ^ 2)),
        R.card = ∏ q ∈ P, (q ^ 2 - T.card) ∧
        ∀ x : ℕ, (x : ZMod (6 * ∏ q ∈ P, q ^ 2)) ∈ R ↔
          x ≡ 1 [MOD 6] ∧ ∀ q ∈ P, ∀ i ∈ T, ¬ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i := by
  intro P hP
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨{(1 : ZMod (6 * ∏ q ∈ (∅ : Finset ℕ), q ^ 2))}, Finset.card_singleton _, fun x ↦ ?_⟩
    simp only [Finset.notMem_empty, false_implies, implies_true, and_true]
    change (x : ZMod 6) ∈ ({(1 : ZMod 6)} : Finset (ZMod 6)) ↔ x ≡ 1 [MOD 6]
    rw [Finset.mem_singleton, ← Nat.cast_one (R := ZMod 6)]
    exact ZMod.natCast_eq_natCast_iff x 1 6
  | @insert q P hqP ih =>
    obtain ⟨hq, hq5⟩ := hP q (Finset.mem_insert_self q P)
    obtain ⟨RP, hRP_card, hRP_mem⟩ := ih fun r hr ↦ hP r (Finset.mem_insert_of_mem hr)
    have hcop_q6 : Nat.Coprime q 6 := hq.coprime_iff_not_dvd.mpr fun hd ↦ by
      have hle6 := Nat.le_of_dvd (by decide) hd
      rcases (by omega : q = 5 ∨ q = 6) with rfl | rfl
      · exact absurd hd (by decide)
      · exact absurd hq (by decide)
    let m : ℕ := 6 * ∏ r ∈ P, r ^ 2
    have hcop_qm : Nat.Coprime q m := Nat.coprime_mul_iff_right.mpr
      ⟨hcop_q6, Nat.Coprime.prod_right fun r hr ↦ ((Nat.coprime_primes hq
         (hP r (Finset.mem_insert_of_mem hr)).1).mpr fun h ↦ hqP (h ▸ hr)).pow_right 2⟩
    let M' : ℕ := 6 * ∏ r ∈ insert q P, r ^ 2
    have hM'_eq : M' = m * q ^ 2 := by dsimp [M', m]; rw [Finset.prod_insert hqP]; ring
    let e := (ZMod.ringEquivCongr hM'_eq).trans (ZMod.chineseRemainder (hcop_qm.pow_left 2).symm)
    have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
    let Bq : Finset (ZMod (q ^ 2)) := T.image (intFormRes q)
    let Aq : Finset (ZMod (q ^ 2)) := Finset.univ \ Bq
    have hAq_card : Aq.card = q ^ 2 - T.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Bq), Finset.card_univ, ZMod.card,
        Finset.card_image_of_injective T (intFormRes_inj hq hq5)]
    let R' : Finset (ZMod M') := (RP ×ˢ Aq).map e.symm.toEquiv.toEmbedding
    refine ⟨R', ?_, fun x ↦ ?_⟩
    · rw [Finset.card_map, Finset.card_product, hRP_card, hAq_card, Finset.prod_insert hqP]; ring
    · have hex : (x : ZMod M') ∈ R' ↔ (x : ZMod m) ∈ RP ∧ (x : ZMod (q ^ 2)) ∈ Aq := by
        simp only [R', Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply,
          RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
        refine ⟨fun ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ⟨(_, _), ⟨hx1, hx2⟩, ?_⟩⟩
        · have he : e (x : ZMod M') = (u, v) := by rw [← huv, RingEquiv.apply_symm_apply]
          have hxm : e (x : ZMod M') = ((x : ZMod m), (x : ZMod (q ^ 2))) := by
            rw [map_natCast]; rfl
          rw [hxm, Prod.mk.injEq] at he; exact ⟨he.1 ▸ hu, he.2 ▸ hv⟩
        · apply e.injective; rw [RingEquiv.apply_symm_apply, map_natCast]; rfl
      rw [hex, hRP_mem x]
      have hAq_mem : (x : ZMod (q ^ 2)) ∈ Aq ↔
          ∀ i ∈ T, ¬ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i := by
        simp only [Aq, Bq, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
          true_and, not_exists, not_and]
        have hdvd_iff := fun i ↦ intFormZ_sq_dvd_iff_zmod (x : ℤ) hq hq5 i
        simp only [Int.cast_natCast] at hdvd_iff
        exact ⟨fun h i hi hdvd ↦ h i hi ((hdvd_iff i).mp hdvd).symm,
          fun h i hi heq ↦ h i hi ((hdvd_iff i).mpr heq.symm)⟩
      rw [hAq_mem]; simp only [Finset.mem_insert, forall_eq_or_imp]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

private lemma card_Icc_filter_zmod_eq {M k : ℕ} (hM : 0 < M) (u : ZMod M) :
    ((Finset.Icc 1 (k * M)).filter (fun x : ℕ ↦ (x : ZMod M) = u)).card = k := by
  have : NeZero M := ⟨hM.ne'⟩
  let u₀ : ℕ := if u.val = 0 then M else u.val
  have hu₀_pos : 1 ≤ u₀ := by dsimp [u₀]; split_ifs <;> omega
  have hu₀_le : u₀ ≤ M := by have := ZMod.val_lt u; dsimp [u₀]; split_ifs <;> omega
  have hu₀_cast : (u₀ : ZMod M) = u := by
    dsimp [u₀]; split_ifs with h
    · rw [ZMod.natCast_self]; exact ((ZMod.val_eq_zero u).mp h).symm
    · exact ZMod.natCast_zmod_val u
  suffices h : (Finset.range k).card =
      ((Finset.Icc 1 (k * M)).filter (fun x : ℕ ↦ (x : ZMod M) = u)).card by
    rw [← h, Finset.card_range]
  refine Finset.card_bij (fun j _ ↦ M * j + u₀) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by nlinarith) ?_
  · rw [Finset.mem_range] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, by simp [hu₀_cast]⟩
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxI, hxu⟩
    have ⟨hx1, hxk⟩ := Finset.mem_Icc.mp hxI
    have hmod : x % M = u.val := by rw [← hxu, ZMod.val_natCast]
    have hdiv := Nat.div_add_mod x M
    refine ⟨if u.val = 0 then x / M - 1 else x / M, Finset.mem_range.mpr ?_, ?_⟩
    · split_ifs with hz
      · have hMx : M ≤ x := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
        have h1 : 1 ≤ x / M := Nat.div_pos hMx hM
        have h2 : x / M ≤ k := Nat.div_le_of_le_mul (by linarith)
        omega
      · by_contra hge; push Not at hge
        have h1 : 1 ≤ u.val := Nat.pos_of_ne_zero hz
        nlinarith
    · dsimp [u₀]; split_ifs with hz
      · have hMx : M ≤ x := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
        have h1 : 1 ≤ x / M := Nat.div_pos hMx hM
        have hsub : M * (x / M - 1) + M = M * (x / M) := by
          rw [← Nat.mul_add_one, show x / M - 1 + 1 = x / M by omega]
        omega
      · omega

/-- Uniform discrepancy bound for integers in `[1, N]` falling in a subset `R ⊆ ZMod M`. -/
theorem card_Icc_filter_zmod_mem_sub_le {M N : ℕ} (hM : 0 < M) (R : Finset (ZMod M)) :
    |(((Finset.Icc 1 N).filter (fun x : ℕ ↦ (x : ZMod M) ∈ R)).card : ℝ) -
        (N : ℝ) * (R.card : ℝ) / (M : ℝ)| ≤ (R.card : ℝ) := by
  let k : ℕ := N / M
  have hkM : k * M ≤ N := Nat.div_mul_le_self N M
  have hN_eq : N = k * M + N % M := by rw [mul_comm k M]; exact (Nat.div_add_mod N M).symm
  have hdisj : Disjoint ((Finset.Icc 1 (k * M)).filter (fun x : ℕ ↦ (x : ZMod M) ∈ R))
      ((Finset.Ioc (k * M) N).filter (fun x : ℕ ↦ (x : ZMod M) ∈ R)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx2).1).1
    omega
  have hmain_card : ((Finset.Icc 1 (k * M)).filter (fun x : ℕ ↦ (x : ZMod M) ∈ R)).card =
      R.card * k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ ↦ (x : ZMod M))
      (s := (Finset.Icc 1 (k * M)).filter (fun x : ℕ ↦ (x : ZMod M) ∈ R)) (t := R)
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2)]
    have hcongr : ∑ u ∈ R, (((Finset.Icc 1 (k * M)).filter (fun x : ℕ ↦ (x : ZMod M) ∈ R)).filter
        (fun x : ℕ ↦ (x : ZMod M) = u)).card = ∑ _u ∈ R, k := by
      refine Finset.sum_congr rfl fun u huR ↦ ?_
      have hf : ((Finset.Icc 1 (k * M)).filter (fun x : ℕ ↦ (x : ZMod M) ∈ R)).filter
          (fun x : ℕ ↦ (x : ZMod M) = u) =
          (Finset.Icc 1 (k * M)).filter (fun x : ℕ ↦ (x : ZMod M) = u) := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ huR⟩, h.2⟩⟩
      rw [hf, card_Icc_filter_zmod_eq hM u]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  have hrem_card : ((Finset.Ioc (k * M) N).filter (fun x : ℕ ↦ (x : ZMod M) ∈ R)).card ≤
      R.card := by
    refine Finset.card_le_card_of_injOn (fun x : ℕ ↦ (x : ZMod M))
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2) fun x₁ hx₁ x₂ hx₂ hcast ↦ ?_
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hx₁ hx₂
    have : NeZero M := ⟨hM.ne'⟩
    have hmod : x₁ % M = x₂ % M := by
      have hm := (ZMod.natCast_eq_natCast_iff x₁ x₂ M).mp hcast; rwa [Nat.ModEq] at hm
    have hdiv_eq : ∀ y : ℕ, k * M < y → y ≤ N → y / M = k := fun y hy1 hy2 ↦ by
      have hlt : y < (k + 1) * M := by have := Nat.mod_lt N hM; nlinarith
      have hdy := Nat.div_add_mod y M; have hry := Nat.mod_lt y hM
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
      · have hm := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hlt')
        rw [Nat.mul_succ, mul_comm M k] at hm; omega
      · have hm := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hgt')
        rw [mul_comm M (k + 1)] at hm; omega
    have hq1 := hdiv_eq x₁ hx₁.1.1 hx₁.1.2
    have hq2 := hdiv_eq x₂ hx₂.1.1 hx₂.1.2
    rw [← Nat.div_add_mod x₁ M, ← Nat.div_add_mod x₂ M, hq1, hq2, hmod]
  have hIcc : Finset.Icc 1 N = Finset.Icc 1 (k * M) ∪ Finset.Ioc (k * M) N := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hcard_eq : ((Finset.Icc 1 N).filter (fun x : ℕ ↦ (x : ZMod M) ∈ R)).card =
      R.card * k + ((Finset.Ioc (k * M) N).filter (fun x : ℕ ↦ (x : ZMod M) ∈ R)).card := by
    rw [hIcc, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hmain_card]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_r : (N : ℝ) = (k : ℝ) * (M : ℝ) + ((N % M : ℕ) : ℝ) := by exact_mod_cast hN_eq
  have hfrac : (N : ℝ) * (R.card : ℝ) / (M : ℝ) =
      (R.card : ℝ) * (k : ℝ) + ((N % M : ℕ) : ℝ) * (R.card : ℝ) / (M : ℝ) := by
    rw [hN_r, add_mul, add_div, mul_comm (k : ℝ) (M : ℝ), mul_assoc,
      mul_div_cancel_left₀ _ hM_pos.ne', mul_comm (k : ℝ) (R.card : ℝ)]
  have hrem_mod : ((N % M : ℕ) : ℝ) * (R.card : ℝ) / (M : ℝ) ≤ (R.card : ℝ) := by
    rw [div_le_iff₀ hM_pos, mul_comm ((N % M : ℕ) : ℝ) (R.card : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mod_lt N hM).le) (Nat.cast_nonneg _)
  have hrem_nn : 0 ≤ ((N % M : ℕ) : ℝ) * (R.card : ℝ) / (M : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hM_pos.le
  have hrem_r : (((Finset.Ioc (k * M) N).filter (fun x : ℕ ↦ (x : ZMod M) ∈ R)).card : ℝ) ≤
      (R.card : ℝ) := by exact_mod_cast hrem_card
  rw [hcard_eq, Nat.cast_add, Nat.cast_mul, hfrac, abs_le]; constructor <;> linarith

/-- CRT sieve main term for integers `1 ≤ x ≤ X` with `x ≡ 1 [MOD 6]` avoiding prime squares
`5 ≤ q ≤ z` across all forms in `T`. -/
theorem sieve_count_approx (T : Finset (Fin 4)) {X z : ℝ} (hX : 0 ≤ X) :
    let P := (Nat.primesLE ⌊z⌋₊).filter (5 ≤ ·)
    let Q := ∏ q ∈ P, q ^ 2
    let A := ((Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦
      x ≡ 1 [MOD 6] ∧ ∀ q ∈ P, ∀ i ∈ T, ¬ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i)).card
    |(A : ℝ) - (X / 6) * ∏ q ∈ P, (1 - (T.card : ℝ) / (q : ℝ) ^ 2)| ≤ 2 * (Q : ℝ) := by
  intro P Q A
  have hP : ∀ q ∈ P, q.Prime ∧ 5 ≤ q := fun q hq ↦
    ⟨Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  obtain ⟨R, hR_card, hR_mem⟩ := exists_crt_allowed_finset T P hP
  let M : ℕ := 6 * Q
  have hQ_pos : 0 < Q := Finset.prod_pos fun q hq ↦ pow_pos (hP q hq).1.pos 2
  have hM_pos : 0 < M := by positivity
  have hA_eq : A = ((Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦ (x : ZMod M) ∈ R)).card := by
    refine card_filter_congr' (Finset.Icc 1 ⌊X⌋₊) _ _ fun x _ ↦ (hR_mem x).symm
  have hbound := card_Icc_filter_zmod_mem_sub_le (N := ⌊X⌋₊) hM_pos R
  rw [← hA_eq] at hbound
  have hT_le_sq : ∀ q ∈ P, T.card ≤ q ^ 2 := fun q hq ↦ by
    have := (hP q hq).2; have hTc : T.card ≤ 4 := le_trans (Finset.card_le_univ T) (by simp)
    nlinarith
  have hR_le_Q : (R.card : ℝ) ≤ (Q : ℝ) := by
    rw [hR_card]; exact_mod_cast Finset.prod_le_prod (s := P) fun q _ ↦ Nat.sub_le (q ^ 2) T.card
  have hR_div_eq : (R.card : ℝ) / (M : ℝ) =
      (1 / 6 : ℝ) * ∏ q ∈ P, (1 - (T.card : ℝ) / (q : ℝ) ^ 2) := by
    have hM_r : (M : ℝ) = 6 * (Q : ℝ) := by exact_mod_cast rfl
    have hR_r : (R.card : ℝ) = ∏ q ∈ P, ((q : ℝ) ^ 2 - (T.card : ℝ)) := by
      rw [hR_card, Nat.cast_prod]; refine Finset.prod_congr rfl fun q hq ↦ ?_
      rw [Nat.cast_sub (hT_le_sq q hq), Nat.cast_pow]
    have hQ_r : (Q : ℝ) = ∏ q ∈ P, (q : ℝ) ^ 2 := by simp [Q]
    rw [hM_r, hR_r, hQ_r,
      show (∏ q ∈ P, ((q : ℝ) ^ 2 - (T.card : ℝ))) / (6 * ∏ q ∈ P, (q : ℝ) ^ 2) =
        (1 / 6 : ℝ) * ((∏ q ∈ P, ((q : ℝ) ^ 2 - (T.card : ℝ))) / ∏ q ∈ P, (q : ℝ) ^ 2) by ring,
      ← Finset.prod_div_distrib]
    congr 1; refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP q hq).1.ne_zero
    field_simp
  have hprod_nn : 0 ≤ (R.card : ℝ) / (M : ℝ) := by positivity
  have hprod_le_one : (R.card : ℝ) / (M : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hM_pos)).mpr
      (hR_le_Q.trans (by exact_mod_cast (by omega : Q ≤ M)))
  have hdiff_X : |(⌊X⌋₊ : ℝ) * (R.card : ℝ) / (M : ℝ) -
      (X / 6) * ∏ q ∈ P, (1 - (T.card : ℝ) / (q : ℝ) ^ 2)| ≤ (Q : ℝ) := by
    rw [show (X / 6) * ∏ q ∈ P, (1 - (T.card : ℝ) / (q : ℝ) ^ 2) =
        X * ((R.card : ℝ) / (M : ℝ)) by rw [hR_div_eq]; ring,
      show (⌊X⌋₊ : ℝ) * (R.card : ℝ) / (M : ℝ) = (⌊X⌋₊ : ℝ) * ((R.card : ℝ) / (M : ℝ)) by ring,
      ← sub_mul, abs_mul, abs_of_nonneg hprod_nn]
    have habsX : |(⌊X⌋₊ : ℝ) - X| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Nat.floor_le hX, Nat.lt_floor_add_one X]
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
    calc |(⌊X⌋₊ : ℝ) - X| * ((R.card : ℝ) / (M : ℝ)) ≤ 1 * 1 :=
          mul_le_mul habsX hprod_le_one hprod_nn zero_le_one
      _ ≤ (Q : ℝ) := by linarith
  have htri := abs_sub_le (A : ℝ) ((⌊X⌋₊ : ℝ) * (R.card : ℝ) / (M : ℝ))
    ((X / 6) * ∏ q ∈ P, (1 - (T.card : ℝ) / (q : ℝ) ^ 2))
  linarith

/-- Chebyshev bound `∏_{5 ≤ q ≤ (1/4) log X} q^2 ≤ X^(log 2)`. -/
theorem prod_primes_sq_le_rpow_log_two {X : ℝ} (hX : 1 ≤ X) :
    ((∏ q ∈ (Nat.primesLE ⌊(1 / 4 : ℝ) * Real.log X⌋₊).filter (5 ≤ ·), q ^ 2 : ℕ) : ℝ) ≤
      X ^ Real.log 2 := by
  let z : ℝ := (1 / 4 : ℝ) * Real.log X
  let P := (Nat.primesLE ⌊z⌋₊).filter (5 ≤ ·)
  let Q : ℕ := ∏ q ∈ P, q ^ 2
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
    exact_mod_cast Finset.prod_pos fun q hq ↦
      pow_pos (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1).pos 2
  have hlogQ : Real.log (Q : ℝ) ≤ 2 * Chebyshev.theta z := by
    rw [show (Q : ℝ) = ∏ q ∈ P, (q : ℝ) ^ 2 by simp [Q],
      Real.log_prod (s := P) (f := fun q ↦ (q : ℝ) ^ 2) fun q hq ↦
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr
          (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1).ne_zero)]
    simp_rw [Real.log_pow, Nat.cast_ofNat, ← Finset.mul_sum]
    rw [Chebyshev.theta_eq_sum_primesLE z]
    have hle : ∑ q ∈ P, Real.log (q : ℝ) ≤ ∑ q ∈ Nat.primesLE ⌊z⌋₊, Real.log (q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (5 ≤ ·) _) fun q hq _ ↦
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_le)
    linarith
  have htheta : 2 * Chebyshev.theta z ≤ Real.log 2 * Real.log X := by
    have hz_nn : 0 ≤ z := mul_nonneg (by norm_num) (Real.log_nonneg hX)
    have h1 := Chebyshev.theta_le_log4_mul_x hz_nn
    rw [show Real.log 4 = 2 * Real.log 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]] at h1
    dsimp [z] at h1; linarith
  have hlog_rpow : Real.log (Q : ℝ) ≤ Real.log (X ^ Real.log 2) := by
    rw [Real.log_rpow (by linarith : 0 < X)]; linarith
  exact (Real.log_le_log_iff hQ_pos (Real.rpow_pos_of_pos (by linarith) _)).mp hlog_rpow

private lemma sum_Ioc_one_div_sq_le (M K : ℕ) (hM : 1 ≤ M) :
    ∑ q ∈ Finset.Ioc M K, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  rcases le_or_gt K M with hKM | hMK
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hterm : ∀ q ∈ Finset.Ioc M K,
        (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) := fun q hq ↦ by
      have hqm : M + 1 ≤ q := (Finset.mem_Ioc.mp hq).1
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
      rw [show 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) = 1 / (((q : ℝ) - 1) * (q : ℝ)) by
        have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (q : ℝ) ≠ 0 := by linarith
        field_simp; ring]
      exact div_le_div_of_nonneg_left zero_le_one
        (mul_pos (by linarith) (by linarith)) (by nlinarith)
    have htele : ∑ q ∈ Finset.Ioc M K, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) =
        1 / (M : ℝ) - 1 / (K : ℝ) := by
      have hbij : ∑ q ∈ Finset.Ioc M K, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) =
          ∑ j ∈ Finset.range (K - M),
            (1 / ((M + j : ℕ) : ℝ) - 1 / ((M + (j + 1) : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun q _ ↦ q - (M + 1))
          (fun q hq ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ioc] at hq; omega))
          (fun q₁ hq₁ q₂ hq₂ h ↦ by rw [Finset.mem_Ioc] at hq₁ hq₂; omega)
          (fun j hj ↦ ⟨M + 1 + j, Finset.mem_Ioc.mpr
            ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩, by omega⟩) fun q hq ↦ ?_
        have hqm : M + 1 ≤ q := (Finset.mem_Ioc.mp hq).1
        rw [show M + (q - (M + 1)) = q - 1 by omega,
          show M + (q - (M + 1) + 1) = q by omega, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hbij, Finset.sum_range_sub' (fun j : ℕ ↦ 1 / ((M + j : ℕ) : ℝ)) (K - M)]
      simp only [add_zero, Nat.add_sub_of_le hMK.le]
    calc ∑ q ∈ Finset.Ioc M K, (1 : ℝ) / (q : ℝ) ^ 2
        ≤ ∑ q ∈ Finset.Ioc M K, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) := Finset.sum_le_sum hterm
      _ = 1 / (M : ℝ) - 1 / (K : ℝ) := htele
      _ ≤ 1 / (M : ℝ) := sub_le_self _ (by positivity)

/-- Tail bound between the small-prime sieve count and the squarefree count (using
`Squarefree (fourFormZ (x : ℤ) i).natAbs`, equivalent via `Int.squarefree_natAbs`). -/
theorem sieve_tail_sub_le (T : Finset (Fin 4)) {X z : ℝ} (hX : 1 ≤ X) (hz1 : 1 ≤ ⌊z⌋₊) :
    let P := (Nat.primesLE ⌊z⌋₊).filter (5 ≤ ·)
    let A := ((Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦
      x ≡ 1 [MOD 6] ∧ ∀ q ∈ P, ∀ i ∈ T, ¬ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i)).card
    let N := ((Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦
      x ≡ 1 [MOD 6] ∧ ∀ i ∈ T, Squarefree (fourFormZ (x : ℤ) i).natAbs)).card
    0 ≤ (A : ℝ) - (N : ℝ) ∧
      (A : ℝ) - (N : ℝ) ≤ 4 * (X / (⌊z⌋₊ : ℝ) + Real.sqrt (6 * X)) := by
  intro P A N
  let S := (Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦
    x ≡ 1 [MOD 6] ∧ ∀ q ∈ P, ∀ i ∈ T, ¬ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i)
  let G := (Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦
    x ≡ 1 [MOD 6] ∧ ∀ i ∈ T, Squarefree (fourFormZ (x : ℤ) i).natAbs)
  have hA_eq : A = S.card := by refine card_filter_congr' _ _ _ fun _ _ ↦ Iff.rfl
  have hN_eq : N = G.card := by refine card_filter_congr' _ _ _ fun _ _ ↦ Iff.rfl
  rw [hA_eq, hN_eq]
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hsub_GS : G ⊆ S := by
    intro x hx; rw [mem_filter_iff'] at hx ⊢
    refine ⟨hx.1, hx.2.1, fun q hq i hi hdvd ↦ ?_⟩
    have hnsq : ¬ Squarefree (fourFormZ (x : ℤ) i) :=
      (not_squarefree_fourFormZ_iff (Int.natCast_modEq_iff.mpr hx.2.1) i).mpr
        ⟨q, Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1,
          (Finset.mem_filter.mp hq).2, hdvd⟩
    exact hnsq (Int.squarefree_natAbs.mp (hx.2.2 i hi))
  have hNA : G.card ≤ S.card := Finset.card_le_card hsub_GS
  refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr hNA), ?_⟩
  let M : ℕ := ⌊z⌋₊; let K : ℕ := Nat.sqrt (6 * ⌊X⌋₊)
  let Qtail := (Finset.Ioc M K).filter (fun q ↦ q.Prime ∧ 5 ≤ q)
  have hdiff_sub : S \ G ⊆ T.biUnion (fun i ↦ Qtail.biUnion (fun q ↦
      (Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i))) := by
    intro x hx
    rw [Finset.mem_sdiff, mem_filter_iff', mem_filter_iff'] at hx
    rcases hx with ⟨⟨hxI, hx6, hxP⟩, hnotG⟩
    have hnot_sf : ¬ ∀ i ∈ T, Squarefree (fourFormZ (x : ℤ) i).natAbs := fun h ↦ hnotG ⟨hxI, hx6, h⟩
    push Not at hnot_sf; obtain ⟨i, hi, hnsq_abs⟩ := hnot_sf
    have hnsq : ¬ Squarefree (fourFormZ (x : ℤ) i) := fun h ↦ hnsq_abs (Int.squarefree_natAbs.mpr h)
    obtain ⟨q, hq, hq5, hdvd⟩ :=
      (not_squarefree_fourFormZ_iff (Int.natCast_modEq_iff.mpr hx6) i).mp hnsq
    have hq_gt : M < q := by
      by_contra hle
      exact hxP q (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hq⟩, hq5⟩) i hi hdvd
    have hxb := Finset.mem_Icc.mp hxI
    have hq_le : q ≤ K := Nat.le_sqrt.mpr
      (by simpa [sq] using sq_le_six_mul_of_dvd_fourFormZ hxb.1 hxb.2 hx6 hq i hdvd)
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨q,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hq_le⟩, hq, hq5⟩,
      Finset.mem_filter.mpr ⟨hxI, hdvd⟩⟩⟩
  have hsingle : ∀ i : Fin 4, ∀ q ∈ Qtail,
      ((Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i)).card ≤
        ⌊X⌋₊ / q ^ 2 + 1 := fun i q hq ↦ by
    have hqm := (Finset.mem_filter.mp hq).2
    have hq_pos : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hqm.1.pos
    have : NeZero (q ^ 2) := ⟨by omega⟩
    have hfilt : (Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i) =
        (Finset.Ioc 0 ⌊X⌋₊).filter
          (fun x : ℕ ↦ (x : ℤ) ≡ ((intFormRes q i).val : ℤ) [ZMOD ((q ^ 2 : ℕ) : ℤ)]) := by
      rw [show Finset.Icc 1 ⌊X⌋₊ = Finset.Ioc 0 ⌊X⌋₊ from by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
      refine Finset.filter_congr fun x _ ↦ ?_
      rw [intFormZ_sq_dvd_iff_zmod (x : ℤ) hqm.1 hqm.2 i, Int.modEq_iff_dvd,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hval : (((intFormRes q i).val : ℤ) : ZMod (q ^ 2)) = intFormRes q i := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      simp only [Int.cast_sub, Int.cast_natCast, hval]; rw [eq_comm, sub_eq_zero, eq_comm]
    rw [hfilt]; exact Nat.card_Ioc_filter_modEq_le hq_pos ((intFormRes q i).val : ℤ)
  have hQtail_sum : ∀ i : Fin 4,
      (∑ q ∈ Qtail, (((Finset.Icc 1 ⌊X⌋₊).filter
        (fun x : ℕ ↦ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i)).card : ℝ)) ≤
        X / (M : ℝ) + Real.sqrt (6 * X) := fun i ↦ by
    have h1 : (∑ q ∈ Qtail, (((Finset.Icc 1 ⌊X⌋₊).filter
        (fun x : ℕ ↦ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i)).card : ℝ)) ≤
        ∑ q ∈ Qtail, ((⌊X⌋₊ / q ^ 2 + 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum fun q hq ↦ by exact_mod_cast hsingle i q hq
    have h2 : ∑ q ∈ Qtail, ((⌊X⌋₊ / q ^ 2 + 1 : ℕ) : ℝ) ≤
        ∑ q ∈ Finset.Ioc M K, (X / (q : ℝ) ^ 2 + 1) := by
      refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
      have hq_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by
        have := (Finset.mem_filter.mp hq).2.1.pos; positivity
      have hdiv_le : ((⌊X⌋₊ / q ^ 2 : ℕ) : ℝ) ≤ X / (q : ℝ) ^ 2 := by
        rw [le_div_iff₀ hq_pos]
        have hnat : ((⌊X⌋₊ / q ^ 2 : ℕ) : ℝ) * (q : ℝ) ^ 2 ≤ (⌊X⌋₊ : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self ⌊X⌋₊ (q ^ 2)
        exact hnat.trans (Nat.floor_le hX0)
      rw [Nat.cast_add, Nat.cast_one]; linarith
    have h3 : ∑ q ∈ Finset.Ioc M K, (X / (q : ℝ) ^ 2 + 1) =
        X * ∑ q ∈ Finset.Ioc M K, (1 : ℝ) / (q : ℝ) ^ 2 + ((Finset.Ioc M K).card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; simp_rw [div_eq_mul_one_div X]; rw [← Finset.mul_sum]
    have hcard_Ioc : ((Finset.Ioc M K).card : ℝ) ≤ Real.sqrt (6 * X) := by
      refine (Nat.cast_le.mpr (by rw [Nat.card_Ioc]; omega : (Finset.Ioc M K).card ≤ K)).trans ?_
      refine Real.le_sqrt_of_sq_le ?_
      have hK_sq : (K : ℝ) ^ 2 ≤ (6 * (⌊X⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [sq] using Nat.sqrt_le (6 * ⌊X⌋₊) : K ^ 2 ≤ 6 * ⌊X⌋₊)
      linarith [Nat.floor_le hX0]
    calc _ ≤ ∑ q ∈ Finset.Ioc M K, (X / (q : ℝ) ^ 2 + 1) := h1.trans h2
      _ = X * ∑ q ∈ Finset.Ioc M K, (1 : ℝ) / (q : ℝ) ^ 2 + ((Finset.Ioc M K).card : ℝ) := h3
      _ ≤ X * (1 / (M : ℝ)) + Real.sqrt (6 * X) :=
          add_le_add (mul_le_mul_of_nonneg_left (sum_Ioc_one_div_sq_le M K hz1) hX0) hcard_Ioc
      _ = X / (M : ℝ) + Real.sqrt (6 * X) := by ring
  have hcard_diff : S.card - G.card ≤ ∑ i ∈ T, ∑ q ∈ Qtail,
      ((Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i)).card := by
    rw [← Finset.card_sdiff_of_subset hsub_GS]
    exact (Finset.card_le_card hdiff_sub).trans
      ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
  rw [← Nat.cast_sub hNA]
  have hT_le : (T.card : ℝ) ≤ 4 := by exact_mod_cast le_trans (Finset.card_le_univ T) (by simp)
  have hc : ((S.card - G.card : ℕ) : ℝ) ≤ ∑ i ∈ T, ∑ q ∈ Qtail, (((Finset.Icc 1 ⌊X⌋₊).filter
      (fun x : ℕ ↦ (q : ℤ) ^ 2 ∣ fourFormZ (x : ℤ) i)).card : ℝ) := by exact_mod_cast hcard_diff
  exact ((hc.trans (Finset.sum_le_sum fun i _ ↦ hQtail_sum i)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])).trans
    (mul_le_mul_of_nonneg_right hT_le (by positivity))

/-- Truncated prime products `∏_{5 ≤ q ≤ z} (1 - j / q^2)` converge to `dFactor j`. -/
theorem tendsto_prod_primesLE_dFactor (j : ℕ) :
    Filter.Tendsto
      (fun z : ℝ ↦
        ∏ q ∈ (Nat.primesLE ⌊z⌋₊).filter (5 ≤ ·), (1 - (j : ℝ) / (q : ℝ) ^ 2))
      Filter.atTop (nhds (dFactor j)) := by
  let T := {q : Nat.Primes // 5 ≤ (q : ℕ)}
  let f : T → ℝ := fun q ↦ 1 - (j : ℝ) / (q : ℝ) ^ 2
  let toNat : T → ℕ := fun q ↦ (q.1 : ℕ)
  have htoNat_inj : Function.Injective toNat := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hg : Summable (fun q : T ↦ -(j : ℝ) / (q : ℝ) ^ 2) := by
    have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by simp
    simpa [div_eq_mul_inv, neg_div] using (hnat.comp_injective htoNat_inj).mul_left (-(j : ℝ))
  have hmult : Multipliable f := by
    rw [show f = fun q : T ↦ 1 + -(j : ℝ) / (q : ℝ) ^ 2 from
      by ext q; dsimp [f]; rw [sub_eq_add_neg, neg_div]]
    exact Real.multipliable_one_add_of_summable hg
  have hprod : Filter.Tendsto (fun s : Finset T ↦ ∏ q ∈ s, f q)
      Filter.atTop (nhds (dFactor j)) := by rw [dFactor_def]; exact hmult.hasProd
  let g : ℝ → Finset T := fun z ↦
    ((Nat.primesLE ⌊z⌋₊).filter (5 ≤ ·)).preimage toNat (fun _ _ _ _ h ↦ htoNat_inj h)
  have hg_atTop : Filter.Tendsto g Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro s₀
    refine ⟨((s₀.sup toNat : ℕ) : ℝ), fun z hz q hq ↦ Finset.mem_preimage.mpr (Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨(Finset.le_sup (f := toNat) hq).trans (Nat.le_floor hz), q.1.2⟩,
       q.2⟩)⟩
  refine (hprod.comp hg_atTop).congr fun z ↦ ?_
  refine Finset.prod_preimage toNat ((Nat.primesLE ⌊z⌋₊).filter (5 ≤ ·))
    (fun _ _ _ _ h ↦ htoNat_inj h) (fun q ↦ 1 - (j : ℝ) / (q : ℝ) ^ 2)
    fun q hq hnot ↦ False.elim ?_
  obtain ⟨hq_le, hq5⟩ := Finset.mem_filter.mp hq
  exact hnot ⟨⟨⟨q, (Nat.mem_primesLE.mp hq_le).2⟩, hq5⟩, rfl⟩

/-- Approximation `|{1 ≤ x ≤ X | x ≡ 1 [MOD 6]}| = X / 6 + O(1)`. -/
theorem card_base_mod_six_approx {X : ℝ} (hX : 0 ≤ X) :
    |(((Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦ x ≡ 1 [MOD 6])).card : ℝ) - X / 6| ≤ 2 := by
  have hbound := card_Icc_filter_zmod_mem_sub_le (M := 6) (N := ⌊X⌋₊) (by decide)
    ({(1 : ZMod 6)} : Finset (ZMod 6))
  have hfilt : (Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦ (x : ZMod 6) ∈ ({1} : Finset (ZMod 6))) =
      (Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦ x ≡ 1 [MOD 6]) :=
    Finset.filter_congr fun x _ ↦ by
      rw [Finset.mem_singleton, ← Nat.cast_one (R := ZMod 6)]
      exact ZMod.natCast_eq_natCast_iff x 1 6
  rw [hfilt, Finset.card_singleton, Nat.cast_one, Nat.cast_ofNat] at hbound
  have hX_diff : |(⌊X⌋₊ : ℝ) * 1 / 6 - X / 6| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [Nat.floor_le hX, Nat.lt_floor_add_one X]
  let C : ℝ := ((Finset.Icc 1 ⌊X⌋₊).filter (fun x : ℕ ↦ x ≡ 1 [MOD 6])).card
  have htri := abs_add_le (C - (⌊X⌋₊ : ℝ) * 1 / 6) ((⌊X⌋₊ : ℝ) * 1 / 6 - X / 6)
  rw [show C - (⌊X⌋₊ : ℝ) * 1 / 6 + ((⌊X⌋₊ : ℝ) * 1 / 6 - X / 6) = C - X / 6 by ring] at htri
  change |C - X / 6| ≤ 2; linarith

/-- Convergence `1 / ⌊(1/4) log X⌋₊ → 0` as `X → ∞`. -/
theorem tendsto_one_div_floor_quarter_log :
    Filter.Tendsto (fun X : ℝ ↦ (1 : ℝ) / ((⌊(1 / 4 : ℝ) * Real.log X⌋₊ : ℝ)))
      Filter.atTop (nhds 0) := by
  have hz_atTop : Filter.Tendsto (fun X : ℝ ↦ (1 / 4 : ℝ) * Real.log X) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) Real.tendsto_log_atTop
  have hfl_atTop : Filter.Tendsto (fun X : ℝ ↦ (⌊(1 / 4 : ℝ) * Real.log X⌋₊ : ℝ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp hz_atTop (max b 0 + 1)
    refine ⟨B, fun X hX ↦ by
      have := hB X hX
      linarith [sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one ((1 / 4 : ℝ) * Real.log X)),
        le_max_left b 0]⟩
  simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hfl_atTop

end

end Papers.arxiv_2610_07214
