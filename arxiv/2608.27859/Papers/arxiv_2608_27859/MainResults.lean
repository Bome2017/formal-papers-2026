module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Saraogi, "Improved Subexponential
   Upper Bounds for $3$-Restricted Matching Vector Families", arXiv:2608.27859 (v1),
   https://arxiv.org/abs/2608.27859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_27859.CollisionRecurrence
public import Papers.arxiv_2608_27859.Defs
public import Papers.arxiv_2608_27859.MatchingVectorCode

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Main Asymptotic Bounds: Theorem 3 and Corollary 4

This module completes the formalization of the main results (Theorem 3, `thm:mvf-upper`, and
Corollary 4, `cor:mvc-lower`) of Sidhant Saraogi, *"Improved Subexponential Upper Bounds for
$3$-Restricted Matching Vector Families"* (`arXiv:2608.27859v1`), building on the collision-class
recurrence and unified power bound $K^s \le m^n n^{4 s^2}$ in `CollisionRecurrence`:

- **Logarithmic upper bound (`main.tex` lines 199–215)**:
  $\log K \le 21 \sqrt{n \log m \log n}$ for every $3$-restricted MVF $(u, v)$ in $\mathbb{Z}_m^n$
  with $m \ge 2$ and $n \ge 4$ (`log_card_le_of_isRestrictedMVF_three`).
- **Theorem 3 (`thm:mvf-upper`, `intro.tex` lines 79–92, `main.tex` lines 147–216)**:
  $\mathrm{MV}(m, n, 3) \le 2^{C \sqrt{n \log m \log n}}$ for every $n \ge 2$ and
  $2 \le m \le \sqrt{n}$ (`mvf_three_restricted_upper_bound`), and the constant-$m$ specialization
  $\mathrm{MV}(m, n, 3) \le 2^{C_m \sqrt{n \log n}}$ (`mvf_three_restricted_upper_bound_const`).
- **Corollary 4 (`cor:mvc-lower`, `intro.tex` lines 96–105)**:
  Every $3$-query matching vector code obtained from a $3$-restricted MVF in $\mathbb{Z}_m^n$ with
  $2 \le m \le \sqrt{n}$, message length $K \ge 3$ (so $\log \log K > 0$), and codeword length
  $N = m^n$ satisfies $N \ge \exp(c (\log K)^2 / \log \log K)$ (`three_query_mvc_lower_bound` and
  `exists_threeQueryMVCode_lower_bound`).
- **Non-vacuity and boundary witnesses**: `exists_nondegenerate_typicalThreeRestrictedMVF`
  ($m = 6, n = 36, K = 3$, jointly satisfying $2 \le m \le \sqrt{n}$, $3 \le K$,
  `IsTypicalThreeRestrictedMVF`, `ThreeQueryMVCode`, and `IsLocallyDecodableCode`) and
  `exists_not_isTypicalThreeRestrictedMVF_primePow` ($m = 4$ obstruction).
-/

namespace Papers.arxiv_2608_27859

public section

/-! ## Power Bound $K^s \le m^n n^{4 s^2}$ and Main Asymptotic Results -/

/-- Elementary binomial lower bound $K^s \le s^s \binom{K}{s}$ for all $s \le K$
(`main.tex` line 209: $\binom{K}{s} \ge (K / s)^s$). -/
theorem pow_le_pow_self_mul_choose : ∀ (s K : ℕ), s ≤ K → K ^ s ≤ s ^ s * K.choose s
  | 0, K, _ => by simp
  | s + 1, K, hsK => by
    rcases eq_zero_or_pos s with rfl | hs_pos
    · simp
    · have hK_pos : 1 ≤ K := by omega
      have hK_eq : K - 1 + 1 = K := Nat.sub_add_cancel hK_pos
      have hs_le : s ≤ K - 1 := by omega
      have hcross : s * K ≤ (s + 1) * (K - 1) := by
        have : s * K + (K - (s + 1)) = (s + 1) * (K - 1) := by
          zify [hK_pos, hsK]
          ring
        omega
      have hpow_cross : s ^ s * K ^ s ≤ (s + 1) ^ s * (K - 1) ^ s := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left hcross s
      have ih := pow_le_pow_self_mul_choose s (K - 1) hs_le
      have hchoose_id : K * (K - 1).choose s = (s + 1) * K.choose (s + 1) := by
        have h1 := Nat.add_one_mul_choose_eq (K - 1) s
        rwa [hK_eq, mul_comm (K.choose (s + 1)) (s + 1)] at h1
      have hmul : s ^ s * K ^ (s + 1) ≤ s ^ s * ((s + 1) ^ (s + 1) * K.choose (s + 1)) := by
        calc s ^ s * K ^ (s + 1)
            = (s ^ s * K ^ s) * K := by rw [pow_succ, mul_assoc]
          _ ≤ ((s + 1) ^ s * (K - 1) ^ s) * K := Nat.mul_le_mul_right K hpow_cross
          _ = (s + 1) ^ s * ((K - 1) ^ s * K) := by ring
          _ ≤ (s + 1) ^ s * ((s ^ s * (K - 1).choose s) * K) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right K ih)
          _ = s ^ s * (s + 1) ^ s * (K * (K - 1).choose s) := by ring
          _ = s ^ s * (s + 1) ^ s * ((s + 1) * K.choose (s + 1)) := by rw [hchoose_id]
          _ = s ^ s * ((s + 1) ^ (s + 1) * K.choose (s + 1)) := by rw [pow_succ]; ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hs_pos)

/-- For every $K, s$ and $M \ge 1$, if $\binom{K}{s} \le M$, then $K^s \le s^s M$. -/
private theorem pow_le_pow_self_mul_of_choose_le {K s M : ℕ} (hM : 1 ≤ M)
    (hch : K.choose s ≤ M) :
    K ^ s ≤ s ^ s * M := by
  by_cases hsK : s ≤ K
  · exact (pow_le_pow_self_mul_choose s K hsK).trans (Nat.mul_le_mul_left (s ^ s) hch)
  · have hKs : K ≤ s := by omega
    calc K ^ s ≤ s ^ s := Nat.pow_le_pow_left hKs s
      _ = s ^ s * 1 := (mul_one _).symm
      _ ≤ s ^ s * M := Nat.mul_le_mul_left (s ^ s) hM

/-- Iterated modular reduction: when $d \mid m'$ and $m' \mid m$, reducing modulo $m'$ and then
modulo $d$ equals reducing directly modulo $d$. -/
private theorem reduceFamilyMod_trans {K n m m' d : ℕ}
    (hd : d ∣ m') (hm' : m' ∣ m) (u : Fin K → Fin n → ZMod m) :
    reduceFamilyMod d (reduceFamilyMod m' u) = reduceFamilyMod d u := by
  ext i k
  simp only [InformationTheory.reduceFamilyMod_apply,
    ← ZMod.castHom_apply (h := hd) (R := ZMod d),
    ← ZMod.castHom_apply (h := hm') (R := ZMod m'),
    ← ZMod.castHom_apply (h := hd.trans hm') (R := ZMod d)]
  exact RingHom.congr_fun (Subsingleton.elim
    ((ZMod.castHom hd (ZMod d)).comp (ZMod.castHom hm' (ZMod m')))
    (ZMod.castHom (hd.trans hm') (ZMod d))) (u i k)

/-- Reducing a family modulo $m$ itself is the identity. -/
private theorem reduceFamilyMod_self {K n m : ℕ}
    (u : Fin K → Fin n → ZMod m) :
    reduceFamilyMod m u = u := by
  ext i k
  simp [InformationTheory.reduceFamilyMod_apply]

/-- **Unified power bound $K^s \le m^n n^{4 s^2}$ for any $3$-restricted MVF (`main.tex` lines
148–196)**: For every $3$-restricted MVF $(u, v)$ in $\mathbb{Z}_m^n$ with $m \ge 2$, $n \ge 4$,
and $s \ge 2$, we have $K^s \le m^n n^{4 s^2}$.
The proof follows lines 148–153 of `main.tex`: we pass to a divisor-minimal modulus $m' \mid m$
for which $(u, v) \bmod m'$ remains a $3$-restricted MVF, and branch on whether $m'$ is a prime
power (applying Lemma 7 `isTypicalThreeRestrictedMVF_of_minimal_not_isPrimePow` and Lemma 11
`equal_sum_moonflower_bound` when $m'$ is not a prime power, and the prime-power level dichotomy
`card_le_add_one_sq_of_same_primePow_level` / `equal_sum_moonflower_bound_of_primePow_dvd` when
$m'$ is a prime power). -/
theorem pow_card_le_of_isRestrictedMVF_three {K n m s : ℕ}
    {u v : Fin K → Fin n → ZMod m} (hm : 2 ≤ m) (hn : 4 ≤ n) (hs : 2 ≤ s)
    (hMVF : IsRestrictedMVF 3 u v) :
    K ^ s ≤ m ^ n * n ^ (4 * s ^ 2) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hss : s ^ s ≤ n ^ (s ^ 2) := by
    have hs_le_pow : s ≤ n ^ s := le_of_lt (Nat.lt_pow_self (by omega : 1 < n))
    calc s ^ s ≤ (n ^ s) ^ s := Nat.pow_le_pow_left hs_le_pow s
      _ = n ^ (s ^ 2) := by rw [← pow_mul, sq]
  have h_from_choose : K.choose s ≤ m ^ n * n ^ (3 * s ^ 2) →
      K ^ s ≤ m ^ n * n ^ (4 * s ^ 2) := by
    intro hch
    have hM_pos : 1 ≤ m ^ n * n ^ (3 * s ^ 2) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    calc K ^ s ≤ s ^ s * (m ^ n * n ^ (3 * s ^ 2)) :=
          pow_le_pow_self_mul_of_choose_le hM_pos hch
      _ ≤ n ^ (s ^ 2) * (m ^ n * n ^ (3 * s ^ 2)) :=
          Nat.mul_le_mul_right _ hss
      _ = m ^ n * (n ^ (s ^ 2) * n ^ (3 * s ^ 2)) := by ring
      _ = m ^ n * n ^ (4 * s ^ 2) := by
        rw [← pow_add]
        congr 2
        ring
  by_cases hK : K ≤ 1
  · calc K ^ s ≤ 1 ^ s := Nat.pow_le_pow_left hK s
      _ = 1 := one_pow s
      _ ≤ m ^ n * n ^ (4 * s ^ 2) :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  · have hK2 : 2 ≤ K := by omega
    -- Choose a minimal divisor m' ∣ m modulo which (u, v) remains a 3-restricted MVF.
    let P (m' : ℕ) : Prop :=
      m' ∣ m ∧ IsRestrictedMVF 3 (reduceFamilyMod m' u) (reduceFamilyMod m' v)
    have hPm : P m := ⟨dvd_rfl, by simpa [reduceFamilyMod_self] using hMVF⟩
    let m' := Nat.find ⟨m, hPm⟩
    have hm'_spec : P m' := Nat.find_spec ⟨m, hPm⟩
    rcases hm'_spec with ⟨hm'_dvd, hm'_mvf⟩
    have hm'_le : m' ≤ m := Nat.find_min' ⟨m, hPm⟩ hPm
    have hm'_pos : 0 < m' := Nat.pos_of_dvd_of_pos hm'_dvd (by omega)
    have : NeZero m' := ⟨ne_of_gt hm'_pos⟩
    let u' := reduceFamilyMod m' u
    let v' := reduceFamilyMod m' v
    have hm'2 : 2 ≤ m' := by
      rcases (InformationTheory.isRestrictedMVF_iff 3 u' v').mp hm'_mvf with ⟨S', _, hS'⟩
      have hne1 : m' ≠ 1 := hS'.modulus_ne_one hK2
      omega
    have hm'_min : ∀ d : ℕ, d ∣ m' → d < m' →
        ¬ IsRestrictedMVF 3 (reduceFamilyMod d u') (reduceFamilyMod d v') := by
      intro d hd_dvd hd_lt h3d
      rw [reduceFamilyMod_trans hd_dvd hm'_dvd u,
        reduceFamilyMod_trans hd_dvd hm'_dvd v] at h3d
      exact Nat.find_min ⟨m, hPm⟩ hd_lt ⟨hd_dvd.trans hm'_dvd, h3d⟩
    -- Branch on whether the minimal modulus m' is a prime power (`main.tex` lines 150–153).
    by_cases hpp : IsPrimePow m'
    · rcases hpp with ⟨q, k, hq_prime, hk, hm'_eq_symm⟩
      have hq : q.Prime := Nat.prime_iff.mpr hq_prime
      have hm'_eq : m' = q ^ k := hm'_eq_symm.symm
      rcases (InformationTheory.isRestrictedMVF_iff 3 u' v').mp hm'_mvf with
        ⟨S', hS'_card, hS'_mvf⟩
      -- Every nonempty S' of size ≤ 2 is a subset of {α, β} for some α, β ∈ ℤ_{m'} \ {0}.
      have h01 : (⟨0, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ := ne_of_beq_false rfl
      let α₀ : ZMod m' := u' ⟨0, by omega⟩ ⬝ᵥ v' ⟨1, by omega⟩
      have hα₀_mem : α₀ ∈ S' := hS'_mvf.dotProduct_mem_of_ne h01
      have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ hS'_mvf.zero_notMem (h0 ▸ hα₀_mem)
      have hex_pair : ∃ α β : ZMod m', α ≠ 0 ∧ β ≠ 0 ∧
          IsSMatchingVectorFamily ({α, β} : Finset (ZMod m')) u' v' := by
        by_cases hSc1 : (S'.erase α₀).Nonempty
        · rcases hSc1 with ⟨β₀, hβ₀_mem⟩
          have hβ₀_S : β₀ ∈ S' := Finset.mem_of_mem_erase hβ₀_mem
          have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ hS'_mvf.zero_notMem (h0 ▸ hβ₀_S)
          have hsub : S' ⊆ {α₀, β₀} := by
            intro x hx
            by_cases hxα : x = α₀
            · simp [hxα]
            · have hx_er : x ∈ S'.erase α₀ := Finset.mem_erase.mpr ⟨hxα, hx⟩
              have hcard_er : (S'.erase α₀).card ≤ 1 := by
                have := Finset.card_erase_of_mem hα₀_mem
                omega
              have h_eq : x = β₀ :=
                Finset.card_le_one.mp hcard_er x hx_er β₀ hβ₀_mem
              simp [h_eq]
          refine ⟨α₀, β₀, hα₀_ne, hβ₀_ne, ?_⟩
          refine hS'_mvf.mono hsub ?_
          simp [Ne.symm hα₀_ne, Ne.symm hβ₀_ne]
        · rw [Finset.not_nonempty_iff_eq_empty] at hSc1
          have hsub : S' ⊆ {α₀, α₀} := by
            intro x hx
            by_cases hxα : x = α₀
            · simp [hxα]
            · exfalso
              have : x ∈ (∅ : Finset (ZMod m')) := hSc1 ▸ Finset.mem_erase.mpr ⟨hxα, hx⟩
              exact Finset.notMem_empty x this
          refine ⟨α₀, α₀, hα₀_ne, hα₀_ne, ?_⟩
          refine hS'_mvf.mono hsub ?_
          simp [Ne.symm hα₀_ne]
      rcases hex_pair with ⟨α, β, hα_ne, hβ_ne, hpair_mvf⟩
      have hqk_pos : 0 < q ^ k := Nat.pow_pos hq.pos
      have : NeZero (q ^ k) := ⟨ne_of_gt hqk_pos⟩
      have hα_val_pos : 0 < α.val :=
        Nat.pos_of_ne_zero fun h0 ↦ hα_ne ((ZMod.val_eq_zero α).mp h0)
      have hβ_val_pos : 0 < β.val :=
        Nat.pos_of_ne_zero fun h0 ↦ hβ_ne ((ZMod.val_eq_zero β).mp h0)
      have hnot_α : ¬ (q ^ k ∣ α.val) :=
        Nat.not_dvd_of_pos_of_lt hα_val_pos (hm'_eq ▸ ZMod.val_lt α)
      have hnot_β : ¬ (q ^ k ∣ β.val) :=
        Nat.not_dvd_of_pos_of_lt hβ_val_pos (hm'_eq ▸ ZMod.val_lt β)
      have hex_α : ∃ e : ℕ, ¬ (q ^ e ∣ α.val) := ⟨k, hnot_α⟩
      have hex_β : ∃ e : ℕ, ¬ (q ^ e ∣ β.val) := ⟨k, hnot_β⟩
      let eα := Nat.find hex_α
      let eβ := Nat.find hex_β
      have heα_spec : ¬ (q ^ eα ∣ α.val) := Nat.find_spec hex_α
      have heβ_spec : ¬ (q ^ eβ ∣ β.val) := Nat.find_spec hex_β
      have heα_le : eα ≤ k := Nat.find_min' hex_α hnot_α
      have heβ_le : eβ ≤ k := Nat.find_min' hex_β hnot_β
      have heα_pos : 1 ≤ eα := by
        by_contra h0
        have he0 : eα = 0 := by omega
        exact heα_spec (he0.symm ▸ (pow_zero q).symm ▸ one_dvd _)
      have heβ_pos : 1 ≤ eβ := by
        by_contra h0
        have he0 : eβ = 0 := by omega
        exact heβ_spec (he0.symm ▸ (pow_zero q).symm ▸ one_dvd _)
      have heα_low : q ^ (eα - 1) ∣ α.val :=
        not_not.mp (Nat.find_min hex_α (by omega : eα - 1 < eα))
      have heβ_low : q ^ (eβ - 1) ∣ β.val :=
        not_not.mp (Nat.find_min hex_β (by omega : eβ - 1 < eβ))
      rcases lt_trichotomy eα eβ with hlt | heq | hgt
      · -- eα < eβ: q^{eα} separates α and β, so Lemma 11 applies modulo m'.
        have hdvd_m' : q ^ eα ∣ m' :=
          hm'_eq ▸ Nat.pow_dvd_pow q heα_le
        have hβ_div : q ^ eα ∣ β.val :=
          (Nat.pow_dvd_pow q (by omega : eα ≤ eβ - 1)).trans heβ_low
        have hF_le : maxCollisionClassCard u' s ≤ n ^ (3 * s ^ 2) :=
          maxCollisionClassCard_le_pow hpair_mvf.injective_left
            (fun hd w L A hA hmf ↦ equal_sum_moonflower_bound_of_primePow_dvd
              hpair_mvf hβ_ne hq heα_pos hdvd_m' heα_low heα_spec hβ_div w hd A hA hmf)
            (by omega) hn
        have hch : K.choose s ≤ m ^ n * n ^ (3 * s ^ 2) := by
          calc K.choose s ≤ m' ^ n * maxCollisionClassCard u' s :=
                choose_le_pow_mul_maxCollisionClassCard u' s
            _ ≤ m ^ n * n ^ (3 * s ^ 2) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hm'_le n) hF_le
        exact h_from_choose hch
      · -- eα = eβ: both α and β lie at the same prime-power level, so K ≤ (n + 1)^2.
        have hdvd_m' : q ^ eα ∣ m' :=
          hm'_eq ▸ Nat.pow_dvd_pow q heα_le
        have hK_le : K ≤ (n + 1) ^ 2 :=
          card_le_add_one_sq_of_same_primePow_level hpair_mvf hq heα_pos hdvd_m'
            heα_low heα_spec (heq ▸ heβ_low) (heq ▸ heβ_spec)
        have hn1_le : n + 1 ≤ n ^ 2 := by
          calc n + 1 ≤ 4 * n := by omega
            _ ≤ n * n := Nat.mul_le_mul_right n hn
            _ = n ^ 2 := (sq n).symm
        have hK_le_n4 : K ≤ n ^ 4 := by
          calc K ≤ (n + 1) ^ 2 := hK_le
            _ ≤ (n ^ 2) ^ 2 := Nat.pow_le_pow_left hn1_le 2
            _ = n ^ 4 := by ring
        calc K ^ s ≤ (n ^ 4) ^ s := Nat.pow_le_pow_left hK_le_n4 s
          _ = n ^ (4 * s) := (pow_mul n 4 s).symm
          _ ≤ n ^ (4 * s ^ 2) :=
            Nat.pow_le_pow_right (by omega : 0 < n) (by nlinarith)
          _ = 1 * n ^ (4 * s ^ 2) := (one_mul _).symm
          _ ≤ m ^ n * n ^ (4 * s ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.one_le_pow n m (by omega))
      · -- eβ < eα: symmetric to eα < eβ by swapping α and β.
        have hdvd_m' : q ^ eβ ∣ m' :=
          hm'_eq ▸ Nat.pow_dvd_pow q heβ_le
        have hα_div : q ^ eβ ∣ α.val :=
          (Nat.pow_dvd_pow q (by omega : eβ ≤ eα - 1)).trans heα_low
        have hpair_swap : IsSMatchingVectorFamily ({β, α} : Finset (ZMod m')) u' v' := by
          simpa [Finset.pair_comm] using hpair_mvf
        have hF_le : maxCollisionClassCard u' s ≤ n ^ (3 * s ^ 2) :=
          maxCollisionClassCard_le_pow hpair_swap.injective_left
            (fun hd w L A hA hmf ↦ equal_sum_moonflower_bound_of_primePow_dvd
              hpair_swap hα_ne hq heβ_pos hdvd_m' heβ_low heβ_spec hα_div w hd A hA hmf)
            (by omega) hn
        have hch : K.choose s ≤ m ^ n * n ^ (3 * s ^ 2) := by
          calc K.choose s ≤ m' ^ n * maxCollisionClassCard u' s :=
                choose_le_pow_mul_maxCollisionClassCard u' s
            _ ≤ m ^ n * n ^ (3 * s ^ 2) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hm'_le n) hF_le
        exact h_from_choose hch
    · -- m' is not a prime power: apply Lemma 7 (`lem:residues`).
      have hTyp : IsTypicalThreeRestrictedMVF u' v' :=
        isTypicalThreeRestrictedMVF_of_minimal_not_isPrimePow hm'2 hm'_mvf hm'_min hpp
      have hch' : K.choose s ≤ m' ^ n * n ^ (3 * s ^ 2) :=
        choose_le_pow_mul_pow_three_sq hTyp (by omega) hn
      have hch : K.choose s ≤ m ^ n * n ^ (3 * s ^ 2) :=
        hch'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm'_le n))
      exact h_from_choose hch

private theorem one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 := Real.add_one_le_exp (-Real.log 2)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
  linarith

private theorem log_ratio_ge (k : ℕ) (hk : 1 ≤ k) :
    (1 / ((k : ℝ) + 1)) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have h1 := Real.add_one_le_exp (-Real.log (((k : ℝ) + 1) / (k : ℝ)))
  rw [Real.exp_neg, Real.exp_log (div_pos hk1_pos hk_pos), inv_div] at h1
  have h2 : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
    field_simp
    ring
  linarith

private theorem thirteen_twelfths_le_log_four : (13 / 12 : ℝ) ≤ Real.log 4 := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := one_half_le_log_two
  have h3 := log_ratio_ge 2 (by omega)
  have h4 := log_ratio_ge 3 (by omega)
  norm_num at h3 h4
  have hsum : Real.log 2 + Real.log (3 / 2) + Real.log (4 / 3) = Real.log 4 := by
    rw [← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    norm_num
  linarith

private theorem one_thirteenth_le_log_log_four :
    (1 / 13 : ℝ) ≤ Real.log (Real.log 4) := by
  have h4 : (13 / 12 : ℝ) ≤ Real.log 4 := thirteen_twelfths_le_log_four
  have h12 := log_ratio_ge 12 (by omega)
  norm_num at h12
  have hmono : Real.log (13 / 12) ≤ Real.log (Real.log 4) :=
    Real.log_le_log (by positivity) h4
  linarith

private theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))

private theorem log_log_pos_of_three_le {K : ℕ} (hK : 3 ≤ K) :
    0 < Real.log (Real.log K) := by
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have h1 : (1 : ℝ) < Real.log K := one_lt_log_three.trans_le (Real.log_le_log (by positivity) hK3)
  exact Real.log_pos h1

/-- Concrete logarithmic upper bound $\log K \le 21 \sqrt{n \log m \log n}$ for any
$3$-restricted MVF $(u, v)$ in $\mathbb{Z}_m^n$ with $m \ge 2$ and $n \ge 4$
(`main.tex` lines 199–215). -/
theorem log_card_le_of_isRestrictedMVF_three {K n m : ℕ}
    {u v : Fin K → Fin n → ZMod m} (hm : 2 ≤ m) (hn : 4 ≤ n)
    (hMVF : IsRestrictedMVF 3 u v) :
    Real.log K ≤ 21 * Real.sqrt ((n : ℝ) * Real.log m * Real.log n) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := one_half_le_log_two
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hlogm_ge : (1 / 2 : ℝ) ≤ Real.log m :=
    hlog2.trans (Real.log_le_log (by positivity) hm_real)
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    hlog2.trans (Real.log_le_log (by positivity) hn_real)
  have hlogn_pos : 0 < Real.log n := by linarith
  have hlogm_pos : 0 < Real.log m := by linarith
  have hlogn_le_n : Real.log n ≤ n := Real.log_le_self (by positivity)
  let t : ℝ := Real.sqrt ((n : ℝ) * Real.log m / Real.log n)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = (n : ℝ) * Real.log m / Real.log n :=
    Real.sq_sqrt (by positivity)
  have ht_mul_logn : t ^ 2 * Real.log n = (n : ℝ) * Real.log m :=
    by rw [ht_sq, div_mul_cancel₀ _ (ne_of_gt hlogn_pos)]
  have ht_ge_half : (1 / 2 : ℝ) ≤ t := by
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ (n : ℝ) * Real.log m / Real.log n := by
      rw [le_div_iff₀ hlogn_pos]
      have : (1 / 2 : ℝ) ^ 2 * Real.log n ≤ 1 * (n : ℝ) * (1 / 2) := by nlinarith
      nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  let s : ℕ := max 2 ⌈t⌉₊
  have hs2 : 2 ≤ s := le_max_left 2 ⌈t⌉₊
  have hs_pos : (0 : ℝ) < s := by positivity
  have ht_le_s : t ≤ s :=
    (Nat.le_ceil t).trans (by exact_mod_cast le_max_right 2 ⌈t⌉₊)
  have hs_le_5t : (s : ℝ) ≤ 5 * t := by
    have hceil : (⌈t⌉₊ : ℝ) ≤ t + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hmax : (s : ℝ) = max (2 : ℝ) (⌈t⌉₊ : ℝ) := by simp [s]
    rw [hmax]
    refine max_le (by linarith) (by linarith)
  by_cases hK0 : K = 0
  · subst hK0
    simp only [Nat.cast_zero, Real.log_zero]
    positivity
  · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
    have hpow_nat : K ^ s ≤ m ^ n * n ^ (4 * s ^ 2) :=
      pow_card_le_of_isRestrictedMVF_three hm hn hs2 hMVF
    have hpow_real : ((K : ℝ) ^ s) ≤ (m : ℝ) ^ n * (n : ℝ) ^ (4 * s ^ 2) := by
      exact_mod_cast hpow_nat
    have hlog_ineq : (s : ℝ) * Real.log K ≤
        (n : ℝ) * Real.log m + 4 * (s : ℝ) ^ 2 * Real.log n := by
      have h1 := Real.log_le_log (by positivity) hpow_real
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      linarith
    have hterm1 : (n : ℝ) * Real.log m ≤ (s : ℝ) * (t * Real.log n) := by
      calc (n : ℝ) * Real.log m = t ^ 2 * Real.log n := ht_mul_logn.symm
        _ = t * (t * Real.log n) := by ring
        _ ≤ (s : ℝ) * (t * Real.log n) :=
          mul_le_mul_of_nonneg_right ht_le_s (mul_nonneg ht_nonneg (le_of_lt hlogn_pos))
    have hterm2 : 4 * (s : ℝ) ^ 2 * Real.log n ≤ 20 * (s : ℝ) * (t * Real.log n) := by
      calc 4 * (s : ℝ) ^ 2 * Real.log n
          = (4 * (s : ℝ) * Real.log n) * (s : ℝ) := by ring
        _ ≤ (4 * (s : ℝ) * Real.log n) * (5 * t) :=
          mul_le_mul_of_nonneg_left hs_le_5t (by positivity)
        _ = 20 * (s : ℝ) * (t * Real.log n) := by ring
    have hcomb : (s : ℝ) * Real.log K ≤ (s : ℝ) * (21 * (t * Real.log n)) := by
      linarith
    have hlogK_le : Real.log K ≤ 21 * (t * Real.log n) :=
      le_of_mul_le_mul_left hcomb hs_pos
    have ht_logn_eq : t * Real.log n = Real.sqrt ((n : ℝ) * Real.log m * Real.log n) := by
      have hnonneg : 0 ≤ t * Real.log n := mul_nonneg ht_nonneg (le_of_lt hlogn_pos)
      rw [← Real.sqrt_sq hnonneg]
      congr 1
      calc (t * Real.log n) ^ 2 = (t ^ 2 * Real.log n) * Real.log n := by ring
        _ = (n : ℝ) * Real.log m * Real.log n := by rw [ht_mul_logn]
    linarith

/-- **Theorem 3 (`thm:mvf-upper`, `intro.tex` lines 79–85)**: For every $n \ge 2$ and every
integer $m$ satisfying $2 \le m \le \sqrt{n}$,
$$\mathrm{MV}(m, n, 3) \le 2^{O(\sqrt{n \log m \log n})}.$$ -/
theorem mvf_three_restricted_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 2 ≤ n → 2 ≤ m → (m : ℝ) ≤ Real.sqrt n →
      (maxRestrictedMVFSize m n 3 : ℝ) ≤
        (2 : ℝ) ^ (C * Real.sqrt ((n : ℝ) * Real.log m * Real.log n)) := by
  refine ⟨21 / Real.log 2, by positivity, ?_⟩
  intro m n _ hm hmsqrt
  have hn4 : 4 ≤ n := by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have h1 : (2 : ℝ) ≤ Real.sqrt n := hm_real.trans hmsqrt
    have h2 : (2 : ℝ) ^ 2 ≤ (Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt (by positivity)] at h2
    exact Nat.ofNat_le_cast.mp (by linarith : (4 : ℝ) ≤ (n : ℝ))
  have hK_bound : maxRestrictedMVFSize m n 3 ≤
      ⌊(2 : ℝ) ^ ((21 / Real.log 2) *
        Real.sqrt ((n : ℝ) * Real.log m * Real.log n))⌋₊ := by
    refine InformationTheory.maxRestrictedMVFSize_le_of_forall fun K u v hMVF ↦ ?_
    refine Nat.le_floor ?_
    by_cases hK0 : K = 0
    · subst hK0
      simp only [Nat.cast_zero]
      positivity
    · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
      have hlog := log_card_le_of_isRestrictedMVF_three hm hn4 hMVF
      have hlog2_pos : 0 < Real.log 2 := by
        have := one_half_le_log_two
        linarith
      rw [← Real.exp_log hK_pos, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have : Real.log 2 * ((21 / Real.log 2) *
          Real.sqrt ((n : ℝ) * Real.log m * Real.log n)) =
          21 * Real.sqrt ((n : ℝ) * Real.log m * Real.log n) := by
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hlog2_pos)]
      linarith
  exact (Nat.cast_le.mpr hK_bound).trans (Nat.floor_le (by positivity))

/-- **Theorem 3, constant-$m$ specialization (`thm:mvf-upper`, `intro.tex` lines 86–91)**:
For every constant integer $m \ge 2$, there exists $C_m > 0$ such that for all $n \ge 2$ with
$m \le \sqrt{n}$,
$$\mathrm{MV}(m, n, 3) \le 2^{C_m \sqrt{n \log n}}.$$ -/
theorem mvf_three_restricted_upper_bound_const (m : ℕ) (hm : 2 ≤ m) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ (n : ℕ), 2 ≤ n → (m : ℝ) ≤ Real.sqrt n →
      (maxRestrictedMVFSize m n 3 : ℝ) ≤
        (2 : ℝ) ^ (C_m * Real.sqrt ((n : ℝ) * Real.log n)) := by
  rcases mvf_three_restricted_upper_bound with ⟨C, hC_pos, hC⟩
  have hlogm_pos : 0 < Real.log m := by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have h1 := one_half_le_log_two.trans (Real.log_le_log (by positivity) hm_real)
    linarith
  refine ⟨C * Real.sqrt (Real.log m), by positivity, ?_⟩
  intro n hn hmsqrt
  have h1 := hC m n hn hm hmsqrt
  have hsqrt_eq : C * Real.sqrt (Real.log m) * Real.sqrt ((n : ℝ) * Real.log n) =
      C * Real.sqrt ((n : ℝ) * Real.log m * Real.log n) := by
    rw [mul_assoc, ← Real.sqrt_mul (le_of_lt hlogm_pos)]
    congr 2
    ring
  rwa [hsqrt_eq]

/-- **Corollary 4 (`cor:mvc-lower`, `intro.tex` lines 96–105)**: Every $3$-query matching vector
code obtained from a $3$-restricted MVF $\mathcal{U}, \mathcal{V} \subseteq \mathbb{Z}_m^n$ with
$2 \le m \le \sqrt{n}$, message length $K \ge 3$ (ensuring $\log \log K > 0$), and codeword length
$N = m^n$ satisfies
$$N \ge \exp\left(c \frac{(\log K)^2}{\log \log K}\right)$$
for an absolute constant $c > 0$. Derived directly from Theorem 3
(`mvf_three_restricted_upper_bound`). -/
theorem three_query_mvc_lower_bound.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m n K N : ℕ} {A : Type u} [Field A] [DecidableEq A],
        ThreeQueryMVCode m n K N A →
        2 ≤ m → (m : ℝ) ≤ Real.sqrt n → 3 ≤ K →
        Real.exp (c * (Real.log K) ^ 2 / Real.log (Real.log K)) ≤ (N : ℝ) := by
  rcases mvf_three_restricted_upper_bound with ⟨C, hC_pos, hC⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := one_half_le_log_two
  have hlog2_pos : 0 < Real.log 2 := by linarith
  let B₀ : ℝ := C * Real.log 2
  have hB₀_pos : 0 < B₀ := mul_pos hC_pos hlog2_pos
  let B₃ : ℝ := max 1 ((Real.log 3) ^ 2 / Real.log (Real.log 3))
  have hB₃_pos : 0 < B₃ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let Kconst : ℝ := max 1 (15 * B₀ ^ 2)
  have hKconst_pos : 0 < Kconst := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let c : ℝ := min (1 / B₃) (1 / (13 * Kconst))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hc_le_B₃ : c ≤ 1 / B₃ := min_le_left _ _
  have hc_le_13K : c ≤ 1 / (13 * Kconst) := min_le_right _ _
  have hc_le_13 : c ≤ 1 / 13 := by
    refine hc_le_13K.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1 ≤ Kconst := le_max_left 1 _
    linarith
  have hc_le_Kconst : c ≤ 1 / Kconst := by
    refine hc_le_13K.trans ?_
    rw [div_le_div_iff₀ (by positivity) hKconst_pos]
    linarith
  refine ⟨c, hc_pos, ?_⟩
  intro m n K N A _ _ M hm hmsqrt hK
  have : NeZero m := ⟨by omega⟩
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hn4 : 4 ≤ n := by
    have h1 : (2 : ℝ) ≤ Real.sqrt n := hm_real.trans hmsqrt
    have h2 : (2 : ℝ) ^ 2 ≤ (Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt (by positivity)] at h2
    exact Nat.ofNat_le_cast.mp (by linarith : (4 : ℝ) ≤ (n : ℝ))
  have hN_ge : 16 ≤ N := by
    rw [M.codeword_length_eq]
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn4
      _ ≤ m ^ n := Nat.pow_le_pow_left hm n
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogm_ge : (1 / 2 : ℝ) ≤ Real.log m :=
    hlog2.trans (Real.log_le_log (by positivity) hm_real)
  have hlogN_eq : Real.log N = (n : ℝ) * Real.log m := by
    rw [M.codeword_length_eq, Nat.cast_pow, Real.log_pow]
  have hlogN_ge_two : 2 ≤ Real.log N := by
    rw [hlogN_eq]
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn4
    nlinarith
  have hllK_pos : 0 < Real.log (Real.log K) := log_log_pos_of_three_le hK
  rw [← Real.log_le_log_iff (Real.exp_pos _) hN_pos, Real.log_exp]
  by_cases hK3 : K = 3
  · subst hK3
    have h3_le : (Real.log (3 : ℕ)) ^ 2 / Real.log (Real.log (3 : ℕ)) ≤ B₃ := by
      simp [B₃]
    have hmul : c * ((Real.log (3 : ℕ)) ^ 2 / Real.log (Real.log (3 : ℕ))) ≤ 1 := by
      calc c * ((Real.log (3 : ℕ)) ^ 2 / Real.log (Real.log (3 : ℕ)))
          ≤ c * B₃ := mul_le_mul_of_nonneg_left h3_le (le_of_lt hc_pos)
        _ ≤ (1 / B₃) * B₃ := mul_le_mul_of_nonneg_right hc_le_B₃ (le_of_lt hB₃_pos)
        _ = 1 := one_div_mul_cancel (ne_of_gt hB₃_pos)
    rw [mul_div_assoc]
    linarith
  · -- K ≥ 4: apply Theorem 3 (`mvf_three_restricted_upper_bound`) to bound log K.
    have hK4 : 4 ≤ K := by omega
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK4_real : (4 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK4
    have hlogK_ge : (13 / 12 : ℝ) ≤ Real.log K :=
      thirteen_twelfths_le_log_four.trans (Real.log_le_log (by positivity) hK4_real)
    have hllK_ge : (1 / 13 : ℝ) ≤ Real.log (Real.log K) :=
      one_thirteenth_le_log_log_four.trans
        (Real.log_le_log (by positivity) (Real.log_le_log (by positivity) hK4_real))
    have hK_le_mv : (K : ℝ) ≤ (maxRestrictedMVFSize m n 3 : ℝ) :=
      Nat.cast_le.mpr (InformationTheory.le_maxRestrictedMVFSize M.isThreeRestricted)
    have hK_upper : (K : ℝ) ≤
        (2 : ℝ) ^ (C * Real.sqrt ((n : ℝ) * Real.log m * Real.log n)) :=
      hK_le_mv.trans (hC m n (by omega) hm hmsqrt)
    have hlogK_le : Real.log K ≤ B₀ * Real.sqrt ((n : ℝ) * Real.log m * Real.log n) := by
      have h1 := Real.log_le_log hK_pos hK_upper
      rw [Real.log_rpow (by positivity : (0 : ℝ) < 2)] at h1
      dsimp [B₀]
      linarith
    by_cases hcase : (Real.log K) ^ 2 ≤ Real.log N
    · rw [div_le_iff₀ hllK_pos]
      have h1 : c * (Real.log K) ^ 2 ≤ (1 / 13 : ℝ) * Real.log N := by
        calc c * (Real.log K) ^ 2
            ≤ (1 / 13 : ℝ) * (Real.log K) ^ 2 :=
              mul_le_mul_of_nonneg_right hc_le_13 (sq_nonneg _)
          _ ≤ (1 / 13 : ℝ) * Real.log N := by linarith
      nlinarith
    · have hlogN_le : Real.log N ≤ (Real.log K) ^ 2 := le_of_not_ge hcase
      have hn_le_2logN : (n : ℝ) ≤ 2 * Real.log N := by
        rw [hlogN_eq]
        nlinarith
      have hn_le : (n : ℝ) ≤ 2 * (Real.log K) ^ 2 := by linarith
      have hlog2_le_one : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2)
        linarith
      have hlogn_le : Real.log n ≤ 15 * Real.log (Real.log K) := by
        have h1 : Real.log n ≤ Real.log (2 * (Real.log K) ^ 2) :=
          Real.log_le_log (by positivity) hn_le
        have hlogK_pos : 0 < Real.log K := by linarith
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
        push_cast at h1
        linarith
      have hlogn_nonneg : 0 ≤ Real.log n :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hsq : (Real.log K) ^ 2 ≤ B₀ ^ 2 * (Real.log N * Real.log n) := by
        have hnonneg : 0 ≤ Real.log K := by linarith
        have h2 : (Real.log K) ^ 2 ≤
            (B₀ * Real.sqrt ((n : ℝ) * Real.log m * Real.log n)) ^ 2 :=
          pow_le_pow_left₀ hnonneg hlogK_le 2
        rw [mul_pow, Real.sq_sqrt (by positivity), ← hlogN_eq] at h2
        linarith
      have hsq2 : (Real.log K) ^ 2 ≤ Kconst * Real.log N * Real.log (Real.log K) := by
        have hprod_nonneg : 0 ≤ Real.log N * Real.log (Real.log K) :=
          mul_nonneg (by linarith) (le_of_lt hllK_pos)
        calc (Real.log K) ^ 2
            ≤ B₀ ^ 2 * (Real.log N * Real.log n) := hsq
          _ ≤ B₀ ^ 2 * (Real.log N * (15 * Real.log (Real.log K))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlogn_le (by linarith)) (sq_nonneg B₀)
          _ = (15 * B₀ ^ 2) * (Real.log N * Real.log (Real.log K)) := by ring
          _ ≤ Kconst * (Real.log N * Real.log (Real.log K)) :=
              mul_le_mul_of_nonneg_right (le_max_right 1 _) hprod_nonneg
          _ = Kconst * Real.log N * Real.log (Real.log K) := by ring
      rw [div_le_iff₀ hllK_pos]
      calc c * (Real.log K) ^ 2
          ≤ (1 / Kconst) * (Real.log K) ^ 2 :=
            mul_le_mul_of_nonneg_right hc_le_Kconst (sq_nonneg _)
        _ ≤ (1 / Kconst) * (Kconst * Real.log N * Real.log (Real.log K)) :=
            mul_le_mul_of_nonneg_left hsq2 (by positivity)
        _ = Real.log N * Real.log (Real.log K) := by
            rw [← mul_assoc, ← mul_assoc, one_div_mul_cancel (ne_of_gt hKconst_pos), one_mul]

/-- **Corollary 4 (`cor:mvc-lower`), finite-field construction form**: Every $3$-restricted
matching vector family $(u, v')$ in $\mathbb{Z}_m^n$ with $2 \le m \le \sqrt{n}$ and $K \ge 3$
gives rise to a $(3, 1/12, 1/4)$-locally decodable $3$-query matching vector code over a finite
prime field $\mathbb{F}_p$ of codeword length $N = m^n$ satisfying
$m^n \ge \exp(c (\log K)^2 / \log \log K)$. -/
theorem exists_threeQueryMVCode_lower_bound.{v} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m n K : ℕ} {u v' : Fin K → Fin n → ZMod m},
        2 ≤ m → (m : ℝ) ≤ Real.sqrt n → 3 ≤ K →
        IsRestrictedMVF 3 u v' →
        ∃ (p : ℕ) (_ : Fact p.Prime) (M : ThreeQueryMVCode m n K (m ^ n) (ZMod p)),
          M.u = u ∧ M.v = v' ∧
          IsLocallyDecodableCode.{v} 3 (1 / 12) (1 / 4) M.encode ∧
          Real.exp (c * (Real.log K) ^ 2 / Real.log (Real.log K)) ≤ ((m ^ n : ℕ) : ℝ) := by
  rcases three_query_mvc_lower_bound with ⟨c, hc_pos, hc⟩
  refine ⟨c, hc_pos, fun {m n K} {u v'} hm hmsqrt hK h3 ↦ ?_⟩
  have : NeZero m := ⟨by omega⟩
  rcases exists_threeQueryMVCode_of_isRestrictedMVF h3 with ⟨p, hp, M, hMu, hMv⟩
  exact ⟨p, hp, M, hMu, hMv, threeQueryMVCode_isLocallyDecodableCode_quarter M,
    hc M hm hmsqrt hK⟩

/-- Concrete non-vacuity witness: there exists a non-degenerate typical $3$-restricted matching
vector family $(u, v)$ of size $K = 3$ in $\mathbb{Z}_6^{36}$ ($m = 6 = 2^1 \cdot 3^1$,
$n = 36$, $S = \{4, 3\}$) jointly satisfying all parameter bounds of Theorem 3 and Corollary 4
($2 \le m \le \sqrt{n}$, $2 \le n$, $3 \le K$), together with a $3$-query matching vector code $M$
over $\mathbb{F}_7$ ($\zeta = 3$, $N = 6^{36}$) that is $(3, 1/12, 1/4)$-locally decodable across
arbitrary coin universes. -/
theorem exists_nondegenerate_typicalThreeRestrictedMVF.{v} :
    ∃ (u v : Fin 3 → Fin 36 → ZMod 6),
      2 ≤ (6 : ℕ) ∧ 2 ≤ (36 : ℕ) ∧ (6 : ℝ) ≤ Real.sqrt 36 ∧ 3 ≤ (3 : ℕ) ∧
      IsTypicalThreeRestrictedMVF u v ∧
      ∃ (A : Type) (_ : Field A) (_ : DecidableEq A)
        (M : ThreeQueryMVCode 6 36 3 (6 ^ 36) A),
        IsLocallyDecodableCode.{v} 3 (1 / 12) (1 / 4) M.encode := by
  let u₄ : Fin 3 → Fin 4 → ZMod 6 := fun i ↦
    match i.1 with
    | 0 => ![1, 1, 4, 0]
    | 1 => ![1, 4, 1, 0]
    | _ => ![4, 4, 0, 4]
  let v₄ : Fin 3 → Fin 4 → ZMod 6 := fun i ↦
    match i.1 with
    | 0 => ![5, 5, 2, 0]
    | 1 => ![5, 2, 5, 0]
    | _ => ![2, 2, 0, 2]
  let pad36 (x : Fin 4 → ZMod 6) : Fin 36 → ZMod 6 :=
    fun k ↦ if hk : (k : ℕ) < 4 then x ⟨k, hk⟩ else 0
  let u : Fin 3 → Fin 36 → ZMod 6 := fun i ↦ pad36 (u₄ i)
  let v : Fin 3 → Fin 36 → ZMod 6 := fun i ↦ pad36 (v₄ i)
  have hpad_dot : ∀ x y : Fin 4 → ZMod 6, pad36 x ⬝ᵥ pad36 y = x ⬝ᵥ y := by
    intro x y
    let ι4 : Fin 4 → Fin 36 := Fin.castLE (by omega)
    let s4 : Finset (Fin 36) := Finset.univ.image ι4
    have hdot_s4 : pad36 x ⬝ᵥ pad36 y = ∑ k ∈ s4, pad36 x k * pad36 y k := by
      refine (Finset.sum_subset (Finset.subset_univ s4) fun k _ hk_not ↦ ?_).symm
      have hnot_lt : ¬ (k : ℕ) < 4 := by
        intro hlt
        apply hk_not
        refine Finset.mem_image.mpr ⟨⟨k, hlt⟩, Finset.mem_univ _, ?_⟩
        ext
        rfl
      simp [pad36, hnot_lt]
    rw [hdot_s4, Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective (by omega) hab)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [pad36, ι4]
  have hMVF : IsSMatchingVectorFamily ({4, 3} : Finset (ZMod 6)) u v := by
    refine (InformationTheory.isSMatchingVectorFamily_iff {4, 3} u v).mpr ⟨by decide, ?_, ?_⟩
    · intro i
      dsimp [u, v]
      rw [hpad_dot]
      fin_cases i <;> decide
    · intro i j hij
      dsimp [u, v]
      rw [hpad_dot]
      fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | decide
  have hTyp : IsTypicalThreeRestrictedMVF u v :=
    (isTypicalThreeRestrictedMVF_iff u v).mpr
      ⟨2, 3, 1, 1, 4, 3, by decide, by decide, by decide, le_rfl, le_rfl, by norm_num, hMVF,
        by decide, by decide, by decide, by decide⟩
  have hζ : IsPrimitiveRoot (3 : ZMod 7) 6 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    have hdiv : 6 * (l / 6) + l % 6 = l := Nat.div_add_mod l 6
    have h729 : ((3 : ZMod 7) ^ 6) = 1 := by decide
    have hpow : (3 : ZMod 7) ^ l = (3 : ZMod 7) ^ (l % 6) := by
      calc (3 : ZMod 7) ^ l = (3 : ZMod 7) ^ (6 * (l / 6) + l % 6) := by rw [hdiv]
        _ = ((3 : ZMod 7) ^ 6) ^ (l / 6) * (3 : ZMod 7) ^ (l % 6) := by rw [pow_add, pow_mul]
        _ = (3 : ZMod 7) ^ (l % 6) := by rw [h729, one_pow, one_mul]
    rw [hpow] at hl
    have hlt : l % 6 < 6 := Nat.mod_lt l (by decide)
    have hmod0 : l % 6 = 0 := by
      interval_cases h : l % 6
      · rfl
      · exfalso; revert hl; decide
      · exfalso; revert hl; decide
      · exfalso; revert hl; decide
      · exfalso; revert hl; decide
      · exfalso; revert hl; decide
    exact Nat.dvd_of_mod_eq_zero hmod0
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let e : Fin (6 ^ 36) ≃ (Fin 36 → ZMod 6) :=
    (finCongr (by simp [Fintype.card_pi, ZMod.card] :
      6 ^ 36 = Fintype.card (Fin 36 → ZMod 6))).trans
      (Fintype.equivFin (Fin 36 → ZMod 6)).symm
  have hsqrt : (6 : ℝ) ≤ Real.sqrt 36 := by
    have h36 : (36 : ℝ) = (6 : ℝ) ^ 2 := by norm_num
    rw [h36, Real.sqrt_sq (by positivity)]
  refine ⟨u, v, by omega, by omega, hsqrt, by omega, hTyp, ZMod 7, inferInstance, inferInstance,
    ?_⟩
  let M : ThreeQueryMVCode 6 36 3 (6 ^ 36) (ZMod 7) := {
    u := u
    v := v
    ζ := 3
    coordEquiv := e
    isPrimitiveRoot := hζ
    isThreeRestricted := hTyp.isRestrictedMVF
    codeword_length_eq := rfl
  }
  exact ⟨M, threeQueryMVCode_isLocallyDecodableCode_quarter M⟩

/-- Negative boundary witness: there exists a $3$-restricted matching vector family $(u, v)$ of
size $K = 3$ modulo the prime power $m = 4 = 2^2$ (specifically a $\{1\}$-MVF in
$\mathbb{Z}_4^4$) that is not typical (`not_isTypicalThreeRestrictedMVF_of_isPrimePow`). -/
theorem exists_not_isTypicalThreeRestrictedMVF_primePow :
    ∃ (u v : Fin 3 → Fin 4 → ZMod 4),
      IsRestrictedMVF 3 u v ∧ IsPrimePow (4 : ℕ) ∧ ¬ IsTypicalThreeRestrictedMVF u v := by
  let u : Fin 3 → Fin 4 → ZMod 4 := fun i k ↦ if i.1 = k.1 then 1 else 0
  let v : Fin 3 → Fin 4 → ZMod 4 := fun i k ↦ if i.1 = k.1 then 0 else 1
  have hSMVF : IsSMatchingVectorFamily ({1} : Finset (ZMod 4)) u v := by
    refine (InformationTheory.isSMatchingVectorFamily_iff {1} u v).mpr ⟨by decide, ?_, ?_⟩
    · intro i
      fin_cases i <;> decide
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | decide
  have h3 : IsRestrictedMVF 3 u v :=
    (InformationTheory.isRestrictedMVF_iff 3 u v).mpr ⟨{1}, by simp, hSMVF⟩
  have hpp : IsPrimePow (4 : ℕ) := by
    refine ⟨2, 2, Nat.Prime.prime (by decide), by decide, by norm_num⟩
  exact ⟨u, v, h3, hpp, not_isTypicalThreeRestrictedMVF_of_isPrimePow u v hpp⟩

end

end Papers.arxiv_2608_27859
