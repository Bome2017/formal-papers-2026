module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Resultants, Recursive Formulas and Binet Formulas for $\textrm{SU}(N)$ Verlinde
   Sums", arXiv:2609.36088, https://arxiv.org/abs/2609.36088. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36088.FactorBridge
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Dihedral Orbit Bounds, Asymptotic Growth, Table 1, and $(4, 13)$ Resonance

This module formalizes the dihedral upper bound $K_{\min}(N, m) \le B(N, m)$ (`cor:kmin-bound`),
the asymptotic expansion $K_{\min}(N, m) \le M_N(m)/(2N) + O(m^{\lfloor N/2 \rfloor})$
(`rem:growth`, `eq:K bound`), exact and gap computations for Table 1 (`tab:bracelet`), and the
resonance coincidence $r_{\{0, 1, 4, 6\}} = r_{\{0, 1, 3, 9\}} = 13$ (`ex:resonance-N4m13`) from
Jorgenson, Karlsson, and Smajlović, *Resultants, Recursive Formulas and Binet Formulas for
$\mathrm{SU}(N)$ Verlinde Sums* (`arXiv:2609.36088`, `v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.36088».exists_alcove_mem_dihedral_orbit`, `kMin_le_braceletCount`:
  Corollary `cor:kmin-bound`.
* `Papers.«arxiv-2609.36088».braceletCount_sub_lead_le`, `braceletCount_sub_lead_isBigO`,
  `kMin_le_lead_add_bigO`, `pow_half_isLittleO_alcoveCard`: Remark `rem:growth` (`eq:K bound`).
* `Papers.«arxiv-2609.36088».cycloAnnih_twelve`, `kMin_eq_eraseDups_length`,
  `kMin_le_braceletCount_sub_of_pair`, `kMin_le_braceletCount_sub_two_of_pairs`: collision bounds.
* `Papers.«arxiv-2609.36088».table1_alcoveCard_braceletCount`, `kMin_four_seven` ..
  `kMin_six_thirteen`, `table1_exact`: Table 1 (`tab:bracelet`).
* `Papers.«arxiv-2609.36088».resonance413A`, `resonance413B`, `resonance413_not_orbitRel`,
  `alcoveRoot_resonance413A`, `alcoveRoot_resonance413B`, `resonance413_kMin_lt_braceletCount`,
  `resonance413_unique_collision`: Example `ex:resonance-N4m13`.

## Source correspondence

* `JKS_SUN_26Sep_AK.tex`, Section 5.2 (`cor:kmin-bound`, `tab:bracelet`, `rem:growth`,
  `eq:K bound`, `ex:resonance-N4m13`, `arXiv:2609.36088`).
-/

public section

namespace Papers.arxiv_2609_36088

open Complex Polynomial
open scoped Papers.arxiv_2609_36088

/-! ### Corollary `cor:kmin-bound`: Dihedral orbit bound $K_{\min}(N, m) \le B(N, m)$ -/

/-- Every $D_m$-orbit of $N$-element subsets of $\mathbb{Z}/m\mathbb{Z}$ contains the underlying
set of an alcove element $x \in \mathcal{A}(m, N)$ whenever $1 \le N$ and $1 \le m$. -/
theorem exists_alcove_mem_dihedral_orbit {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (T : {T : Finset (ZMod m) // T.card = N}) :
    ∃ x ∈ alcove m N, ∃ g : DihedralGroup m, alcoveToZModSet m x = (g • T).1 := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T.1.card)
  let g : DihedralGroup m := DihedralGroup.r t₀
  have h0 : (0 : ZMod m) ∈ (g • T).1 := by
    rw [coe_dihedral_smul_subset]; exact Finset.mem_image.mpr ⟨t₀, ht₀, by simp [g]⟩
  let S : Finset ℤ := ((g • T).1.erase 0).image fun y : ZMod m ↦ (y.val : ℤ)
  have hinj : Function.Injective (fun y : ZMod m ↦ (y.val : ℤ)) := fun _ _ h ↦
    ZMod.val_injective m (Int.ofNat.inj h)
  have hScard : S.card = N - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem h0, (g • T).2]
  let x : Fin (N - 1) → ℤ := fun i ↦ S.orderEmbOfFin hScard i
  refine ⟨x, mem_alcove_iff.mpr ⟨(S.orderEmbOfFin hScard).strictMono, fun i ↦ ?_⟩, g, ?_⟩
  · obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hScard i)
    dsimp only [x]; rw [← hyz]
    exact ⟨Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h ↦
        (Finset.mem_erase.mp hy).1 ((ZMod.val_eq_zero y).mp h)),
      Int.ofNat_lt.mpr (ZMod.val_lt y)⟩
  · ext y; simp only [alcoveToZModSet_def, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      by_cases ha0 : a.1 = 0
      · rw [show a = ⟨0, hN⟩ from Fin.ext ha0, alcoveExtFin_zero hN]; simpa using h0
      · let i : Fin (N - 1) := ⟨a.1 - 1, by omega⟩
        rw [show a = ⟨i.1 + 1, by omega⟩ from Fin.ext (by simp [i]; omega), alcoveExtFin_succ hN]
        obtain ⟨u, hu, huS⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hScard i)
        change ((x i : ℤ) : ZMod m) ∈ (g • T).1
        dsimp only [x]; rw [← huS]; simpa using (Finset.mem_erase.mp hu).2
    · intro hyT
      by_cases hy0 : y = 0
      · subst hy0; exact ⟨⟨0, hN⟩, by simp [alcoveExtFin_zero hN]⟩
      · have hmem : (y.val : ℤ) ∈ S :=
          Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hy0, hyT⟩, rfl⟩
        obtain ⟨i, hi⟩ := (Set.ext_iff.mp (Finset.range_orderEmbOfFin S hScard) _).mpr hmem
        refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
        rw [alcoveExtFin_succ hN _ i, show x i = (y.val : ℤ) from hi]; simp

private noncomputable def rhoOrbit (m N : ℕ) (hm : 1 ≤ m) :
    MulAction.orbitRel.Quotient (DihedralGroup m) {T : Finset (ZMod m) // T.card = N} → ℝ :=
  Quotient.lift (fun T : {T : Finset (ZMod m) // T.card = N} ↦ subsetRho T.1)
    fun T₁ T₂ h ↦ by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      rw [← hg, subsetRho_dihedral_smul hm]

private lemma rhoOrbit_mk_alcove {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {x : Fin (N - 1) → ℤ} (hx : x ∈ alcove m N) :
    rhoOrbit m N hm ⟦⟨alcoveToZModSet m x, card_alcoveToZModSet hN hm hx⟩⟧ = alcoveRoot m x :=
  (alcoveRoot_eq_subsetRho hN hm hx).symm

private lemma kMin_le_card_of_cover {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (s : Finset (MulAction.orbitRel.Quotient (DihedralGroup m)
      {T : Finset (ZMod m) // T.card = N}))
    (hs : ∀ q, ∃ q' ∈ s, rhoOrbit m N hm q' = rhoOrbit m N hm q) :
    kMin N m ≤ s.card := by
  have himg : distinctRoots m N ⊆ s.image (rhoOrbit m N hm) := by
    intro a ha; obtain ⟨x, hx, rfl⟩ := mem_distinctRoots_iff.mp ha
    obtain ⟨q', hq', heq⟩ := hs ⟦⟨alcoveToZModSet m x, card_alcoveToZModSet hN hm hx⟩⟧
    exact Finset.mem_image.mpr ⟨q', hq', heq.trans (rhoOrbit_mk_alcove hN hm hx)⟩
  calc kMin N m = (distinctRoots m N).card := kMin_def N m
    _ ≤ (s.image (rhoOrbit m N hm)).card := Finset.card_le_card himg
    _ ≤ s.card := Finset.card_image_le

/-- **Corollary `cor:kmin-bound`**: for fixed $1 \le N$ and $1 \le m$, the minimal linear
recursion order satisfies $K_{\min}(N, m) \le B(N, m)$. -/
theorem kMin_le_braceletCount {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    kMin N m ≤ braceletCount N m := by
  have : NeZero m := ⟨by omega⟩
  let Ω := MulAction.orbitRel.Quotient (DihedralGroup m) {T : Finset (ZMod m) // T.card = N}
  let _instFinΩ : Fintype Ω := Fintype.ofFinite Ω
  calc kMin N m ≤ (Finset.univ : Finset Ω).card :=
      kMin_le_card_of_cover hN hm Finset.univ fun q ↦ ⟨q, Finset.mem_univ _, rfl⟩
    _ = braceletCount N m := by
      rw [Finset.card_univ, braceletCount_def, @Nat.card_eq_fintype_card Ω _instFinΩ]

/-! ### Remark `rem:growth`: Asymptotic bound `eq:K bound` -/

/-- Exact leading-term identity $M_N(m) / (2N) = \frac{1}{2m} \binom{m}{N}$ for $1 \le N$ and
$1 \le m$. -/
theorem alcoveCard_div_two_mul_eq_choose {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (alcoveCard N m : ℝ) / (2 * (N : ℝ)) = (m.choose N : ℝ) / (2 * (m : ℝ)) := by
  rw [alcoveCard_def]
  have hnat : m * (m - 1).choose (N - 1) = m.choose N * N := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    exact Nat.add_one_mul_choose_eq m' N'
  have hreal : (m : ℝ) * ((m - 1).choose (N - 1) : ℝ) = (m.choose N : ℝ) * (N : ℝ) := by
    exact_mod_cast hnat
  field_simp [(by positivity : (m : ℝ) ≠ 0), (by positivity : (N : ℝ) ≠ 0)]; linarith

private lemma choose_le_pow (a b : ℕ) : a.choose b ≤ a ^ b := by
  have hmul : a.choose b ≤ b.factorial * a.choose b :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at hmul
  exact hmul.trans (Nat.descFactorial_le_pow a b)

private lemma guptaReflectionSum_le {N m : ℕ} (hm : 1 ≤ m) :
    guptaReflectionSum N m ≤ m * m ^ (N / 2) := by
  rw [guptaReflectionSum_def]
  split_ifs with hm_odd hN_even
  · exact Nat.mul_le_mul_left m ((choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _))
  · exact Nat.mul_le_mul_left m
      ((choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.div_le_self m 2) _))
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hN_even
    rw [show (2 * k + 1 - 1) / 2 = (2 * k + 1) / 2 by omega]
    exact Nat.mul_le_mul_left m ((choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _))

/-- Explicit non-asymptotic remainder bound for $B(N, m) - M_N(m)/(2N)$ when $1 \le N$ and
$1 \le m$. -/
theorem braceletCount_sub_lead_le {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    0 ≤ (braceletCount N m : ℝ) - (alcoveCard N m : ℝ) / (2 * (N : ℝ)) ∧
      (braceletCount N m : ℝ) - (alcoveCard N m : ℝ) / (2 * (N : ℝ)) ≤
        (N + 1 : ℝ) * (m : ℝ) ^ (N / 2) := by
  have hg_ne : Nat.gcd m N ≠ 0 := fun h ↦ by have := (Nat.gcd_eq_zero_iff.mp h).1; omega
  let remRot : ℕ := ∑ q ∈ (Nat.gcd m N).divisors.erase 1,
    Nat.totient q * (m / q).choose (N / q)
  have hrot_eq : guptaRotationSum N m = m.choose N + remRot := by
    rw [guptaRotationSum_def, ← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr hg_ne)]
    simp [remRot]
  have h2m_eq : 2 * m * braceletCount N m = m.choose N + (remRot + guptaReflectionSum N m) := by
    rw [two_mul_braceletCount_eq_gupta hm, hrot_eq, add_assoc]
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiff_eq : (braceletCount N m : ℝ) - (alcoveCard N m : ℝ) / (2 * (N : ℝ)) =
      ((remRot : ℝ) + (guptaReflectionSum N m : ℝ)) / (2 * (m : ℝ)) := by
    rw [alcoveCard_div_two_mul_eq_choose hN hm]
    have hcast : (2 : ℝ) * (m : ℝ) * (braceletCount N m : ℝ) =
        (m.choose N : ℝ) + ((remRot : ℝ) + (guptaReflectionSum N m : ℝ)) := by
      exact_mod_cast h2m_eq
    field_simp [ne_of_gt hm0]; linarith
  rw [hdiff_eq]; refine ⟨by positivity, ?_⟩
  have hrem_le : remRot ≤ N * m ^ (N / 2) := by
    calc remRot ≤ ∑ q ∈ (Nat.gcd m N).divisors.erase 1, Nat.totient q * m ^ (N / 2) :=
          Finset.sum_le_sum fun q hq ↦ by
            have hq_pos : 0 < q := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hq).2
            have hq1 : 1 < q := by have := (Finset.mem_erase.mp hq).1; omega
            exact Nat.mul_le_mul_left _ ((choose_le_pow _ _).trans
              ((Nat.pow_le_pow_left (Nat.div_le_self m q) _).trans
                (Nat.pow_le_pow_right hm (Nat.div_le_div_left (by omega) (by omega)))))
      _ ≤ (∑ q ∈ N.divisors, Nat.totient q) * m ^ (N / 2) := by
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset
          ((Finset.erase_subset 1 _).trans
            (Nat.divisors_subset_of_dvd (by omega) (Nat.gcd_dvd_right m N))))
      _ = N * m ^ (N / 2) := by rw [Nat.sum_totient]
  rw [div_le_iff₀ (by positivity)]
  have hrem_R : (remRot : ℝ) ≤ (N : ℝ) * (m : ℝ) ^ (N / 2) := by exact_mod_cast hrem_le
  have hrefl_R : (guptaReflectionSum N m : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ (N / 2) := by
    exact_mod_cast guptaReflectionSum_le (N := N) hm
  have hm1_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hquad : 0 ≤ ((2 * (m : ℝ) - 1) * (N : ℝ) + (m : ℝ)) * (m : ℝ) ^ (N / 2) :=
    mul_nonneg (add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg N)) (by linarith))
      (by positivity)
  nlinarith

/-- For every fixed $1 \le N$, $B(N, m) - M_N(m)/(2N) = O(m^{\lfloor N/2 \rfloor})$ as
$m \to \infty$. -/
theorem braceletCount_sub_lead_isBigO {N : ℕ} (hN : 1 ≤ N) :
    (fun m : ℕ ↦ (braceletCount N m : ℝ) - (alcoveCard N m : ℝ) / (2 * (N : ℝ)))
      =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (N / 2)) := by
  refine Asymptotics.IsBigO.of_bound (N + 1 : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  obtain ⟨h0, hle⟩ := braceletCount_sub_lead_le hN hm
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity)]; exact hle

/-- **Remark `rem:growth` (`eq:K bound`)**: for every fixed $N \ge 3$, there is
$\mathrm{err} = O(m^{\lfloor N/2 \rfloor})$ such that
$K_{\min}(N, m) \le M_N(m)/(2N) + \mathrm{err}(m)$ for all $m \ge 1$. -/
theorem kMin_le_lead_add_bigO {N : ℕ} (hN : 3 ≤ N) :
    ∃ err : ℕ → ℝ, err =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (N / 2)) ∧
      ∀ m : ℕ, 1 ≤ m →
        (kMin N m : ℝ) ≤ (alcoveCard N m : ℝ) / (2 * (N : ℝ)) + err m := by
  refine ⟨_, braceletCount_sub_lead_isBigO (by omega), fun m hm ↦ ?_⟩
  linarith [show (kMin N m : ℝ) ≤ (braceletCount N m : ℝ) from
    Nat.cast_le.mpr (kMin_le_braceletCount (by omega) hm)]

private lemma sub_add_one_pow_le_descFactorial (a k : ℕ) (hk : k ≤ a) :
    (a - k + 1) ^ k ≤ a.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, show a - (k + 1) + 1 = a - k from by omega, pow_succ']
    exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega : a - k ≤ a - k + 1) k).trans (ih (by omega)))

/-- For fixed $N \ge 3$, $m^{\lfloor N/2 \rfloor} = o(M_N(m)/(2N))$ as $m \to \infty$, confirming
that the dihedral reduction saves a constant factor of $2N$ asymptotically while retaining the
same polynomial growth order $\Theta(m^{N-1})$. -/
theorem pow_half_isLittleO_alcoveCard {N : ℕ} (hN : 3 ≤ N) :
    (fun m : ℕ ↦ (m : ℝ) ^ (N / 2)) =o[Filter.atTop]
      (fun m : ℕ ↦ (alcoveCard N m : ℝ) / (2 * (N : ℝ))) := by
  let C : ℝ := ((2 ^ N : ℝ) * (N : ℝ) * ((N - 1).factorial : ℝ))⁻¹
  have hC : 0 < C := by positivity
  have hlower : ∀ m : ℕ, 2 * N ≤ m →
      C * (m : ℝ) ^ (N - 1) ≤ (alcoveCard N m : ℝ) / (2 * (N : ℝ)) := by
    intro m hm
    have hnat : (m - N + 1) ^ (N - 1) ≤ (N - 1).factorial * alcoveCard N m := by
      rw [alcoveCard_def, ← Nat.descFactorial_eq_factorial_mul_choose]
      have hle := sub_add_one_pow_le_descFactorial (m - 1) (N - 1) (by omega)
      rwa [show m - 1 - (N - 1) + 1 = m - N + 1 from by omega] at hle
    have hhalf : (m : ℝ) / 2 ≤ ((m - N + 1 : ℕ) : ℝ) :=
      div_le_of_le_mul₀ (by positivity) (by positivity)
        (by exact_mod_cast (by omega : m ≤ (m - N + 1) * 2))
    have hpow_half : ((m : ℝ) / 2) ^ (N - 1) ≤ ((N - 1).factorial : ℝ) * (alcoveCard N m : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hhalf (N - 1)).trans (by exact_mod_cast hnat)
    have h2N : (2 : ℝ) ^ (N - 1) * 2 = (2 : ℝ) ^ N := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc C * (m : ℝ) ^ (N - 1) =
            ((m : ℝ) / 2) ^ (N - 1) / ((N - 1).factorial : ℝ) / (2 * (N : ℝ)) := by
          rw [div_pow]; simp only [C, ← h2N]
          field_simp [(by positivity : ((N - 1).factorial : ℝ) ≠ 0),
            (by positivity : (N : ℝ) ≠ 0)]
      _ ≤ (alcoveCard N m : ℝ) / (2 * (N : ℝ)) := by
          gcongr; exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hpow_half)
  rw [Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((c * C)⁻¹)
  filter_upwards [Filter.eventually_ge_atTop (max (2 * N) (max M₀ 1))] with m hm
  have hcm : 1 ≤ c * C * (m : ℝ) := by
    have h1 : (c * C)⁻¹ ≤ (m : ℝ) := hM₀.le.trans (Nat.cast_le.mpr (by omega))
    calc 1 = c * C * (c * C)⁻¹ := (mul_inv_cancel₀ (ne_of_gt (mul_pos hc hC))).symm
      _ ≤ c * C * (m : ℝ) := by gcongr
  have hpow_le : (m : ℝ) * (m : ℝ) ^ (N / 2) ≤ (m : ℝ) ^ (N - 1) := by
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by omega)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (m : ℝ) ^ (N / 2) ≤ c * C * (m : ℝ) * (m : ℝ) ^ (N / 2) :=
        le_mul_of_one_le_left (by positivity) hcm
    _ = c * (C * ((m : ℝ) * (m : ℝ) ^ (N / 2))) := by ring
    _ ≤ c * (C * (m : ℝ) ^ (N - 1)) := by gcongr
    _ ≤ c * ((alcoveCard N m : ℝ) / (2 * (N : ℝ))) := by gcongr; exact hlower m (by omega)

/-- For fixed $N \ge 3$, $B(N, m) - M_N(m)/(2N) = o(M_N(m)/(2N))$ as $m \to \infty$. -/
theorem braceletCount_sub_lead_isLittleO {N : ℕ} (hN : 3 ≤ N) :
    (fun m : ℕ ↦ (braceletCount N m : ℝ) - (alcoveCard N m : ℝ) / (2 * (N : ℝ)))
      =o[Filter.atTop] (fun m : ℕ ↦ (alcoveCard N m : ℝ) / (2 * (N : ℝ))) :=
  (braceletCount_sub_lead_isBigO (by omega)).trans_isLittleO (pow_half_isLittleO_alcoveCard hN)

/-! ### Cyclotomic `eraseDups` count, orbit collision bounds, and Table 1 (`tab:bracelet`) -/

/-- Monic cyclotomic annihilator $\Phi_{12}(X) = X^4 - X^2 + 1$ for $\zeta_{12}$. -/
theorem cycloAnnih_twelve :
    ([0, -1, 0, 1] : List ℤ).length = Nat.totient 12 ∧
      circleRoot 12 1 ^ ([0, -1, 0, 1] : List ℤ).length +
        evalRev (circleRoot 12 1) [0, -1, 0, 1] = 0 := by
  refine ⟨by decide, ?_⟩
  have hprim := circleRoot_one_isPrimitiveRoot (m := 12) (by omega)
  have hdvd : ∀ k, k < 12 → 0 < k → circleRoot 12 1 ^ k ≠ 1 := fun k hk hpos h ↦ by
    have := Nat.le_of_dvd hpos ((hprim.pow_eq_one_iff_dvd k).mp h); omega
  have h6neg : circleRoot 12 1 ^ 6 + 1 = 0 := by
    have hmul : (circleRoot 12 1 ^ 6 - 1) * (circleRoot 12 1 ^ 6 + 1) = 0 := by
      linear_combination hprim.pow_eq_one
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hdvd 6 (by omega) (by omega)))
  have hne : circleRoot 12 1 ^ 2 + 1 ≠ 0 := fun h ↦
    hdvd 4 (by omega) (by omega) (by linear_combination (circleRoot 12 1 ^ 2 - 1) * h)
  have hmul : (circleRoot 12 1 ^ 2 + 1) *
      (circleRoot 12 1 ^ 4 - circleRoot 12 1 ^ 2 + 1) = 0 := by linear_combination h6neg
  simpa [evalRev_cons] using by linear_combination (mul_eq_zero.mp hmul).resolve_left hne

private lemma nodup_eraseDups {α : Type*} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨?_, ih (as.filter fun b ↦ !(b == a)).length ?_ _ rfl⟩
      · intro hmem; rw [List.mem_eraseDups, List.mem_filter] at hmem; simp at hmem
      · rw [← hn]; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Exact computable formula for $K_{\min}(N, m)$ via deduplicating cyclotomic normal forms. -/
theorem kMin_eq_eraseDups_length {N m : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) (qTail : List ℤ)
    (hqlen : qTail.length = Nat.totient m)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0) :
    kMin N m = ((alcoveList m N).map (alcoveCycloNorm m qTail)).eraseDups.length := by
  let norms := (alcoveList m N).map (alcoveCycloNorm m qTail)
  have hre : ∀ {xs : List ℤ} (_ : xs ∈ alcoveList m N),
      evalReal m (alcoveCycloNorm m qTail xs) =
        alcoveRoot m (listToAlcoveTuple (N - 1) xs) := fun hxs ↦ by
    have hev := congrArg Complex.re
      (evalRev_alcoveCycloNorm hN (by omega) qTail hq (length_of_mem_alcoveList hxs))
    simpa [evalReal_def] using hev
  have hset : distinctRoots m N = (norms.eraseDups.map (evalReal m)).toFinset := by
    ext a; simp only [mem_distinctRoots_iff, List.mem_toFinset, List.mem_map, List.mem_eraseDups]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxs : List.ofFn x ∈ alcoveList m N := mem_alcove_iff_mem_alcoveList.mp hx
      refine ⟨alcoveCycloNorm m qTail (List.ofFn x), List.mem_map.mpr ⟨_, hxs, rfl⟩, ?_⟩
      rw [hre hxs, listToAlcoveTuple_ofFn]
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hr
      exact ⟨listToAlcoveTuple (N - 1) xs, listToAlcoveTuple_mem_alcove hxs, (hre hxs).symm⟩
  have hnd_eval : (norms.eraseDups.map (evalReal m)).Nodup := by
    refine List.Nodup.map_on ?_ (nodup_eraseDups norms)
    intro r₁ hr₁ r₂ hr₂ heq; rw [List.mem_eraseDups] at hr₁ hr₂
    obtain ⟨xs₁, hxs₁, rfl⟩ := List.mem_map.mp hr₁
    obtain ⟨xs₂, hxs₂, rfl⟩ := List.mem_map.mp hr₂
    apply evalRev_inj_of_noLeadingZero hm
      (head?_alcoveCycloNorm_ne_zero m qTail xs₁) (head?_alcoveCycloNorm_ne_zero m qTail xs₂)
      (hqlen ▸ length_alcoveCycloNorm_le m qTail xs₁)
      (hqlen ▸ length_alcoveCycloNorm_le m qTail xs₂)
    have ev₁ := evalRev_alcoveCycloNorm hN (by omega) qTail hq (length_of_mem_alcoveList hxs₁)
    have ev₂ := evalRev_alcoveCycloNorm hN (by omega) qTail hq (length_of_mem_alcoveList hxs₂)
    exact ev₁.trans ((congrArg Complex.ofReal ((hre hxs₁).symm.trans (heq.trans (hre hxs₂)))).trans
      ev₂.symm)
  rw [kMin_def, hset, List.toFinset_card_of_nodup hnd_eval, List.length_map]

private lemma not_orbitRel_of_not_exists_dihedral_smul {m N : ℕ}
    {T₁ T₂ : {T : Finset (ZMod m) // T.card = N}}
    (hne : ¬ ∃ g : DihedralGroup m, T₁.1.image (g • ·) = T₂.1) :
    ¬ MulAction.orbitRel (DihedralGroup m) {T : Finset (ZMod m) // T.card = N} T₁ T₂ := by
  intro hrel
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
  exact hne ⟨g⁻¹, congrArg Subtype.val (by rw [← hg, inv_smul_smul] : g⁻¹ • T₁ = T₂)⟩

private lemma orbit_ne_of_not_exists_dihedral_smul {m N : ℕ}
    {T₁ T₂ : {T : Finset (ZMod m) // T.card = N}}
    (hne : ¬ ∃ g : DihedralGroup m, T₁.1.image (g • ·) = T₂.1) :
    (⟦T₁⟧ : MulAction.orbitRel.Quotient (DihedralGroup m)
      {T : Finset (ZMod m) // T.card = N}) ≠ ⟦T₂⟧ :=
  fun heq ↦ not_orbitRel_of_not_exists_dihedral_smul hne (Quotient.exact heq)

/-- Orbit-collision bound: a $D_m$-inequivalent pair in $\mathcal{A}(m, N)$ sharing the same
alcove root forces $K_{\min}(N, m) \le B(N, m) - 1$. -/
theorem kMin_le_braceletCount_sub_of_pair {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {x₁ x₂ : Fin (N - 1) → ℤ} (hx₁ : x₁ ∈ alcove m N) (hx₂ : x₂ ∈ alcove m N)
    (hne : ¬ ∃ g : DihedralGroup m,
      (alcoveToZModSet m x₁).image (g • ·) = alcoveToZModSet m x₂)
    (heq : alcoveRoot m x₁ = alcoveRoot m x₂) :
    kMin N m ≤ braceletCount N m - 1 := by
  classical
  have : NeZero m := ⟨by omega⟩
  let Ω := MulAction.orbitRel.Quotient (DihedralGroup m) {T : Finset (ZMod m) // T.card = N}
  let _instFinΩ : Fintype Ω := Fintype.ofFinite Ω
  let q₁ : Ω := ⟦⟨alcoveToZModSet m x₁, card_alcoveToZModSet hN hm hx₁⟩⟧
  let q₂ : Ω := ⟦⟨alcoveToZModSet m x₂, card_alcoveToZModSet hN hm hx₂⟩⟧
  have hq_ne : q₁ ≠ q₂ := orbit_ne_of_not_exists_dihedral_smul hne
  have hq_eq : rhoOrbit m N hm q₁ = rhoOrbit m N hm q₂ :=
    (rhoOrbit_mk_alcove hN hm hx₁).trans (heq.trans (rhoOrbit_mk_alcove hN hm hx₂).symm)
  calc kMin N m ≤ (Finset.univ.erase q₂).card :=
      kMin_le_card_of_cover hN hm (Finset.univ.erase q₂) fun q ↦ by
        by_cases hq2 : q = q₂
        · exact ⟨q₁, by simp [hq_ne], hq2 ▸ hq_eq⟩
        · exact ⟨q, by simp [hq2], rfl⟩
    _ = braceletCount N m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        braceletCount_def, @Nat.card_eq_fintype_card Ω _instFinΩ]

/-- Two-pair orbit-collision bound: two $D_m$-inequivalent colliding pairs with distinct shared
root values force $K_{\min}(N, m) \le B(N, m) - 2$. -/
theorem kMin_le_braceletCount_sub_two_of_pairs {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {x₁ x₂ x₃ x₄ : Fin (N - 1) → ℤ}
    (hx₁ : x₁ ∈ alcove m N) (hx₂ : x₂ ∈ alcove m N)
    (hx₃ : x₃ ∈ alcove m N) (hx₄ : x₄ ∈ alcove m N)
    (hne₁ : ¬ ∃ g : DihedralGroup m,
      (alcoveToZModSet m x₁).image (g • ·) = alcoveToZModSet m x₂)
    (hne₂ : ¬ ∃ g : DihedralGroup m,
      (alcoveToZModSet m x₃).image (g • ·) = alcoveToZModSet m x₄)
    (heq₁ : alcoveRoot m x₁ = alcoveRoot m x₂)
    (heq₂ : alcoveRoot m x₃ = alcoveRoot m x₄)
    (hdiff : alcoveRoot m x₁ ≠ alcoveRoot m x₃) :
    kMin N m ≤ braceletCount N m - 2 := by
  classical
  have : NeZero m := ⟨by omega⟩
  let Ω := MulAction.orbitRel.Quotient (DihedralGroup m) {T : Finset (ZMod m) // T.card = N}
  let _instFinΩ : Fintype Ω := Fintype.ofFinite Ω
  let q₁ : Ω := ⟦⟨alcoveToZModSet m x₁, card_alcoveToZModSet hN hm hx₁⟩⟧
  let q₂ : Ω := ⟦⟨alcoveToZModSet m x₂, card_alcoveToZModSet hN hm hx₂⟩⟧
  let q₃ : Ω := ⟦⟨alcoveToZModSet m x₃, card_alcoveToZModSet hN hm hx₃⟩⟧
  let q₄ : Ω := ⟦⟨alcoveToZModSet m x₄, card_alcoveToZModSet hN hm hx₄⟩⟧
  have h12 : q₁ ≠ q₂ := orbit_ne_of_not_exists_dihedral_smul hne₁
  have h34 : q₃ ≠ q₄ := orbit_ne_of_not_exists_dihedral_smul hne₂
  have hr12 : rhoOrbit m N hm q₁ = rhoOrbit m N hm q₂ :=
    (rhoOrbit_mk_alcove hN hm hx₁).trans (heq₁.trans (rhoOrbit_mk_alcove hN hm hx₂).symm)
  have hr34 : rhoOrbit m N hm q₃ = rhoOrbit m N hm q₄ :=
    (rhoOrbit_mk_alcove hN hm hx₃).trans (heq₂.trans (rhoOrbit_mk_alcove hN hm hx₄).symm)
  have hr13 : rhoOrbit m N hm q₁ ≠ rhoOrbit m N hm q₃ := fun h ↦
    hdiff ((rhoOrbit_mk_alcove hN hm hx₁).symm.trans (h.trans (rhoOrbit_mk_alcove hN hm hx₃)))
  have h14 : q₁ ≠ q₄ := fun h ↦ hr13 (by rw [h, hr34])
  have h32 : q₃ ≠ q₂ := fun h ↦ hr13 (by rw [hr12, ← h])
  have h24 : q₂ ≠ q₄ := fun h ↦ hr13 (by rw [hr12, h, hr34])
  calc kMin N m ≤ ((Finset.univ.erase q₂).erase q₄).card :=
      kMin_le_card_of_cover hN hm ((Finset.univ.erase q₂).erase q₄) fun q ↦ by
        by_cases hq2 : q = q₂
        · exact ⟨q₁, by simp [h14, h12], hq2 ▸ hr12⟩
        · by_cases hq4 : q = q₄
          · exact ⟨q₃, by simp [h34, h32], hq4 ▸ hr34⟩
          · exact ⟨q, by simp [hq4, hq2], rfl⟩
    _ = braceletCount N m - 2 := by
      rw [Finset.card_erase_of_mem (by simp [h24.symm]), Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ, braceletCount_def,
        @Nat.card_eq_fintype_card Ω _instFinΩ]; omega

private lemma braceletCount_eq_of_gupta {N m k : ℕ} (hm : 1 ≤ m)
    (h : guptaRotationSum N m + guptaReflectionSum N m = 2 * m * k) :
    braceletCount N m = k := by
  have h2 := two_mul_braceletCount_eq_gupta (N := N) hm
  rw [h] at h2; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * m) h2

/-- Exact values $(M_N(m), B(N, m))$ for all $10$ rows of Table 1 (`tab:bracelet`). -/
theorem table1_alcoveCard_braceletCount :
    (alcoveCard 4 7, braceletCount 4 7) = (20, 4) ∧
    (alcoveCard 4 9, braceletCount 4 9) = (56, 10) ∧
    (alcoveCard 4 11, braceletCount 4 11) = (120, 20) ∧
    (alcoveCard 4 12, braceletCount 4 12) = (165, 29) ∧
    (alcoveCard 4 13, braceletCount 4 13) = (220, 35) ∧
    (alcoveCard 4 17, braceletCount 4 17) = (560, 84) ∧
    (alcoveCard 5 9, braceletCount 5 9) = (70, 10) ∧
    (alcoveCard 5 13, braceletCount 5 13) = (495, 57) ∧
    (alcoveCard 6 11, braceletCount 6 11) = (252, 26) ∧
    (alcoveCard 6 13, braceletCount 6 13) = (792, 76) := by
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_,
    Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  all_goals first
    | (rw [alcoveCard_def]; decide)
    | exact braceletCount_eq_of_gupta (by omega)
        (by rw [guptaRotationSum_def, guptaReflectionSum_def]; decide)

private lemma kMin_eq_of_annih {N m k : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) (qTail : List ℤ)
    (h : qTail.length = Nat.totient m ∧
      circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    (hc : ((alcoveList m N).map (alcoveCycloNorm m qTail)).eraseDups.length = k) :
    kMin N m = k := (kMin_eq_eraseDups_length hN hm qTail h.1 h.2).trans hc

private lemma kMin_eq_of_prime {N p k : ℕ} (hN : 1 ≤ N) (hp : Nat.Prime p)
    (hc : ((alcoveList p N).map
      (alcoveCycloNorm p (List.replicate (p - 1) 1))).eraseDups.length = k) :
    kMin N p = k :=
  kMin_eq_of_annih hN hp.two_le _ ⟨by simp [Nat.totient_prime hp],
    by simpa using (cycloAnnih_of_prime hp).2⟩ hc

/-- Table 1 (`tab:bracelet`), row $(4, 7)$: $K_{\min}(4, 7) = 4$. -/
theorem kMin_four_seven : kMin 4 7 = 4 := kMin_eq_of_prime (by omega) (by decide) (by decide)

/-- Table 1 (`tab:bracelet`), row $(4, 9)$: $K_{\min}(4, 9) = 10$. -/
theorem kMin_four_nine : kMin 4 9 = 10 :=
  kMin_eq_of_annih (by omega) (by omega) [0, 0, 1, 0, 0, 1] cycloAnnih_nine (by decide)

/-- Table 1 (`tab:bracelet`), row $(4, 11)$: $K_{\min}(4, 11) = 20$. -/
theorem kMin_four_eleven : kMin 4 11 = 20 := kMin_eq_of_prime (by omega) (by decide) (by decide)

/-- Table 1 (`tab:bracelet`), row $(4, 12)$: $K_{\min}(4, 12) = 25$ (gap $4$). -/
theorem kMin_four_twelve : kMin 4 12 = 25 :=
  kMin_eq_of_annih (by omega) (by omega) [0, -1, 0, 1] cycloAnnih_twelve (by decide)

/-- Table 1 (`tab:bracelet`), row $(4, 13)$: $K_{\min}(4, 13) = 34$ (gap $1$). -/
theorem kMin_four_thirteen : kMin 4 13 = 34 :=
  kMin_eq_of_prime (by omega) (by decide) (by decide)

/-- Table 1 (`tab:bracelet`), row $(5, 9)$: $K_{\min}(5, 9) = 10$. -/
theorem kMin_five_nine : kMin 5 9 = 10 :=
  kMin_eq_of_annih (by omega) (by omega) [0, 0, 1, 0, 0, 1] cycloAnnih_nine (by decide)

private lemma listToAlcoveTuple_getElem {k : ℕ} {xs : List ℤ} (hlen : xs.length = k)
    {i : ℕ} (hi : i < k) : listToAlcoveTuple k xs ⟨i, hi⟩ = xs[i]'(hlen ▸ hi) := by
  have h := congrArg (fun l : List ℤ ↦ l[i]?) (ofFn_listToAlcoveTuple hlen)
  simp only [List.getElem?_ofFn, hi, ↓reduceDIte] at h
  rw [List.getElem?_eq_getElem (hlen ▸ hi)] at h; exact Option.some.inj h

private lemma alcoveToZModSet_listToAlcoveTuple {m N : ℕ} (hN : 1 ≤ N) {xs : List ℤ}
    (hlen : xs.length = N - 1) :
    alcoveToZModSet m (listToAlcoveTuple (N - 1) xs) =
      ((0 :: xs).map fun z : ℤ ↦ (z : ZMod m)).toFinset := by
  ext y
  simp only [alcoveToZModSet_def, Finset.mem_image, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha0 : a.1 = 0
    · exact ⟨0, List.mem_cons_self,
        by rw [show a = ⟨0, hN⟩ from Fin.ext ha0, alcoveExtFin_zero hN]⟩
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero ha0
      have hj' : j < N - 1 := by omega
      refine ⟨xs[j], List.mem_cons_of_mem 0 (List.getElem_mem (hlen ▸ hj')), ?_⟩
      rw [show a = ⟨j + 1, by clear a hj ha0; omega⟩ from Fin.ext hj,
        alcoveExtFin_succ hN _ ⟨j, hj'⟩, listToAlcoveTuple_getElem hlen hj']
  · rintro ⟨z, hz, rfl⟩
    rcases List.mem_cons.mp hz with rfl | hzx
    · exact ⟨⟨0, hN⟩, by simp [alcoveExtFin_zero hN]⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hzx
      refine ⟨⟨j + 1, by omega⟩, ?_⟩
      rw [alcoveExtFin_succ hN _ ⟨j, hlen ▸ hj⟩, listToAlcoveTuple_getElem hlen (hlen ▸ hj)]

private lemma int_natMod_eq_of_zmod_eq {m : ℕ} (hm : 1 ≤ m) {a b : ℤ}
    (h : (a : ZMod m) = (b : ZMod m)) : a.natMod m = b.natMod m := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hcast : ∀ x : ℤ, ((x.natMod m : ℕ) : ZMod m) = (x : ZMod m) := fun x ↦ by
    rw [← Int.cast_natCast (R := ZMod m), Int.natMod,
      Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt hm_pos)), ZMod.intCast_mod]
  have hval := congrArg ZMod.val ((hcast a).trans (h.trans (hcast b).symm))
  have hlt : ∀ x : ℤ, x.natMod m < m := fun x ↦ by
    rw [Int.natMod, Int.toNat_lt (Int.emod_nonneg x (ne_of_gt hm_pos))]
    exact Int.emod_lt_of_pos x hm_pos
  rwa [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at hval

private lemma not_exists_dihedral_smul_of_decide {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {xs₁ xs₂ : List ℤ} (h₁ : xs₁.length = N - 1) (h₂ : xs₂.length = N - 1)
    (hrot : (List.range m).all (fun i ↦
      !((0 :: xs₁).all fun z ↦
        ((0 :: xs₂).map fun w ↦ w.natMod m).elem ((z - (i : ℤ)).natMod m))) = true)
    (hrefl : (List.range m).all (fun j ↦
      !((0 :: xs₁).all fun z ↦
        ((0 :: xs₂).map fun w ↦ w.natMod m).elem (((j : ℤ) - z).natMod m))) = true) :
    ¬ ∃ g : DihedralGroup m,
      (alcoveToZModSet m (listToAlcoveTuple (N - 1) xs₁)).image (g • ·) =
        alcoveToZModSet m (listToAlcoveTuple (N - 1) xs₂) := by
  have : NeZero m := ⟨by omega⟩
  rw [alcoveToZModSet_listToAlcoveTuple hN h₁, alcoveToZModSet_listToAlcoveTuple hN h₂]
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hrot hrefl
  have hstep : ∀ (f : ZMod m → ZMod m) (fz : ℤ → ℤ),
      (∀ z : ℤ, ((fz z : ℤ) : ZMod m) = f (z : ZMod m)) →
      ((0 :: xs₁).all fun z ↦
        ((0 :: xs₂).map fun w ↦ w.natMod m).elem ((fz z).natMod m)) = false →
      ((0 :: xs₁).map fun u : ℤ ↦ (u : ZMod m)).toFinset.image f ≠
        ((0 :: xs₂).map fun u : ℤ ↦ (u : ZMod m)).toFinset := by
    intro f fz hfz hfalse hg; rw [Bool.eq_false_iff] at hfalse; apply hfalse
    rw [List.all_eq_true]; intro z hz
    have himg : f (z : ZMod m) ∈ ((0 :: xs₂).map fun u : ℤ ↦ (u : ZMod m)).toFinset :=
      hg ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩))
    rw [List.mem_toFinset, List.mem_map] at himg; obtain ⟨w, hw, hweq⟩ := himg
    simp only [List.elem_eq_mem, List.mem_map, decide_eq_true_eq]
    exact ⟨w, hw, (int_natMod_eq_of_zmod_eq hm ((hfz z).trans hweq.symm)).symm⟩
  rintro ⟨g, hg⟩
  cases g with
  | r i =>
    exact hstep (DihedralGroup.r i • ·) (fun z ↦ z - (i.val : ℤ))
      (fun z ↦ by simp) (hrot i.val (ZMod.val_lt i)) hg
  | sr j =>
    exact hstep (DihedralGroup.sr j • ·) (fun z ↦ (j.val : ℤ) - z)
      (fun z ↦ by simp) (hrefl j.val (ZMod.val_lt j)) hg

private def strictIncBounds (lo hi : ℤ) : List ℤ → Bool
  | [] => true
  | a :: as => decide (lo ≤ a ∧ a < hi) && strictIncBounds (a + 1) hi as

private lemma strictIncBounds_eq_true_iff {lo hi : ℤ} {xs : List ℤ} :
    strictIncBounds lo hi xs = true ↔
      List.Pairwise (· < ·) xs ∧ ∀ z ∈ xs, lo ≤ z ∧ z < hi := by
  induction xs generalizing lo with
  | nil => simp [strictIncBounds]
  | cons a as ih =>
    simp only [strictIncBounds, Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons,
      List.mem_cons]
    constructor
    · rintro ⟨⟨hla, hah⟩, hpw, hbds⟩
      refine ⟨⟨fun z hz ↦ by have := (hbds z hz).1; omega, hpw⟩, ?_⟩
      rintro z (rfl | hz)
      · exact ⟨hla, hah⟩
      · exact ⟨by have := (hbds z hz).1; omega, (hbds z hz).2⟩
    · rintro ⟨⟨ha_lt, hpw⟩, hbds⟩
      have ha := hbds a (Or.inl rfl)
      exact ⟨ha, hpw, fun z hz ↦ ⟨by have := ha_lt z hz; omega, (hbds z (Or.inr hz)).2⟩⟩

private def isAlcoveList (m N : ℕ) (xs : List ℤ) : Bool :=
  decide (xs.length = N - 1) && strictIncBounds 1 (m : ℤ) xs

private lemma mem_alcove_of_isAlcoveList {m N : ℕ} {xs : List ℤ}
    (hxs : isAlcoveList m N xs = true) :
    listToAlcoveTuple (N - 1) xs ∈ alcove m N ∧ xs.length = N - 1 := by
  simp only [isAlcoveList, Bool.and_eq_true, decide_eq_true_eq, strictIncBounds_eq_true_iff] at hxs
  rcases hxs with ⟨hlen, hpw, hbds⟩
  refine ⟨mem_alcove_iff.mpr ⟨?_, fun i ↦ ?_⟩, hlen⟩
  · intro i j hij
    have hi : i.1 < xs.length := by omega
    have hj : j.1 < xs.length := by omega
    rw [show listToAlcoveTuple (N - 1) xs i = listToAlcoveTuple (N - 1) xs ⟨i.1, i.2⟩ from rfl,
      show listToAlcoveTuple (N - 1) xs j = listToAlcoveTuple (N - 1) xs ⟨j.1, j.2⟩ from rfl,
      listToAlcoveTuple_getElem hlen i.2, listToAlcoveTuple_getElem hlen j.2]
    exact (List.pairwise_iff_getElem.mp hpw) i.1 j.1 hi hj hij
  · have hi : i.1 < xs.length := by omega
    rw [show listToAlcoveTuple (N - 1) xs i = listToAlcoveTuple (N - 1) xs ⟨i.1, i.2⟩ from rfl,
      listToAlcoveTuple_getElem hlen i.2]
    exact hbds _ (List.getElem_mem hi)

private def ltListZ : List ℤ → List ℤ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && ltListZ as bs)

private lemma ltListZ_irrefl (u : List ℤ) : ltListZ u u = false := by
  induction u with
  | nil => rfl
  | cons a as ih => simp [ltListZ, ih]

private lemma ltListZ_trans {u v w : List ℤ} (huv : ltListZ u v = true)
    (hvw : ltListZ v w = true) : ltListZ u w = true := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => simp [ltListZ] at huv
    | cons _ _ =>
      cases w with
      | nil => simp [ltListZ] at hvw
      | cons _ _ => simp [ltListZ]
  | cons a as ih =>
    cases v with
    | nil => simp [ltListZ] at huv
    | cons b bs =>
      cases w with
      | nil => simp [ltListZ] at hvw
      | cons c cs =>
        simp only [ltListZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv hvw ⊢
        rcases huv with hab | ⟨rfl, has⟩
        · rcases hvw with hbc | ⟨rfl, _⟩
          · exact Or.inl (lt_trans hab hbc)
          · exact Or.inl hab
        · rcases hvw with hbc | ⟨rfl, hbc⟩
          · exact Or.inl hbc
          · exact Or.inr ⟨rfl, ih has hbc⟩

private def strictChainListZ : List (List ℤ) → Bool
  | [] => true
  | [_] => true
  | u :: v :: vs => ltListZ u v && strictChainListZ (v :: vs)

private lemma pairwise_of_strictChainListZ :
    ∀ {l : List (List ℤ)}, strictChainListZ l = true →
      l.Pairwise (fun u v ↦ ltListZ u v = true)
  | [], _ => List.Pairwise.nil
  | [x], _ => List.pairwise_singleton _ x
  | u :: v :: vs, h => by
    simp only [strictChainListZ, Bool.and_eq_true] at h
    have hpw := pairwise_of_strictChainListZ h.2
    refine List.Pairwise.cons (fun w hw ↦ ?_) hpw
    rcases List.mem_cons.mp hw with rfl | hws
    · exact h.1
    · exact ltListZ_trans h.1 ((List.pairwise_cons.mp hpw).1 w hws)

private lemma nodup_of_strictChainListZ {l : List (List ℤ)}
    (h : strictChainListZ l = true) : l.Nodup :=
  (pairwise_of_strictChainListZ h).imp fun hlt heq ↦ by
    subst heq; simp [ltListZ_irrefl] at hlt

private lemma k_le_kMin_of_prime_reps {N p k : ℕ} (hN : 1 ≤ N) (hp : Nat.Prime p)
    (reps : List (List ℤ)) (hlen : reps.length = k)
    (halc : reps.all (isAlcoveList p N) = true)
    (hchain : strictChainListZ
      (reps.map (alcoveCycloNorm p (List.replicate (p - 1) 1))) = true) :
    k ≤ kMin N p := by
  let qTail : List ℤ := List.replicate (p - 1) 1
  let norms := reps.map (alcoveCycloNorm p qTail)
  have hqlen : qTail.length = Nat.totient p := by simp [qTail, Nat.totient_prime hp]
  have hq : circleRoot p 1 ^ qTail.length + evalRev (circleRoot p 1) qTail = 0 := by
    simpa [qTail] using (cycloAnnih_of_prime hp).2
  have hmem : ∀ {xs : List ℤ}, xs ∈ reps →
      listToAlcoveTuple (N - 1) xs ∈ alcove p N ∧ xs.length = N - 1 := fun {xs} hxs ↦
    mem_alcove_of_isAlcoveList ((List.all_eq_true.mp halc) xs hxs)
  have hre : ∀ {xs : List ℤ}, xs ∈ reps →
      evalReal p (alcoveCycloNorm p qTail xs) =
        alcoveRoot p (listToAlcoveTuple (N - 1) xs) := fun {xs} hxs ↦ by
    have hev := congrArg Complex.re
      (evalRev_alcoveCycloNorm hN hp.one_le qTail hq (hmem hxs).2)
    simpa [evalReal_def] using hev
  have hnd_eval : (norms.map (evalReal p)).Nodup := by
    refine List.Nodup.map_on ?_ (nodup_of_strictChainListZ hchain)
    intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨xs₁, hxs₁, rfl⟩ := List.mem_map.mp hr₁
    obtain ⟨xs₂, hxs₂, rfl⟩ := List.mem_map.mp hr₂
    apply evalRev_inj_of_noLeadingZero hp.two_le
      (head?_alcoveCycloNorm_ne_zero p qTail xs₁)
      (head?_alcoveCycloNorm_ne_zero p qTail xs₂)
      (hqlen ▸ length_alcoveCycloNorm_le p qTail xs₁)
      (hqlen ▸ length_alcoveCycloNorm_le p qTail xs₂)
    have ev₁ := evalRev_alcoveCycloNorm hN hp.one_le qTail hq (hmem hxs₁).2
    have ev₂ := evalRev_alcoveCycloNorm hN hp.one_le qTail hq (hmem hxs₂).2
    exact ev₁.trans
      ((congrArg Complex.ofReal ((hre hxs₁).symm.trans (heq.trans (hre hxs₂)))).trans
        ev₂.symm)
  have hsub : (norms.map (evalReal p)).toFinset ⊆ distinctRoots p N := by
    intro a ha
    rw [List.mem_toFinset, List.mem_map] at ha
    obtain ⟨r, hr, rfl⟩ := ha
    obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hr
    exact mem_distinctRoots_iff.mpr
      ⟨listToAlcoveTuple (N - 1) xs, (hmem hxs).1, (hre hxs).symm⟩
  calc k = reps.length := hlen.symm
    _ = norms.length := (List.length_map _).symm
    _ = (norms.map (evalReal p)).length := (List.length_map _).symm
    _ = (norms.map (evalReal p)).toFinset.card := (List.toFinset_card_of_nodup hnd_eval).symm
    _ ≤ (distinctRoots p N).card := Finset.card_le_card hsub
    _ = kMin N p := (kMin_def N p).symm

private def reps417 : List (List ℤ) := [[1, 3, 15], [2, 5, 7], [2, 4, 7], [1, 3, 10], [1, 6, 12],
  [1, 3, 6], [1, 2, 3], [2, 6, 12], [1, 3, 5], [2, 5, 12], [2, 4, 6], [2, 5, 11], [2, 5, 9],
  [2, 7, 10], [4, 8, 12], [1, 2, 7], [1, 4, 14], [3, 7, 10], [1, 8, 10], [2, 6, 11], [2, 7, 9],
  [3, 7, 13], [2, 8, 10], [1, 4, 6], [2, 5, 8], [1, 3, 12], [1, 3, 11], [2, 5, 14], [2, 4, 9],
  [1, 2, 6], [1, 3, 13], [2, 5, 13], [1, 2, 4], [3, 6, 10], [1, 4, 8], [1, 6, 8], [1, 3, 8],
  [1, 4, 13], [1, 5, 9], [2, 5, 10], [2, 7, 11], [1, 2, 5], [2, 7, 12], [2, 6, 13], [1, 5, 13],
  [3, 8, 12], [2, 6, 9], [2, 4, 10], [1, 5, 11], [1, 3, 7], [1, 2, 9], [1, 7, 9], [1, 3, 4],
  [1, 2, 8], [1, 4, 9], [1, 7, 11], [2, 6, 10], [1, 5, 6], [3, 7, 11], [1, 5, 12], [1, 6, 10],
  [2, 4, 8], [2, 6, 8], [1, 6, 11], [1, 4, 11], [1, 4, 5], [3, 7, 12], [3, 6, 11], [1, 4, 12],
  [1, 3, 14], [1, 5, 7], [1, 6, 7], [1, 3, 9], [2, 8, 11], [1, 5, 8], [1, 4, 7], [1, 4, 10],
  [1, 5, 10], [3, 8, 11], [1, 7, 10], [1, 6, 9], [3, 6, 9], [1, 7, 8], [1, 8, 9]]

private def reps513 : List (List ℤ) := [[1, 2, 3, 8], [2, 5, 7, 10], [1, 2, 3, 5], [1, 3, 6, 8],
  [1, 4, 5, 9], [2, 4, 7, 10], [1, 3, 6, 11], [1, 3, 5, 11], [1, 2, 4, 5], [1, 3, 5, 9],
  [1, 2, 5, 10], [1, 3, 5, 10], [2, 4, 7, 9], [1, 3, 4, 6], [1, 2, 7, 8], [1, 2, 6, 8],
  [1, 5, 7, 9], [1, 4, 7, 9], [1, 2, 4, 7], [1, 3, 5, 8], [1, 3, 8, 10], [2, 4, 6, 8],
  [1, 2, 4, 9], [2, 4, 6, 9], [1, 2, 5, 7], [1, 4, 6, 9], [1, 3, 5, 6], [1, 4, 6, 8],
  [1, 2, 4, 10], [1, 2, 4, 6], [1, 3, 7, 11], [1, 2, 3, 6], [1, 2, 5, 9], [1, 2, 3, 7],
  [1, 3, 6, 10], [1, 4, 6, 10], [1, 3, 7, 9], [1, 2, 6, 9], [1, 3, 6, 7], [1, 2, 3, 4],
  [1, 3, 4, 8], [1, 3, 7, 8], [1, 2, 6, 7], [1, 3, 5, 7], [1, 2, 4, 8], [1, 2, 5, 6],
  [1, 3, 9, 10], [1, 3, 6, 9], [1, 3, 7, 10], [1, 3, 8, 9], [1, 2, 4, 11], [1, 2, 5, 8],
  [1, 3, 4, 7], [1, 4, 8, 9], [1, 4, 5, 8], [1, 4, 7, 8], [1, 4, 7, 10]]

private def reps611 : List (List ℤ) := [[1, 2, 3, 4, 5], [1, 3, 5, 7, 9], [1, 2, 3, 5, 9],
  [1, 2, 3, 4, 6], [1, 2, 4, 5, 8], [1, 3, 4, 6, 9], [1, 3, 5, 7, 8], [1, 3, 4, 6, 8],
  [1, 3, 5, 6, 8], [1, 2, 4, 6, 9], [1, 2, 4, 5, 9], [1, 2, 3, 6, 8], [1, 2, 4, 5, 7],
  [1, 2, 4, 6, 8], [1, 2, 4, 7, 8], [1, 2, 4, 6, 7], [1, 2, 3, 5, 8], [1, 2, 3, 4, 7],
  [1, 2, 3, 5, 6], [1, 2, 4, 5, 6], [1, 2, 5, 6, 8], [1, 2, 3, 5, 7], [1, 3, 4, 6, 7],
  [1, 2, 3, 6, 7], [1, 2, 5, 6, 7], [1, 3, 4, 7, 8]]

private def reps613 : List (List ℤ) := [[1, 3, 6, 8, 11], [1, 2, 3, 4, 5], [1, 2, 3, 5, 11],
  [1, 3, 4, 6, 11], [1, 3, 5, 8, 11], [1, 2, 3, 6, 8], [1, 2, 6, 7, 8], [2, 4, 6, 8, 10],
  [1, 2, 4, 5, 9], [1, 3, 5, 9, 11], [1, 3, 5, 8, 10], [1, 2, 3, 5, 10], [1, 2, 3, 5, 8],
  [1, 2, 4, 5, 10], [1, 3, 6, 8, 10], [1, 2, 3, 4, 6], [1, 3, 5, 6, 8], [1, 2, 3, 5, 7],
  [1, 2, 5, 7, 9], [1, 3, 5, 7, 10], [1, 4, 6, 8, 10], [1, 2, 3, 5, 6], [1, 3, 5, 9, 10],
  [1, 3, 4, 6, 8], [1, 2, 4, 6, 11], [1, 2, 4, 6, 9], [1, 3, 6, 7, 9], [1, 2, 5, 7, 8],
  [1, 3, 5, 7, 11], [1, 2, 4, 5, 7], [1, 3, 5, 8, 9], [1, 2, 4, 7, 9], [1, 2, 4, 5, 6],
  [1, 3, 5, 6, 9], [1, 2, 4, 6, 10], [1, 2, 4, 6, 7], [1, 2, 4, 8, 9], [1, 3, 5, 7, 9],
  [1, 2, 4, 6, 8], [1, 2, 4, 7, 10], [1, 3, 4, 7, 9], [1, 2, 4, 8, 10], [1, 2, 4, 9, 10],
  [1, 2, 3, 5, 9], [1, 2, 3, 7, 8], [1, 4, 5, 8, 10], [1, 3, 6, 7, 11], [1, 2, 3, 6, 10],
  [1, 2, 4, 7, 8], [1, 3, 4, 6, 9], [1, 2, 5, 7, 10], [1, 2, 5, 6, 8], [1, 3, 4, 6, 7],
  [1, 3, 4, 6, 10], [1, 2, 5, 6, 10], [1, 2, 3, 6, 9], [1, 2, 3, 4, 7], [1, 2, 6, 7, 9],
  [1, 2, 4, 7, 11], [1, 3, 6, 8, 9], [1, 2, 3, 4, 8], [1, 2, 5, 6, 9], [1, 2, 4, 5, 11],
  [1, 2, 3, 6, 7], [1, 3, 7, 9, 10], [1, 2, 3, 7, 9], [1, 3, 6, 7, 10], [1, 2, 5, 8, 9],
  [1, 3, 6, 9, 10], [1, 2, 5, 6, 7], [1, 3, 4, 7, 8], [1, 3, 4, 8, 9], [1, 3, 4, 7, 10],
  [1, 4, 5, 8, 9]]

/-- Table 1 (`tab:bracelet`), row $(4, 17)$: $K_{\min}(4, 17) = 84$. -/
theorem kMin_four_seventeen : kMin 4 17 = 84 := by
  have hB : braceletCount 4 17 = 84 :=
    congrArg Prod.snd table1_alcoveCard_braceletCount.2.2.2.2.2.1
  have hle : kMin 4 17 ≤ 84 := hB ▸ kMin_le_braceletCount (by omega) (by omega)
  have hge : 84 ≤ kMin 4 17 :=
    k_le_kMin_of_prime_reps (N := 4) (p := 17) (by omega) (by decide) reps417 rfl
      (by decide) (by decide)
  omega

/-- Table 1 (`tab:bracelet`), row $(5, 13)$: $K_{\min}(5, 13) = 57$. -/
theorem kMin_five_thirteen : kMin 5 13 = 57 := by
  have hB : braceletCount 5 13 = 57 :=
    congrArg Prod.snd table1_alcoveCard_braceletCount.2.2.2.2.2.2.2.1
  have hle : kMin 5 13 ≤ 57 := hB ▸ kMin_le_braceletCount (by omega) (by omega)
  have hge : 57 ≤ kMin 5 13 :=
    k_le_kMin_of_prime_reps (N := 5) (p := 13) (by omega) (by decide) reps513 rfl
      (by decide) (by decide)
  omega

/-- Table 1 (`tab:bracelet`), row $(6, 11)$: $K_{\min}(6, 11) = 26$. -/
theorem kMin_six_eleven : kMin 6 11 = 26 := by
  have hB : braceletCount 6 11 = 26 :=
    congrArg Prod.snd table1_alcoveCard_braceletCount.2.2.2.2.2.2.2.2.1
  have hle : kMin 6 11 ≤ 26 := hB ▸ kMin_le_braceletCount (by omega) (by omega)
  have hge : 26 ≤ kMin 6 11 :=
    k_le_kMin_of_prime_reps (N := 6) (p := 11) (by omega) (by decide) reps611 rfl
      (by decide) (by decide)
  omega

private lemma alcoveRoot_of_norm {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {qTail xs v : List ℤ}
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    (hxs : xs ∈ alcoveList m N) (hnorm : alcoveCycloNorm m qTail xs = v) :
    (alcoveRoot m (listToAlcoveTuple (N - 1) xs) : ℂ) = evalRev (circleRoot m 1) v := by
  rw [← hnorm]
  exact (evalRev_alcoveCycloNorm hN hm qTail hq (length_of_mem_alcoveList hxs)).symm

private lemma kMin_six_thirteen_le_74 : kMin 6 13 ≤ 74 := by
  let xs₁ : List ℤ := [1, 2, 3, 6, 10]; let xs₂ : List ℤ := [1, 2, 4, 5, 8]
  let xs₃ : List ℤ := [1, 2, 4, 7, 9]; let xs₄ : List ℤ := [1, 3, 5, 7, 8]
  have hxs₁ : xs₁ ∈ alcoveList 13 6 := by decide
  have hxs₂ : xs₂ ∈ alcoveList 13 6 := by decide
  have hxs₃ : xs₃ ∈ alcoveList 13 6 := by decide
  have hxs₄ : xs₄ ∈ alcoveList 13 6 := by decide
  have hann := (cycloAnnih_of_prime (by decide : Nat.Prime 13)).2
  let qTail := List.replicate 12 (1 : ℤ)
  let v₁ : List ℤ := [507, 0, 0, 507, 507, 507, 507, 0, 0, 507, 0, 1352]
  let v₂ : List ℤ := [-507, 0, 0, -507, -507, -507, -507, 0, 0, -507, 0, 845]
  have e1 := alcoveRoot_of_norm (N := 6) (m := 13) (by omega) (by omega) hann hxs₁
    (by decide : alcoveCycloNorm 13 qTail xs₁ = v₁)
  have e2 := alcoveRoot_of_norm (N := 6) (m := 13) (by omega) (by omega) hann hxs₂
    (by decide : alcoveCycloNorm 13 qTail xs₂ = v₁)
  have e3 := alcoveRoot_of_norm (N := 6) (m := 13) (by omega) (by omega) hann hxs₃
    (by decide : alcoveCycloNorm 13 qTail xs₃ = v₂)
  have e4 := alcoveRoot_of_norm (N := 6) (m := 13) (by omega) (by omega) hann hxs₄
    (by decide : alcoveCycloNorm 13 qTail xs₄ = v₂)
  have hdiff : alcoveRoot (N := 6) 13 (listToAlcoveTuple 5 xs₁) ≠
      alcoveRoot (N := 6) 13 (listToAlcoveTuple 5 xs₃) := fun heq ↦
    (by decide : v₁ ≠ v₂) (evalRev_inj_of_noLeadingZero (m := 13) (by omega)
      (by decide : v₁.head? ≠ some 0) (by decide : v₂.head? ≠ some 0)
      (by decide : v₁.length ≤ Nat.totient 13) (by decide : v₂.length ≤ Nat.totient 13)
      (e1.symm.trans ((congrArg Complex.ofReal heq).trans e3)))
  have hk := kMin_le_braceletCount_sub_two_of_pairs (by omega) (by omega)
    (listToAlcoveTuple_mem_alcove hxs₁) (listToAlcoveTuple_mem_alcove hxs₂)
    (listToAlcoveTuple_mem_alcove hxs₃) (listToAlcoveTuple_mem_alcove hxs₄)
    (not_exists_dihedral_smul_of_decide (N := 6) (by omega) (by omega)
      (length_of_mem_alcoveList hxs₁) (length_of_mem_alcoveList hxs₂) (by decide) (by decide))
    (not_exists_dihedral_smul_of_decide (N := 6) (by omega) (by omega)
      (length_of_mem_alcoveList hxs₃) (length_of_mem_alcoveList hxs₄) (by decide) (by decide))
    (Complex.ofReal_injective (e1.trans e2.symm))
    (Complex.ofReal_injective (e3.trans e4.symm)) hdiff
  have hB : braceletCount 6 13 = 76 :=
    congrArg Prod.snd table1_alcoveCard_braceletCount.2.2.2.2.2.2.2.2.2
  omega

/-- Table 1 (`tab:bracelet`), row $(6, 13)$: $K_{\min}(6, 13) = 74$ (gap $2$). -/
theorem kMin_six_thirteen : kMin 6 13 = 74 := by
  have hge : 74 ≤ kMin 6 13 :=
    k_le_kMin_of_prime_reps (N := 6) (p := 13) (by omega) (by decide) reps613 rfl
      (by decide) (by decide)
  exact le_antisymm kMin_six_thirteen_le_74 hge

/-- Complete exact Table 1 (`tab:bracelet`): triples $(M_N(m), B(N, m), K_{\min}(N, m))$ for all
$10$ pairs $(N, m)$. -/
theorem table1_exact :
    (alcoveCard 4 7, braceletCount 4 7, kMin 4 7) = (20, 4, 4) ∧
    (alcoveCard 4 9, braceletCount 4 9, kMin 4 9) = (56, 10, 10) ∧
    (alcoveCard 4 11, braceletCount 4 11, kMin 4 11) = (120, 20, 20) ∧
    (alcoveCard 4 12, braceletCount 4 12, kMin 4 12) = (165, 29, 25) ∧
    (alcoveCard 4 13, braceletCount 4 13, kMin 4 13) = (220, 35, 34) ∧
    (alcoveCard 4 17, braceletCount 4 17, kMin 4 17) = (560, 84, 84) ∧
    (alcoveCard 5 9, braceletCount 5 9, kMin 5 9) = (70, 10, 10) ∧
    (alcoveCard 5 13, braceletCount 5 13, kMin 5 13) = (495, 57, 57) ∧
    (alcoveCard 6 11, braceletCount 6 11, kMin 6 11) = (252, 26, 26) ∧
    (alcoveCard 6 13, braceletCount 6 13, kMin 6 13) = (792, 76, 74) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := table1_alcoveCard_braceletCount
  simp only [Prod.ext_iff] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, kMin_four_seven, kMin_four_nine,
    kMin_four_eleven, kMin_four_twelve, kMin_four_thirteen, kMin_four_seventeen, kMin_five_nine,
    kMin_five_thirteen, kMin_six_eleven, kMin_six_thirteen, and_self]

/-! ### Example `ex:resonance-N4m13`: $(4, 13)$ resonance `{0, 1, 4, 6}` and `{0, 1, 3, 9}` -/

/-- First resonance configuration $\{0, 1, 4, 6\} \in \mathcal{A}(13, 4)$ in Example
`ex:resonance-N4m13`. -/
def resonance413A : Fin 3 → ℤ := listToAlcoveTuple 3 [1, 4, 6]

theorem resonance413A_def : resonance413A = listToAlcoveTuple 3 [1, 4, 6] := by rfl

/-- Second resonance configuration $\{0, 1, 3, 9\} \in \mathcal{A}(13, 4)$ in Example
`ex:resonance-N4m13`. -/
def resonance413B : Fin 3 → ℤ := listToAlcoveTuple 3 [1, 3, 9]

theorem resonance413B_def : resonance413B = listToAlcoveTuple 3 [1, 3, 9] := by rfl

/-- Both resonance configurations belong to $\mathcal{A}(13, 4)$. -/
theorem resonance413_mem_alcove :
    resonance413A ∈ alcove 13 4 ∧ resonance413B ∈ alcove 13 4 := by
  rw [resonance413A_def, resonance413B_def]
  exact ⟨listToAlcoveTuple_mem_alcove (by decide : [1, 4, 6] ∈ alcoveList 13 4),
    listToAlcoveTuple_mem_alcove (by decide : [1, 3, 9] ∈ alcoveList 13 4)⟩

/-- The underlying $4$-subsets $\{0, 1, 4, 6\}$ and $\{0, 1, 3, 9\}$ in $\mathbb{Z}/13\mathbb{Z}$
are $D_{13}$-inequivalent (`ex:resonance-N4m13`). -/
theorem resonance413_not_orbitRel :
    ¬ MulAction.orbitRel (DihedralGroup 13) {T : Finset (ZMod 13) // T.card = 4}
      ⟨alcoveToZModSet (N := 4) 13 resonance413A,
        card_alcoveToZModSet (by omega) (by omega) resonance413_mem_alcove.1⟩
      ⟨alcoveToZModSet (N := 4) 13 resonance413B,
        card_alcoveToZModSet (by omega) (by omega) resonance413_mem_alcove.2⟩ := by
  refine not_orbitRel_of_not_exists_dihedral_smul ?_
  dsimp only; rw [resonance413A_def, resonance413B_def]
  exact not_exists_dihedral_smul_of_decide (N := 4) (m := 13) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide)

private lemma alcoveRoot_resonance413 {xs : List ℤ} (hxs : xs ∈ alcoveList 13 4)
    (hnorm : alcoveCycloNorm 13 (List.replicate 12 1) xs = [13]) :
    alcoveRoot (N := 4) 13 (listToAlcoveTuple 3 xs) = 13 := by
  have h := alcoveRoot_of_norm (N := 4) (m := 13) (by omega) (by omega)
    (cycloAnnih_of_prime (by decide : Nat.Prime 13)).2 hxs hnorm
  rw [evalRev_singleton] at h; exact Complex.ofReal_injective (by simpa using h)

/-- Shared alcove root $r_{\{0, 1, 4, 6\}} = 13$ (`ex:resonance-N4m13`). -/
theorem alcoveRoot_resonance413A : alcoveRoot (N := 4) 13 resonance413A = 13 := by
  rw [resonance413A_def]; exact alcoveRoot_resonance413 (by decide) (by decide)

/-- Shared alcove root $r_{\{0, 1, 3, 9\}} = 13$ (`ex:resonance-N4m13`). -/
theorem alcoveRoot_resonance413B : alcoveRoot (N := 4) 13 resonance413B = 13 := by
  rw [resonance413B_def]; exact alcoveRoot_resonance413 (by decide) (by decide)

/-- Strict inequality $K_{\min}(4, 13) = 34 < 35 = B(4, 13)$ (`ex:resonance-N4m13`). -/
theorem resonance413_kMin_lt_braceletCount :
    kMin 4 13 = 34 ∧ braceletCount 4 13 = 35 ∧ kMin 4 13 < braceletCount 4 13 := by
  have hb : braceletCount 4 13 = 35 :=
    congrArg Prod.snd table1_alcoveCard_braceletCount.2.2.2.2.1
  exact ⟨kMin_four_thirteen, hb, by simp [kMin_four_thirteen, hb]⟩

/-- Uniqueness of the $(4, 13)$ resonance collision (`ex:resonance-N4m13`): any two
$D_{13}$-inequivalent configurations $x_1, x_2 \in \mathcal{A}(13, 4)$ with
$r_{x_1} = r_{x_2}$ must satisfy $r_{x_1} = 13$ and lie in the dihedral orbits of
$\{0, 1, 4, 6\}$ (`resonance413A`) and $\{0, 1, 3, 9\}$ (`resonance413B`). -/
theorem resonance413_unique_collision {x₁ x₂ : Fin 3 → ℤ}
    (hx₁ : x₁ ∈ alcove 13 4) (hx₂ : x₂ ∈ alcove 13 4)
    (hne : ¬ MulAction.orbitRel (DihedralGroup 13) {T : Finset (ZMod 13) // T.card = 4}
      ⟨alcoveToZModSet (N := 4) 13 x₁, card_alcoveToZModSet (by omega) (by omega) hx₁⟩
      ⟨alcoveToZModSet (N := 4) 13 x₂, card_alcoveToZModSet (by omega) (by omega) hx₂⟩)
    (heq : alcoveRoot (N := 4) 13 x₁ = alcoveRoot (N := 4) 13 x₂) :
    alcoveRoot (N := 4) 13 x₁ = 13 ∧
      ((MulAction.orbitRel (DihedralGroup 13) {T : Finset (ZMod 13) // T.card = 4}
          ⟨alcoveToZModSet (N := 4) 13 x₁, card_alcoveToZModSet (by omega) (by omega) hx₁⟩
          ⟨alcoveToZModSet (N := 4) 13 resonance413A,
            card_alcoveToZModSet (by omega) (by omega) resonance413_mem_alcove.1⟩ ∧
        MulAction.orbitRel (DihedralGroup 13) {T : Finset (ZMod 13) // T.card = 4}
          ⟨alcoveToZModSet (N := 4) 13 x₂, card_alcoveToZModSet (by omega) (by omega) hx₂⟩
          ⟨alcoveToZModSet (N := 4) 13 resonance413B,
            card_alcoveToZModSet (by omega) (by omega) resonance413_mem_alcove.2⟩) ∨
       (MulAction.orbitRel (DihedralGroup 13) {T : Finset (ZMod 13) // T.card = 4}
          ⟨alcoveToZModSet (N := 4) 13 x₁, card_alcoveToZModSet (by omega) (by omega) hx₁⟩
          ⟨alcoveToZModSet (N := 4) 13 resonance413B,
            card_alcoveToZModSet (by omega) (by omega) resonance413_mem_alcove.2⟩ ∧
        MulAction.orbitRel (DihedralGroup 13) {T : Finset (ZMod 13) // T.card = 4}
          ⟨alcoveToZModSet (N := 4) 13 x₂, card_alcoveToZModSet (by omega) (by omega) hx₂⟩
          ⟨alcoveToZModSet (N := 4) 13 resonance413A,
            card_alcoveToZModSet (by omega) (by omega) resonance413_mem_alcove.1⟩)) := by
  classical
  let Ω := MulAction.orbitRel.Quotient (DihedralGroup 13) {T : Finset (ZMod 13) // T.card = 4}
  let _instFinΩ : Fintype Ω := Fintype.ofFinite Ω
  let f : Ω → ℝ := rhoOrbit 13 4 (by omega)
  let qA : Ω := ⟦⟨alcoveToZModSet (N := 4) 13 resonance413A,
    card_alcoveToZModSet (by omega) (by omega) resonance413_mem_alcove.1⟩⟧
  let qB : Ω := ⟦⟨alcoveToZModSet (N := 4) 13 resonance413B,
    card_alcoveToZModSet (by omega) (by omega) resonance413_mem_alcove.2⟩⟧
  let q₁ : Ω := ⟦⟨alcoveToZModSet (N := 4) 13 x₁,
    card_alcoveToZModSet (by omega) (by omega) hx₁⟩⟧
  let q₂ : Ω := ⟦⟨alcoveToZModSet (N := 4) 13 x₂,
    card_alcoveToZModSet (by omega) (by omega) hx₂⟩⟧
  have hqAB : qA ≠ qB := fun h ↦ resonance413_not_orbitRel (Quotient.exact h)
  have hq12 : q₁ ≠ q₂ := fun h ↦ hne (Quotient.exact h)
  have hfA : f qA = 13 :=
    (rhoOrbit_mk_alcove (N := 4) (m := 13) (by omega) (by omega)
      resonance413_mem_alcove.1).trans alcoveRoot_resonance413A
  have hfB : f qB = 13 :=
    (rhoOrbit_mk_alcove (N := 4) (m := 13) (by omega) (by omega)
      resonance413_mem_alcove.2).trans alcoveRoot_resonance413B
  have hf1 : f q₁ = alcoveRoot (N := 4) 13 x₁ :=
    rhoOrbit_mk_alcove (N := 4) (m := 13) (by omega) (by omega) hx₁
  have hf2 : f q₂ = alcoveRoot (N := 4) 13 x₂ :=
    rhoOrbit_mk_alcove (N := 4) (m := 13) (by omega) (by omega) hx₂
  have hf12 : f q₁ = f q₂ := hf1.trans (heq.trans hf2.symm)
  have himg : (Finset.univ.erase qB).image f = distinctRoots 13 4 := by
    ext a
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, mem_distinctRoots_iff]
    constructor
    · rintro ⟨q, _, rfl⟩
      obtain ⟨T, rfl⟩ := Quotient.exists_rep q
      obtain ⟨x, hx, g, hgx⟩ := exists_alcove_mem_dihedral_orbit (N := 4) (m := 13) (by omega)
        (by omega) T
      refine ⟨x, hx, ?_⟩
      change alcoveRoot (N := 4) 13 x = subsetRho T.1
      rw [← subsetRho_dihedral_smul (by omega) g T, ← hgx,
        ← alcoveRoot_eq_subsetRho (by omega) (by omega) hx]
    · rintro ⟨x, hx, rfl⟩
      let qx : Ω := ⟦⟨alcoveToZModSet (N := 4) 13 x,
        card_alcoveToZModSet (by omega) (by omega) hx⟩⟧
      by_cases hqx : qx = qB
      · refine ⟨qA, hqAB, ?_⟩
        rw [hfA, ← hfB, ← hqx]
        exact rhoOrbit_mk_alcove (N := 4) (m := 13) (by omega) (by omega) hx
      · exact ⟨qx, hqx, rhoOrbit_mk_alcove (N := 4) (m := 13) (by omega) (by omega) hx⟩
  have hcard_univ : (Finset.univ : Finset Ω).card = 35 := by
    rw [Finset.card_univ, ← @Nat.card_eq_fintype_card Ω _instFinΩ, ← braceletCount_def]
    exact congrArg Prod.snd table1_alcoveCard_braceletCount.2.2.2.2.1
  have hcard_erase : (Finset.univ.erase qB).card = 34 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ]
  have hinj : Set.InjOn f (Finset.univ.erase qB : Set Ω) := by
    refine Finset.card_image_iff.mp ?_
    rw [himg, ← kMin_def 4 13, kMin_four_thirteen, hcard_erase]
  by_cases h1B : q₁ = qB
  · have h2B : q₂ ≠ qB := fun h ↦ hq12 (h1B.trans h.symm)
    have h2A : q₂ = qA :=
      hinj (by simp [h2B]) (by simp [hqAB]) (hf12.symm.trans (h1B ▸ hfB.trans hfA.symm))
    exact ⟨hf1.symm.trans (h1B ▸ hfB), Or.inr ⟨Quotient.exact h1B, Quotient.exact h2A⟩⟩
  · by_cases h2B : q₂ = qB
    · have h1A : q₁ = qA :=
        hinj (by simp [h1B]) (by simp [hqAB]) (hf12.trans (h2B ▸ hfB.trans hfA.symm))
      exact ⟨hf1.symm.trans (h1A ▸ hfA), Or.inl ⟨Quotient.exact h1A, Quotient.exact h2B⟩⟩
    · exact absurd (hinj (by simp [h1B]) (by simp [h2B]) hf12) hq12

end Papers.arxiv_2609_36088
