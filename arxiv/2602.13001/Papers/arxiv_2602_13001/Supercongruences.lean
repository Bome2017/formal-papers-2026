module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Wang, He-Xia Ni, "A supercongruence
   related to Whipple's ${}_5F_4$ formula and Dwork's dash operation", arXiv:2602.13001,
   https://arxiv.org/abs/2602.13001. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13001.WZPair

/-!
# Lemma 3.4 and Main Parametric Supercongruence (Theorem 1.1)

Formalization of Lemma 3.4 and Theorem 1.1 from Chen Wang and
He-Xia Ni, *A supercongruence related to Whipple's ${}_5F_4$ formula and Dwork's dash operation*
(`arXiv:2602.13001`).

## Main declarations

* `Papers.arxiv_2602_13001.sum_wzG_prime_pow_modEq_aux`: modulo-$p^{r+3}$ expansion of
  $\sum_{l=0}^{a-1} G(\alpha + l, p^r)$ valid for any odd prime $p$.
* `Papers.arxiv_2602_13001.sum_wzG_prime_pow_modEq`: Lemma 3.4.
* `Papers.arxiv_2602_13001.sum_wzF_modEq`: Theorem 1.1.

## Formalization Notes

None in this module (Section 2 errata on Lemmas 2.3 and 2.4 are documented in `DworkDash.lean`
and `PochhammerAndHarmonic.lean`).
-/

public section

namespace Papers.arxiv_2602_13001

/-! ### Lemma 3.4 and Theorem 1.1 -/

private lemma moritaGammaRatio_add_prime_pow_sub_one_dvd {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (y : ℤ_[p]) {j : ℕ} (hj : 1 ≤ j) :
    (p : ℤ_[p]) ∣ moritaGammaRatio p (y + (p : ℤ_[p]) ^ j) y - 1 := by
  rw [← PadicInt.norm_lt_one_iff_dvd]
  have hu : ‖PadicInt.moritaGamma y‖ = 1 := PadicInt.norm_moritaGamma y
  have hmul : (moritaGammaRatio p (y + (p : ℤ_[p]) ^ j) y - 1) * PadicInt.moritaGamma y =
      PadicInt.moritaGamma (y + (p : ℤ_[p]) ^ j) - PadicInt.moritaGamma y := by
    rw [sub_mul, one_mul, moritaGammaRatio_mul_right]
  have hnorm_eq : ‖moritaGammaRatio p (y + (p : ℤ_[p]) ^ j) y - 1‖ =
      ‖PadicInt.moritaGamma (y + (p : ℤ_[p]) ^ j) - PadicInt.moritaGamma y‖ := by
    rw [← hmul, norm_mul, hu, mul_one]
  rw [hnorm_eq]
  calc ‖PadicInt.moritaGamma (y + (p : ℤ_[p]) ^ j) - PadicInt.moritaGamma y‖
      ≤ ‖(y + (p : ℤ_[p]) ^ j) - y‖ := PadicInt.norm_moritaGamma_sub_le hp2 _ _
    _ = ‖(p : ℤ_[p]) ^ j‖ := by ring_nf
    _ = ((p : ℝ)⁻¹) ^ j := by rw [norm_pow, PadicInt.norm_p]
    _ ≤ (p : ℝ)⁻¹ :=
        pow_le_of_le_one (inv_nonneg.mpr (Nat.cast_nonneg p))
          (le_of_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))) (by omega)
    _ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

private lemma prod_sub_one_dvd_of_forall_sub_one_dvd {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℤ_[p]) (hf : ∀ i ∈ s, (p : ℤ_[p]) ∣ f i - 1) :
    (p : ℤ_[p]) ∣ (∏ i ∈ s, f i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : f a * ∏ i ∈ s, f i - 1 = (f a - 1) * (∏ i ∈ s, f i) + ((∏ i ∈ s, f i) - 1) := by
      ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) h2

private lemma ofRat_dworkDashRatIter_eq {p : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hq : ¬ p ∣ q.den) (n : ℕ) :
    dworkDashIter p n (PadicInt.ofRat p q) = PadicInt.ofRat p (dworkDashRatIter p n q) := by
  induction n with
  | zero => simp [dworkDashIter_zero, dworkDashRatIter_zero]
  | succ n ih =>
    rw [dworkDashIter_succ, dworkDashRatIter_succ, ih]
    have hint_n := dworkDashRatIter_isModIntegral (p := p) hq n
    have hden_n : ¬ p ∣ (dworkDashRatIter p n q).den := fun hd ↦
      hp.out.not_dvd_one (hint_n.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
    exact (ofRat_dworkDashRat p hden_n).symm

/-- Iterating Dwork's dash operation on $1 \in \mathbb{Q}$ fixes $1$. -/
theorem dworkDashRatIter_one_eq (p : ℕ) [hp : Fact p.Prime] (r : ℕ) :
    dworkDashRatIter p r (1 : ℚ) = 1 := by
  have h1_den : ¬ p ∣ (1 : ℚ).den := by simp [hp.out.ne_one]
  have hint : Rat.IsModIntegral p (dworkDashRatIter p r (1 : ℚ)) :=
    dworkDashRatIter_isModIntegral h1_den r
  have hden : ¬ p ∣ (dworkDashRatIter p r (1 : ℚ)).den := fun hd ↦
    hp.out.not_dvd_one (hint.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  apply Rat.cast_injective (α := ℚ_[p])
  rw [← PadicInt.coe_ofRat hden, ← ofRat_dworkDashRatIter_eq h1_den r, PadicInt.ofRat_one]
  have hone : ∀ k : ℕ, dworkDashIter p k (1 : ℤ_[p]) = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [dworkDashIter_succ, ih, dworkDash_one]
  rw [hone, PadicInt.coe_one, Rat.cast_one]

/-- Iterating Dwork's dash operation on $1/2 \in \mathbb{Q}$ fixes $1/2$ for every odd prime $p$. -/
theorem dworkDashRatIter_half_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) :
    dworkDashRatIter p r (1 / 2 : ℚ) = 1 / 2 := by
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hhalf_den : ¬ p ∣ (1 / 2 : ℚ).den := by
    have : (1 / 2 : ℚ).den = 2 := by norm_num
    rw [this]; intro h2; have := hp.out.two_le; have : p ≤ 2 := Nat.le_of_dvd (by decide) h2; omega
  have hstep : dworkDashRat p (1 / 2 : ℚ) = 1 / 2 := by
    have happr : (-PadicInt.ofRat p (1 / 2 : ℚ)).appr 1 = (p - 1) / 2 := by
      set m : ℕ := (p - 1) / 2
      have hdiv : 2 * m = p - 1 := by omega
      have hspec : (p : ℤ_[p]) ∣ (-PadicInt.ofRat p (1 / 2 : ℚ)) -
          ((-PadicInt.ofRat p (1 / 2 : ℚ)).appr 1 : ℤ_[p]) := by
        simpa using
          Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 (-PadicInt.ofRat p (1 / 2 : ℚ)))
      have h2_unit : IsUnit (2 : ℤ_[p]) := by
        have hnot_lt : ¬ ‖(2 : ℤ_[p])‖ < 1 := fun hlt ↦ by
          have hd2 : (p : ℤ_[p]) ∣ (2 : ℤ_[p]) := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
          have hzdvd : ((p ^ 1 : ℕ) : ℤ) ∣ (2 : ℤ) :=
            (PadicInt.pow_p_dvd_int_iff 1 2).mp (by simpa using hd2)
          rw [pow_one] at hzdvd
          have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hzdvd
          have := hp.out.two_le
          omega
        exact PadicInt.isUnit_iff.mpr (le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt))
      have hmul2 :
          (2 : ℤ_[p]) * ((-PadicInt.ofRat p (1 / 2 : ℚ)) - (m : ℤ_[p])) = -(p : ℤ_[p]) := by
        apply PadicInt.coe_inj.mp
        push_cast
        rw [PadicInt.coe_ofRat hhalf_den]
        have hm_cast : (2 : ℚ_[p]) * (m : ℚ_[p]) = (p : ℚ_[p]) - 1 := by
          have h1 : ((2 * m : ℕ) : ℚ_[p]) = ((p - 1 : ℕ) : ℚ_[p]) := by exact_mod_cast hdiv
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp.out.pos, Nat.cast_one] at h1
          exact h1
        rw [show ((2 : ℤ_[p]) : ℚ_[p]) = (2 : ℚ_[p]) by
          rw [show (2 : ℤ_[p]) = ((2 : ℕ) : ℤ_[p]) from rfl, PadicInt.coe_natCast,
            Nat.cast_ofNat]]
        linear_combination -hm_cast
      have hspec2 : (p : ℤ_[p]) ∣ (-PadicInt.ofRat p (1 / 2 : ℚ)) - (m : ℤ_[p]) := by
        refine ⟨-((h2_unit.unit⁻¹ : Units ℤ_[p]) : ℤ_[p]), ?_⟩
        apply h2_unit.mul_left_cancel
        calc (2 : ℤ_[p]) * ((-PadicInt.ofRat p (1 / 2 : ℚ)) - (m : ℤ_[p]))
            = -(p : ℤ_[p]) := hmul2
          _ = -(((h2_unit.unit : ℤ_[p]) *
                ((h2_unit.unit⁻¹ : Units ℤ_[p]) : ℤ_[p])) * (p : ℤ_[p])) := by
                rw [Units.mul_inv, one_mul]
          _ = (2 : ℤ_[p]) * ((p : ℤ_[p]) * -((h2_unit.unit⁻¹ : Units ℤ_[p]) : ℤ_[p])) := by
                rw [IsUnit.unit_spec]
                ring
      have hdiff : (p : ℤ_[p]) ∣
          ((((-PadicInt.ofRat p (1 / 2 : ℚ)).appr 1 : ℤ) - (m : ℤ) : ℤ) : ℤ_[p]) := by
        have heq : ((((-PadicInt.ofRat p (1 / 2 : ℚ)).appr 1 : ℤ) - (m : ℤ) : ℤ) : ℤ_[p]) =
            ((-PadicInt.ofRat p (1 / 2 : ℚ)) - (m : ℤ_[p])) -
              ((-PadicInt.ofRat p (1 / 2 : ℚ)) -
                ((-PadicInt.ofRat p (1 / 2 : ℚ)).appr 1 : ℤ_[p])) := by
          push_cast; ring
        rw [heq]
        exact dvd_sub hspec2 hspec
      have hzdvd : ((p ^ 1 : ℕ) : ℤ) ∣
          ((-PadicInt.ofRat p (1 / 2 : ℚ)).appr 1 : ℤ) - (m : ℤ) :=
        (PadicInt.pow_p_dvd_int_iff 1 _).mp (by simpa using hdiff)
      rw [pow_one] at hzdvd
      obtain ⟨k, hk⟩ := hzdvd
      have ha_lt : ((-PadicInt.ofRat p (1 / 2 : ℚ)).appr 1 : ℤ) < (p : ℤ) := by
        have := (-PadicInt.ofRat p (1 / 2 : ℚ)).appr_lt 1
        rw [pow_one] at this
        exact Int.ofNat_lt.mpr this
      have hb_lt : (m : ℤ) < (p : ℤ) := by
        have : m < p := by omega
        exact Int.ofNat_lt.mpr this
      have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with hklt | rfl | hkgt
        · have h1 : (p : ℤ) * (k + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          have h2 : (p : ℤ) * (k + 1) = (p : ℤ) * k + (p : ℤ) := by ring
          linarith
        · rfl
        · have h1 : 0 ≤ (p : ℤ) * (k - 1) := mul_nonneg (by omega) (by omega)
          have h2 : (p : ℤ) * (k - 1) = (p : ℤ) * k - (p : ℤ) := by ring
          linarith
      rw [hk0, mul_zero] at hk
      omega
    rw [dworkDashRat_def, happr]
    have hdiv : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hcast : (2 : ℚ) * (((p - 1) / 2 : ℕ) : ℚ) = (p : ℚ) - 1 := by
      have h1 : ((2 * ((p - 1) / 2) : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hdiv
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp.out.pos, Nat.cast_one] at h1
      exact h1
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    field_simp [hp0]
    linarith
  induction r with
  | zero => rfl
  | succ r ih => rw [dworkDashRatIter_succ, ih, hstep]

private lemma qModEq_zero_of_prime_dvd_ofRat {p : ℕ} [hp : Fact p.Prime] {z : ℚ}
    (hz_den : ¬ p ∣ z.den) (hdvd : (p : ℤ_[p]) ∣ PadicInt.ofRat p z) :
    Rat.QModEq p z 0 := by
  have hint : Rat.IsModIntegral p z := (hp.out.coprime_iff_not_dvd.mpr hz_den).symm
  refine ⟨by simpa using hint, ?_⟩
  rw [sub_zero]
  obtain ⟨w, hw⟩ := hdvd
  have hnorm_z : ‖(z : ℚ_[p])‖ < 1 := by
    have hcoe : ((PadicInt.ofRat p z : ℤ_[p]) : ℚ_[p]) = (z : ℚ_[p]) := PadicInt.coe_ofRat hz_den
    rw [← hcoe, hw]
    change ‖(p : ℤ_[p]) * w‖ < 1
    rw [norm_mul, PadicInt.norm_p]
    have hle : ‖w‖ ≤ 1 := PadicInt.norm_le_one w
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have hpos_p : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)
    nlinarith [norm_nonneg w]
  have hunit_den : IsUnit ((z.den : ℕ) : ℤ_[p]) := by
    rw [← PadicInt.ofRat_natCast]
    exact PadicInt.isUnit_ofRat (by simpa using hp.out.not_dvd_one) (by simpa using hz_den)
  have hnorm_num : ‖((z.num : ℤ) : ℤ_[p])‖ < 1 := by
    have hq_eq : (z.num : ℚ_[p]) = (z : ℚ_[p]) * ((z.den : ℕ) : ℚ_[p]) := by
      conv_rhs => enter [1]; rw [← Rat.num_div_den z]
      push_cast
      have hd0 : ((z.den : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
      field_simp [hd0]
    have hnorm_den : ‖((z.den : ℕ) : ℚ_[p])‖ = 1 := by
      have := PadicInt.isUnit_iff.mp hunit_den
      simpa using this
    change ‖(z.num : ℚ_[p])‖ < 1
    rw [hq_eq, norm_mul, hnorm_den, mul_one]
    exact hnorm_z
  have hp_num : (p : ℤ_[p]) ∣ ((z.num : ℤ) : ℤ_[p]) :=
    (PadicInt.norm_lt_one_iff_dvd _).mp hnorm_num
  have hzdvd : ((p ^ 1 : ℕ) : ℤ) ∣ z.num :=
    (PadicInt.pow_p_dvd_int_iff 1 z.num).mp (by simpa using hp_num)
  simpa using hzdvd

private lemma pochhammer_front_ratio_modEq {p r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hr : 1 ≤ r) {α : ℚ} (hα_pos : 0 < α) (hα_den : ¬ p ∣ α.den)
    (hhalf_den : ¬ p ∣ (1 / 2 + α).den)
    (hγ_nz : ¬ Rat.QModEq p (dworkDashRatIter p r (1 / 2 + α)) 0) :
    let β := dworkDashRatIter p r α
    let γ := dworkDashRatIter p r (1 / 2 + α)
    let P_front :=
      (NumberTheory.ratPochhammer α (p ^ r) ^ 3 * NumberTheory.ratPochhammer (1 / 2) (p ^ r)) /
        (NumberTheory.ratPochhammer 1 (p ^ r) ^ 3 * NumberTheory.ratPochhammer (1 / 2 + α) (p ^ r))
    Rat.IsModIntegral p P_front ∧ Rat.QModEq p P_front (β ^ 3 / (2 * γ)) := by
  intro β γ P_front
  have hhalf_q_den : ¬ p ∣ (1 / 2 : ℚ).den := by
    have : (1 / 2 : ℚ).den = 2 := by norm_num
    rw [this]; intro h2; have := hp.out.two_le; have : p ≤ 2 := Nat.le_of_dvd (by decide) h2; omega
  have h1_den : ¬ p ∣ (1 : ℚ).den := by simp [hp.out.ne_one]
  set E : ℕ := ∑ j ∈ Finset.range r, p ^ (r - 1 - j)
  let prodGamma : ℚ → ℤ_[p] := fun q ↦
    ∏ j ∈ Finset.range r,
      moritaGammaRatio p
        (dworkDashIter p j (PadicInt.ofRat p q) + (p : ℤ_[p]) ^ (r - j))
        (dworkDashIter p j (PadicInt.ofRat p q))
  have hprod_dvd : ∀ q : ℚ, (p : ℤ_[p]) ∣ prodGamma q - 1 := fun q ↦
    prod_sub_one_dvd_of_forall_sub_one_dvd _ _ fun j hj ↦
      moritaGammaRatio_add_prime_pow_sub_one_dvd hp2 _ (by have := Finset.mem_range.mp hj; omega)
  have hpoch_eq : ∀ q : ℚ, ¬ p ∣ q.den →
      PadicInt.ofRat p (NumberTheory.ratPochhammer q (p ^ r)) =
        (-1 : ℤ_[p]) ^ r * (p : ℤ_[p]) ^ E *
          PadicInt.ofRat p (dworkDashRatIter p r q) * prodGamma q := by
    intro q hq
    rw [ofRat_ratPochhammer p hq, pochhammer_prime_pow_eq_moritaGamma_prod hp2 _ hr,
      Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, ofRat_dworkDashRatIter_eq hq r]
    dsimp only [E, prodGamma]
    ring
  have hβ_int : Rat.IsModIntegral p β := dworkDashRatIter_isModIntegral hα_den r
  have hβ_den : ¬ p ∣ β.den := fun hd ↦
    hp.out.not_dvd_one (hβ_int.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  have hγ_int : Rat.IsModIntegral p γ := dworkDashRatIter_isModIntegral hhalf_den r
  have hγ_den : ¬ p ∣ γ.den := fun hd ↦
    hp.out.not_dvd_one (hγ_int.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  set N_zp : ℤ_[p] :=
    PadicInt.ofRat p (β ^ 3 * (1 / 2)) * (prodGamma α ^ 3 * prodGamma (1 / 2))
  set D_zp : ℤ_[p] :=
    PadicInt.ofRat p γ * (prodGamma 1 ^ 3 * prodGamma (1 / 2 + α))
  have hγ_unit : IsUnit (PadicInt.ofRat p γ) := by
    have hnot_lt : ¬ ‖PadicInt.ofRat p γ‖ < 1 := fun hlt ↦
      hγ_nz (qModEq_zero_of_prime_dvd_ofRat hγ_den ((PadicInt.norm_lt_one_iff_dvd _).mp hlt))
    exact PadicInt.isUnit_iff.mpr (le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt))
  have hprod_unit : ∀ q : ℚ, IsUnit (prodGamma q) := fun q ↦ by
    have hnot_lt : ¬ ‖prodGamma q‖ < 1 := fun hlt ↦ by
      have hd1 : (p : ℤ_[p]) ∣ prodGamma q := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
      have h1 : (p : ℤ_[p]) ∣ (1 : ℤ_[p]) := by
        simpa using dvd_sub hd1 (hprod_dvd q)
      have hlt1 : ‖(1 : ℤ_[p])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr h1
      simp at hlt1
    exact PadicInt.isUnit_iff.mpr (le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt))
  have hD_unit : IsUnit D_zp :=
    hγ_unit.mul (((hprod_unit 1).pow 3).mul (hprod_unit (1 / 2 + α)))
  have hD_ne0 : (D_zp : ℚ_[p]) ≠ 0 := by
    have hu : ‖(D_zp : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hD_unit
    intro h0
    rw [h0, norm_zero] at hu
    norm_num at hu
  have hdenP_ne0 :
      NumberTheory.ratPochhammer 1 (p ^ r) ^ 3 *
        NumberTheory.ratPochhammer (1 / 2 + α) (p ^ r) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 3 (ratPochhammer_one_ne_zero _)) ?_
    refine ratPochhammer_half_add_ne_zero (fun n ↦ ?_) _
    positivity
  have hpoch_den : ∀ q : ℚ, ¬ p ∣ q.den →
      ¬ p ∣ (NumberTheory.ratPochhammer q (p ^ r)).den := by
    intro q hq hd
    have hq_int : Rat.IsModIntegral p q := (hp.out.coprime_iff_not_dvd.mpr hq).symm
    have hint : Rat.IsModIntegral p (NumberTheory.ratPochhammer q (p ^ r)) := by
      rw [NumberTheory.ratPochhammer_eq_prod_range]
      exact Rat.isModIntegral_prod _ _ fun j _ ↦ hq_int.add (Rat.isModIntegral_natCast p j)
    exact hp.out.not_dvd_one (hint.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  have hnumP_den : ¬ p ∣
      (NumberTheory.ratPochhammer α (p ^ r) ^ 3 *
        NumberTheory.ratPochhammer (1 / 2) (p ^ r)).den := by
    have ha : Rat.IsModIntegral p (NumberTheory.ratPochhammer α (p ^ r)) :=
      (hp.out.coprime_iff_not_dvd.mpr (hpoch_den α hα_den)).symm
    have hh : Rat.IsModIntegral p (NumberTheory.ratPochhammer (1 / 2) (p ^ r)) :=
      (hp.out.coprime_iff_not_dvd.mpr (hpoch_den (1 / 2) hhalf_q_den)).symm
    have hint := (ha.pow 3).mul hh
    exact fun hd ↦ hp.out.not_dvd_one (hint.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  have hdenP_den : ¬ p ∣
      (NumberTheory.ratPochhammer 1 (p ^ r) ^ 3 *
        NumberTheory.ratPochhammer (1 / 2 + α) (p ^ r)).den := by
    have h1 : Rat.IsModIntegral p (NumberTheory.ratPochhammer 1 (p ^ r)) :=
      (hp.out.coprime_iff_not_dvd.mpr (hpoch_den 1 h1_den)).symm
    have ha : Rat.IsModIntegral p (NumberTheory.ratPochhammer (1 / 2 + α) (p ^ r)) :=
      (hp.out.coprime_iff_not_dvd.mpr (hpoch_den (1 / 2 + α) hhalf_den)).symm
    have hint := (h1.pow 3).mul ha
    exact fun hd ↦ hp.out.not_dvd_one (hint.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  have hnum_zp :
      PadicInt.ofRat p
        (NumberTheory.ratPochhammer α (p ^ r) ^ 3 * NumberTheory.ratPochhammer (1 / 2) (p ^ r)) =
      (p : ℤ_[p]) ^ (4 * E) * N_zp := by
    apply PadicInt.coe_inj.mp
    rw [PadicInt.coe_ofRat hnumP_den]
    simp only [Rat.cast_mul, Rat.cast_pow]
    rw [← PadicInt.coe_ofRat (hpoch_den α hα_den),
      ← PadicInt.coe_ofRat (hpoch_den (1 / 2) hhalf_q_den),
      hpoch_eq α hα_den, hpoch_eq (1 / 2) hhalf_q_den, dworkDashRatIter_half_eq hp2 r]
    have hβ3_den : ¬ p ∣ (β ^ 3 * (1 / 2)).den := by
      have hhalf_q_int : Rat.IsModIntegral p (1 / 2 : ℚ) :=
        (hp.out.coprime_iff_not_dvd.mpr hhalf_q_den).symm
      have hint := (hβ_int.pow 3).mul hhalf_q_int
      exact fun hd ↦ hp.out.not_dvd_one (hint.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
    dsimp only [N_zp]
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_neg,
      PadicInt.coe_one]
    rw [PadicInt.coe_ofRat hβ3_den, PadicInt.coe_ofRat hβ_den, PadicInt.coe_ofRat hhalf_q_den]
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    have hm1 : ((-1 : ℚ_[p]) ^ r) ^ 3 * (-1 : ℚ_[p]) ^ r = 1 := by
      have h4 : ((-1 : ℚ_[p]) ^ r) ^ 4 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, show (-1 : ℚ_[p]) ^ 4 = 1 by norm_num, one_pow]
      linear_combination h4
    have hpE : ((p : ℚ_[p]) ^ E) ^ 3 * (p : ℚ_[p]) ^ E = (p : ℚ_[p]) ^ (4 * E) := by
      rw [← pow_succ, ← pow_mul]; congr 1; omega
    calc (((-1 : ℚ_[p]) ^ r * (p : ℚ_[p]) ^ E * (β : ℚ_[p]) * (prodGamma α : ℚ_[p])) ^ 3 *
          ((-1 : ℚ_[p]) ^ r * (p : ℚ_[p]) ^ E * (1 / 2 : ℚ_[p]) * (prodGamma (1 / 2) : ℚ_[p])))
        = ((-1 : ℚ_[p]) ^ r) ^ 3 * (-1 : ℚ_[p]) ^ r *
            (((p : ℚ_[p]) ^ E) ^ 3 * (p : ℚ_[p]) ^ E) *
            ((β : ℚ_[p]) ^ 3 * (1 / 2 : ℚ_[p])) *
            ((prodGamma α : ℚ_[p]) ^ 3 * (prodGamma (1 / 2) : ℚ_[p])) := by ring
      _ = (p : ℚ_[p]) ^ (4 * E) *
            ((β : ℚ_[p]) ^ 3 * (1 / 2 : ℚ_[p]) *
              ((prodGamma α : ℚ_[p]) ^ 3 * (prodGamma (1 / 2) : ℚ_[p]))) := by
          rw [hm1, hpE]; ring
  have hden_zp :
      PadicInt.ofRat p
        (NumberTheory.ratPochhammer 1 (p ^ r) ^ 3 *
          NumberTheory.ratPochhammer (1 / 2 + α) (p ^ r)) =
      (p : ℤ_[p]) ^ (4 * E) * D_zp := by
    apply PadicInt.coe_inj.mp
    rw [PadicInt.coe_ofRat hdenP_den]
    simp only [Rat.cast_mul, Rat.cast_pow]
    rw [← PadicInt.coe_ofRat (hpoch_den 1 h1_den),
      ← PadicInt.coe_ofRat (hpoch_den (1 / 2 + α) hhalf_den),
      hpoch_eq 1 h1_den, hpoch_eq (1 / 2 + α) hhalf_den, dworkDashRatIter_one_eq p r,
      PadicInt.ofRat_one]
    dsimp only [D_zp]
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_neg,
      PadicInt.coe_one]
    rw [PadicInt.coe_ofRat hγ_den]
    have hm1 : ((-1 : ℚ_[p]) ^ r) ^ 3 * (-1 : ℚ_[p]) ^ r = 1 := by
      have h4 : ((-1 : ℚ_[p]) ^ r) ^ 4 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, show (-1 : ℚ_[p]) ^ 4 = 1 by norm_num, one_pow]
      linear_combination h4
    have hpE : ((p : ℚ_[p]) ^ E) ^ 3 * (p : ℚ_[p]) ^ E = (p : ℚ_[p]) ^ (4 * E) := by
      rw [← pow_succ, ← pow_mul]; congr 1; omega
    calc (((-1 : ℚ_[p]) ^ r * (p : ℚ_[p]) ^ E * 1 * (prodGamma 1 : ℚ_[p])) ^ 3 *
          ((-1 : ℚ_[p]) ^ r * (p : ℚ_[p]) ^ E * (γ : ℚ_[p]) * (prodGamma (1 / 2 + α) : ℚ_[p])))
        = ((-1 : ℚ_[p]) ^ r) ^ 3 * (-1 : ℚ_[p]) ^ r *
            (((p : ℚ_[p]) ^ E) ^ 3 * (p : ℚ_[p]) ^ E) *
            ((γ : ℚ_[p]) * ((prodGamma 1 : ℚ_[p]) ^ 3 * (prodGamma (1 / 2 + α) : ℚ_[p]))) := by ring
      _ = (p : ℚ_[p]) ^ (4 * E) *
            ((γ : ℚ_[p]) * ((prodGamma 1 : ℚ_[p]) ^ 3 * (prodGamma (1 / 2 + α) : ℚ_[p]))) := by
          rw [hm1, hpE, one_mul]
  have hP_qp : (P_front : ℚ_[p]) = (N_zp : ℚ_[p]) / (D_zp : ℚ_[p]) := by
    dsimp only [P_front]
    simp only [Rat.cast_div]
    rw [← PadicInt.coe_ofRat hnumP_den, ← PadicInt.coe_ofRat hdenP_den, hnum_zp, hden_zp]
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
    have hpE0 : ((p : ℚ_[p]) ^ (4 * E)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    exact mul_div_mul_left _ _ hpE0
  have hP_int : Rat.IsModIntegral p P_front := by
    have hnorm_P : ‖(P_front : ℚ_[p])‖ ≤ 1 := by
      rw [hP_qp, norm_div]
      have hD1 : ‖(D_zp : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hD_unit
      rw [hD1, div_one]
      exact PadicInt.norm_le_one N_zp
    have hunit := PadicInt.isUnit_den P_front hnorm_P
    refine (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm
    obtain ⟨m, hm⟩ := hd
    have hnorm1 : ‖((P_front.den : ℕ) : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hunit
    rw [hm, Nat.cast_mul, norm_mul, PadicInt.norm_p] at hnorm1
    have hle_m : ‖(m : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    nlinarith [norm_nonneg (m : ℤ_[p]), inv_nonneg.mpr (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hP_den : ¬ p ∣ P_front.den := fun hd ↦
    hp.out.not_dvd_one (hP_int.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  have hmul_zp : PadicInt.ofRat p P_front * D_zp = N_zp := by
    apply PadicInt.coe_inj.mp
    simp only [PadicInt.coe_mul]
    rw [PadicInt.coe_ofRat hP_den, hP_qp, div_mul_cancel₀ _ hD_ne0]
  have hmod_mul : Rat.QModEq p (P_front * γ) (β ^ 3 * (1 / 2)) := by
    have hhalf_q_int : Rat.IsModIntegral p (1 / 2 : ℚ) :=
      (hp.out.coprime_iff_not_dvd.mpr hhalf_q_den).symm
    have hsub_den : ¬ p ∣ (P_front * γ - β ^ 3 * (1 / 2)).den := by
      have hint := (hP_int.mul hγ_int).sub ((hβ_int.pow 3).mul hhalf_q_int)
      exact fun hd ↦ hp.out.not_dvd_one (hint.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
    have hdvd_sub : (p : ℤ_[p]) ∣ PadicInt.ofRat p (P_front * γ - β ^ 3 * (1 / 2)) := by
      have hofRat_eq : PadicInt.ofRat p (P_front * γ - β ^ 3 * (1 / 2)) =
          PadicInt.ofRat p P_front * PadicInt.ofRat p γ - PadicInt.ofRat p (β ^ 3 * (1 / 2)) := by
        apply PadicInt.coe_inj.mp
        have hβ3_den : ¬ p ∣ (β ^ 3 * (1 / 2)).den := by
          have hint := (hβ_int.pow 3).mul hhalf_q_int
          exact fun hd ↦ hp.out.not_dvd_one (hint.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
        rw [PadicInt.coe_ofRat hsub_den]
        simp only [PadicInt.coe_sub, PadicInt.coe_mul]
        rw [PadicInt.coe_ofRat hP_den, PadicInt.coe_ofRat hγ_den, PadicInt.coe_ofRat hβ3_den]
        simp only [Rat.cast_sub, Rat.cast_mul]
      have hrearr : PadicInt.ofRat p P_front * PadicInt.ofRat p γ -
          PadicInt.ofRat p (β ^ 3 * (1 / 2)) =
          (PadicInt.ofRat p P_front *
            (PadicInt.ofRat p γ * (prodGamma 1 ^ 3 * prodGamma (1 / 2 + α))) -
            PadicInt.ofRat p (β ^ 3 * (1 / 2)) * (prodGamma α ^ 3 * prodGamma (1 / 2))) -
          PadicInt.ofRat p P_front * PadicInt.ofRat p γ *
            (prodGamma 1 ^ 3 * prodGamma (1 / 2 + α) - 1) +
          PadicInt.ofRat p (β ^ 3 * (1 / 2)) * (prodGamma α ^ 3 * prodGamma (1 / 2) - 1) := by ring
      rw [hofRat_eq, hrearr]
      change (p : ℤ_[p]) ∣
        (PadicInt.ofRat p P_front * D_zp - N_zp) -
          PadicInt.ofRat p P_front * PadicInt.ofRat p γ *
            (prodGamma 1 ^ 3 * prodGamma (1 / 2 + α) - 1) +
          PadicInt.ofRat p (β ^ 3 * (1 / 2)) * (prodGamma α ^ 3 * prodGamma (1 / 2) - 1)
      rw [hmul_zp, sub_self, zero_sub]
      have h1 : (p : ℤ_[p]) ∣ prodGamma 1 ^ 3 * prodGamma (1 / 2 + α) - 1 := by
        have h1' : (p : ℤ_[p]) ∣ prodGamma 1 ^ 3 - 1 := by
          have heq : prodGamma 1 ^ 3 - 1 =
              (prodGamma 1 - 1) * (prodGamma 1 ^ 2 + prodGamma 1 + 1) := by ring
          rw [heq]; exact dvd_mul_of_dvd_left (hprod_dvd 1) _
        have h2' : (p : ℤ_[p]) ∣ prodGamma (1 / 2 + α) - 1 := hprod_dvd (1 / 2 + α)
        have heq : prodGamma 1 ^ 3 * prodGamma (1 / 2 + α) - 1 =
            (prodGamma 1 ^ 3 - 1) * prodGamma (1 / 2 + α) + (prodGamma (1 / 2 + α) - 1) := by ring
        rw [heq]; exact dvd_add (dvd_mul_of_dvd_left h1' _) h2'
      have h2 : (p : ℤ_[p]) ∣ prodGamma α ^ 3 * prodGamma (1 / 2) - 1 := by
        have h1' : (p : ℤ_[p]) ∣ prodGamma α ^ 3 - 1 := by
          have heq : prodGamma α ^ 3 - 1 =
              (prodGamma α - 1) * (prodGamma α ^ 2 + prodGamma α + 1) := by ring
          rw [heq]; exact dvd_mul_of_dvd_left (hprod_dvd α) _
        have h2' : (p : ℤ_[p]) ∣ prodGamma (1 / 2) - 1 := hprod_dvd (1 / 2)
        have heq : prodGamma α ^ 3 * prodGamma (1 / 2) - 1 =
            (prodGamma α ^ 3 - 1) * prodGamma (1 / 2) + (prodGamma (1 / 2) - 1) := by ring
        rw [heq]; exact dvd_add (dvd_mul_of_dvd_left h1' _) h2'
      exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right h1 _)) (dvd_mul_of_dvd_right h2 _)
    have hq0 := qModEq_zero_of_prime_dvd_ofRat hsub_den hdvd_sub
    have hadd := hq0.add (Rat.QModEq.refl p (β ^ 3 * (1 / 2)))
    simpa using hadd
  refine ⟨hP_int, ?_⟩
  have hγ_inv_int := isModIntegral_inv_of_not_qModEq_zero hγ_int hγ_nz
  have hscaled := Rat.QModEq.mul_left hγ_inv_int hmod_mul
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    clear * - hα_pos
    induction r with
    | zero => rw [dworkDashRatIter_zero]; positivity
    | succ r ih =>
      rw [dworkDashRatIter_succ, dworkDashRat_def]
      have : (0 : ℚ) ≤ ((-PadicInt.ofRat p (dworkDashRatIter p r (1 / 2 + α))).appr 1 : ℚ) :=
        Nat.cast_nonneg _
      have hp0 : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.out.pos
      positivity
  have hγ0 : γ ≠ 0 := hγ_pos.ne'
  refine hscaled.congr ?_ ?_
  · field_simp [hγ0]
  · field_simp [hγ0]

/-- Auxiliary modulo-$p^{r+3}$ expansion of $\sum_{l=0}^{a-1} G(\alpha + l, p^r)$ valid for all odd
primes $p$ (including $p = 3$). -/
theorem sum_wzG_prime_pow_modEq_aux {c d s p r : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hp2 : p ≠ 2) (hps : p ≡ s [MOD d]) (hr : 1 ≤ r)
    (hnondeg : ¬ Rat.QModEq p
      (dworkDashRatIter p r (1 / 2 + (c : ℚ) / (d : ℚ)) *
        (1 / 2 + dworkDashRatIter p r ((c : ℚ) / (d : ℚ)))) 0) :
    let α := (c : ℚ) / (d : ℚ)
    let β := dworkDashRatIter p r α
    let γ := dworkDashRatIter p r (1 / 2 + α)
    let a := (-PadicInt.ofRat p α).appr r
    Rat.QModEq (p ^ (r + 3))
      (∑ l ∈ Finset.range a, wzG (α + (l : ℚ)) (p ^ r))
      (∑ l ∈ Finset.range a,
        (β ^ 3 / γ) *
          (if a < (p ^ r + 1) / 2 ∨ l < a - (p ^ r - 1) / 2 then 1
           else (2 * β - 1) / (2 * β + 1)) *
          ((p : ℚ) ^ (3 * r) / (α + (l : ℚ)) ^ 2)) := by
  intro α β γ a
  have hc_cop : Nat.Coprime c d := Nat.Coprime.coprime_mul_right hcs
  have hs_cop : Nat.Coprime s d := Nat.Coprime.coprime_mul_left hcs
  have hpd : Nat.Coprime p d := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hps, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hs_cop
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpr0 : (p : ℚ) ^ r ≠ 0 := pow_ne_zero r hp0
  have ha_lt_pr : a < p ^ r := (-PadicInt.ofRat p α).appr_lt r
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hprOdd : p ^ r % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hpOdd).pow)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_den : ¬ p ∣ α.den := by
    have hint : Rat.IsModIntegral p α :=
      (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega) hpd.symm
        (show α = ((c : ℤ) : ℚ) / (d : ℚ) by dsimp only [α]; push_cast; rfl)).1
    exact fun hd ↦ hp.out.not_dvd_one (hint.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  have hp_not_dvd_2d : ¬ p ∣ 2 * d := by
    intro hdvd
    rcases hp.out.dvd_mul.mp hdvd with h2 | hd_dvd
    · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.out.ne_one)
    · exact hp.out.not_dvd_one (hpd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_dvd)
  have hhalf_den : ¬ p ∣ (1 / 2 + α).den := by
    have heq : 1 / 2 + α = ((d + 2 * c : ℕ) : ℚ) / ((2 * d : ℕ) : ℚ) := by
      dsimp only [α]; push_cast; field_simp [hd0]
    have hint : Rat.IsModIntegral p (1 / 2 + α) :=
      (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega)
        (hp.out.coprime_iff_not_dvd.mpr hp_not_dvd_2d).symm heq).1
    exact fun hd ↦ hp.out.not_dvd_one (hint.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  have hβ_int : Rat.IsModIntegral p β := dworkDashRatIter_isModIntegral hα_den r
  have hγ_int : Rat.IsModIntegral p γ := dworkDashRatIter_isModIntegral hhalf_den r
  have hβ_pos : 0 < β := dworkDashRatIter_alpha_pos hd hc1 hcd hs1 hsd hcs hps
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    clear * - hα_pos
    induction r with
    | zero => rw [dworkDashRatIter_zero]; positivity
    | succ r ih =>
      rw [dworkDashRatIter_succ, dworkDashRat_def]
      have : (0 : ℚ) ≤ ((-PadicInt.ofRat p (dworkDashRatIter p r (1 / 2 + α))).appr 1 : ℚ) :=
        Nat.cast_nonneg _
      have hp0' : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.out.pos
      positivity
  have hhalf2 : Rat.IsModIntegral p (1 / 2 : ℚ) := by
    have hcop2 : Nat.Coprime 2 p :=
      (hp.out.coprime_iff_not_dvd.mpr fun h2 ↦
        hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.out.ne_one)).symm
    exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega) hcop2
      (show (1 / 2 : ℚ) = ((1 : ℤ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num)).1
  have hγ_nz : ¬ Rat.QModEq p γ 0 := by
    intro hz
    have hm := Rat.QModEq.mul hγ_int (hhalf2.add hβ_int)
      hz (Rat.QModEq.refl p (1 / 2 + β))
    rw [zero_mul] at hm
    exact hnondeg hm
  have hnot_zero_halfβ : ¬ Rat.QModEq p (1 / 2 + β) 0 := by
    intro hz
    have hm := Rat.QModEq.mul_left hγ_int hz
    rw [mul_zero] at hm
    exact hnondeg hm
  have h2β1_inv_int : Rat.IsModIntegral p (1 / (2 * β + 1)) := by
    have hinv_half := isModIntegral_inv_of_not_qModEq_zero (hhalf2.add hβ_int) hnot_zero_halfβ
    have heq : 1 / (2 * β + 1) = (1 / 2 : ℚ) * (1 / (1 / 2 + β)) := by
      have h1 : 1 / 2 + β ≠ 0 := by positivity
      have h2 : 2 * β + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    rw [heq]
    exact hhalf2.mul hinv_half
  have hγ_inv_int : Rat.IsModIntegral p (1 / γ) :=
    isModIntegral_inv_of_not_qModEq_zero hγ_int hγ_nz
  have hβ3_γ_int : Rat.IsModIntegral p (β ^ 3 / γ) := by
    rw [div_eq_mul_one_div]
    exact (hβ_int.pow 3).mul hγ_inv_int
  set P_front : ℚ :=
    (NumberTheory.ratPochhammer α (p ^ r) ^ 3 * NumberTheory.ratPochhammer (1 / 2) (p ^ r)) /
      (NumberTheory.ratPochhammer 1 (p ^ r) ^ 3 * NumberTheory.ratPochhammer (1 / 2 + α) (p ^ r))
  obtain ⟨hP_int, hP_mod⟩ :=
    pochhammer_front_ratio_modEq hp2 hr hα_pos hα_den hhalf_den hγ_nz
  have h2P_mod : Rat.QModEq p (2 * P_front) (β ^ 3 / γ) := by
    have hm := Rat.QModEq.mul_left (Rat.isModIntegral_natCast p 2) hP_mod
    refine hm.congr rfl ?_
    have hγ0 : γ ≠ 0 := hγ_pos.ne'
    dsimp only [β, γ] at hγ0 ⊢
    field_simp [hγ0]
    ring
  have h2P_int : Rat.IsModIntegral p (2 * P_front) :=
    (Rat.isModIntegral_natCast p 2).mul hP_int
  have hα_a_eq : α + (a : ℚ) = β * (p : ℚ) ^ r := by
    have h := dworkDashRatIter_eq_add_appr_div_pow (p := p) hd hc1 hcd hs1 hsd hcs hps hr
    have hmul := congrArg (· * (p : ℚ) ^ r) h
    dsimp only [β, α, a] at hmul ⊢
    rw [div_mul_cancel₀ _ hpr0] at hmul
    exact hmul.symm
  have hval_αl : ∀ l : ℕ, l < a → padicValRat p (α + (l : ℚ)) ≤ (r : ℤ) - 1 := by
    intro l hl
    have heq : α + (l : ℚ) = ((c + d * l : ℕ) : ℚ) / (d : ℚ) := by
      dsimp only [α]; push_cast; field_simp [hd0]
    rw [heq, padicValRat.div (Nat.cast_ne_zero.mpr (by omega)) hd0, padicValRat.of_nat]
    have hvd : padicValRat p (d : ℚ) = 0 := by
      have : (d : ℚ) = ((d : ℕ) : ℚ) := rfl
      have hnot_d : ¬ p ∣ d := fun hd_dvd ↦
        hp.out.not_dvd_one (hpd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_dvd)
      rw [this, padicValRat.of_nat, Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hnot_d)),
        Nat.cast_zero]
    rw [hvd, sub_zero]
    have hm_le : multiplicity p (c + d * l) ≤ r - 1 := by
      by_contra hge
      have hdvd_pr : p ^ r ∣ c + d * l :=
        dvd_trans (Nat.pow_dvd_pow p (by omega : r ≤ multiplicity p (c + d * l)))
          (pow_multiplicity_dvd p (c + d * l))
      have : NeZero d := ⟨by omega⟩
      set uR := leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
      have ha_uR : c + d * a = uR * p ^ r := by
        have h1 := hα_a_eq
        dsimp only [β, α] at h1
        rw [dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r] at h1
        have hq : (c : ℚ) + (d : ℚ) * (a : ℚ) = (uR : ℚ) * (p : ℚ) ^ r := by
          have : (d : ℚ) * (((c : ℚ) / (d : ℚ)) + (a : ℚ)) =
              (d : ℚ) * (((uR : ℚ) / (d : ℚ)) * (p : ℚ) ^ r) := congrArg ((d : ℚ) * ·) h1
          field_simp [hd0] at this
          linarith
        exact_mod_cast hq
      have hsplit : c + d * a = (c + d * l) + d * (a - l) := by
        have hsub_mul : d * (a - l) = d * a - d * l := Nat.mul_sub_left_distrib d a l
        have hle_mul : d * l ≤ d * a := Nat.mul_le_mul_left d (by omega)
        omega
      have hdvd_dl : p ^ r ∣ d * (a - l) := by
        have : d * (a - l) = uR * p ^ r - (c + d * l) := by omega
        rw [this]
        exact Nat.dvd_sub (dvd_mul_left (p ^ r) uR) hdvd_pr
      have hdvd_al : p ^ r ∣ a - l := (hpd.pow_left r).dvd_of_dvd_mul_left hdvd_dl
      exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hdvd_al) (by omega : a - l < p ^ r)
    omega
  let C : ℕ → ℚ := fun l ↦
    if a < (p ^ r + 1) / 2 ∨ l < a - (p ^ r - 1) / 2 then 1
    else (2 * β - 1) / (2 * β + 1)
  have hC_int : ∀ l : ℕ, Rat.IsModIntegral p (C l) := by
    intro l
    dsimp only [C]
    split_ifs
    · exact Rat.isModIntegral_one p
    · have heq : (2 * β - 1) / (2 * β + 1) = 1 - 2 * (1 / (2 * β + 1)) := by
        have hne : 2 * β + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [heq]
      exact (Rat.isModIntegral_one p).sub
        ((Rat.isModIntegral_natCast p 2).mul h2β1_inv_int)
  refine Rat.QModEq.sum (Finset.range a) fun l hl ↦ ?_
  have hl' : l < a := Finset.mem_range.mp hl
  have hv_le := hval_αl l hl'
  have hαl_pos : 0 < α + (l : ℚ) := by positivity
  have hαl_ne : α + (l : ℚ) ≠ 0 := hαl_pos.ne'
  have hp3r : ((p : ℚ) ^ r) ^ 3 = (p : ℚ) ^ (3 * r) := by rw [← pow_mul]; ring
  have hp4r : ((p : ℚ) ^ r) ^ 4 = (p : ℚ) ^ (4 * r) := by rw [← pow_mul]; ring
  have hpoch_shift : ∀ x : ℚ,
      NumberTheory.ratPochhammer (x + (l : ℚ)) (p ^ r) * NumberTheory.ratPochhammer x l =
        NumberTheory.ratPochhammer x (p ^ r) * NumberTheory.ratPochhammer (x + (p : ℚ) ^ r) l := by
    intro x
    have h1 := NumberTheory.ratPochhammer_add x l (p ^ r)
    have h2 := NumberTheory.ratPochhammer_add x (p ^ r) l
    rw [Nat.add_comm l (p ^ r)] at h1
    rw [Nat.cast_pow] at h2
    linear_combination h2 - h1
  have hne_poch_α : NumberTheory.ratPochhammer α (p ^ r) ≠ 0 ∧
      NumberTheory.ratPochhammer α l ≠ 0 := by
    refine ⟨?_, ?_⟩ <;>
      (rw [NumberTheory.ratPochhammer_eq_prod_range]
       refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
       positivity)
  have hne_poch_ha : NumberTheory.ratPochhammer (1 / 2 + α) (p ^ r) ≠ 0 ∧
      NumberTheory.ratPochhammer (1 / 2 + α + (p : ℚ) ^ r) l ≠ 0 := by
    refine ⟨?_, ?_⟩ <;>
      (rw [NumberTheory.ratPochhammer_eq_prod_range]
       refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
       positivity)
  have hne_poch_1 : NumberTheory.ratPochhammer 1 (p ^ r) ≠ 0 := ratPochhammer_one_ne_zero _
  have hG_decomp : wzG (α + (l : ℚ)) (p ^ r) =
      (2 * P_front * ((p : ℚ) ^ (3 * r) / (α + (l : ℚ)) ^ 2) +
        P_front * ((p : ℚ) ^ (4 * r) / (α + (l : ℚ)) ^ 3)) *
      ((NumberTheory.ratPochhammer (α + (p : ℚ) ^ r) l / NumberTheory.ratPochhammer α l) ^ 3 *
        (NumberTheory.ratPochhammer (1 / 2 + α) l /
          NumberTheory.ratPochhammer (1 / 2 + α + (p : ℚ) ^ r) l)) := by
    have hs1 := hpoch_shift α
    have hs2 := hpoch_shift (1 / 2 + α)
    have hrat1 : NumberTheory.ratPochhammer (α + (l : ℚ)) (p ^ r) =
        NumberTheory.ratPochhammer α (p ^ r) *
          (NumberTheory.ratPochhammer (α + (p : ℚ) ^ r) l / NumberTheory.ratPochhammer α l) := by
      rw [← mul_div_assoc, eq_div_iff hne_poch_α.2]
      exact hs1
    have hrat2 : NumberTheory.ratPochhammer (1 / 2 + α + (l : ℚ)) (p ^ r) =
        NumberTheory.ratPochhammer (1 / 2 + α) (p ^ r) *
          (NumberTheory.ratPochhammer (1 / 2 + α + (p : ℚ) ^ r) l /
            NumberTheory.ratPochhammer (1 / 2 + α) l) := by
      have hne_l : NumberTheory.ratPochhammer (1 / 2 + α) l ≠ 0 := by
        rw [NumberTheory.ratPochhammer_eq_prod_range]
        exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
      rw [← mul_div_assoc, eq_div_iff hne_l]
      exact hs2
    rw [wzG_def]
    dsimp only [P_front]
    rw [show 1 / 2 + (α + (l : ℚ)) = 1 / 2 + α + (l : ℚ) by ring, hrat1, hrat2]
    push_cast
    rw [← hp3r, ← hp4r]
    have hne_l : NumberTheory.ratPochhammer (1 / 2 + α) l ≠ 0 := by
      rw [NumberTheory.ratPochhammer_eq_prod_range]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
    field_simp [hαl_ne, hne_poch_α.1, hne_poch_α.2, hne_poch_ha.1, hne_poch_ha.2,
      hne_poch_1, hne_l]
    ring
  have hA_mod : Rat.QModEq p
      (NumberTheory.ratPochhammer (α + (p : ℚ) ^ r) l / NumberTheory.ratPochhammer α l) 1 := by
    rw [NumberTheory.ratPochhammer_eq_prod_range, NumberTheory.ratPochhammer_eq_prod_range,
      ← Finset.prod_div_distrib]
    refine (Rat.QModEq.prod (g := fun _ ↦ (1 : ℚ)) (Finset.range l)
      (fun j hj ↦ ?_) (fun j hj ↦ ?_)).trans (by simp)
    · have hj_lt : j < l := Finset.mem_range.mp hj
      have hvj := hval_αl j (by omega)
      have hterm_eq : (α + (p : ℚ) ^ r + (j : ℚ)) / (α + (j : ℚ)) - 1 =
          (p : ℚ) ^ r / (α + (j : ℚ)) := by
        have hne : α + (j : ℚ) ≠ 0 := by positivity
        field_simp [hne]; ring
      have hmod1 : Rat.QModEq (p ^ 1) ((α + (p : ℚ) ^ r + (j : ℚ)) / (α + (j : ℚ)) - 1) 0 := by
        rw [hterm_eq]
        refine qModEq_prime_pow_zero_of_le_padicValRat (Or.inr ?_)
        rw [padicValRat.div hpr0 (by positivity), padicValRat.pow (p : ℚ),
          padicValRat.self hp.out.one_lt]
        simp only [mul_one]; omega
      have hmod1' : Rat.QModEq p ((α + (p : ℚ) ^ r + (j : ℚ)) / (α + (j : ℚ)) - 1) 0 := by
        simpa only [pow_one] using hmod1
      have h1 := hmod1'.add (Rat.QModEq.refl p (1 : ℚ))
      rw [sub_add_cancel, zero_add] at h1
      exact h1.isModIntegral_left (Rat.isModIntegral_one p)
    · have hj_lt : j < l := Finset.mem_range.mp hj
      have hvj := hval_αl j (by omega)
      have hterm_eq : (α + (p : ℚ) ^ r + (j : ℚ)) / (α + (j : ℚ)) - 1 =
          (p : ℚ) ^ r / (α + (j : ℚ)) := by
        have hne : α + (j : ℚ) ≠ 0 := by positivity
        field_simp [hne]; ring
      have hmod1 : Rat.QModEq (p ^ 1) ((α + (p : ℚ) ^ r + (j : ℚ)) / (α + (j : ℚ)) - 1) 0 := by
        rw [hterm_eq]
        refine qModEq_prime_pow_zero_of_le_padicValRat (Or.inr ?_)
        rw [padicValRat.div hpr0 (by positivity), padicValRat.pow (p : ℚ),
          padicValRat.self hp.out.one_lt]
        simp only [mul_one]; omega
      have hmod1' : Rat.QModEq p ((α + (p : ℚ) ^ r + (j : ℚ)) / (α + (j : ℚ)) - 1) 0 := by
        simpa only [pow_one] using hmod1
      have h1 := hmod1'.add (Rat.QModEq.refl p (1 : ℚ))
      simpa using h1
  have hA_int : Rat.IsModIntegral p
      (NumberTheory.ratPochhammer (α + (p : ℚ) ^ r) l / NumberTheory.ratPochhammer α l) :=
    hA_mod.isModIntegral_left (Rat.isModIntegral_one p)
  have hA3_mod : Rat.QModEq p
      ((NumberTheory.ratPochhammer (α + (p : ℚ) ^ r) l /
        NumberTheory.ratPochhammer α l) ^ 3) 1 := by
    simpa only [one_pow] using Rat.QModEq.pow hA_int hA_mod 3
  have hB_mod : Rat.QModEq p
      (NumberTheory.ratPochhammer (1 / 2 + α) l /
        NumberTheory.ratPochhammer (1 / 2 + α + (p : ℚ) ^ r) l) (C l) :=
    half_add_pochhammer_div_modEq hd hc1 hcd hs1 hsd hcs hp2 hps hr hnondeg hl'
  have hAB_mod : Rat.QModEq p
      ((NumberTheory.ratPochhammer (α + (p : ℚ) ^ r) l / NumberTheory.ratPochhammer α l) ^ 3 *
        (NumberTheory.ratPochhammer (1 / 2 + α) l /
          NumberTheory.ratPochhammer (1 / 2 + α + (p : ℚ) ^ r) l)) (C l) := by
    have hm := Rat.QModEq.mul (hA_int.pow 3) (hC_int l) hA3_mod hB_mod
    simpa only [one_mul] using hm
  have hAB_int : Rat.IsModIntegral p
      ((NumberTheory.ratPochhammer (α + (p : ℚ) ^ r) l / NumberTheory.ratPochhammer α l) ^ 3 *
        (NumberTheory.ratPochhammer (1 / 2 + α) l /
          NumberTheory.ratPochhammer (1 / 2 + α + (p : ℚ) ^ r) l)) :=
    hAB_mod.isModIntegral_left (hC_int l)
  have hp4_mod : Rat.QModEq (p ^ (r + 3))
      (P_front * ((p : ℚ) ^ (4 * r) / (α + (l : ℚ)) ^ 3) *
        ((NumberTheory.ratPochhammer (α + (p : ℚ) ^ r) l / NumberTheory.ratPochhammer α l) ^ 3 *
          (NumberTheory.ratPochhammer (1 / 2 + α) l /
            NumberTheory.ratPochhammer (1 / 2 + α + (p : ℚ) ^ r) l))) 0 := by
    have hdiv_mod : Rat.QModEq (p ^ (r + 3)) ((p : ℚ) ^ (4 * r) / (α + (l : ℚ)) ^ 3) 0 := by
      refine qModEq_prime_pow_zero_of_le_padicValRat (Or.inr ?_)
      rw [padicValRat.div (pow_ne_zero (4 * r) hp0) (pow_ne_zero 3 hαl_ne),
        padicValRat.pow (p : ℚ), padicValRat.pow (α + (l : ℚ)), padicValRat.self hp.out.one_lt]
      simp only [mul_one]; omega
    have hrest_int := isModIntegral_prime_pow_of_prime (hP_int.mul hAB_int) (r + 3)
    have hm := Rat.QModEq.mul_left hrest_int hdiv_mod
    rw [mul_zero] at hm
    exact hm.congr (by ring) rfl
  have h2_int : Rat.IsModIntegral p ((p : ℚ) ^ (2 * r - 2) / (α + (l : ℚ)) ^ 2) := by
    refine isModIntegral_of_nonneg_padicValRat (Or.inr ?_)
    rw [padicValRat.div (pow_ne_zero (2 * r - 2) hp0) (pow_ne_zero 2 hαl_ne),
      padicValRat.pow (p : ℚ), padicValRat.pow (α + (l : ℚ)), padicValRat.self hp.out.one_lt]
    simp only [mul_one]; omega
  have h1_mod : Rat.QModEq (p ^ 1)
      (2 * P_front * ((p : ℚ) ^ (2 * r - 2) / (α + (l : ℚ)) ^ 2) *
        ((NumberTheory.ratPochhammer (α + (p : ℚ) ^ r) l / NumberTheory.ratPochhammer α l) ^ 3 *
          (NumberTheory.ratPochhammer (1 / 2 + α) l /
            NumberTheory.ratPochhammer (1 / 2 + α + (p : ℚ) ^ r) l)))
      ((β ^ 3 / γ) * ((p : ℚ) ^ (2 * r - 2) / (α + (l : ℚ)) ^ 2) * C l) := by
    rw [pow_one]
    have hm1 := Rat.QModEq.mul h2P_int h2_int h2P_mod
      (Rat.QModEq.refl p ((p : ℚ) ^ (2 * r - 2) / (α + (l : ℚ)) ^ 2))
    exact Rat.QModEq.mul (h2P_int.mul h2_int) (hC_int l) hm1 hAB_mod
  have hscaled := h1_mod.mul_prime_pow_modulus (k := r + 2) le_rfl
  have hp3_mod : Rat.QModEq (p ^ (r + 3))
      (2 * P_front * ((p : ℚ) ^ (3 * r) / (α + (l : ℚ)) ^ 2) *
        ((NumberTheory.ratPochhammer (α + (p : ℚ) ^ r) l / NumberTheory.ratPochhammer α l) ^ 3 *
          (NumberTheory.ratPochhammer (1 / 2 + α) l /
            NumberTheory.ratPochhammer (1 / 2 + α + (p : ℚ) ^ r) l)))
      ((β ^ 3 / γ) * C l * ((p : ℚ) ^ (3 * r) / (α + (l : ℚ)) ^ 2)) := by
    refine hscaled.congr ?_ ?_
    · have hpow_eq : (p : ℚ) ^ (r + 2) * (p : ℚ) ^ (2 * r - 2) = (p : ℚ) ^ (3 * r) := by
        rw [← pow_add]; congr 1; omega
      linear_combination (2 * P_front *
        ((NumberTheory.ratPochhammer (α + (p : ℚ) ^ r) l / NumberTheory.ratPochhammer α l) ^ 3 *
          (NumberTheory.ratPochhammer (1 / 2 + α) l /
            NumberTheory.ratPochhammer (1 / 2 + α + (p : ℚ) ^ r) l)) /
        (α + (l : ℚ)) ^ 2) * hpow_eq
    · have hpow_eq : (p : ℚ) ^ (r + 2) * (p : ℚ) ^ (2 * r - 2) = (p : ℚ) ^ (3 * r) := by
        rw [← pow_add]; congr 1; omega
      linear_combination ((β ^ 3 / γ) * C l / (α + (l : ℚ)) ^ 2) * hpow_eq
  rw [hG_decomp]
  exact (hp3_mod.add hp4_mod).congr (by ring) (by ring)

/-- **Lemma 3.4**: under the conditions of Theorem 1.1, with $\alpha = c/d$ and
$a = \langle -\alpha \rangle_{p^r} = (-\mathrm{ofRat}\, p\, \alpha).\mathrm{appr}\, r$,
$$\sum_{l=0}^{a-1} G(\alpha + l, p^r) \equiv \frac{(\alpha^{*_r})^3}{(1/2 + \alpha)^{*_r}}
p^{r+2} H_{\alpha^{*_r} p - \alpha^{*_{r-1}}}^{(2)} \pmod{p^{r+3}}.$$ -/
theorem sum_wzG_prime_pow_modEq {c d s p r : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hp5 : 5 ≤ p) (hps : p ≡ s [MOD d]) (hr : 1 ≤ r)
    (hnondeg : ¬ Rat.QModEq p
      (dworkDashRatIter p r (1 / 2 + (c : ℚ) / (d : ℚ)) *
        (1 / 2 + dworkDashRatIter p r ((c : ℚ) / (d : ℚ)))) 0) :
    let α := (c : ℚ) / (d : ℚ)
    let a := (-PadicInt.ofRat p α).appr r
    Rat.QModEq (p ^ (r + 3))
      (∑ l ∈ Finset.range a, wzG (α + (l : ℚ)) (p ^ r))
      ((dworkDashRatIter p r α ^ 3 / dworkDashRatIter p r (1 / 2 + α)) * (p : ℚ) ^ (r + 2) *
        NumberTheory.quadraticHarmonic (dashShiftDiff c d s p r (r - 1))) := by
  intro α a
  have hsum1 := sum_wzG_prime_pow_modEq_aux hd hc1 hcd hs1 hsd hcs
    (by omega : p ≠ 2) hps hr hnondeg
  dsimp only at hsum1
  have hp2 : p ≠ 2 := by omega
  have hs_cop : Nat.Coprime s d := Nat.Coprime.coprime_mul_left hcs
  have hpd : Nat.Coprime p d := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hps, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hs_cop
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hprOdd : p ^ r % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hpOdd).pow)
  set β : ℚ := dworkDashRatIter p r α
  set γ : ℚ := dworkDashRatIter p r (1 / 2 + α)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_den : ¬ p ∣ α.den := by
    have hint : Rat.IsModIntegral p α :=
      (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega) hpd.symm
        (show α = ((c : ℤ) : ℚ) / (d : ℚ) by dsimp only [α]; push_cast; rfl)).1
    exact fun hd ↦ hp.out.not_dvd_one (hint.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  have hp_not_dvd_2d : ¬ p ∣ 2 * d := by
    intro hdvd
    rcases hp.out.dvd_mul.mp hdvd with h2 | hd_dvd
    · have : p ≤ 2 := Nat.le_of_dvd (by decide) h2; omega
    · exact hp.out.not_dvd_one (hpd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_dvd)
  have hhalf_den : ¬ p ∣ (1 / 2 + α).den := by
    have heq : 1 / 2 + α = ((d + 2 * c : ℕ) : ℚ) / ((2 * d : ℕ) : ℚ) := by
      dsimp only [α]; push_cast; field_simp [hd0]
    have hint : Rat.IsModIntegral p (1 / 2 + α) :=
      (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega)
        (hp.out.coprime_iff_not_dvd.mpr hp_not_dvd_2d).symm heq).1
    exact fun hd ↦ hp.out.not_dvd_one (hint.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  have hβ_int : Rat.IsModIntegral p β := dworkDashRatIter_isModIntegral hα_den r
  have hγ_int : Rat.IsModIntegral p γ := dworkDashRatIter_isModIntegral hhalf_den r
  have hβ_pos : 0 < β := dworkDashRatIter_alpha_pos hd hc1 hcd hs1 hsd hcs hps
  have hhalf2 : Rat.IsModIntegral p (1 / 2 : ℚ) := by
    have hcop2 : Nat.Coprime 2 p :=
      (hp.out.coprime_iff_not_dvd.mpr fun h2 ↦ by
        have : p ≤ 2 := Nat.le_of_dvd (by decide) h2; omega).symm
    exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega) hcop2
      (show (1 / 2 : ℚ) = ((1 : ℤ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num)).1
  have hγ_nz : ¬ Rat.QModEq p γ 0 := by
    intro hz
    have hm := Rat.QModEq.mul hγ_int (hhalf2.add hβ_int)
      hz (Rat.QModEq.refl p (1 / 2 + β))
    rw [zero_mul] at hm
    exact hnondeg hm
  have hnot_zero_halfβ : ¬ Rat.QModEq p (1 / 2 + β) 0 := by
    intro hz
    have hm := Rat.QModEq.mul_left hγ_int hz
    rw [mul_zero] at hm
    exact hnondeg hm
  have h2β1_inv_int : Rat.IsModIntegral p (1 / (2 * β + 1)) := by
    have hinv_half := isModIntegral_inv_of_not_qModEq_zero (hhalf2.add hβ_int) hnot_zero_halfβ
    have heq : 1 / (2 * β + 1) = (1 / 2 : ℚ) * (1 / (1 / 2 + β)) := by
      have h1 : 1 / 2 + β ≠ 0 := by positivity
      have h2 : 2 * β + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    rw [heq]
    exact hhalf2.mul hinv_half
  have hγ_inv_int : Rat.IsModIntegral p (1 / γ) :=
    isModIntegral_inv_of_not_qModEq_zero hγ_int hγ_nz
  have hβ3_γ_int : Rat.IsModIntegral p (β ^ 3 / γ) := by
    rw [div_eq_mul_one_div]
    exact (hβ_int.pow 3).mul hγ_inv_int
  have hharm_red1 : Rat.QModEq (p ^ (r + 3))
      ((β ^ 3 / γ) * (p : ℚ) ^ r *
        ((p : ℚ) ^ (2 * r) * ∑ l ∈ Finset.Icc 1 a, (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2))
      ((β ^ 3 / γ) * (p : ℚ) ^ (r + 2) *
        NumberTheory.quadraticHarmonic (dashShiftDiff c d s p r (r - 1))) := by
    have h1 := (harmonic_dash_reduce_one hd hc1 hcd hs1 hsd hcs hp5 hps hr).mul_prime_pow_modulus
      (k := r) (m := 3) (by omega)
    have hc := isModIntegral_prime_pow_of_prime hβ3_γ_int (r + 3)
    have hm := Rat.QModEq.mul_left hc h1
    refine hm.congr (by ring) ?_
    have hpow_eq : (p : ℚ) ^ r * (p : ℚ) ^ 2 = (p : ℚ) ^ (r + 2) := by rw [← pow_add]
    linear_combination (β ^ 3 / γ) *
      NumberTheory.quadraticHarmonic (dashShiftDiff c d s p r (r - 1)) * hpow_eq
  have hreindex_all : ∑ l ∈ Finset.range a, ((p : ℚ) ^ (3 * r) / (α + (l : ℚ)) ^ 2) =
      (p : ℚ) ^ r * ((p : ℚ) ^ (2 * r) *
        ∑ l ∈ Finset.Icc 1 a, (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_nbij (fun l ↦ a - l) ?_ ?_ ?_ ?_).symm
    · intro l hl
      simp only [Finset.mem_Icc] at hl
      exact Finset.mem_range.mpr (by omega)
    · intro l₁ hl₁ l₂ hl₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hl₁ hl₂
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨a - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro l hl
      simp only [Finset.mem_Icc] at hl
      have hsub : ((a - l : ℕ) : ℚ) = (a : ℚ) - (l : ℚ) := Nat.cast_sub hl.2
      rw [hsub]
      have hpow_eq : (p : ℚ) ^ r * (p : ℚ) ^ (2 * r) = (p : ℚ) ^ (3 * r) := by
        rw [← pow_add]; congr 1; omega
      have hadd_eq : α + ((a : ℚ) - (l : ℚ)) = α + (a : ℚ) - (l : ℚ) := by ring
      rw [hadd_eq, div_eq_mul_one_div, ← mul_assoc, hpow_eq]
      ring
  refine hsum1.trans ?_
  by_cases hcase : a < (p ^ r + 1) / 2
  · have hsum_eq : ∑ l ∈ Finset.range a,
        ((β ^ 3 / γ) *
          (if a < (p ^ r + 1) / 2 ∨ l < a - (p ^ r - 1) / 2 then 1
           else (2 * β - 1) / (2 * β + 1)) *
          ((p : ℚ) ^ (3 * r) / (α + (l : ℚ)) ^ 2)) =
        (β ^ 3 / γ) * ∑ l ∈ Finset.range a, ((p : ℚ) ^ (3 * r) / (α + (l : ℚ)) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [hcase, true_or, ↓reduceIte]
      ring
    rw [hsum_eq, hreindex_all, ← mul_assoc]
    exact hharm_red1
  · push Not at hcase
    set m := a - (p ^ r - 1) / 2
    have hm_le_a : m ≤ a := Nat.sub_le _ _
    have hsplit_range : Finset.range a = Finset.range m ∪ Finset.Ico m a := by
      ext l
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj_range : Disjoint (Finset.range m) (Finset.Ico m a) := by
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      simp only [Finset.mem_range, Finset.mem_Ico] at hl1 hl2
      omega
    rw [hsplit_range, Finset.sum_union hdisj_range]
    have hhead_eq : ∑ l ∈ Finset.range m,
        ((β ^ 3 / γ) *
          (if a < (p ^ r + 1) / 2 ∨ l < a - (p ^ r - 1) / 2 then 1
           else (2 * β - 1) / (2 * β + 1)) *
          ((p : ℚ) ^ (3 * r) / (α + (l : ℚ)) ^ 2)) =
        (β ^ 3 / γ) * (p : ℚ) ^ r * ((p : ℚ) ^ (2 * r) *
          ∑ l ∈ Finset.Icc ((p ^ r + 1) / 2) a, (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine (Finset.sum_nbij (fun l ↦ a - l) ?_ ?_ ?_ ?_).symm
      · intro l hl
        simp only [Finset.mem_Icc] at hl
        exact Finset.mem_range.mpr (by omega)
      · intro l₁ hl₁ l₂ hl₂ h
        simp only [Finset.mem_coe, Finset.mem_Icc] at hl₁ hl₂
        dsimp only at h
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨a - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro l hl
        simp only [Finset.mem_Icc] at hl
        have hj_lt : a - l < a - (p ^ r - 1) / 2 := by omega
        have hsub_cast : ((a - l : ℕ) : ℚ) = (a : ℚ) - (l : ℚ) := Nat.cast_sub hl.2
        simp only [hj_lt, or_true, ↓reduceIte, mul_one, hsub_cast]
        have hpow_eq : (p : ℚ) ^ r * (p : ℚ) ^ (2 * r) = (p : ℚ) ^ (3 * r) := by
          rw [← pow_add]; congr 1; omega
        have hadd_eq : α + ((a : ℚ) - (l : ℚ)) = α + (a : ℚ) - (l : ℚ) := by ring
        rw [hadd_eq]
        calc (β ^ 3 / γ) * (p : ℚ) ^ r * ((p : ℚ) ^ (2 * r) * (1 / (α + (a : ℚ) - (l : ℚ)) ^ 2))
            = (β ^ 3 / γ) * ((p : ℚ) ^ r * (p : ℚ) ^ (2 * r)) *
                (1 / (α + (a : ℚ) - (l : ℚ)) ^ 2) := by ring
          _ = (β ^ 3 / γ) * ((p : ℚ) ^ (3 * r) / (α + (a : ℚ) - (l : ℚ)) ^ 2) := by
                rw [hpow_eq]; ring
    have htail_eq : ∑ l ∈ Finset.Ico m a,
        ((β ^ 3 / γ) *
          (if a < (p ^ r + 1) / 2 ∨ l < a - (p ^ r - 1) / 2 then 1
           else (2 * β - 1) / (2 * β + 1)) *
          ((p : ℚ) ^ (3 * r) / (α + (l : ℚ)) ^ 2)) =
        (β ^ 3 / γ) * ((2 * β - 1) / (2 * β + 1)) * (p : ℚ) ^ r * ((p : ℚ) ^ (2 * r) *
          ∑ l ∈ Finset.Icc 1 ((p ^ r - 1) / 2), (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine (Finset.sum_nbij (fun l ↦ a - l) ?_ ?_ ?_ ?_).symm
      · intro l hl
        simp only [Finset.mem_Icc] at hl
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro l₁ hl₁ l₂ hl₂ h
        simp only [Finset.mem_coe, Finset.mem_Icc] at hl₁ hl₂
        dsimp only at h
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj
        exact ⟨a - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro l hl
        simp only [Finset.mem_Icc] at hl
        have hj_not : ¬ (a < (p ^ r + 1) / 2 ∨ a - l < a - (p ^ r - 1) / 2) := by omega
        have hsub_cast : ((a - l : ℕ) : ℚ) = (a : ℚ) - (l : ℚ) :=
          Nat.cast_sub (by omega : l ≤ a)
        simp only [hj_not, ↓reduceIte, hsub_cast]
        have hpow_eq : (p : ℚ) ^ r * (p : ℚ) ^ (2 * r) = (p : ℚ) ^ (3 * r) := by
          rw [← pow_add]; congr 1; omega
        have hadd_eq : α + ((a : ℚ) - (l : ℚ)) = α + (a : ℚ) - (l : ℚ) := by ring
        rw [hadd_eq]
        calc (β ^ 3 / γ) * ((2 * β - 1) / (2 * β + 1)) * (p : ℚ) ^ r *
              ((p : ℚ) ^ (2 * r) * (1 / (α + (a : ℚ) - (l : ℚ)) ^ 2))
            = (β ^ 3 / γ) * ((2 * β - 1) / (2 * β + 1)) *
                ((p : ℚ) ^ r * (p : ℚ) ^ (2 * r)) * (1 / (α + (a : ℚ) - (l : ℚ)) ^ 2) := by ring
          _ = (β ^ 3 / γ) * ((2 * β - 1) / (2 * β + 1)) *
                ((p : ℚ) ^ (3 * r) / (α + (a : ℚ) - (l : ℚ)) ^ 2) := by
                rw [hpow_eq]; ring
    have hIcc_split : Finset.Icc 1 a =
        Finset.Icc 1 ((p ^ r - 1) / 2) ∪ Finset.Icc ((p ^ r + 1) / 2) a := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hIcc_disj : Disjoint (Finset.Icc 1 ((p ^ r - 1) / 2))
        (Finset.Icc ((p ^ r + 1) / 2) a) := by
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      simp only [Finset.mem_Icc] at hl1 hl2
      omega
    have hsum_split : ∑ l ∈ Finset.Icc ((p ^ r + 1) / 2) a, (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2 =
        (∑ l ∈ Finset.Icc 1 a, (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2) -
          ∑ l ∈ Finset.Icc 1 ((p ^ r - 1) / 2), (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2 := by
      rw [hIcc_split, Finset.sum_union hIcc_disj]
      ring
    have hcomb_eq : (β ^ 3 / γ) * (p : ℚ) ^ r * ((p : ℚ) ^ (2 * r) *
          ∑ l ∈ Finset.Icc ((p ^ r + 1) / 2) a, (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2) +
        (β ^ 3 / γ) * ((2 * β - 1) / (2 * β + 1)) * (p : ℚ) ^ r * ((p : ℚ) ^ (2 * r) *
          ∑ l ∈ Finset.Icc 1 ((p ^ r - 1) / 2), (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2) =
        (β ^ 3 / γ) * (p : ℚ) ^ r * ((p : ℚ) ^ (2 * r) *
          ∑ l ∈ Finset.Icc 1 a, (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2) -
        (β ^ 3 / γ) * (2 * (1 / (2 * β + 1))) * (p : ℚ) ^ r * ((p : ℚ) ^ (2 * r) *
          ∑ l ∈ Finset.Icc 1 ((p ^ r - 1) / 2), (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2) := by
      rw [hsum_split]
      have hdiff_c : 1 - (2 * β - 1) / (2 * β + 1) = 2 * (1 / (2 * β + 1)) := by
        have hne : 2 * β + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      linear_combination -(β ^ 3 / γ) * (p : ℚ) ^ r * ((p : ℚ) ^ (2 * r) *
        ∑ l ∈ Finset.Icc 1 ((p ^ r - 1) / 2), (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2) * hdiff_c
    have hharm2_zero : Rat.QModEq (p ^ (r + 3))
        ((β ^ 3 / γ) * (2 * (1 / (2 * β + 1))) * (p : ℚ) ^ r * ((p : ℚ) ^ (2 * r) *
          ∑ l ∈ Finset.Icc 1 ((p ^ r - 1) / 2), (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2)) 0 := by
      have h1 := (harmonic_dash_reduce_two hd hc1 hcd hs1 hsd hcs hp5 hps hr).mul_prime_pow_modulus
        (k := r) (m := 3) (by omega)
      have hc := isModIntegral_prime_pow_of_prime
        (hβ3_γ_int.mul ((Rat.isModIntegral_natCast p 2).mul h2β1_inv_int)) (r + 3)
      have hm := Rat.QModEq.mul_left hc h1
      rw [mul_zero, mul_zero] at hm
      exact hm.congr (by ring) rfl
    rw [hhead_eq, htail_eq, hcomb_eq]
    have hsub := hharm_red1.sub hharm2_zero
    simpa only [sub_zero] using hsub

/-- **Theorem 1.1**: let $c, d, s \in \mathbb{Z}^+$ with $d \ge 2$,
$1 \le c, s \le d$, and $\gcd(cs, d) = 1$, and let $p \ge 5$ be a prime with $p \equiv s \pmod d$.
Then for any $r \in \mathbb{Z}^+$ with
$(1/2 + \alpha)^{*_r}(1/2 + \alpha^{*_r}) \not\equiv 0 \pmod p$ ($\alpha = c/d$),
$$\sum_{k=0}^{p^r - 1} (2k + \alpha)
\frac{(\alpha)_k^3 (\frac{1}{2})_k}{(1)_k^3 (\frac{1}{2} + \alpha)_k}
\equiv \alpha^{*_r} p^r - \frac{(\alpha^{*_r})^3}{(\frac{1}{2} + \alpha)^{*_r}}
p^{r+2} H_{\alpha^{*_r} p - \alpha^{*_{r-1}}}^{(2)} \pmod{p^{r+3}}.$$ -/
theorem sum_wzF_modEq {c d s p r : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hp5 : 5 ≤ p) (hps : p ≡ s [MOD d]) (hr : 1 ≤ r)
    (hnondeg : ¬ Rat.QModEq p
      (dworkDashRatIter p r (1 / 2 + (c : ℚ) / (d : ℚ)) *
        (1 / 2 + dworkDashRatIter p r ((c : ℚ) / (d : ℚ)))) 0) :
    let α := (c : ℚ) / (d : ℚ)
    Rat.QModEq (p ^ (r + 3))
      (∑ k ∈ Finset.range (p ^ r), wzF α k)
      (dworkDashRatIter p r α * (p : ℚ) ^ r -
        (dworkDashRatIter p r α ^ 3 / dworkDashRatIter p r (1 / 2 + α)) * (p : ℚ) ^ (r + 2) *
          NumberTheory.quadraticHarmonic (dashShiftDiff c d s p r (r - 1))) := by
  intro α
  set a := (-PadicInt.ofRat p α).appr r
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hp0 : (p : ℚ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hα_a : α + (a : ℚ) = dworkDashRatIter p r α * (p : ℚ) ^ r := by
    have h := dworkDashRatIter_eq_add_appr_div_pow (p := p) hd hc1 hcd hs1 hsd hcs hps hr
    have hmul := congrArg (· * (p : ℚ) ^ r) h
    dsimp only [α, a] at hmul ⊢
    rw [div_mul_cancel₀ _ hp0] at hmul
    exact hmul.symm
  have htele : (∑ k ∈ Finset.range (p ^ r), wzF α k) =
      (∑ k ∈ Finset.range (p ^ r), wzF (dworkDashRatIter p r α * (p : ℚ) ^ r) k) -
        ∑ l ∈ Finset.range a, wzG (α + (l : ℚ)) (p ^ r) := by
    have hwz : ∑ l ∈ Finset.range a, ∑ k ∈ Finset.range (p ^ r),
          (wzF (α + (l : ℚ) + 1) k - wzF (α + (l : ℚ)) k) =
        ∑ l ∈ Finset.range a, ∑ k ∈ Finset.range (p ^ r),
          (wzG (α + (l : ℚ)) (k + 1) - wzG (α + (l : ℚ)) k) := by
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      refine wzF_sub_eq_wzG_sub (by positivity) (fun n ↦ by positivity) k
    have hlhs : ∑ l ∈ Finset.range a, ∑ k ∈ Finset.range (p ^ r),
          (wzF (α + (l : ℚ) + 1) k - wzF (α + (l : ℚ)) k) =
        (∑ k ∈ Finset.range (p ^ r), wzF (dworkDashRatIter p r α * (p : ℚ) ^ r) k) -
          ∑ k ∈ Finset.range (p ^ r), wzF α k := by
      rw [Finset.sum_comm]
      have hinner : ∀ k ∈ Finset.range (p ^ r),
          ∑ l ∈ Finset.range a, (wzF (α + (l : ℚ) + 1) k - wzF (α + (l : ℚ)) k) =
            wzF (dworkDashRatIter p r α * (p : ℚ) ^ r) k - wzF α k := by
        intro k _
        have ht := Finset.sum_range_sub (fun l ↦ wzF (α + (l : ℚ)) k) a
        simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero] at ht
        rw [ht, hα_a]
      rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
    have hrhs : ∑ l ∈ Finset.range a, ∑ k ∈ Finset.range (p ^ r),
          (wzG (α + (l : ℚ)) (k + 1) - wzG (α + (l : ℚ)) k) =
        ∑ l ∈ Finset.range a, wzG (α + (l : ℚ)) (p ^ r) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_range_sub (fun k ↦ wzG (α + (l : ℚ)) k) (p ^ r), wzG_zero, sub_zero]
    rw [hlhs, hrhs] at hwz
    linarith
  rw [htele]
  exact (sum_wzF_dworkDash_mul_prime_pow_modEq hd hc1 hcd hs1 hsd hcs hp5 hps hr hnondeg).sub
    (sum_wzG_prime_pow_modEq hd hc1 hcd hs1 hsd hcs hp5 hps hr hnondeg)

end Papers.arxiv_2602_13001
