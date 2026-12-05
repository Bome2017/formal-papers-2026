module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cohomology of Trivial Linear Cycle Sets", arXiv:2606.05520 (v1),
   https://arxiv.org/abs/2606.05520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05520.EndomorphismReduction

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Large-Modulus Prime-Power Cohomology: Odd-Prime Case $q < \eta$ (Subcases 1–3)

Formalizes the Case-a shear simplification (`eq2'`–`eq5'`) and Subcases 1–3 of Theorem
`\label{prop 4.10'}` Third Case ($p$ odd, $\eta < r$, $q < \eta$), together with the
corresponding $H^2_{\blackdiamond,\Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})$ group
structures from Subsection 2.2 of `arXiv:2606.05520v1`, under standard Lean axioms.

## Main declarations

- Shear setup (`eq2'`–`eq5'`, L1247–1294; Remark L1494–1495): `shearCoeffA`, `shearCoeffA_cast`,
  `isUnit_of_pow_eta_mul_kDoublePrimeUnit_eq`, `remark_r_lt_two_mul_eta`,
  `normElem_add_weighted_sum_eq_pow_eta`, `tildeT1A_eq_subsec22_lt`, `tildeT2A_eq_subsec22_lt`,
  `tildeSA_eq_subsec22_lt`, `tildeT1A_eq_subsec22_lt_factored`, `tildeT2A_eq_subsec22_lt_factored`,
  `tildeT1A_sub_tildeT2A_eq_subsec22_lt`, `mem_range_tildeSA_subsec22_lt_iff`,
  `range_tildeSA_subsec22_lt_eq`, `natCard_range_tildeSA_subsec22_lt`,
  `pow_nsmul_mk_eq_zero_iff_subsec22_lt`, `addOrderOf_mk_eq_prime_pow_subsec22_lt`,
  `mem_ker_tildeA_subsec22_lt_iff_t1`, `mem_ker_tildeA_subsec22_lt_iff_t2`,
  `range_tildeSA_le_ker_tildeA_subsec22_lt`, `natCard_quotient_tildeA_subsec22_lt`.
- Subcase 1 ($q = q' = \beta$, L1067–1070, L1531–1534): `paramSet22_lt_eq`,
  `theorem_prop_4_10_prime_lt_eq`, `h2ModelZp_lt_eq_equiv`.
- Subcase 2 ($q = q' < \beta$, L1072–1075, L1536–1539): `paramSet22_lt_lt`,
  `theorem_prop_4_10_prime_lt_lt`, `h2ModelZp_lt_lt_equiv`.
- Subcase 3 ($q' = \beta < q$, L1077–1080, L1570–1573): `paramSet22_lt_q'_eq_β`,
  `theorem_prop_4_10_prime_lt_q'_eq_β`, `h2ModelZp_lt_q'_eq_β_equiv`,
  `isEmpty_h2ModelZp_lt_q'_eq_β_paper_formula`, `counterexample_h2ModelZp_lt_q'_eq_β`.

## Formalization Notes

In `cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex` (`arXiv:2606.05520v1`), L1570–1573
(proof L1609–1633), for $p$ odd, $\eta < r$, $q < \eta$, $q' = \beta < q$, the stated structure
$\mathbb{Z}_{p^{\max(\beta, q - r + \eta)}} \oplus
\mathbb{Z}_{p^{\beta + q - r + \eta - \max(\beta, q - r + \eta)}}$ is false in every instance
(L1611 factors $p^{r - \beta} z_1 - p^{r - q}\kappa z_2$ as $p^{r - \beta}(z_1 - p^{q - \beta}
\kappa z_2)$ despite $r - q < r - \beta$). The sharp structure is
$H^2 \simeq_+ \mathbb{Z}_{p^q} \times \mathbb{Z}_{p^{\beta + \eta - r}}$
(`h2ModelZp_lt_q'_eq_β_equiv`), universally disproving the stated formula
(`isEmpty_h2ModelZp_lt_q'_eq_β_paper_formula`) with concrete witness $(3, 5, 6, 55, 27)$
(`counterexample_h2ModelZp_lt_q'_eq_β`).
-/

public section

namespace Papers.arxiv_2606_05520

/-! ### Private prime-power arithmetic and quotient helpers -/

private lemma subsec22Regime_of_odd_lt {p η r : ℕ} (hodd : Odd p) (hηr : η < r) :
    IsSubsec22Regime p η r :=
  isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩

private lemma three_le_of_prime_odd {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have h2 : 2 ≤ p := hp.two_le
  have hne2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hodd; omega
  omega

private lemma add_two_le_pow_of_three_le {p t : ℕ} (hp3 : 3 ≤ p) (ht : 1 ≤ t) :
    t + 2 ≤ p ^ t := by
  induction t with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp; omega
    · have ih' := ih hk
      calc k + 1 + 2 ≤ 3 * (k + 2) := by omega
        _ ≤ p * p ^ k := Nat.mul_le_mul hp3 ih'
        _ = p ^ (k + 1) := by rw [pow_succ']

private lemma pow_choose_mul_pow_eq_zero {p η r β s l : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hηr : η < r) (hs : s = 1 ∨ s = 2) (hβ : s = 1 ∨ r ≤ β + η) (hl1 : 1 ≤ l) :
    ((p : ZMod (p ^ r)) ^ β * (Nat.choose (p ^ η) (l + s) : ZMod (p ^ r)) *
      ((p : ZMod (p ^ r)) ^ (r - η)) ^ l) = 0 := by
  by_cases hgt : p ^ η < l + s
  · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, zero_mul]
  · push Not at hgt
    have hp3 : 3 ≤ p := three_le_of_prime_odd hp hodd
    set t := (l + s).factorization p
    have hpt_le : p ^ t ≤ l + s := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (l + s) p)
    have ht_le_η : t ≤ η := by
      by_contra hgt'; have := Nat.pow_lt_pow_right hp.one_lt (by omega : η < t); omega
    have hnot_succ : ¬ p ^ (t + 1) ∣ l + s := by
      rw [hp.pow_dvd_iff_le_factorization (by omega)]; omega
    obtain ⟨m, hm⟩ := Nat.pow_sub_dvd_choose hp (by omega) (dvd_refl (p ^ η)) hnot_succ
    have htl : (s = 1 ∧ t + 1 ≤ l) ∨ (s = 2 ∧ t ≤ l) := by
      rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
      · rcases hs with rfl | rfl <;> [left; right] <;> omega
      · have := add_two_le_pow_of_three_le hp3 ht_pos
        rcases hs with rfl | rfl <;> [left; right] <;> omega
    have hexp : r ≤ β + (η - t) + (r - η) * l := by
      have h1 : l - 1 ≤ (r - η) * (l - 1) := Nat.le_mul_of_pos_left (l - 1) (by omega)
      have h2 : (r - η) * l = (r - η) + (r - η) * (l - 1) := by
        calc (r - η) * l = (r - η) * (1 + (l - 1)) := by congr 1; omega
          _ = (r - η) + (r - η) * (l - 1) := by rw [mul_add, mul_one]
      rcases htl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [omega; rcases hβ with h | h <;> omega]
    have hdvd : p ^ r ∣ p ^ β * Nat.choose (p ^ η) (l + s) * (p ^ (r - η)) ^ l := by
      rw [hm, ← pow_mul]
      refine dvd_trans (Nat.pow_dvd_pow p hexp) ⟨m, by rw [pow_add, pow_add]; ring⟩
    simpa [Nat.cast_mul, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff (p ^ β * Nat.choose (p ^ η) (l + s) * (p ^ (r - η)) ^ l)
        (p ^ r)).mpr hdvd

private lemma mul_eq_zero_iff_sub_pVal_le {p r : ℕ} (hp : p.Prime) (w z : ZMod (p ^ r)) :
    w * z = 0 ↔ r - ZMod.pVal p r w ≤ ZMod.pVal p r z := by
  have hw : ZMod.pVal p r w ≤ r := ZMod.pVal_le hp w
  rw [← ZMod.pVal_eq_r_iff hp, ZMod.pVal_mul_eq_min hp]
  omega

private lemma eq_of_le_pVal_natCast_sub {p r k z w : ℕ} (hp : p.Prime) (hk : k ≤ r)
    (hz : z < p ^ k) (hw : w < p ^ k)
    (hpv : k ≤ ZMod.pVal p r ((z : ZMod (p ^ r)) - (w : ZMod (p ^ r)))) : z = w := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hcast : ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))
      ((z : ZMod (p ^ r)) - (w : ZMod (p ^ r))) = 0 :=
    (ZMod.castHom_eq_zero_iff_le_pVal hp hk _).mpr hpv
  rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at hcast
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hz, ZMod.val_natCast_of_lt hw] at hval

private lemma pow_sub_mul_eq_pow_sub_mul_mod {p r k : ℕ} (hp : p.Prime) (hk : k ≤ r)
    (w : ZMod (p ^ r)) :
    (p : ZMod (p ^ r)) ^ (r - k) * w =
      (p : ZMod (p ^ r)) ^ (r - k) * ((w.val % p ^ k : ℕ) : ZMod (p ^ r)) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hdiv : w.val = p ^ k * (w.val / p ^ k) + w.val % p ^ k := (Nat.div_add_mod _ _).symm
  have hw : w = (p : ZMod (p ^ r)) ^ k * ((w.val / p ^ k : ℕ) : ZMod (p ^ r)) +
      ((w.val % p ^ k : ℕ) : ZMod (p ^ r)) := by
    calc w = (w.val : ZMod (p ^ r)) := (ZMod.natCast_zmod_val w).symm
      _ = ((p ^ k * (w.val / p ^ k) + w.val % p ^ k : ℕ) : ZMod (p ^ r)) := by rw [← hdiv]
      _ = _ := by simp [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  have hpr0 : (p : ZMod (p ^ r)) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  conv_lhs => rw [hw]
  rw [mul_add, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk, hpr0, zero_mul, zero_add]

private lemma phiA_image_diag_eq {p r k₁ k₂ m₂ : ℕ} (hp : p.Prime) (hk₁ : k₁ ≤ r) (c : ℤ)
    (κ : ZMod (p ^ r))
    (hcp : (c : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ k₂ = (p : ZMod (p ^ r)) ^ (r - k₁) * κ) :
    PhiA (ZMod (p ^ r)) c ''
      { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ k₁ ∧ z₂ < p ^ m₂ ∧
        x = ((p : ZMod (p ^ r)) ^ (r - k₁) * (z₁ : ZMod (p ^ r)),
          (p : ZMod (p ^ r)) ^ k₂ * (z₂ : ZMod (p ^ r))) } =
      { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ k₁ ∧ z₂ < p ^ m₂ ∧
        x = ((p : ZMod (p ^ r)) ^ (r - k₁) * (z₁ : ZMod (p ^ r)),
          (p : ZMod (p ^ r)) ^ k₂ * (z₂ : ZMod (p ^ r))) } := by
  ext ⟨u, v⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, PhiA_apply, zsmul_eq_mul]
  constructor
  · rintro ⟨_, ⟨z₁, z₂, hz₁, hz₂, rfl⟩, huv⟩
    obtain ⟨hu, hv⟩ := Prod.mk.inj huv
    set w : ZMod (p ^ r) := (z₁ : ZMod (p ^ r)) + κ * (z₂ : ZMod (p ^ r))
    refine ⟨w.val % p ^ k₁, z₂, Nat.mod_lt _ (pow_pos hp.pos _), hz₂, ?_⟩
    ext
    · rw [← hu, ← mul_assoc, hcp, mul_assoc, ← mul_add, pow_sub_mul_eq_pow_sub_mul_mod hp hk₁ w]
    · exact hv.symm
  · rintro ⟨z₁, z₂, hz₁, hz₂, huv⟩
    obtain ⟨hu, hv⟩ := Prod.mk.inj huv
    set w : ZMod (p ^ r) := (z₁ : ZMod (p ^ r)) - κ * (z₂ : ZMod (p ^ r))
    refine ⟨((p : ZMod (p ^ r)) ^ (r - k₁) * ((w.val % p ^ k₁ : ℕ) : ZMod (p ^ r)),
        (p : ZMod (p ^ r)) ^ k₂ * (z₂ : ZMod (p ^ r))),
      ⟨w.val % p ^ k₁, z₂, Nat.mod_lt _ (pow_pos hp.pos _), hz₂, rfl⟩, ?_⟩
    ext
    · rw [← pow_sub_mul_eq_pow_sub_mul_mod hp hk₁ w, ← mul_assoc, hcp, hu]
      dsimp [w]; ring
    · exact hv.symm

private def zmodAddEquivOfEq {n m : ℕ} (h : n = m) : ZMod n ≃+ ZMod m :=
  h ▸ AddEquiv.refl (ZMod n)

private noncomputable def prodQuotientDirectSumEquiv {p r k₁ k₂ q : ℕ} (hp : p.Prime)
    {K L : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r))} (hk₁ : k₁ ≤ r) (hk₂ : k₂ ≤ q) (hq : q ≤ r)
    (hK : K = (AddSubgroup.zmultiples ((p ^ k₁ : ℕ) : ZMod (p ^ r))).prod
      (AddSubgroup.zmultiples ((p ^ k₂ : ℕ) : ZMod (p ^ r))))
    (hL : L = (⊥ : AddSubgroup (ZMod (p ^ r))).prod
      (AddSubgroup.zmultiples ((p ^ q : ℕ) : ZMod (p ^ r)))) :
    ↥K ⧸ L.comap K.subtype ≃+ ZMod (p ^ (r - k₁)) × ZMod (p ^ (q - k₂)) := by
  set I₁ := AddSubgroup.zmultiples ((p ^ k₁ : ℕ) : ZMod (p ^ r))
  set I₂ := AddSubgroup.zmultiples ((p ^ k₂ : ℕ) : ZMod (p ^ r))
  have hsub : q - k₂ ≤ r - k₂ := by omega
  have h1 : ∀ x : ↥K, x.1.1 ∈ I₁ := fun ⟨_, hv⟩ ↦ (AddSubgroup.mem_prod.mp (hK ▸ hv)).1
  have h2 : ∀ x : ↥K, x.1.2 ∈ I₂ := fun ⟨_, hv⟩ ↦ (AddSubgroup.mem_prod.mp (hK ▸ hv)).2
  let e1 : ↥I₁ ≃+ ZMod (p ^ (r - k₁)) :=
    (ZMod.zmultiplesPowAddEquiv (p := p) (r := r) (k := k₁) hp).trans
      (zmodAddEquivOfEq (congrArg (p ^ ·) (by rw [min_eq_left hk₁])))
  let e2 : ↥I₂ ≃+ ZMod (p ^ (r - k₂)) :=
    (ZMod.zmultiplesPowAddEquiv (p := p) (r := r) (k := k₂) hp).trans
      (zmodAddEquivOfEq (congrArg (p ^ ·) (by rw [min_eq_left (le_trans hk₂ hq)])))
  let π := (ZMod.castHom (pow_dvd_pow p hsub) (ZMod (p ^ (q - k₂)))).toAddMonoidHom
  let φ : ↥K →+ ZMod (p ^ (r - k₁)) × ZMod (p ^ (q - k₂)) :=
    AddMonoidHom.mk' (fun x ↦ (e1 ⟨x.1.1, h1 x⟩, π (e2 ⟨x.1.2, h2 x⟩))) fun a b ↦
      Prod.ext (map_add e1 ⟨a.1.1, h1 a⟩ ⟨b.1.1, h1 b⟩)
        (map_add (π.comp e2.toAddMonoidHom) ⟨a.1.2, h2 a⟩ ⟨b.1.2, h2 b⟩)
  have hsurj : Function.Surjective φ := fun ⟨a₁, a₂⟩ ↦ by
    obtain ⟨b₂, rfl⟩ := ZMod.castHom_surjective (pow_dvd_pow p hsub) a₂
    exact ⟨⟨((e1.symm a₁).1, (e2.symm b₂).1), by
      rw [hK, AddSubgroup.mem_prod]; exact ⟨(e1.symm a₁).2, (e2.symm b₂).2⟩⟩,
      by ext <;> simp [φ, π]⟩
  have hker : φ.ker = L.comap K.subtype := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, AddSubgroup.coe_subtype, hL,
      AddSubgroup.mem_prod, AddSubgroup.mem_bot, ZMod.mem_zmultiples_pow_iff_le_pVal hp hq]
    change (e1 ⟨x.1.1, h1 x⟩, π (e2 ⟨x.1.2, h2 x⟩)) = (0, 0) ↔ x.1.1 = 0 ∧ q ≤ ZMod.pVal p r x.1.2
    rw [Prod.mk.injEq, map_eq_zero_iff e1 e1.injective, ← Subtype.coe_inj, AddSubgroup.coe_zero]
    refine and_congr_right fun _ ↦ ?_
    change ZMod.castHom (pow_dvd_pow p hsub) (ZMod (p ^ (q - k₂))) (e2 ⟨x.1.2, h2 x⟩) = 0 ↔ _
    rw [ZMod.castHom_eq_zero_iff_le_pVal hp hsub, ← ZMod.pow_mul_eq_zero_iff_le_pVal hp hsub,
      ← nsmul_eq_mul, show r - k₂ - (q - k₂) = r - q by omega, ← map_nsmul,
      map_eq_zero_iff e2 e2.injective, ← Subtype.coe_inj, AddSubgroup.coe_nsmul,
      AddSubgroup.coe_zero, nsmul_eq_mul, ZMod.pow_mul_eq_zero_iff_le_pVal hp hq]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

private lemma eq_of_pow_mul_natCast_eq {p r k z w : ℕ} (hp : p.Prime) (hk : k ≤ r)
    (hz : z < p ^ (r - k)) (hw : w < p ^ (r - k))
    (h : (p : ZMod (p ^ r)) ^ k * (z : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ k * (w : ZMod (p ^ r))) : z = w := by
  have hpv := (mul_eq_zero_iff_sub_pVal_le hp ((p : ZMod (p ^ r)) ^ k)
    ((z : ZMod (p ^ r)) - (w : ZMod (p ^ r)))).mp (by rw [mul_sub, sub_eq_zero]; exact h)
  rw [ZMod.pVal_pow hp] at hpv
  exact eq_of_le_pVal_natCast_sub hp (Nat.sub_le r k) hz hw (by omega)

private lemma eq_of_le_pVal_pow_mul_natCast_sub {p r k q z w : ℕ} (hp : p.Prime) (hkq : k ≤ q)
    (hq : q ≤ r) (hz : z < p ^ (q - k)) (hw : w < p ^ (q - k))
    (h : q ≤ ZMod.pVal p r ((p : ZMod (p ^ r)) ^ k * (z : ZMod (p ^ r)) -
      (p : ZMod (p ^ r)) ^ k * (w : ZMod (p ^ r)))) : z = w := by
  rw [← mul_sub, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp] at h
  exact eq_of_le_pVal_natCast_sub (r := r) hp (by omega) hz hw (by omega)

private lemma isCompleteCosetRepSet_prod_zmultiples {p r k₁ k₂ q : ℕ} (hp : p.Prime)
    {K L : AddSubgroup (ZMod (p ^ r) × ZMod (p ^ r))} (hk₁ : k₁ ≤ r) (hk₂ : k₂ ≤ q) (hq : q ≤ r)
    (hK : K = (AddSubgroup.zmultiples ((p ^ k₁ : ℕ) : ZMod (p ^ r))).prod
      (AddSubgroup.zmultiples ((p ^ k₂ : ℕ) : ZMod (p ^ r))))
    (hL : L = (⊥ : AddSubgroup (ZMod (p ^ r))).prod
      (AddSubgroup.zmultiples ((p ^ q : ℕ) : ZMod (p ^ r)))) :
    IsCompleteCosetRepSet K L
      { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ (r - k₁) ∧ z₂ < p ^ (q - k₂) ∧
        x = ((p : ZMod (p ^ r)) ^ k₁ * (z₁ : ZMod (p ^ r)),
          (p : ZMod (p ^ r)) ^ k₂ * (z₂ : ZMod (p ^ r))) } := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [isCompleteCosetRepSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨z₁, z₂, _, _, rfl⟩
    rw [SetLike.mem_coe, hK, AddSubgroup.mem_prod, ZMod.mem_zmultiples_pow_iff_le_pVal hp hk₁,
      ZMod.mem_zmultiples_pow_iff_le_pVal hp (le_trans hk₂ hq),
      ← ZMod.pow_dvd_iff_le_pVal hp hk₁, ← ZMod.pow_dvd_iff_le_pVal hp (le_trans hk₂ hq)]
    exact ⟨⟨z₁, by rw [Nat.cast_pow]⟩, ⟨z₂, by rw [Nat.cast_pow]⟩⟩
  · rintro _ ⟨z₁, z₂, hz₁, hz₂, rfl⟩ _ ⟨w₁, w₂, hw₁, hw₂, rfl⟩ hdiff
    rw [hL, AddSubgroup.mem_prod, AddSubgroup.mem_bot,
      ZMod.mem_zmultiples_pow_iff_le_pVal hp hq] at hdiff
    rw [eq_of_pow_mul_natCast_eq hp hk₁ hz₁ hw₁ (sub_eq_zero.mp hdiff.1),
      eq_of_le_pVal_pow_mul_natCast_sub hp hk₂ hq hz₂ hw₂ hdiff.2]
  · intro x hx
    rw [hK, AddSubgroup.mem_prod, ZMod.mem_zmultiples_pow_iff_le_pVal hp hk₁,
      ZMod.mem_zmultiples_pow_iff_le_pVal hp (le_trans hk₂ hq)] at hx
    set z₁ := x.1.val / p ^ k₁
    have hz₁_mul : p ^ k₁ * z₁ = x.1.val :=
      Nat.mul_div_cancel' ((ZMod.pow_dvd_val_iff_le_pVal hp hk₁ x.1).mpr hx.1)
    have hz₁_lt : z₁ < p ^ (r - k₁) := (Nat.mul_lt_mul_left (pow_pos hp.pos k₁)).mp
      (by rw [hz₁_mul, ← pow_add, Nat.add_sub_cancel' hk₁]; exact x.1.val_lt)
    have hx1_eq : (p : ZMod (p ^ r)) ^ k₁ * (z₁ : ZMod (p ^ r)) = x.1 := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, hz₁_mul, ZMod.natCast_zmod_val]
    set u₂ := x.2.val / p ^ k₂
    have hu₂_mul : p ^ k₂ * u₂ = x.2.val :=
      Nat.mul_div_cancel' ((ZMod.pow_dvd_val_iff_le_pVal hp (le_trans hk₂ hq) x.2).mpr hx.2)
    set z₂ := u₂ % p ^ (q - k₂)
    refine ⟨((p : ZMod (p ^ r)) ^ k₁ * (z₁ : ZMod (p ^ r)),
        (p : ZMod (p ^ r)) ^ k₂ * (z₂ : ZMod (p ^ r))),
      ⟨z₁, z₂, hz₁_lt, Nat.mod_lt u₂ (pow_pos hp.pos _), rfl⟩, ?_⟩
    rw [hL, AddSubgroup.mem_prod, AddSubgroup.mem_bot, ZMod.mem_zmultiples_pow_iff_le_pVal hp hq]
    refine ⟨by simp [hx1_eq], ?_⟩
    rw [← ZMod.pow_dvd_iff_le_pVal hp hq]
    refine ⟨((u₂ / p ^ (q - k₂) : ℕ) : ZMod (p ^ r)), ?_⟩
    have hx2_eq : x.2 = (p : ZMod (p ^ r)) ^ k₂ * (u₂ : ZMod (p ^ r)) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, hu₂_mul, ZMod.natCast_zmod_val]
    rw [Prod.snd_sub, hx2_eq, show (u₂ : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ (q - k₂) * ((u₂ / p ^ (q - k₂) : ℕ) : ZMod (p ^ r)) +
        (z₂ : ZMod (p ^ r)) by
      conv_lhs => rw [← Nat.div_add_mod u₂ (p ^ (q - k₂))]
      simp [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, z₂],
      mul_add, add_sub_cancel_right, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk₂, Nat.cast_pow]

/-! ### Shared Case-a shear setup ($p$ odd, $\eta < r$, $q < \eta$) -/

/-- Integer shear coefficient $c = (p^{\eta - q}\kappa).\mathrm{val} \in \mathbb{Z}$ for the
Case-a shear automorphism $\Phi_A(x, y) = (x + cy, y)$ when $q < \eta$. -/
def shearCoeffA (p η r : ℕ) (a b κ : ZMod (p ^ r)) : ℤ :=
  (((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ).val : ℤ)

/-- Definitional unfolding of `shearCoeffA`. -/
theorem shearCoeffA_def (p η r : ℕ) (a b κ : ZMod (p ^ r)) :
    shearCoeffA p η r a b κ = (((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ).val : ℤ) := by rfl

/-- Reduction of `shearCoeffA` back to $\mathbb{Z}/p^r\mathbb{Z}$ equals
$p^{\eta - q}\kappa$. -/
@[simp, grind =]
theorem shearCoeffA_cast {p η r : ℕ} [Fact p.Prime] (a b κ : ZMod (p ^ r)) :
    (shearCoeffA p η r a b κ : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [shearCoeffA_def, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Any $\kappa \in \mathbb{Z}/p^r\mathbb{Z}$ satisfying $p^\eta \kappa k'' = p^\eta$ with
$\eta < r$ is automatically a unit in $\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem isUnit_of_pow_eta_mul_kDoublePrimeUnit_eq {p η r : ℕ} [Fact p.Prime] (hηr : η < r)
    {a b κ : ZMod (p ^ r)}
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) :
    IsUnit κ := by
  have hp : p.Prime := Fact.out
  have hpv := congrArg (ZMod.pVal p r) hκ
  rw [ZMod.pVal_mul_unit hp, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp] at hpv
  exact (ZMod.pVal_eq_zero_iff_isUnit hp).mp (by omega)

/-- For odd prime $p$, $\eta < r$, admissible $(a, b)$, and $q < \eta$, we have $r < 2\eta$. -/
theorem remark_r_lt_two_mul_eta {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) : r < 2 * η :=
  (remark_cond_si_q_lt_eta Fact.out (subsec22Regime_of_odd_lt hodd hηr) hadm).2 hqη

/-- Binomial vanishing in the odd-prime large-modulus regime $\eta < r$:
$N(a) + b \sum_{j = 1}^{p^\eta - 1} j a^j = p^\eta$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem normElem_add_weighted_sum_eq_pow_eta {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    normElem p η r a + b * ∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * a ^ j =
      (p : ZMod (p ^ r)) ^ η := by
  have hp : p.Prime := Fact.out
  have hreg : IsSubsec22Regime p η r := subsec22Regime_of_odd_lt hodd hηr
  obtain ⟨ha_pow, hpb, hb2⟩ := isAdmissiblePrimePowerPair_iff.mp hadm
  have hβ : r ≤ betaParam p r b + η :=
    le_trans ((remark_1_11_iff hp b).mp ⟨hpb, hb2⟩) (min_le_right _ _)
  set k : ZMod (p ^ r) :=
    (p : ZMod (p ^ r)) ^ uParam22 p η r a * (sUnit22 p r a : ZMod (p ^ r))
  set m : ZMod (p ^ r) := (p : ZMod (p ^ r)) ^ (r - η) * k
  have ha_eq : a = 1 + m := by
    rw [a_eq_one_add_pow_uParam22_mul_sUnit22 hreg ha_pow]
    dsimp [m, k]; rw [pow_add, mul_assoc]
  have hpos : 0 < p ^ η := pow_pos hp.pos η
  have h1_vanish : ∀ l, 1 ≤ l → (Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) * m ^ l = 0 := by
    intro l hl; dsimp [m]
    have h0 := pow_choose_mul_pow_eq_zero (β := 0) (s := 1) hp hodd hηr (Or.inl rfl) (Or.inl rfl) hl
    rw [pow_zero, one_mul] at h0; rw [mul_pow, ← mul_assoc, h0, zero_mul]
  have hnorm : normElem p η r a = (p : ZMod (p ^ r)) ^ η := by
    rw [normElem_apply, ha_eq, sum_one_add_pow_eq m (p ^ η), Finset.range_eq_Ico,
      ← Finset.insert_Ico_succ_left_eq_Ico hpos, Finset.sum_insert (by simp),
      show Order.succ (0 : ℕ) = 1 from rfl,
      Finset.sum_eq_zero fun l hl ↦ h1_vanish l (Finset.mem_Ico.mp hl).1, add_zero,
      Nat.choose_one_right, pow_zero, mul_one, Nat.cast_pow]
  have hweighted : b * ∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * a ^ j = 0 := by
    have hico : ∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * a ^ j =
        ∑ j ∈ Finset.range (p ^ η), (j : ZMod (p ^ r)) * a ^ j := by
      simpa only [nsmul_eq_mul] using sum_Ico_one_nsmul_eq_sum_range (p ^ η) (fun j ↦ a ^ j)
    rw [hico, ha_eq, sum_mul_one_add_pow_eq m (p ^ η), Finset.mul_sum, Finset.range_eq_Ico,
      ← Finset.insert_Ico_succ_left_eq_Ico hpos, Finset.sum_insert (by simp),
      show Order.succ (0 : ℕ) = 1 from rfl]
    have h0 : b * (((((p ^ η : ℕ) : ZMod (p ^ r)) - 1) *
        (Nat.choose (p ^ η) (0 + 1) : ZMod (p ^ r)) -
        (Nat.choose (p ^ η) (0 + 2) : ZMod (p ^ r))) * m ^ 0) = 0 := by
      have hpη_dvd : p ^ η ∣ Nat.choose (p ^ η) 2 := by
        have h2 : 2 * Nat.choose (p ^ η) 2 = p ^ η * (p ^ η - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
        have hndvd : ¬ p ∣ 2 := fun hdvd ↦
          ((Nat.dvd_prime Nat.prime_two).mp hdvd).elim hp.ne_one
            (by rintro rfl; obtain ⟨t, ht⟩ := hodd; omega)
        exact ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left η).dvd_of_dvd_mul_left ⟨p ^ η - 1, h2⟩
      obtain ⟨c2, hc2⟩ := hpη_dvd
      have hterm2 : b * (Nat.choose (p ^ η) 2 : ZMod (p ^ r)) = 0 := by
        rw [hc2, Nat.cast_mul, show b * (((p ^ η : ℕ) : ZMod (p ^ r)) * (c2 : ZMod (p ^ r))) =
          (((p ^ η : ℕ) : ZMod (p ^ r)) * b) * (c2 : ZMod (p ^ r)) by ring, hpb, zero_mul]
      rw [zero_add, zero_add, pow_zero, mul_one, Nat.choose_one_right, mul_sub, hterm2, sub_zero,
        show b * ((((p ^ η : ℕ) : ZMod (p ^ r)) - 1) * ((p ^ η : ℕ) : ZMod (p ^ r))) =
          (((p ^ η : ℕ) : ZMod (p ^ r)) - 1) * (((p ^ η : ℕ) : ZMod (p ^ r)) * b) by ring,
        hpb, mul_zero]
    have hrest : ∑ l ∈ Finset.Ico 1 (p ^ η),
        b * (((((p ^ η : ℕ) : ZMod (p ^ r)) - 1) * (Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) -
          (Nat.choose (p ^ η) (l + 2) : ZMod (p ^ r))) * m ^ l) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
      have h2 : b * (Nat.choose (p ^ η) (l + 2) : ZMod (p ^ r)) * m ^ l = 0 := by
        rw [← b_eq_pow_betaParam_mul_kPrimeUnit b]; dsimp [m]; rw [mul_pow]
        have hz := pow_choose_mul_pow_eq_zero (β := betaParam p r b) (s := 2) hp hodd hηr
          (Or.inr rfl) (Or.inr hβ) hl1
        calc _ = ((p : ZMod (p ^ r)) ^ betaParam p r b *
              (Nat.choose (p ^ η) (l + 2) : ZMod (p ^ r)) * ((p : ZMod (p ^ r)) ^ (r - η)) ^ l) *
              ((kPrimeUnit p r b : ZMod (p ^ r)) * k ^ l) := by ring
          _ = 0 := by rw [hz, zero_mul]
      calc _ = b * (((p ^ η : ℕ) : ZMod (p ^ r)) - 1) *
              ((Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) * m ^ l) -
            b * (Nat.choose (p ^ η) (l + 2) : ZMod (p ^ r)) * m ^ l := by ring
        _ = 0 := by rw [h1_vanish l hl1, h2]; ring
    rw [h0, hrest, add_zero]
  rw [hnorm, hweighted, add_zero]

private lemma mulEnd_caseA_hyp_subsec22_lt {p η r : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) :
    shearCoeffA p η r a b κ • (mulEnd b * mulEnd a + mulEnd a - 1) =
      (p ^ η : ℤ) • (1 : AddMonoid.End (ZMod (p ^ r))) := by
  refine mulEnd_caseA_hyp_of_mul_eq ?_
  rw [shearCoeffA_cast, Nat.cast_pow]
  exact (mul_ba_add_a_sub_one_of_qParam_lt_eta hadm hqη hκ).1

/-- Simplified $\widetilde{T}_1(x, y) = cby - (a - 1)x$ under the Case-a shear when $p$ is odd,
$\eta < r$, and $q < \eta$. -/
theorem tildeT1A_eq_subsec22_lt {p η r : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) (x y : ZMod (p ^ r)) :
    tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ) (x, y) =
      (shearCoeffA p η r a b κ : ZMod (p ^ r)) * b * y - (a - 1) * x := by
  have hc := mulEnd_caseA_hyp_subsec22_lt hadm hqη hκ
  have hcba := (mul_ba_add_a_sub_one_of_qParam_lt_eta hadm hqη hκ).2.1
  rw [tildeT1A_apply hc, ← mulEnd_one, ← mulEnd_sub, mulEnd_apply, mulEnd_apply, mulEnd_apply,
    zsmul_eq_mul]
  calc (1 - a) * x + (shearCoeffA p η r a b κ : ZMod (p ^ r)) * (b * (a * y))
      = ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * (b * a)) * y - (a - 1) * x := by ring
    _ = ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * b) * y - (a - 1) * x := by
        rw [shearCoeffA_cast, hcba]

/-- Simplified $\widetilde{T}_2(x, y) = p^\eta y - cby - bx$ under the Case-a shear when $p$ is
odd, $\eta < r$, and $q < \eta$. -/
theorem tildeT2A_eq_subsec22_lt {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b) (x y : ZMod (p ^ r)) :
    tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ) (x, y) =
      (p : ZMod (p ^ r)) ^ η * y - (shearCoeffA p η r a b κ : ZMod (p ^ r)) * b * y - b * x := by
  rw [tildeT2A_apply]
  simp only [← mulEnd_pow, mulEnd_apply, normEnd_mulEnd, nsmul_eq_mul, zsmul_eq_mul]
  have hfac : b * (∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * (a ^ j * y)) +
      normElem p η r a * y =
      (normElem p η r a + b * ∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * a ^ j) * y := by
    rw [add_mul, mul_assoc, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun _ _ ↦ (by ring :
      (↑_ : ZMod (p ^ r)) * (a ^ _ * y) = (↑_ : ZMod (p ^ r)) * a ^ _ * y)]
    ring
  rw [hfac, normElem_add_weighted_sum_eq_pow_eta hodd hηr hadm]
  ring

/-- Simplified $\widetilde{S}(t) = (0, p^q k'' t)$ under the Case-a shear when $p$ is odd,
$\eta < r$, and $q < \eta$. -/
theorem tildeSA_eq_subsec22_lt {p η r : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) (t : ZMod (p ^ r)) :
    tildeSA (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ) t =
      (0, (p : ZMod (p ^ r)) ^ qParam p r a b * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * t) := by
  rw [tildeSA_apply (mulEnd_caseA_hyp_subsec22_lt hadm hqη hκ)]
  simp only [mulEnd_apply]
  ext
  · rfl
  · rw [← ba_add_a_sub_one_eq]; ring

/-- Factored form $\widetilde{T}_1(x, y) = p^\eta y - (a - 1)(cy + x)$ when $q < \eta$. -/
theorem tildeT1A_eq_subsec22_lt_factored {p η r : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) (x y : ZMod (p ^ r)) :
    tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ) (x, y) =
      (p : ZMod (p ^ r)) ^ η * y -
        (a - 1) * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) := by
  have hc3 := (mul_ba_add_a_sub_one_of_qParam_lt_eta hadm hqη hκ).2.2
  rw [← shearCoeffA_cast] at hc3
  rw [tildeT1A_eq_subsec22_lt hadm hqη hκ, show (shearCoeffA p η r a b κ : ZMod (p ^ r)) * b =
    (p : ZMod (p ^ r)) ^ η - (shearCoeffA p η r a b κ : ZMod (p ^ r)) * (a - 1) by rw [← hc3]; ring]
  ring

/-- Factored form $\widetilde{T}_2(x, y) = p^\eta y - b(cy + x)$ when $p$ is odd, $\eta < r$, and
$q < \eta$. -/
theorem tildeT2A_eq_subsec22_lt_factored {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b) (x y : ZMod (p ^ r)) :
    tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ) (x, y) =
      (p : ZMod (p ^ r)) ^ η * y - b * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) := by
  rw [tildeT2A_eq_subsec22_lt hodd hηr hadm]; ring

/-- Difference identity $\widetilde{T}_1(x, y) - \widetilde{T}_2(x, y) = (b - a + 1)(cy + x)$ when
$p$ is odd, $\eta < r$, and $q < \eta$. -/
theorem tildeT1A_sub_tildeT2A_eq_subsec22_lt {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) (x y : ZMod (p ^ r)) :
    tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ) (x, y) -
        tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ) (x, y) =
      (b - a + 1) * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) := by
  rw [tildeT1A_eq_subsec22_lt_factored hadm hqη hκ,
    tildeT2A_eq_subsec22_lt_factored hodd hηr hadm]
  ring

/-- Valuation characterization of $\mathrm{Im}(\widetilde{S})$ in the odd-prime case $q < \eta$:
$z \in \mathrm{Im}(\widetilde{S}) \iff z_1 = 0 \wedge q \le \mathrm{pVal}_{p, r}(z_2)$. -/
theorem mem_range_tildeSA_subsec22_lt_iff {p η r : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) (z : ZMod (p ^ r) × ZMod (p ^ r)) :
    z ∈ (tildeSA (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).range ↔
      z.1 = 0 ∧ qParam p r a b ≤ ZMod.pVal p r z.2 := by
  have hp : p.Prime := Fact.out
  rw [AddMonoidHom.mem_range, ← ZMod.pow_dvd_iff_le_pVal hp (qParam_le_r hp a b) z.2]
  constructor
  · rintro ⟨t, ht⟩
    rw [tildeSA_eq_subsec22_lt hadm hqη hκ] at ht
    refine ⟨(congrArg Prod.fst ht).symm, (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * t, ?_⟩
    rw [(congrArg Prod.snd ht).symm, Nat.cast_pow, mul_assoc]
  · rintro ⟨hz1, ⟨t', ht'⟩⟩
    refine ⟨((kDoublePrimeUnit p r a b)⁻¹ : (ZMod (p ^ r))ˣ) * t', ?_⟩
    rw [tildeSA_eq_subsec22_lt hadm hqη hκ]
    ext
    · exact hz1.symm
    · rw [ht', Nat.cast_pow, mul_assoc, ← mul_assoc (kDoublePrimeUnit p r a b : ZMod (p ^ r)),
        Units.mul_inv, one_mul]

/-- Subgroup characterization
$\mathrm{Im}(\widetilde{S}) = \{0\} \times p^q \mathbb{Z}/p^r\mathbb{Z}$
in the odd-prime case $q < \eta$. -/
theorem range_tildeSA_subsec22_lt_eq {p η r : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) :
    (tildeSA (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).range =
      (⊥ : AddSubgroup (ZMod (p ^ r))).prod
        (AddSubgroup.zmultiples ((p ^ qParam p r a b : ℕ) : ZMod (p ^ r))) := by
  have hp : p.Prime := Fact.out
  ext z
  rw [mem_range_tildeSA_subsec22_lt_iff hadm hqη hκ, AddSubgroup.mem_prod, AddSubgroup.mem_bot,
    ZMod.mem_zmultiples_pow_iff_le_pVal hp (qParam_le_r hp a b)]

/-- Cardinality $|\mathrm{Im}(\widetilde{S})| = p^{r - q}$ in the odd-prime case $q < \eta$. -/
theorem natCard_range_tildeSA_subsec22_lt {p η r : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) :
    Nat.card (tildeSA (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).range =
      p ^ (r - qParam p r a b) := by
  have hp : p.Prime := Fact.out
  rw [range_tildeSA_subsec22_lt_eq hadm hqη hκ]
  have heq : ↥((⊥ : AddSubgroup (ZMod (p ^ r))).prod
      (AddSubgroup.zmultiples ((p ^ qParam p r a b : ℕ) : ZMod (p ^ r)))) ≃
      ↥(AddSubgroup.zmultiples ((p ^ qParam p r a b : ℕ) : ZMod (p ^ r))) :=
    { toFun := fun x ↦ ⟨x.1.2, (AddSubgroup.mem_prod.mp x.2).2⟩
      invFun := fun y ↦ ⟨(0, y.1), AddSubgroup.mem_prod.mpr ⟨AddSubgroup.mem_bot.mpr rfl, y.2⟩⟩
      left_inv := fun ⟨⟨x₁, _⟩, hx⟩ ↦ by
        have h0 : x₁ = 0 := AddSubgroup.mem_bot.mp (AddSubgroup.mem_prod.mp hx).1
        subst h0; rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, ZMod.natCard_zmultiples_pow hp, min_eq_left (qParam_le_r hp a b)]

/-- Prime-power annihilation criterion in the Case-a sheared quotient:
$p^j \cdot \overline{(x, y)} = 0 \iff r - \mathrm{pVal}_{p, r}(x) \le j \wedge
q - \mathrm{pVal}_{p, r}(y) \le j$. -/
theorem pow_nsmul_mk_eq_zero_iff_subsec22_lt {p η r : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (z : ↥((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
      (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker)) (j : ℕ) :
    (p ^ j) • (QuotientAddGroup.mk z :
      ↥((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
        (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker) ⧸
      (tildeSA (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).range.comap
        ((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
          (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker).subtype) = 0 ↔
      r - ZMod.pVal p r z.1.1 ≤ j ∧ qParam p r a b - ZMod.pVal p r z.1.2 ≤ j := by
  have hp : p.Prime := Fact.out
  have hq_le : qParam p r a b ≤ r := qParam_le_r hp a b
  have hv1 : ZMod.pVal p r z.1.1 ≤ r := ZMod.pVal_le hp z.1.1
  have hv2 : ZMod.pVal p r z.1.2 ≤ r := ZMod.pVal_le hp z.1.2
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap,
    AddSubgroup.coe_subtype, AddSubgroup.coe_nsmul,
    mem_range_tildeSA_subsec22_lt_iff hadm hqη hκ]
  change (p ^ j) • z.1.1 = 0 ∧ qParam p r a b ≤ ZMod.pVal p r ((p ^ j) • z.1.2) ↔ _
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow, ← ZMod.pVal_eq_r_iff hp,
    ZMod.pVal_mul_eq_min hp, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]
  omega

/-- Exact additive order formula in the Case-a sheared quotient:
$\mathrm{addOrderOf}(\overline{(x, y)}) =
p^{\max(r - \mathrm{pVal}_{p, r}(x),\, q - \mathrm{pVal}_{p, r}(y))}$. -/
theorem addOrderOf_mk_eq_prime_pow_subsec22_lt {p η r : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (z : ↥((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
      (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker)) :
    addOrderOf (QuotientAddGroup.mk z :
      ↥((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
        (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker) ⧸
      (tildeSA (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).range.comap
        ((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
          (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker).subtype) =
      p ^ max (r - ZMod.pVal p r z.1.1) (qParam p r a b - ZMod.pVal p r z.1.2) := by
  have hp : p.Prime := Fact.out
  set M := max (r - ZMod.pVal p r z.1.1) (qParam p r a b - ZMod.pVal p r z.1.2)
  have hiff : ∀ j : ℕ, (p ^ j) • (QuotientAddGroup.mk z :
      ↥((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
        (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker) ⧸
      (tildeSA (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).range.comap
        ((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
          (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker).subtype) = 0 ↔
      M ≤ j := fun j ↦ by
    rw [pow_nsmul_mk_eq_zero_iff_subsec22_lt hadm hqη hκ z j, max_le_iff]
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp
    (addOrderOf_dvd_of_nsmul_eq_zero ((hiff M).mpr le_rfl))
  have hk_ge : M ≤ k := (hiff k).mp (by rw [← hk_eq]; exact addOrderOf_nsmul_eq_zero _)
  rw [hk_eq, le_antisymm hk_le hk_ge]

/-- Membership in $\ker \widetilde{T}_1 \cap \ker \widetilde{T}_2$ rewritten via
$\widetilde{T}_1 - \widetilde{T}_2 = 0$ and $\widetilde{T}_1 = 0$ when $p$ is odd, $\eta < r$,
and $q < \eta$. -/
theorem mem_ker_tildeA_subsec22_lt_iff_t1 {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) (x y : ZMod (p ^ r)) :
    (x, y) ∈ (tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
      (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker ↔
      (b - a + 1) * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) = 0 ∧
        (p : ZMod (p ^ r)) ^ η * y -
          (a - 1) * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) = 0 := by
  rw [AddSubgroup.mem_inf, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker,
    ← tildeT1A_sub_tildeT2A_eq_subsec22_lt hodd hηr hadm hqη hκ,
    ← tildeT1A_eq_subsec22_lt_factored hadm hqη hκ]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2, sub_self], h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h2, by rw [h2, zero_sub, neg_eq_zero] at h1; exact h1⟩⟩

/-- Membership in $\ker \widetilde{T}_1 \cap \ker \widetilde{T}_2$ rewritten via
$\widetilde{T}_1 - \widetilde{T}_2 = 0$ and $\widetilde{T}_2 = 0$ when $p$ is odd, $\eta < r$,
and $q < \eta$. -/
theorem mem_ker_tildeA_subsec22_lt_iff_t2 {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η) (x y : ZMod (p ^ r)) :
    (x, y) ∈ (tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
      (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker ↔
      (b - a + 1) * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) = 0 ∧
        (p : ZMod (p ^ r)) ^ η * y -
          b * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) = 0 := by
  rw [AddSubgroup.mem_inf, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker,
    ← tildeT1A_sub_tildeT2A_eq_subsec22_lt hodd hηr hadm hqη hκ,
    ← tildeT2A_eq_subsec22_lt_factored hodd hηr hadm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2, sub_self], h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rw [h2, sub_zero] at h1; exact h1, h2⟩⟩

/-- Coboundary inclusion $\mathrm{Im}(\widetilde{S}) \le \ker \widetilde{T}_1 \cap
\ker \widetilde{T}_2$ in the Case-a sheared coordinates. -/
theorem range_tildeSA_le_ker_tildeA_subsec22_lt {p η r : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    (tildeSA (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).range ≤
      (tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
        (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker := by
  rintro _ ⟨t, rfl⟩
  rw [← PhiA_mem_ker_iff, tildeSA_def, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply, ← T1Zp_def, ← T2Zp_def, ← SZp_def]
  exact SZp_mem_ker Fact.out hadm t

/-- Quotient cardinality formula in the Case-a sheared coordinates: if $|\ker \widetilde{T}_1 \cap
\ker \widetilde{T}_2| = p^N$ with $r - q \le N$, then
$|(\ker \widetilde{T}_1 \cap \ker \widetilde{T}_2) / \mathrm{Im}(\widetilde{S})| =
p^{N - (r - q)}$. -/
theorem natCard_quotient_tildeA_subsec22_lt {p η r N : ℕ} [Fact p.Prime] {a b κ : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hcardK : Nat.card ↥((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
      (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker) = p ^ N)
    (hN : r - qParam p r a b ≤ N) :
    Nat.card (↥((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
        (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker) ⧸
      (tildeSA (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).range.comap
        ((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
          (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker).subtype) =
      p ^ (N - (r - qParam p r a b)) := by
  have hp : p.Prime := Fact.out
  set K := (tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
    (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker
  set L := (tildeSA (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).range
  have hLK : L ≤ K := range_tildeSA_le_ker_tildeA_subsec22_lt hadm
  have hL_eq : ↥(L.comap K.subtype) ≃ ↥L :=
    ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun y ↦ ⟨⟨y.1, hLK y.2⟩, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (L.comap K.subtype)
  rw [hcardK, Nat.card_congr hL_eq, natCard_range_tildeSA_subsec22_lt hadm hqη hκ] at hlag
  refine Nat.mul_right_cancel (pow_pos hp.pos (r - qParam p r a b)) ?_
  rw [← hlag, ← pow_add, Nat.sub_add_cancel hN]

private lemma mem_ker_tildeA_lt_q'_eq_β_iff {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hq'_eq_β : qPrimeParam p r a b = betaParam p r b) (x y : ZMod (p ^ r)) :
    (x, y) ∈ (tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
      (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker ↔
      r - betaParam p r b ≤ ZMod.pVal p r ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) ∧
        r - η ≤ ZMod.pVal p r y := by
  have hp : p.Prime := Fact.out
  have hq'_pv : qPrimeParam p r a b = ZMod.pVal p r (b - a + 1) :=
    qPrimeParam_eq_pVal_b_sub_a_add_one_of_lt_eta (subsec22Regime_of_odd_lt hodd hηr) hadm hqη
  rw [mem_ker_tildeA_subsec22_lt_iff_t2 hodd hηr hadm hqη hκ]
  have hba_iff : (b - a + 1) * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) = 0 ↔
      b * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) = 0 := by
    rw [mul_eq_zero_iff_sub_pVal_le hp, mul_eq_zero_iff_sub_pVal_le hp, ← hq'_pv,
      ← betaParam_def p r b, hq'_eq_β]
  rw [hba_iff]
  constructor
  · rintro ⟨hbz, ht2⟩
    rw [hbz, sub_zero] at ht2
    have hy := (mul_eq_zero_iff_sub_pVal_le hp ((p : ZMod (p ^ r)) ^ η) y).mp ht2
    rw [ZMod.pVal_pow hp] at hy
    exact ⟨by simpa [← betaParam_def p r b] using (mul_eq_zero_iff_sub_pVal_le hp b _).mp hbz,
      by omega⟩
  · rintro ⟨hz, hy⟩
    have hbz : b * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) = 0 := by
      rw [mul_eq_zero_iff_sub_pVal_le hp, ← betaParam_def p r b]; exact hz
    have hpηy : (p : ZMod (p ^ r)) ^ η * y = 0 := by
      rw [mul_eq_zero_iff_sub_pVal_le hp, ZMod.pVal_pow hp]; omega
    exact ⟨hbz, by rw [hpηy, hbz, sub_zero]⟩

/-! ### Subcase 1: $p$ odd, $\eta < r$, $q < \eta$, and $q = q' = \beta$ -/

/-- Parameter set for Subcase 1 ($q = q' = \beta$):
$\{(p^{r - q'} z_1, p^{r - \eta} z_2) : 0 \le z_1 < p^{q'},\, 0 \le z_2 < p^{\beta + \eta - r}\}$.
-/
def paramSet22_lt_eq (p η r : ℕ) (a b : ZMod (p ^ r)) : Set (ZMod (p ^ r) × ZMod (p ^ r)) :=
  { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ qPrimeParam p r a b ∧ z₂ < p ^ (betaParam p r b + η - r) ∧
      x = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
        (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) }

/-- Definitional unfolding of `paramSet22_lt_eq`. -/
theorem paramSet22_lt_eq_def (p η r : ℕ) (a b : ZMod (p ^ r)) :
    paramSet22_lt_eq p η r a b =
      { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ qPrimeParam p r a b ∧ z₂ < p ^ (betaParam p r b + η - r) ∧
          x = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
            (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) } := by rfl

/-- Membership characterization for `paramSet22_lt_eq`. -/
@[simp, grind =]
theorem mem_paramSet22_lt_eq_iff {p η r : ℕ} {a b : ZMod (p ^ r)}
    {x : ZMod (p ^ r) × ZMod (p ^ r)} :
    x ∈ paramSet22_lt_eq p η r a b ↔
      ∃ z₁ z₂ : ℕ, z₁ < p ^ qPrimeParam p r a b ∧ z₂ < p ^ (betaParam p r b + η - r) ∧
        x = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
          (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) := by rfl

private lemma ker_tildeA_lt_eq {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hq_eq_q' : qParam p r a b = qPrimeParam p r a b)
    (hq_eq_β : qParam p r a b = betaParam p r b) :
    (tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
      (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker =
      (AddSubgroup.zmultiples ((p ^ (r - betaParam p r b) : ℕ) : ZMod (p ^ r))).prod
        (AddSubgroup.zmultiples ((p ^ (r - η) : ℕ) : ZMod (p ^ r))) := by
  have hp : p.Prime := Fact.out
  have huκ : IsUnit κ := isUnit_of_pow_eta_mul_kDoublePrimeUnit_eq hηr hκ
  ext ⟨x, y⟩
  rw [mem_ker_tildeA_lt_q'_eq_β_iff hodd hηr hadm hqη hκ (by omega), AddSubgroup.mem_prod,
    ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r _),
    ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r _)]
  dsimp only
  have hcy : r - η ≤ ZMod.pVal p r y →
      r - betaParam p r b ≤ ZMod.pVal p r ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y) := by
    intro hy
    rw [shearCoeffA_cast, show ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ) * y =
        ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * y) * (huκ.unit : ZMod (p ^ r)) by
      rw [IsUnit.unit_spec]; ring,
      ZMod.pVal_mul_unit hp, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]
    omega
  constructor
  · rintro ⟨hz, hy⟩
    have hsub := ZMod.pVal_sub_ge_min hp ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x)
      ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y)
    rw [add_sub_cancel_left] at hsub
    have := hcy hy; exact ⟨by omega, hy⟩
  · rintro ⟨hx, hy⟩
    have hadd := ZMod.pVal_add_ge_min hp ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y) x
    have := hcy hy; exact ⟨by omega, hy⟩

private lemma isCompleteCosetRepSet_of_ker_diag {p η r k₁ : ℕ} [Fact p.Prime] {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hqη : qParam p r a b < η) (hηr : η < r)
    (hq : r - η ≤ qParam p r a b) (hkq : k₁ = r - qParam p r a b)
    (hK : (tildeT1A (p ^ η) (mulEnd a)
        (shearCoeffA p η r a b (kappaUnit p r a b : ZMod (p ^ r)))).ker ⊓
      (tildeT2A (p ^ η) (mulEnd a) (mulEnd b)
        (shearCoeffA p η r a b (kappaUnit p r a b : ZMod (p ^ r)))).ker =
      (AddSubgroup.zmultiples ((p ^ k₁ : ℕ) : ZMod (p ^ r))).prod
        (AddSubgroup.zmultiples ((p ^ (r - η) : ℕ) : ZMod (p ^ r)))) :
    IsCompleteCosetRepSet ((T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (SZp p η r a b).range
      { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ (r - k₁) ∧ z₂ < p ^ (qParam p r a b - (r - η)) ∧
        x = ((p : ZMod (p ^ r)) ^ k₁ * (z₁ : ZMod (p ^ r)),
          (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) } := by
  have hp : p.Prime := Fact.out
  set κ : ZMod (p ^ r) := (kappaUnit p r a b : ZMod (p ^ r))
  have hκ := pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b
  have hq_le : qParam p r a b ≤ r := qParam_le_r hp a b
  have hrep := (isCompleteCosetRepSet_prod_zmultiples hp (by omega : k₁ ≤ r) hq hq_le hK
    (range_tildeSA_subsec22_lt_eq hadm hqη hκ)).map_PhiA
  rw [← T1Zp_def, ← T2Zp_def, ← SZp_def] at hrep
  have hcp : (shearCoeffA p η r a b κ : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ (r - η) =
      (p : ZMod (p ^ r)) ^ (r - (r - k₁)) * κ := by
    rw [shearCoeffA_cast, mul_right_comm, ← pow_add]; congr 2; omega
  have hset := phiA_image_diag_eq (m₂ := qParam p r a b - (r - η)) hp (Nat.sub_le r k₁)
    (shearCoeffA p η r a b κ) κ hcp
  rw [show r - (r - k₁) = k₁ by omega] at hset
  rwa [hset] at hrep

/-- Theorem `\label{prop 4.10'}` Third Case, Subcase 1 ($p$ odd, $\eta < r$, $q < \eta$,
$q = q' = \beta$): `paramSet22_lt_eq p η r a b` is a complete irredundant set of coset
representatives of $\ker T_1 \cap \ker T_2$ modulo $\mathrm{Im}(S)$. -/
theorem theorem_prop_4_10_prime_lt_eq {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_q' : qParam p r a b = qPrimeParam p r a b)
    (hq_eq_β : qParam p r a b = betaParam p r b) :
    IsCompleteCosetRepSet ((T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (SZp p η r a b).range
      (paramSet22_lt_eq p η r a b) := by
  have hp : p.Prime := Fact.out
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hβ_ge : r - η ≤ betaParam p r b := by
    have := le_trans ((remark_1_11_iff hp b).mp (isAdmissiblePrimePowerPair_iff.mp hadm).2)
      (min_le_right _ _); omega
  have hrep := isCompleteCosetRepSet_of_ker_diag hadm hqη hηr (by omega) (by omega)
    (ker_tildeA_lt_eq hodd hηr hadm hqη (pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b)
      hq_eq_q' hq_eq_β)
  rw [show r - (r - betaParam p r b) = qPrimeParam p r a b by omega,
    show qParam p r a b - (r - η) = betaParam p r b + η - r by omega,
    show r - betaParam p r b = r - qPrimeParam p r a b by omega, ← paramSet22_lt_eq_def] at hrep
  exact hrep

/-- Additive group structure of $H^2_{\blackdiamond,\Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})$
in Subcase 1 ($p$ odd, $\eta < r$, $q < \eta$, $q = q' = \beta$):
$H^2 \simeq_+ \mathbb{Z}_{p^\beta} \times \mathbb{Z}_{p^{\beta + \eta - r}}$. -/
noncomputable def h2ModelZp_lt_eq_equiv {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_q' : qParam p r a b = qPrimeParam p r a b)
    (hq_eq_β : qParam p r a b = betaParam p r b) :
    H2ModelZp p η r a b ≃+
      ZMod (p ^ betaParam p r b) × ZMod (p ^ (betaParam p r b + η - r)) := by
  have hp : p.Prime := Fact.out
  have hκ := pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hβ_ge : r - η ≤ betaParam p r b := by
    have := le_trans ((remark_1_11_iff hp b).mp (isAdmissiblePrimePowerPair_iff.mp hadm).2)
      (min_le_right _ _); omega
  have e := prodQuotientDirectSumEquiv hp (Nat.sub_le r (betaParam p r b))
    (by omega : r - η ≤ qParam p r a b) (qParam_le_r hp a b)
    (ker_tildeA_lt_eq hodd hηr hadm hqη hκ hq_eq_q' hq_eq_β)
    (range_tildeSA_subsec22_lt_eq hadm hqη hκ)
  exact (PhiABarEquiv (p ^ η) (mulEnd a) (mulEnd b) _).symm.trans
    (e.trans ((zmodAddEquivOfEq (congrArg (p ^ ·) (by omega))).prodCongr
      (zmodAddEquivOfEq (congrArg (p ^ ·) (by omega)))))

/-! ### Subcase 2: $p$ odd, $\eta < r$, $q < \eta$, and $q = q' < \beta$ -/

/-- Parameter set for Subcase 2 ($q = q' < \beta$):
$\{(p^{r - q'} z_1, p^{r - \eta} z_2) : 0 \le z_1 < p^{q'},\, 0 \le z_2 < p^u\}$. -/
def paramSet22_lt_lt (p η r : ℕ) (a b : ZMod (p ^ r)) : Set (ZMod (p ^ r) × ZMod (p ^ r)) :=
  { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ qPrimeParam p r a b ∧ z₂ < p ^ uParam22 p η r a ∧
      x = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
        (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) }

/-- Definitional unfolding of `paramSet22_lt_lt`. -/
theorem paramSet22_lt_lt_def (p η r : ℕ) (a b : ZMod (p ^ r)) :
    paramSet22_lt_lt p η r a b =
      { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ qPrimeParam p r a b ∧ z₂ < p ^ uParam22 p η r a ∧
          x = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
            (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) } := by rfl

/-- Membership characterization for `paramSet22_lt_lt`. -/
@[simp, grind =]
theorem mem_paramSet22_lt_lt_iff {p η r : ℕ} {a b : ZMod (p ^ r)}
    {x : ZMod (p ^ r) × ZMod (p ^ r)} :
    x ∈ paramSet22_lt_lt p η r a b ↔
      ∃ z₁ z₂ : ℕ, z₁ < p ^ qPrimeParam p r a b ∧ z₂ < p ^ uParam22 p η r a ∧
        x = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
          (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) := by rfl

private lemma trichotomy_lt_lt {p η r : ℕ} (hp : p.Prime) (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hq_eq_q' : qParam p r a b = qPrimeParam p r a b)
    (hq_lt_β : qParam p r a b < betaParam p r b) :
    a ≠ 1 ∧ qParam p r a b = r - η + uParam22 p η r a := by
  obtain ⟨hne, htri, _⟩ := subsec22_trichotomy_of_not_all_eq hp
    (subsec22Regime_of_odd_lt hodd hηr) hadm hodd (by omega)
  rcases htri with ⟨_, h1, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> exact ⟨hne, by omega⟩

private lemma ker_tildeA_lt_lt {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hq_eq_q' : qParam p r a b = qPrimeParam p r a b)
    (hq_lt_β : qParam p r a b < betaParam p r b) :
    (tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
      (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker =
      (AddSubgroup.zmultiples ((p ^ (η - uParam22 p η r a) : ℕ) : ZMod (p ^ r))).prod
        (AddSubgroup.zmultiples ((p ^ (r - η) : ℕ) : ZMod (p ^ r))) := by
  have hp : p.Prime := Fact.out
  have hreg := subsec22Regime_of_odd_lt hodd hηr
  obtain ⟨_, hq_eq_m⟩ := trichotomy_lt_lt hp hodd hηr hadm hq_eq_q' hq_lt_β
  have ha1_pv : ZMod.pVal p r (a - 1) = qParam p r a b := by
    rw [pVal_sub_one_eq_r_sub_eta_add_uParam22 hp hreg (isAdmissiblePrimePowerPair_iff.mp hadm).1,
      ← hq_eq_m]
  have hq'_pv : qPrimeParam p r a b = ZMod.pVal p r (b - a + 1) :=
    qPrimeParam_eq_pVal_b_sub_a_add_one_of_lt_eta hreg hadm hqη
  have huκ : IsUnit κ := isUnit_of_pow_eta_mul_kDoublePrimeUnit_eq hηr hκ
  have hac_pv : ZMod.pVal p r ((a - 1) * (shearCoeffA p η r a b κ : ZMod (p ^ r))) = η := by
    rw [shearCoeffA_cast, show (a - 1) * ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ) =
        ((a - 1) * (p : ZMod (p ^ r)) ^ (η - qParam p r a b)) * (huκ.unit : ZMod (p ^ r)) by
      rw [IsUnit.unit_spec]; ring,
      ZMod.pVal_mul_unit hp, ZMod.pVal_mul_eq_min hp, ha1_pv, ZMod.pVal_pow hp]
    omega
  have hrq : r - qParam p r a b = η - uParam22 p η r a := by omega
  ext ⟨x, y⟩
  rw [mem_ker_tildeA_subsec22_lt_iff_t1 hodd hηr hadm hqη hκ, AddSubgroup.mem_prod,
    ZMod.mem_zmultiples_pow_iff_le_pVal hp (by omega),
    ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r _)]
  dsimp only
  have hba_iff : (b - a + 1) * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) = 0 ↔
      (a - 1) * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) = 0 := by
    rw [mul_eq_zero_iff_sub_pVal_le hp, mul_eq_zero_iff_sub_pVal_le hp, ← hq'_pv, ha1_pv, hq_eq_q']
  rw [hba_iff]
  constructor
  · rintro ⟨haz, ht1⟩
    rw [haz, sub_zero] at ht1
    have hy : r - η ≤ ZMod.pVal p r y := by
      have := (mul_eq_zero_iff_sub_pVal_le hp ((p : ZMod (p ^ r)) ^ η) y).mp ht1
      rw [ZMod.pVal_pow hp] at this; omega
    have hacy : (a - 1) * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y) = 0 := by
      rw [← mul_assoc, mul_eq_zero_iff_sub_pVal_le hp, hac_pv]; exact hy
    have hax : (a - 1) * x = 0 := by rw [mul_add, hacy, zero_add] at haz; exact haz
    exact ⟨by simpa [ha1_pv, hrq] using (mul_eq_zero_iff_sub_pVal_le hp (a - 1) x).mp hax, hy⟩
  · rintro ⟨hx, hy⟩
    have hacy : (a - 1) * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y) = 0 := by
      rw [← mul_assoc, mul_eq_zero_iff_sub_pVal_le hp, hac_pv]; exact hy
    have hax : (a - 1) * x = 0 := by rw [mul_eq_zero_iff_sub_pVal_le hp, ha1_pv, hrq]; exact hx
    have haz : (a - 1) * ((shearCoeffA p η r a b κ : ZMod (p ^ r)) * y + x) = 0 := by
      rw [mul_add, hacy, hax, add_zero]
    have hpηy : (p : ZMod (p ^ r)) ^ η * y = 0 := by
      rw [mul_eq_zero_iff_sub_pVal_le hp, ZMod.pVal_pow hp]; omega
    exact ⟨haz, by rw [hpηy, haz, sub_zero]⟩

/-- Theorem `\label{prop 4.10'}` Third Case, Subcase 2 ($p$ odd, $\eta < r$, $q < \eta$,
$q = q' < \beta$): $a \ne 1$, $r - q = \eta - u$, and `paramSet22_lt_lt p η r a b` is a complete
irredundant set of coset representatives of $\ker T_1 \cap \ker T_2$ modulo $\mathrm{Im}(S)$. -/
theorem theorem_prop_4_10_prime_lt_lt {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_q' : qParam p r a b = qPrimeParam p r a b)
    (hq_lt_β : qParam p r a b < betaParam p r b) :
    a ≠ 1 ∧ r - qParam p r a b = η - uParam22 p η r a ∧
      IsCompleteCosetRepSet ((T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (SZp p η r a b).range
        (paramSet22_lt_lt p η r a b) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hne, hq_eq_m⟩ := trichotomy_lt_lt hp hodd hηr hadm hq_eq_q' hq_lt_β
  refine ⟨hne, by omega, ?_⟩
  have hrep := isCompleteCosetRepSet_of_ker_diag hadm hqη hηr (by omega) (by omega)
    (ker_tildeA_lt_lt hodd hηr hadm hqη (pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b)
      hq_eq_q' hq_lt_β)
  rw [show r - (η - uParam22 p η r a) = qPrimeParam p r a b by omega,
    show qParam p r a b - (r - η) = uParam22 p η r a by omega,
    show η - uParam22 p η r a = r - qPrimeParam p r a b by omega, ← paramSet22_lt_lt_def] at hrep
  exact hrep

/-- Additive group structure of $H^2_{\blackdiamond,\Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})$
in Subcase 2 ($p$ odd, $\eta < r$, $q < \eta$, $q = q' < \beta$):
$H^2 \simeq_+ \mathbb{Z}_{p^{r - \eta + u}} \times \mathbb{Z}_{p^u}$. -/
noncomputable def h2ModelZp_lt_lt_equiv {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq_eq_q' : qParam p r a b = qPrimeParam p r a b)
    (hq_lt_β : qParam p r a b < betaParam p r b) :
    H2ModelZp p η r a b ≃+
      ZMod (p ^ (r - η + uParam22 p η r a)) × ZMod (p ^ uParam22 p η r a) := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, hq_eq_m⟩ := trichotomy_lt_lt hp hodd hηr hadm hq_eq_q' hq_lt_β
  have hκ := pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b
  have e := prodQuotientDirectSumEquiv hp (by omega : η - uParam22 p η r a ≤ r)
    (by omega : r - η ≤ qParam p r a b) (qParam_le_r hp a b)
    (ker_tildeA_lt_lt hodd hηr hadm hqη hκ hq_eq_q' hq_lt_β)
    (range_tildeSA_subsec22_lt_eq hadm hqη hκ)
  exact (PhiABarEquiv (p ^ η) (mulEnd a) (mulEnd b) _).symm.trans
    (e.trans ((zmodAddEquivOfEq (congrArg (p ^ ·) (by omega))).prodCongr
      (zmodAddEquivOfEq (congrArg (p ^ ·) (by omega)))))

/-! ### Subcase 3: $p$ odd, $\eta < r$, $q < \eta$, and $q' = \beta < q$ -/

/-- Parameter set for Subcase 3 ($q' = \beta < q$):
$\{(p^{r - q'} z_1, p^{r - \eta} z_2) : 0 \le z_1 < p^{q'},\, 0 \le z_2 < p^{q + \eta - r}\}$. -/
def paramSet22_lt_q'_eq_β (p η r : ℕ) (a b : ZMod (p ^ r)) : Set (ZMod (p ^ r) × ZMod (p ^ r)) :=
  { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ qPrimeParam p r a b ∧ z₂ < p ^ (qParam p r a b + η - r) ∧
      x = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
        (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) }

/-- Definitional unfolding of `paramSet22_lt_q'_eq_β`. -/
theorem paramSet22_lt_q'_eq_β_def (p η r : ℕ) (a b : ZMod (p ^ r)) :
    paramSet22_lt_q'_eq_β p η r a b =
      { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ qPrimeParam p r a b ∧ z₂ < p ^ (qParam p r a b + η - r) ∧
          x = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
            (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) } := by rfl

/-- Membership characterization for `paramSet22_lt_q'_eq_β`. -/
@[simp, grind =]
theorem mem_paramSet22_lt_q'_eq_β_iff {p η r : ℕ} {a b : ZMod (p ^ r)}
    {x : ZMod (p ^ r) × ZMod (p ^ r)} :
    x ∈ paramSet22_lt_q'_eq_β p η r a b ↔
      ∃ z₁ z₂ : ℕ, z₁ < p ^ qPrimeParam p r a b ∧ z₂ < p ^ (qParam p r a b + η - r) ∧
        x = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
          (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) := by rfl

private lemma trichotomy_lt_q'_eq_β {p η r : ℕ} (hp : p.Prime) (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hq'_eq_β : qPrimeParam p r a b = betaParam p r b)
    (hβ_lt_q : betaParam p r b < qParam p r a b) :
    a ≠ 1 ∧ betaParam p r b = r - η + uParam22 p η r a := by
  obtain ⟨hne, htri, _⟩ := subsec22_trichotomy_of_not_all_eq hp
    (subsec22Regime_of_odd_lt hodd hηr) hadm hodd (by omega)
  rcases htri with ⟨_, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, _⟩ <;> exact ⟨hne, by omega⟩

private noncomputable def kerTildeA_lt_q'_eq_β_equiv {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b κ : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η)
    (hκ : (p : ZMod (p ^ r)) ^ η * κ * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ η)
    (hq'_eq_β : qPrimeParam p r a b = betaParam p r b) :
    ZMod (p ^ betaParam p r b) × ZMod (p ^ η) ≃+
      ↥((tildeT1A (p ^ η) (mulEnd a) (shearCoeffA p η r a b κ)).ker ⊓
        (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffA p η r a b κ)).ker) := by
  have hp : p.Prime := Fact.out
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  set I₁ := AddSubgroup.zmultiples ((p ^ (r - betaParam p r b) : ℕ) : ZMod (p ^ r))
  set I₂ := AddSubgroup.zmultiples ((p ^ (r - η) : ℕ) : ZMod (p ^ r))
  set c := shearCoeffA p η r a b κ
  have e1 : ZMod (p ^ betaParam p r b) ≃+ ↥I₁ :=
    (zmodAddEquivOfEq (congrArg (p ^ ·) (by omega : betaParam p r b =
      r - min (r - betaParam p r b) r))).trans
      (ZMod.zmultiplesPowAddEquiv (p := p) (r := r) (k := r - betaParam p r b) hp).symm
  have e2 : ZMod (p ^ η) ≃+ ↥I₂ :=
    (zmodAddEquivOfEq (congrArg (p ^ ·) (by omega : η = r - min (r - η) r))).trans
      (ZMod.zmultiplesPowAddEquiv (p := p) (r := r) (k := r - η) hp).symm
  let eShear : ↥I₁ × ↥I₂ ≃+
      ↥((tildeT1A (p ^ η) (mulEnd a) c).ker ⊓ (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) c).ker) :=
    { toFun := fun p' ↦ ⟨(PhiA (ZMod (p ^ r)) c).symm (p'.1.1, p'.2.1), by
        rw [PhiA_symm_apply, mem_ker_tildeA_lt_q'_eq_β_iff hodd hηr hadm hqη hκ hq'_eq_β]
        have h1 := (ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r _) p'.1.1).mp p'.1.2
        have h2 := (ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r _) p'.2.1).mp p'.2.2
        have hcancel : (c : ZMod (p ^ r)) * p'.2.1 + (p'.1.1 - (c : ZMod (p ^ r)) * p'.2.1) =
            p'.1.1 := by ring
        rw [zsmul_eq_mul, hcancel]
        exact ⟨h1, h2⟩⟩
      invFun := fun z ↦
        have hz := (mem_ker_tildeA_lt_q'_eq_β_iff hodd hηr hadm hqη hκ hq'_eq_β z.1.1 z.1.2).mp z.2
        (⟨(c : ZMod (p ^ r)) * z.1.2 + z.1.1,
            (ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r _) _).mpr hz.1⟩,
          ⟨z.1.2, (ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r _) _).mpr hz.2⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> simp [PhiA_symm_apply, zsmul_eq_mul]
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp [PhiA_symm_apply, zsmul_eq_mul]
      map_add' := fun _ _ ↦ by ext <;> simp [PhiA_symm_apply, zsmul_eq_mul]; ring }
  exact (e1.prodCongr e2).trans eShear

/-- Theorem `\label{prop 4.10'}` Third Case, Subcase 3 ($p$ odd, $\eta < r$, $q < \eta$,
$q' = \beta < q$): $a \ne 1$, $r - q' = \eta - u$, and `paramSet22_lt_q'_eq_β p η r a b` is a
complete irredundant set of coset representatives of $\ker T_1 \cap \ker T_2$ modulo
$\mathrm{Im}(S)$. -/
theorem theorem_prop_4_10_prime_lt_q'_eq_β {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq'_eq_β : qPrimeParam p r a b = betaParam p r b)
    (hβ_lt_q : betaParam p r b < qParam p r a b) :
    a ≠ 1 ∧ r - qPrimeParam p r a b = η - uParam22 p η r a ∧
      IsCompleteCosetRepSet ((T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (SZp p η r a b).range
        (paramSet22_lt_q'_eq_β p η r a b) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hne, hβ_eq_m⟩ := trichotomy_lt_q'_eq_β hp hodd hηr hadm hq'_eq_β hβ_lt_q
  refine ⟨hne, by omega, ?_⟩
  set κ : ZMod (p ^ r) := (kappaUnit p r a b : ZMod (p ^ r))
  have hκ := pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b
  set c := shearCoeffA p η r a b κ
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hq_ge : r - η ≤ qParam p r a b := by
    have := (remark_cond_si_q_lt_eta hp (subsec22Regime_of_odd_lt hodd hηr) hadm).1; omega
  have : NeZero (p ^ betaParam p r b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ η) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set K := (tildeT1A (p ^ η) (mulEnd a) c).ker ⊓ (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) c).ker
  set L := (tildeSA (p ^ η) (mulEnd a) (mulEnd b) c).range
  set K' : Set (ZMod (p ^ r) × ZMod (p ^ r)) :=
    { x | ∃ z₁ z₂ : ℕ, z₁ < p ^ betaParam p r b ∧ z₂ < p ^ (qParam p r a b + η - r) ∧
      x = ((p : ZMod (p ^ r)) ^ (r - betaParam p r b) * (z₁ : ZMod (p ^ r)) -
          (c : ZMod (p ^ r)) * ((p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))),
        (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) }
  have hRK : K' ⊆ K := by
    rintro _ ⟨z₁, z₂, _, _, rfl⟩
    change (_, _) ∈ (tildeT1A (p ^ η) (mulEnd a) c).ker ⊓
      (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) c).ker
    rw [mem_ker_tildeA_lt_q'_eq_β_iff hodd hηr hadm hqη hκ hq'_eq_β]
    refine ⟨?_, ?_⟩
    · rw [add_sub_cancel, ← ZMod.pow_dvd_iff_le_pVal hp (Nat.sub_le r _)]
      exact ⟨z₁, by rw [Nat.cast_pow]⟩
    · rw [← ZMod.pow_dvd_iff_le_pVal hp (Nat.sub_le r _)]
      exact ⟨z₂, by rw [Nat.cast_pow]⟩
  have hcardK : Nat.card K = p ^ (betaParam p r b + η) := by
    rw [← Nat.card_congr (kerTildeA_lt_q'_eq_β_equiv hodd hηr hadm hqη hκ hq'_eq_β).toEquiv,
      Nat.card_prod, Nat.card_zmod, Nat.card_zmod, pow_add]
  have hcardK' : Nat.card K' = p ^ (betaParam p r b + (qParam p r a b + η - r)) := by
    let f : Fin (p ^ betaParam p r b) × Fin (p ^ (qParam p r a b + η - r)) → K' := fun ⟨z₁, z₂⟩ ↦
      ⟨((p : ZMod (p ^ r)) ^ (r - betaParam p r b) * (z₁.1 : ZMod (p ^ r)) -
          (c : ZMod (p ^ r)) * ((p : ZMod (p ^ r)) ^ (r - η) * (z₂.1 : ZMod (p ^ r))),
        (p : ZMod (p ^ r)) ^ (r - η) * (z₂.1 : ZMod (p ^ r))), ⟨z₁.1, z₂.1, z₁.2, z₂.2, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, fun ⟨_, z₁, z₂, hz₁, hz₂, rfl⟩ ↦ ⟨(⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩), rfl⟩⟩
      rintro ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val heq)
      dsimp only [f] at h1 h2
      have hpv2 : η ≤ ZMod.pVal p r ((z₂ : ZMod (p ^ r)) - (w₂ : ZMod (p ^ r))) := by
        have h := (mul_eq_zero_iff_sub_pVal_le hp ((p : ZMod (p ^ r)) ^ (r - η))
          ((z₂ : ZMod (p ^ r)) - (w₂ : ZMod (p ^ r)))).mp (by rw [mul_sub, sub_eq_zero]; exact h2)
        rw [ZMod.pVal_pow hp] at h; omega
      have hzw2 : z₂ = w₂ := eq_of_le_pVal_natCast_sub hp hηr.le
        (lt_of_lt_of_le hz₂ (Nat.pow_le_pow_right hp.pos (by omega)))
        (lt_of_lt_of_le hw₂ (Nat.pow_le_pow_right hp.pos (by omega))) hpv2
      subst hzw2
      have hpv1 : betaParam p r b ≤ ZMod.pVal p r ((z₁ : ZMod (p ^ r)) - (w₁ : ZMod (p ^ r))) := by
        have h := (mul_eq_zero_iff_sub_pVal_le hp ((p : ZMod (p ^ r)) ^ (r - betaParam p r b))
          ((z₁ : ZMod (p ^ r)) - (w₁ : ZMod (p ^ r)))).mp
            (by rw [mul_sub, sub_eq_zero]; exact sub_left_inj.mp h1)
        rw [ZMod.pVal_pow hp] at h; omega
      have hzw1 : z₁ = w₁ := eq_of_le_pVal_natCast_sub hp hβ_le hz₁ hw₁ hpv1
      subst hzw1; rfl
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, Nat.card_fin, Nat.card_fin,
      pow_add]
  have hrep : IsCompleteCosetRepSet K L K' := by
    refine isCompleteCosetRepSet_of_card (range_tildeSA_le_ker_tildeA_subsec22_lt hadm) hRK ?_ ?_
    · rw [hcardK', natCard_range_tildeSA_subsec22_lt hadm hqη hκ, hcardK, ← pow_add]; congr 1; omega
    · rintro _ ⟨z₁, z₂, hz₁, hz₂, rfl⟩ _ ⟨w₁, w₂, hw₁, hw₂, rfl⟩ hdiff
      rw [mem_range_tildeSA_subsec22_lt_iff hadm hqη hκ] at hdiff
      have hpv2 : qParam p r a b + η - r ≤
          ZMod.pVal p r ((z₂ : ZMod (p ^ r)) - (w₂ : ZMod (p ^ r))) := by
        have h2 : qParam p r a b ≤ ZMod.pVal p r ((p : ZMod (p ^ r)) ^ (r - η) *
            ((z₂ : ZMod (p ^ r)) - (w₂ : ZMod (p ^ r)))) := by simpa [mul_sub] using hdiff.2
        rw [ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp] at h2; omega
      have hzw2 : z₂ = w₂ := eq_of_le_pVal_natCast_sub hp (by omega) hz₂ hw₂ hpv2
      subst hzw2
      have hpv1 : betaParam p r b ≤ ZMod.pVal p r ((z₁ : ZMod (p ^ r)) - (w₁ : ZMod (p ^ r))) := by
        have h := (mul_eq_zero_iff_sub_pVal_le hp _ _).mp
          (by simpa [mul_sub, sub_sub_sub_cancel_right] using hdiff.1 :
            (p : ZMod (p ^ r)) ^ (r - betaParam p r b) *
              ((z₁ : ZMod (p ^ r)) - (w₁ : ZMod (p ^ r))) = 0)
        rw [ZMod.pVal_pow hp] at h; omega
      rw [eq_of_le_pVal_natCast_sub hp hβ_le hz₁ hw₁ hpv1]
  have hmapped := hrep.map_PhiA
  rw [← T1Zp_def, ← T2Zp_def, ← SZp_def] at hmapped
  have hset : PhiA (ZMod (p ^ r)) c '' K' = paramSet22_lt_q'_eq_β p η r a b := by
    ext ⟨u, v⟩
    simp only [Set.mem_image, mem_paramSet22_lt_q'_eq_β_iff, PhiA_apply, zsmul_eq_mul, hq'_eq_β]
    exact ⟨fun ⟨_, ⟨z₁, z₂, hz₁, hz₂, rfl⟩, huv⟩ ↦
        ⟨z₁, z₂, hz₁, hz₂, by simpa [sub_add_cancel] using huv.symm⟩,
      fun ⟨z₁, z₂, hz₁, hz₂, huv⟩ ↦
        ⟨((p : ZMod (p ^ r)) ^ (r - betaParam p r b) * (z₁ : ZMod (p ^ r)) -
            (c : ZMod (p ^ r)) * ((p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))),
          (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))),
        ⟨z₁, z₂, hz₁, hz₂, rfl⟩, by simpa [sub_add_cancel] using huv.symm⟩⟩
  rwa [hset] at hmapped

/-- Repaired additive group structure of
$H^2_{\blackdiamond,\Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})$ in Subcase 3 ($p$ odd,
$\eta < r$, $q < \eta$, $q' = \beta < q$):
$H^2 \simeq_+ \mathbb{Z}_{p^q} \times \mathbb{Z}_{p^{\beta + \eta - r}}$.
(This repairs the erroneous exponent $\max(\beta, q - r + \eta)$ stated in the paper's Second Case
of the $H^2$ structure theorem.) -/
noncomputable def h2ModelZp_lt_q'_eq_β_equiv {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq'_eq_β : qPrimeParam p r a b = betaParam p r b)
    (hβ_lt_q : betaParam p r b < qParam p r a b) :
    H2ModelZp p η r a b ≃+
      ZMod (p ^ qParam p r a b) × ZMod (p ^ (betaParam p r b + η - r)) := by
  have hp : p.Prime := Fact.out
  set κ : ZMod (p ^ r) := (kappaUnit p r a b : ZMod (p ^ r))
  have hκ := pow_eta_mul_kappaUnit_mul_kDoublePrimeUnit (η := η) a b
  set c := shearCoeffA p η r a b κ
  set K := (tildeT1A (p ^ η) (mulEnd a) c).ker ⊓ (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) c).ker
  set L := (tildeSA (p ^ η) (mulEnd a) (mulEnd b) c).range
  set Q := ↥K ⧸ L.comap K.subtype
  have hβ_ge : r - η ≤ betaParam p r b := by
    have := le_trans ((remark_1_11_iff hp b).mp (isAdmissiblePrimePowerPair_iff.mp hadm).2)
      (min_le_right _ _); omega
  have hq_le : qParam p r a b ≤ r := qParam_le_r hp a b
  have : NeZero (p ^ betaParam p r b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ η) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have eK := kerTildeA_lt_q'_eq_β_equiv hodd hηr hadm hqη hκ hq'_eq_β
  let f : ZMod (p ^ betaParam p r b) × ZMod (p ^ η) →+ Q :=
    (QuotientAddGroup.mk' (L.comap K.subtype)).comp eK.toAddMonoidHom
  have hcardK : Nat.card K = p ^ (betaParam p r b + η) := by
    rw [← Nat.card_congr eK.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, pow_add]
  have hcardQ : Nat.card Q = p ^ (betaParam p r b + η - (r - qParam p r a b)) :=
    natCard_quotient_tildeA_subsec22_lt hadm hqη hκ hcardK (by omega)
  have hnsmul : ∀ g : Q, p ^ qParam p r a b • g = 0 := by
    intro g
    rcases QuotientAddGroup.mk_surjective g with ⟨z, rfl⟩
    rw [pow_nsmul_mk_eq_zero_iff_subsec22_lt hadm hqη hκ z (qParam p r a b)]
    have hz := (mem_ker_tildeA_lt_q'_eq_β_iff hodd hηr hadm hqη hκ hq'_eq_β z.1.1 z.1.2).mp z.2
    have hcy : r - qParam p r a b ≤ ZMod.pVal p r ((c : ZMod (p ^ r)) * z.1.2) := by
      rw [shearCoeffA_cast, show ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * κ) * z.1.2 =
          ((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * z.1.2) *
            (kappaUnit p r a b : ZMod (p ^ r)) by ring,
        ZMod.pVal_mul_unit hp, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]
      omega
    have hsub := ZMod.pVal_sub_ge_min hp ((c : ZMod (p ^ r)) * z.1.2 + z.1.1)
      ((c : ZMod (p ^ r)) * z.1.2)
    rw [add_sub_cancel_left] at hsub
    have hz1 : r - betaParam p r b ≤ ZMod.pVal p r ((c : ZMod (p ^ r)) * z.1.2 + z.1.1) := hz.1
    exact ⟨by omega, by omega⟩
  have hex : ∃ g : Q, addOrderOf g = p ^ qParam p r a b := by
    set x0 : ZMod (p ^ r) := -(c : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ (r - η)
    set y0 : ZMod (p ^ r) := (p : ZMod (p ^ r)) ^ (r - η)
    have hmem : (x0, y0) ∈ K := by
      change (x0, y0) ∈ (tildeT1A (p ^ η) (mulEnd a) c).ker ⊓
        (tildeT2A (p ^ η) (mulEnd a) (mulEnd b) c).ker
      rw [mem_ker_tildeA_lt_q'_eq_β_iff hodd hηr hadm hqη hκ hq'_eq_β]
      refine ⟨?_, ?_⟩
      · rw [show (c : ZMod (p ^ r)) * y0 + x0 = 0 by dsimp [x0, y0]; ring, ZMod.pVal_zero]
        exact Nat.sub_le r _
      · dsimp [y0]; rw [ZMod.pVal_pow hp]; omega
    refine ⟨QuotientAddGroup.mk ⟨(x0, y0), hmem⟩, ?_⟩
    rw [addOrderOf_mk_eq_prime_pow_subsec22_lt hadm hqη hκ]
    have hx0_pv : ZMod.pVal p r x0 = r - qParam p r a b := by
      have hx0_eq : x0 = -((p : ZMod (p ^ r)) ^ (r - qParam p r a b) *
          (kappaUnit p r a b : ZMod (p ^ r))) := by
        dsimp [x0, c, κ]; rw [shearCoeffA_cast]
        calc _ = -(((p : ZMod (p ^ r)) ^ (η - qParam p r a b) * (p : ZMod (p ^ r)) ^ (r - η)) *
                (kappaUnit p r a b : ZMod (p ^ r))) := by ring
          _ = -((p : ZMod (p ^ r)) ^ (r - qParam p r a b) *
                (kappaUnit p r a b : ZMod (p ^ r))) := by rw [← pow_add]; congr 3; omega
      rw [hx0_eq, ZMod.pVal_neg hp, ZMod.pVal_pow_mul_unit hp (Nat.sub_le r _)]
    have hy0_pv : ZMod.pVal p r y0 = r - η := by dsimp [y0]; rw [ZMod.pVal_pow hp]; omega
    rw [hx0_pv, hy0_pv]; congr 1; omega
  have hstruc := AddCommGroup.addEquiv_zmod_prime_pow_prod_of_surjective_prod_zmod hp f
    ((QuotientAddGroup.mk'_surjective _).comp eK.surjective) hcardQ hnsmul hex
  exact (PhiABarEquiv (p ^ η) (mulEnd a) (mulEnd b) c).symm.trans
    ((Classical.choice hstruc.2.2).trans
      ((AddEquiv.refl _).prodCongr (zmodAddEquivOfEq (congrArg (p ^ ·) (by omega)))))

/-- Universal disproof of the paper's stated $H^2$ group structure in Subcase 3 ($p$ odd,
$\eta < r$, $q < \eta$, $q' = \beta < q$): in every instance of this subcase, the true exponent
is $p^q$ while the paper's stated exponent is $p^{\max(\beta, q + \eta - r)} < p^q$, so
$H^2 \not\simeq_+ \mathbb{Z}_{p^{\max(\beta, q + \eta - r)}} \times
\mathbb{Z}_{p^{\beta + (q + \eta - r) - \max(\beta, q + \eta - r)}}$. -/
theorem isEmpty_h2ModelZp_lt_q'_eq_β_paper_formula {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hqη : qParam p r a b < η) (hq'_eq_β : qPrimeParam p r a b = betaParam p r b)
    (hβ_lt_q : betaParam p r b < qParam p r a b) :
    IsEmpty (H2ModelZp p η r a b ≃+
      ZMod (p ^ max (betaParam p r b) (qParam p r a b + η - r)) ×
      ZMod (p ^ (betaParam p r b + (qParam p r a b + η - r) -
        max (betaParam p r b) (qParam p r a b + η - r)))) := by
  have hp : p.Prime := Fact.out
  set M := max (betaParam p r b) (qParam p r a b + η - r)
  set M₂ := betaParam p r b + (qParam p r a b + η - r) - M
  have hM₂_le : M₂ ≤ M := by omega
  have hM_lt_q : M < qParam p r a b := by omega
  refine ⟨fun e ↦ ?_⟩
  let e' : ZMod (p ^ qParam p r a b) × ZMod (p ^ (betaParam p r b + η - r)) ≃+
      ZMod (p ^ M) × ZMod (p ^ M₂) :=
    (h2ModelZp_lt_q'_eq_β_equiv hodd hηr hadm hqη hq'_eq_β hβ_lt_q).symm.trans e
  have hann : ∀ w : ZMod (p ^ M) × ZMod (p ^ M₂), p ^ M • w = 0 := by
    intro ⟨w₁, w₂⟩
    simp only [Prod.smul_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    refine ⟨?_, ?_⟩
    · rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p hM₂_le), zero_mul]
  have h0 : p ^ M • ((1 : ZMod (p ^ qParam p r a b)), (0 : ZMod (p ^ (betaParam p r b + η - r)))) =
      0 := e'.injective (by rw [map_nsmul, map_zero, hann])
  have h1 : ((p ^ M : ℕ) : ZMod (p ^ qParam p r a b)) = 0 := by
    simpa [nsmul_eq_mul] using congrArg Prod.fst h0
  have hle : qParam p r a b ≤ M :=
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ((ZMod.natCast_eq_zero_iff _ _).mp h1)
  omega

/-- Concrete genuine-carrier counterexample to the paper's stated Subcase 3 $H^2$ formula:
for $(p, \eta, r, a, b) = (3, 5, 6, 55, 27)$, all standing and local hypotheses of Subcase 3 hold
with $\beta = q' = 3 < q = 4 < \eta = 5 < r = 6$, the true cohomology group is
$H^2 \simeq_+ \mathbb{Z}_{3^4} \times \mathbb{Z}_{3^2}$, and it is not isomorphic to the paper's
claimed $\mathbb{Z}_{3^3} \times \mathbb{Z}_{3^3}$. -/
theorem counterexample_h2ModelZp_lt_q'_eq_β :
    Odd 3 ∧ 5 < 6 ∧
      IsAdmissiblePrimePowerPair 3 5 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) ∧
      qParam 3 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) < 5 ∧
      qPrimeParam 3 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) =
        betaParam 3 6 (27 : ZMod (3 ^ 6)) ∧
      betaParam 3 6 (27 : ZMod (3 ^ 6)) <
        qParam 3 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) ∧
      Nonempty (H2ModelZp 3 5 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) ≃+
        ZMod (3 ^ 4) × ZMod (3 ^ 2)) ∧
      IsEmpty (H2ModelZp 3 5 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) ≃+
        ZMod (3 ^ 3) × ZMod (3 ^ 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp3 : Nat.Prime 3 := Fact.out
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hηr : 5 < 6 := by decide
  have hadm : IsAdmissiblePrimePowerPair 3 5 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) := by
    rw [isAdmissiblePrimePowerPair_iff]; exact ⟨by decide, by decide, by decide⟩
  have hβ : betaParam 3 6 (27 : ZMod (3 ^ 6)) = 3 := by
    have hval : (27 : ZMod (3 ^ 6)) = ((3 : ℕ) : ZMod (3 ^ 6)) ^ 3 := by decide
    rw [betaParam_def, hval, ZMod.pVal_pow hp3]; decide
  have hq : qParam 3 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) = 4 := by
    have hval : (27 : ZMod (3 ^ 6)) * 55 + 55 - 1 = ((3 : ℕ) : ZMod (3 ^ 6)) ^ 4 := by decide
    rw [qParam_def, hval, ZMod.pVal_pow hp3]; decide
  have hq' : qPrimeParam 3 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) = 3 := by
    have hval : (27 : ZMod (3 ^ 6)) * 55 - 55 + 1 = -(((3 : ℕ) : ZMod (3 ^ 6)) ^ 3) := by decide
    rw [qPrimeParam_def, hval, ZMod.pVal_neg hp3, ZMod.pVal_pow hp3]; decide
  have hqη : qParam 3 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) < 5 := by rw [hq]; decide
  have hq'_eq_β : qPrimeParam 3 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) =
      betaParam 3 6 (27 : ZMod (3 ^ 6)) := by rw [hq', hβ]
  have hβ_lt_q : betaParam 3 6 (27 : ZMod (3 ^ 6)) <
      qParam 3 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) := by rw [hβ, hq]; decide
  have htrue : Nonempty (H2ModelZp 3 5 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) ≃+
      ZMod (3 ^ 4) × ZMod (3 ^ 2)) := by
    have e := h2ModelZp_lt_q'_eq_β_equiv hodd hηr hadm hqη hq'_eq_β hβ_lt_q
    rw [hq, hβ] at e; exact ⟨e⟩
  have hfalse : IsEmpty (H2ModelZp 3 5 6 (55 : ZMod (3 ^ 6)) (27 : ZMod (3 ^ 6)) ≃+
      ZMod (3 ^ 3) × ZMod (3 ^ 3)) := by
    have hemp := isEmpty_h2ModelZp_lt_q'_eq_β_paper_formula hodd hηr hadm hqη hq'_eq_β hβ_lt_q
    rw [hβ, hq] at hemp; exact hemp
  exact ⟨hodd, hηr, hadm, hqη, hq'_eq_β, hβ_lt_q, htrue, hfalse⟩

end Papers.arxiv_2606_05520
