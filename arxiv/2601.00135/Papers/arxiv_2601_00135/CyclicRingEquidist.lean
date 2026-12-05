module

public import Papers.arxiv_2601_00135.Defs

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Zi Li Lim, Akshat Mudgal,
   "Generalised Fermat equations in dense variables over finite fields and rings",
   arXiv:2601.00135, https://arxiv.org/abs/2601.00135. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Equidistribution of Powers in Bohr Sets and Wrappers over Cyclic Rings

This module formalizes Section 5.1 of Chow–Lim–Mudgal (`arXiv:2601.00135`), establishing
average Fourier decay for inhomogeneous Bohr sets over $\mathbb{Z}/p^m\mathbb{Z}$ and
equidistribution of polynomial power tuples $(c_1 x^{i_1}, \dots, c_r x^{i_r})$ in Bohr sets and
$(\tau_j, d_j)$-wrappers modulo prime powers and rough composite integers $N$.

## Main declarations

- `Papers.arxiv_2601_00135.lem5_1_bohr_fourier_decay_prime_pow`: average Fourier $L^1$ decay
  $\|\widehat{\mathbf{1}_B}\|_1 \le (4 \log p^m)^d$ for rank-$d$ convex Bohr sets in
  $\mathbb{Z}/p^m\mathbb{Z}$.
- `Papers.arxiv_2601_00135.prop5_2_equidistribution_prime_pow`: power-saving equidistribution
  in rank-$d$ Bohr sets modulo $p^m$ for $1 \le i_1 < \dots < i_r < p$.
- `Papers.arxiv_2601_00135.prop5_3_equidistribution_mod_n`: CRT-sliced equidistribution in
  rank-$d$ Bohr sets modulo $N = \prod_{u=1}^t p_u^{m_u}$ with all $p_u > i_r$.
- `Papers.arxiv_2601_00135.cor5_4_equidistribution_wrappers`: extension to families of
  $(\tau_j, d_j)$-wrappers with $\tau_j \ge D^{-1}$ and $d_j \le D$.

## Source correspondence

Corresponds to `DenseFermat.tex` Section 5.1 (lines 1235–1370):
- `\label{Fourier decay prime power}`: `lem5_1_bohr_fourier_decay_prime_pow`.
- `\label{equidistribution prime power}`: `prop5_2_equidistribution_prime_pow`.
- `\label{equidistribution mod N}`: `prop5_3_equidistribution_mod_n`.
- `\label{equidistribution wrappers}`: `cor5_4_equidistribution_wrappers`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2601_00135

/-! ### 1. Elementary Fourier, Logarithmic, and Modular Progression Helpers -/

private lemma zmodAddEquiv_apply_eq_stdAddChar {N : ℕ} [NeZero N] (ξ x : ZMod N) :
    ((AddChar.zmodAddEquiv (n := N) ξ) x : ℂ) = (ZMod.stdAddChar (ξ * x) : ℂ) := by
  rw [AddChar.zmodAddEquiv_apply]
  let ξZ : ℤ := (ξ.val : ℤ)
  let xZ : ℤ := (x.val : ℤ)
  have hξ : (ξZ : ZMod N) = ξ := by simp [ξZ]
  have hx : (xZ : ZMod N) = x := by simp [xZ]
  change ((AddChar.zmod N ξ x : Circle) : ℂ) = _
  rw [← hξ, ← hx, AddChar.zmod_intCast, Circle.coe_exp, ← Int.cast_mul (α := ZMod N),
    ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma addChar_sum {G ι : Type*} [AddCommMonoid G] (ψ : AddChar G ℂ)
    (s : Finset ι) (f : ι → G) :
    (ψ (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ψ (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, AddChar.map_add_eq_mul]

private lemma paperL1Norm_paperHat_indicator_eq_zmod {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    paperL1Norm (paperHat (fun x : ZMod N ↦ if x ∈ S then (1 : ℂ) else 0)) =
      (N : ℝ)⁻¹ * ∑ ξ : ZMod N, ‖ZMod.indicatorFourierSum S ξ‖ := by
  rw [paperL1Norm_apply, Fintype.card_eq_nat_card, Nat.card_zmod]
  congr 1
  refine (Fintype.sum_equiv (AddChar.zmodAddEquiv (n := N)).toEquiv _ _ fun ξ ↦ ?_).symm
  simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, paperHat_indicator,
    ZMod.indicatorFourierSum_def]
  exact congrArg norm (Finset.sum_congr rfl fun x _ ↦
    (zmodAddEquiv_apply_eq_stdAddChar ξ x).symm)

private lemma one_le_four_mul_log {M : ℕ} (hM : 2 ≤ M) : (1 : ℝ) ≤ 4 * Real.log M := by
  have h12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h12
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h12 hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith
  have hexp1 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog1 : (1 : ℝ) ≤ Real.log ((2 : ℝ) ^ (4 : ℕ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (hexp1.trans (by norm_num))
  rw [Real.log_pow, Nat.cast_ofNat] at hlog1
  linarith [Real.log_le_log two_pos (by exact_mod_cast hM : (2 : ℝ) ≤ M)]

private lemma coe_unitAddCircle_fract_shift_eq (a r : ℝ) :
    ((a + Int.fract (r - a) : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-(⌊r - a⌋), ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.fract]
  ring

private lemma toAddCircle_mem_image_iff_exists_intCast {M : ℕ} [NeZero M] (y : ZMod M)
    (I : Set ℝ) :
    (ZMod.toAddCircle y : UnitAddCircle) ∈ ((↑) '' I) ↔
      ∃ j : ℤ, (j : ZMod M) = y ∧ (j : ℝ) / M ∈ I := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  constructor
  · rintro ⟨t, htI, hty⟩
    have hsub : ((t - (y.val : ℝ) / M : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hty, ZMod.toAddCircle_apply, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at hsub
    obtain ⟨k, hk⟩ := hsub
    simp only [zsmul_eq_mul, mul_one] at hk
    refine ⟨(y.val : ℤ) + k * (M : ℤ), ?_, ?_⟩
    · push_cast; simp
    · have hdiv : (((y.val : ℤ) + k * (M : ℤ) : ℤ) : ℝ) / M = (y.val : ℝ) / M + (k : ℝ) := by
        push_cast; field_simp [hM_pos.ne']
      rw [hdiv, show (y.val : ℝ) / M + (k : ℝ) = t by linarith [hk]]
      exact htI
  · rintro ⟨j, rfl, hjI⟩
    refine ⟨(j : ℝ) / M, hjI, ?_⟩
    rw [ZMod.toAddCircle_intCast]

private lemma isUnitStepProgression_filter_toAddCircle_mem_image
    {M : ℕ} [NeZero M] {b : ZMod M} (hb : IsUnit b) {I : Set ℝ} (hI : Convex ℝ I) :
    ZMod.IsUnitStepProgression
      (@Finset.filter (ZMod M)
        (fun x ↦ (ZMod.toAddCircle (b * x) : UnitAddCircle) ∈ ((↑) '' I))
        (Classical.decPred _) Finset.univ) := by
  classical
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  by_cases hbdd : BddBelow I ∧ BddAbove I
  · obtain ⟨a, ha⟩ := hbdd.1
    obtain ⟨c, hc⟩ := hbdd.2
    let F : Finset ℤ := (Finset.Icc ⌊(M : ℝ) * a⌋ ⌈(M : ℝ) * c⌉).filter
      fun j : ℤ ↦ (j : ℝ) / M ∈ I
    have hmemF : ∀ j : ℤ, j ∈ F ↔ (j : ℝ) / M ∈ I := fun j ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun h ↦ h.2, fun hjI ↦ ⟨⟨?_, ?_⟩, hjI⟩⟩
      · have hja : (M : ℝ) * a ≤ (j : ℝ) := by
          have := ha hjI; rwa [le_div_iff₀ hM_pos, mul_comm] at this
        exact Int.cast_le.mp ((Int.floor_le ((M : ℝ) * a)).trans hja)
      · have hjc : (j : ℝ) ≤ (M : ℝ) * c := by
          have := hc hjI; rwa [div_le_iff₀ hM_pos, mul_comm] at this
        exact Int.cast_le.mp (hjc.trans (Int.le_ceil ((M : ℝ) * c)))
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · have hfilt : (@Finset.filter (ZMod M)
          (fun x ↦ (ZMod.toAddCircle (b * x) : UnitAddCircle) ∈ ((↑) '' I))
          (Classical.decPred _) Finset.univ) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨j, _, hjI⟩ :=
          (toAddCircle_mem_image_iff_exists_intCast (b * x) I).mp (Finset.mem_filter.mp hx).2
        have hjF : j ∈ F := (hmemF j).mpr hjI
        rw [hFe] at hjF
        exact Finset.notMem_empty j hjF
      rw [hfilt]
      exact ZMod.isUnitStepProgression_empty
    · let u := F.min' hFne
      let v := F.max' hFne
      have huI : (u : ℝ) / M ∈ I := (hmemF u).mp (Finset.min'_mem F hFne)
      have hvI : (v : ℝ) / M ∈ I := (hmemF v).mp (Finset.max'_mem F hFne)
      have hFIcc : F = Finset.Icc u v := by
        ext j
        rw [Finset.mem_Icc]
        refine ⟨fun hj ↦ ⟨Finset.min'_le F j hj, Finset.le_max' F j hj⟩, fun ⟨huj, hjv⟩ ↦ ?_⟩
        rw [hmemF]
        exact hI.ordConnected.out huI hvI
          ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr huj) hM_pos.le,
           div_le_div_of_nonneg_right (Int.cast_le.mpr hjv) hM_pos.le⟩
      have hfilt : (@Finset.filter (ZMod M)
            (fun x ↦ (ZMod.toAddCircle (b * x) : UnitAddCircle) ∈ ((↑) '' I))
            (Classical.decPred _) Finset.univ) =
          Finset.univ.filter (fun x : ZMod M ↦ ∃ j ∈ Finset.Icc u v, (j : ZMod M) = b * x) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          toAddCircle_mem_image_iff_exists_intCast, Finset.mem_Icc]
        refine ⟨fun ⟨j, hjx, hjI⟩ ↦ ?_, fun ⟨j, ⟨huj, hjv⟩, hjx⟩ ↦ ?_⟩
        · have hjIcc : j ∈ Finset.Icc u v := hFIcc ▸ (hmemF j).mpr hjI
          exact ⟨j, Finset.mem_Icc.mp hjIcc, hjx⟩
        · have hjF : j ∈ F := hFIcc ▸ Finset.mem_Icc.mpr ⟨huj, hjv⟩
          exact ⟨j, hjx, (hmemF j).mp hjF⟩
      rw [hfilt]
      convert ZMod.isUnitStepProgression_filter_exists_intCast_mem_Icc u v hb
  · have hI_ne : I.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      exact hbdd ⟨bddBelow_empty, bddAbove_empty⟩
    obtain ⟨t₀, ht₀⟩ := hI_ne
    have huniv : ∀ z : UnitAddCircle, z ∈ ((↑) '' I) := fun z ↦ by
      let r : ℝ := AddCircle.equivIco 1 0 z
      have hrz : (r : UnitAddCircle) = z := AddCircle.coe_equivIco (y := z)
      rw [← hrz]
      rcases not_and_or.mp hbdd with hnb | hna
      · obtain ⟨t₁, ht₁, ht₁_lt⟩ := not_bddBelow_iff.mp hnb (t₀ - 1)
        let t : ℝ := (t₀ - 1) + Int.fract (r - (t₀ - 1))
        have htI : t ∈ I := hI.ordConnected.out ht₁ ht₀
          ⟨by linarith [Int.fract_nonneg (r - (t₀ - 1))],
           by linarith [Int.fract_lt_one (r - (t₀ - 1))]⟩
        exact ⟨t, htI, coe_unitAddCircle_fract_shift_eq (t₀ - 1) r⟩
      · obtain ⟨t₁, ht₁, ht₁_gt⟩ := not_bddAbove_iff.mp hna (t₀ + 1)
        let t : ℝ := t₀ + Int.fract (r - t₀)
        have htI : t ∈ I := hI.ordConnected.out ht₀ ht₁
          ⟨by linarith [Int.fract_nonneg (r - t₀)],
           by linarith [Int.fract_lt_one (r - t₀)]⟩
        exact ⟨t, htI, coe_unitAddCircle_fract_shift_eq t₀ r⟩
    have hfilt : (@Finset.filter (ZMod M)
          (fun x ↦ (ZMod.toAddCircle (b * x) : UnitAddCircle) ∈ ((↑) '' I))
          (Classical.decPred _) Finset.univ) = Finset.univ := by
      ext x
      simp [huniv _]
    rw [hfilt]
    exact ZMod.isUnitStepProgression_univ M

/-! ### 2. Lemma 5.1: Average Fourier Decay of Bohr Sets Modulo Prime Powers -/

private lemma stdAddChar_mul_eq_of_dvd {N A B : ℕ} [NeZero N] [NeZero A] [NeZero B]
    (hN : N = A * B) (n : ℤ) :
    (ZMod.stdAddChar (N := N) (((A : ℤ) * n : ℤ) : ZMod N) : ℂ) =
      (ZMod.stdAddChar (N := B) (n : ZMod B) : ℂ) := by
  have hA : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne A)
  have hB : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hNC : (N : ℂ) = (A : ℂ) * (B : ℂ) := by exact_mod_cast hN
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, hNC]
  congr 1; push_cast; field_simp [hA, hB]

private lemma zmod_split_bijective {N A B : ℕ} [NeZero N] [NeZero A] [NeZero B] (hN : N = A * B) :
    Function.Bijective (fun qy : ZMod A × ZMod B ↦
      ((qy.1.val + A * qy.2.val : ℕ) : ZMod N)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [ZMod.card, hN]⟩
  intro qy₁ qy₂ heq
  have hA_pos : 0 < A := NeZero.pos A
  have hlt : ∀ qy : ZMod A × ZMod B, qy.1.val + A * qy.2.val < N := fun qy ↦ by
    calc qy.1.val + A * qy.2.val
        < A + A * qy.2.val := Nat.add_lt_add_right qy.1.val_lt _
      _ = A * (qy.2.val + 1) := by ring
      _ ≤ A * B := Nat.mul_le_mul_left A qy.2.val_lt
      _ = N := hN.symm
  have hnat : qy₁.1.val + A * qy₁.2.val = qy₂.1.val + A * qy₂.2.val := by
    have h := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (hlt qy₁), ZMod.val_natCast_of_lt (hlt qy₂)] at h
  have h1 : qy₁.1.val = qy₂.1.val := by
    have hm := congrArg (· % A) hnat
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt qy₁.1.val_lt, Nat.mod_eq_of_lt qy₂.1.val_lt] at hm
  have h2 : qy₁.2.val = qy₂.2.val := by
    have hd := congrArg (· / A) hnat
    rwa [Nat.add_mul_div_left _ _ hA_pos, Nat.add_mul_div_left _ _ hA_pos,
      Nat.div_eq_of_lt qy₁.1.val_lt, Nat.div_eq_of_lt qy₂.1.val_lt, zero_add, zero_add] at hd
  exact Prod.ext (ZMod.val_injective A h1) (ZMod.val_injective B h2)

private lemma lem5_1_rank1 (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (β : ZMod (p ^ m)) (I : Set ℝ) (hI : Convex ℝ I) :
    paperL1Norm (paperHat (fun x : ZMod (p ^ m) ↦
      if x ∈ zmodBohrSet (p ^ m) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ I) then (1 : ℂ) else 0)) ≤
      4 * Real.log ((p ^ m : ℕ) : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  have hpm_ge2 : 2 ≤ p ^ m := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hlog_ge1 : (1 : ℝ) ≤ 4 * Real.log ((p ^ m : ℕ) : ℝ) := one_le_four_mul_log hpm_ge2
  set B := zmodBohrSet (p ^ m) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ I)
  by_cases hβ0 : β = 0
  · subst hβ0
    by_cases h0 : (0 : UnitAddCircle) ∈ ((↑) '' I)
    · have hB_univ : B = Finset.univ := by ext x; simp [B, h0]
      have hind : (fun x : ZMod (p ^ m) ↦ if x ∈ B then (1 : ℂ) else 0) = fun _ ↦ 1 := by
        ext x; simp [hB_univ]
      rw [hind, paperL1Norm_paperHat_eq_spectralNorm, AddChar.spectralNorm_const, norm_one]
      exact hlog_ge1
    · have hB_empty : B = ∅ := by ext x; simp [B, h0]
      have hind : (fun x : ZMod (p ^ m) ↦ if x ∈ B then (1 : ℂ) else 0) = 0 := by
        ext x; simp [hB_empty]
      rw [hind, paperL1Norm_paperHat_eq_spectralNorm, AddChar.spectralNorm_zero]
      linarith
  · have hβval_pos : 0 < β.val := ZMod.val_pos.mpr hβ0
    have hβval_lt : β.val < p ^ m := β.val_lt
    let S : Finset ℕ := (Finset.range m).filter (fun k ↦ p ^ k ∣ β.val)
    have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, by simp⟩
    let ℓ : ℕ := S.max' ⟨0, h0S⟩
    have hℓ_mem := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
    have hℓ_lt : ℓ < m := Finset.mem_range.mp hℓ_mem.1
    have hℓ_dvd : p ^ ℓ ∣ β.val := hℓ_mem.2
    let b₀ : ℕ := β.val / p ^ ℓ
    have hb₀_eq : β.val = p ^ ℓ * b₀ := (Nat.mul_div_cancel' hℓ_dvd).symm
    have hndvd : ¬ p ∣ b₀ := fun hdvd ↦ by
      have hsucc_dvd : p ^ (ℓ + 1) ∣ β.val := by
        rw [hb₀_eq, pow_succ]; exact mul_dvd_mul_left (p ^ ℓ) hdvd
      by_cases hlt1 : ℓ + 1 < m
      · have hle := Finset.le_max' S (ℓ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt1,
          hsucc_dvd⟩)
        change ℓ + 1 ≤ ℓ at hle; omega
      · have hm_eq : ℓ + 1 = m := by omega
        rw [hm_eq] at hsucc_dvd
        exact absurd (Nat.le_of_dvd hβval_pos hsucc_dvd) (not_le.mpr hβval_lt)
    let K : ℕ := m - ℓ
    have hK_pos : 1 ≤ K := by omega
    have hKm_add : K + ℓ = m := Nat.sub_add_cancel hℓ_lt.le
    have hpm_eq : p ^ m = p ^ K * p ^ ℓ := by rw [← pow_add, hKm_add]
    have hpK_ge2 : 2 ≤ p ^ K := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    have hcop : Nat.Coprime b₀ (p ^ K) :=
      (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right K
    let b₀' : ZMod (p ^ K) := (b₀ : ZMod (p ^ K))
    have hb₀' : IsUnit b₀' := (ZMod.isUnit_iff_coprime b₀ (p ^ K)).mpr hcop
    let Q : Finset (ZMod (p ^ K)) := Finset.univ.filter
      fun q : ZMod (p ^ K) ↦ (ZMod.toAddCircle (b₀' * q) : UnitAddCircle) ∈ ((↑) '' I)
    have hQ : ZMod.IsUnitStepProgression Q := by
      convert isUnitStepProgression_filter_toAddCircle_mem_image hb₀' hI
    have hmemB : ∀ (q : ZMod (p ^ K)) (y : ZMod (p ^ ℓ)),
        (((q.val + p ^ K * y.val : ℕ) : ZMod (p ^ m)) ∈ B) ↔ q ∈ Q := fun q y ↦ by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
      dsimp [B]
      rw [mem_zmodBohrSet_iff, Fin.forall_fin_one]
      have harg : β * ((q.val + p ^ K * y.val : ℕ) : ZMod (p ^ m)) =
          ((p ^ ℓ * (b₀ * q.val) : ℕ) : ZMod (p ^ m)) := by
        calc β * ((q.val + p ^ K * y.val : ℕ) : ZMod (p ^ m))
            = ((β.val : ℕ) : ZMod (p ^ m)) * ((q.val + p ^ K * y.val : ℕ) : ZMod (p ^ m)) := by
              rw [ZMod.natCast_zmod_val]
          _ = (((p ^ ℓ * b₀) * (q.val + p ^ K * y.val) : ℕ) : ZMod (p ^ m)) := by
              rw [← hb₀_eq, Nat.cast_mul]
          _ = ((p ^ ℓ * (b₀ * q.val) + p ^ m * (b₀ * y.val) : ℕ) : ZMod (p ^ m)) := by
              congr 1; rw [hpm_eq]; ring
          _ = ((p ^ ℓ * (b₀ * q.val) : ℕ) : ZMod (p ^ m)) := by
              rw [Nat.cast_add, Nat.cast_mul (p ^ m), ZMod.natCast_self, zero_mul, add_zero]
      have hcirc :
          ZMod.toAddCircle (N := p ^ m) (β * ((q.val + p ^ K * y.val : ℕ) : ZMod (p ^ m))) =
            ZMod.toAddCircle (N := p ^ K) (b₀' * q) := by
        rw [harg]
        have hL : ((p ^ ℓ * (b₀ * q.val) : ℕ) : ZMod (p ^ m)) =
            (((p ^ ℓ * (b₀ * q.val) : ℕ) : ℤ) : ZMod (p ^ m)) := by simp
        have hR : b₀' * q = (((b₀ * q.val : ℕ) : ℤ) : ZMod (p ^ K)) := by
          dsimp [b₀']; push_cast; simp
        rw [hL, hR, ZMod.toAddCircle_intCast, ZMod.toAddCircle_intCast]
        congr 1
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [show ((p ^ m : ℕ) : ℝ) = ((p ^ K : ℕ) : ℝ) * ((p ^ ℓ : ℕ) : ℝ) by exact_mod_cast hpm_eq]
        push_cast; field_simp [hp_ne]
      rw [hcirc]
    have hsplit_ind : ∀ ξ : ZMod (p ^ m),
        ZMod.indicatorFourierSum B ξ =
          (∑ q ∈ Q, (ZMod.stdAddChar (N := p ^ m) (ξ * (q.val : ZMod (p ^ m))) : ℂ)) *
            (if (ξ.val : ZMod (p ^ ℓ)) = 0 then ((p ^ ℓ : ℕ) : ℂ) else 0) := fun ξ ↦ by
      rw [ZMod.indicatorFourierSum_def, ← Finset.univ_inter B, ← Finset.filter_mem_eq_inter,
        Finset.sum_filter]
      have hbij := zmod_split_bijective hpm_eq
      rw [← Fintype.sum_bijective _ hbij _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp_rw [hmemB]
      have hinner : ∀ q : ZMod (p ^ K), (∑ y : ZMod (p ^ ℓ),
          if q ∈ Q then (ZMod.stdAddChar (N := p ^ m)
            (ξ * ((q.val + p ^ K * y.val : ℕ) : ZMod (p ^ m))) : ℂ) else 0) =
          (if q ∈ Q then (ZMod.stdAddChar (N := p ^ m) (ξ * (q.val : ZMod (p ^ m))) : ℂ) else 0) *
            (if (ξ.val : ZMod (p ^ ℓ)) = 0 then ((p ^ ℓ : ℕ) : ℂ) else 0) := fun q ↦ by
        by_cases hq : q ∈ Q
        · simp only [hq, ↓reduceIte]
          have hterm : ∀ y : ZMod (p ^ ℓ),
              (ZMod.stdAddChar (N := p ^ m)
                (ξ * ((q.val + p ^ K * y.val : ℕ) : ZMod (p ^ m))) : ℂ) =
              (ZMod.stdAddChar (N := p ^ m) (ξ * (q.val : ZMod (p ^ m))) : ℂ) *
                (ZMod.stdAddChar (N := p ^ ℓ) ((ξ.val : ZMod (p ^ ℓ)) * y) : ℂ) := fun y ↦ by
            have hadd : ξ * ((q.val + p ^ K * y.val : ℕ) : ZMod (p ^ m)) =
                ξ * (q.val : ZMod (p ^ m)) +
                  (((p ^ K : ℕ) : ℤ) * ((ξ.val : ℤ) * (y.val : ℤ)) : ZMod (p ^ m)) := by
              push_cast
              rw [ZMod.natCast_zmod_val]
              ring
            rw [hadd, AddChar.map_add_eq_mul]; congr 1
            rw [show (((p ^ K : ℕ) : ℤ) * ((ξ.val : ℤ) * (y.val : ℤ)) : ZMod (p ^ m)) =
                ((((p ^ K : ℕ) : ℤ) * ((ξ.val : ℤ) * (y.val : ℤ)) : ℤ) : ZMod (p ^ m)) by simp,
              stdAddChar_mul_eq_of_dvd hpm_eq]
            congr 2; push_cast; simp
          simp_rw [hterm, ← Finset.mul_sum, ZMod.sum_stdAddChar_mul]
        · simp [hq]
      simp_rw [hinner, ← Finset.sum_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    have hsum_norm : ∑ ξ : ZMod (p ^ m), ‖ZMod.indicatorFourierSum B ξ‖ =
        ((p ^ ℓ : ℕ) : ℝ) * ∑ η : ZMod (p ^ K), ‖ZMod.indicatorFourierSum Q η‖ := by
      have hpm_eq' : p ^ m = p ^ ℓ * p ^ K := by rw [hpm_eq, mul_comm]
      rw [← Fintype.sum_bijective _ (zmod_split_bijective hpm_eq') _ _ (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      simp_rw [hsplit_ind]
      have hlt : ∀ (z : ZMod (p ^ ℓ)) (η : ZMod (p ^ K)), z.val + p ^ ℓ * η.val < p ^ m :=
        fun z η ↦ by
          calc z.val + p ^ ℓ * η.val < p ^ ℓ + p ^ ℓ * η.val := Nat.add_lt_add_right z.val_lt _
            _ = p ^ ℓ * (η.val + 1) := by ring
            _ ≤ p ^ ℓ * p ^ K := Nat.mul_le_mul_left (p ^ ℓ) η.val_lt
            _ = p ^ m := hpm_eq'.symm
      have hmod_val : ∀ (z : ZMod (p ^ ℓ)) (η : ZMod (p ^ K)),
          ((((z.val + p ^ ℓ * η.val : ℕ) : ZMod (p ^ m)).val : ℕ) : ZMod (p ^ ℓ)) = z :=
        fun z η ↦ by
          rw [ZMod.val_natCast_of_lt (hlt z η), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
            zero_mul, add_zero, ZMod.natCast_zmod_val]
      simp_rw [hmod_val]
      rw [Finset.sum_eq_single (0 : ZMod (p ^ ℓ))]
      · simp only [↓reduceIte, norm_mul, Complex.norm_natCast, mul_comm _ ((p ^ ℓ : ℕ) : ℝ),
          ← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun η _ ↦ congrArg norm ?_
        rw [ZMod.indicatorFourierSum_def]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hzero : ((0 : ZMod (p ^ ℓ)).val : ℕ) = 0 := ZMod.val_zero
        rw [hzero, zero_add]
        have harg : (((p ^ ℓ * η.val : ℕ) : ZMod (p ^ m)) * (q.val : ZMod (p ^ m))) =
            ((((p ^ ℓ : ℕ) : ℤ) * ((η.val : ℤ) * (q.val : ℤ)) : ℤ) : ZMod (p ^ m)) := by
          push_cast; ring
        rw [harg, stdAddChar_mul_eq_of_dvd hpm_eq']
        congr 2; push_cast; simp
      · intro z _ hz
        simp [hz]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [paperL1Norm_paperHat_indicator_eq_zmod, hsum_norm]
    have hQ_bound := ZMod.sum_norm_indicatorFourierSum_le_of_isUnit hpK_ge2 hQ
    have hlog_le : Real.log ((p ^ K : ℕ) : ℝ) ≤ Real.log ((p ^ m : ℕ) : ℝ) := by
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast Nat.pow_le_pow_right hp.pos (by omega : K ≤ m)
    have hpK_pos : (0 : ℝ) < (p ^ K : ℕ) := by positivity
    have hpℓ_nn : (0 : ℝ) ≤ (p ^ ℓ : ℕ) := Nat.cast_nonneg _
    have hpm_real : ((p ^ m : ℕ) : ℝ) = ((p ^ K : ℕ) : ℝ) * ((p ^ ℓ : ℕ) : ℝ) := by
      exact_mod_cast hpm_eq
    calc (((p ^ m : ℕ) : ℝ)⁻¹ * (((p ^ ℓ : ℕ) : ℝ) * ∑ η : ZMod (p ^ K),
            ‖ZMod.indicatorFourierSum Q η‖))
        ≤ ((p ^ m : ℕ) : ℝ)⁻¹ *
            (((p ^ ℓ : ℕ) : ℝ) * (4 * ((p ^ K : ℕ) : ℝ) * Real.log ((p ^ K : ℕ) : ℝ))) := by
          gcongr
      _ = 4 * Real.log ((p ^ K : ℕ) : ℝ) := by
          have hpℓ_ne : ((p ^ ℓ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero ℓ hp.ne_zero)
          rw [hpm_real]; field_simp [hpK_pos.ne', hpℓ_ne]
      _ ≤ 4 * Real.log ((p ^ m : ℕ) : ℝ) := by linarith

/-- **Lemma 5.1**: for any prime `p`, integer `m ≥ 1`, and
inhomogeneous Bohr set `B = zmodBohrSet (p ^ m) β I` of rank `d` with convex coordinate sets
`I j : Set ℝ`, the normalized Fourier `L¹` norm satisfies
`‖(1_B)̂‖₁ ≤ (4 * log (p ^ m)) ^ d`. -/
theorem lem5_1_bohr_fourier_decay_prime_pow (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    {d : ℕ} (β : Fin d → ZMod (p ^ m)) (I : Fin d → Set ℝ) (hI : ∀ j, Convex ℝ (I j)) :
    paperL1Norm (paperHat (fun x : ZMod (p ^ m) ↦
      if x ∈ zmodBohrSet (p ^ m) β I then (1 : ℂ) else 0)) ≤
      (4 * Real.log ((p ^ m : ℕ) : ℝ)) ^ d := by
  have hp : p.Prime := Fact.out
  have hpm_ge2 : 2 ≤ p ^ m := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hlog_nn : 0 ≤ 4 * Real.log ((p ^ m : ℕ) : ℝ) :=
    zero_le_one.trans (one_le_four_mul_log hpm_ge2)
  induction d with
  | zero =>
    have hB : zmodBohrSet (p ^ m) β I = Finset.univ := by ext x; simp
    have hind : (fun x : ZMod (p ^ m) ↦ if x ∈ zmodBohrSet (p ^ m) β I then (1 : ℂ) else 0) =
        fun _ ↦ 1 := by ext x; simp [hB]
    rw [hind, paperL1Norm_paperHat_eq_spectralNorm, AddChar.spectralNorm_const, norm_one, pow_zero]
  | succ d ih =>
    let β₀ : Fin 1 → ZMod (p ^ m) := fun _ ↦ β (Fin.last d)
    let I₀ : Fin 1 → Set ℝ := fun _ ↦ I (Fin.last d)
    let β' : Fin d → ZMod (p ^ m) := fun j ↦ β j.castSucc
    let I' : Fin d → Set ℝ := fun j ↦ I j.castSucc
    have hmul : (fun x : ZMod (p ^ m) ↦ if x ∈ zmodBohrSet (p ^ m) β I then (1 : ℂ) else 0) =
        (fun x : ZMod (p ^ m) ↦ if x ∈ zmodBohrSet (p ^ m) β₀ I₀ then (1 : ℂ) else 0) *
          (fun x : ZMod (p ^ m) ↦ if x ∈ zmodBohrSet (p ^ m) β' I' then (1 : ℂ) else 0) := by
      ext x
      have hx_iff : x ∈ zmodBohrSet (p ^ m) β I ↔
          x ∈ zmodBohrSet (p ^ m) β₀ I₀ ∧ x ∈ zmodBohrSet (p ^ m) β' I' := by
        simp only [mem_zmodBohrSet_iff, β₀, I₀, β', I']
        rw [Fin.forall_fin_succ', Fin.forall_fin_one]
        exact and_comm
      rw [Pi.mul_apply]
      by_cases h0 : x ∈ zmodBohrSet (p ^ m) β I
      · have h12 := hx_iff.mp h0
        simp [h0, h12.1, h12.2]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : x ∈ zmodBohrSet (p ^ m) β₀ I₀
        · have h2 : x ∉ zmodBohrSet (p ^ m) β' I' := fun h2 ↦ h0 (hx_iff.mpr ⟨h1, h2⟩)
          simp [h1, h2]
        · simp [h1]
    rw [hmul, paperL1Norm_paperHat_eq_spectralNorm]
    refine (AddChar.spectralNorm_mul_le _ _).trans ?_
    rw [← paperL1Norm_paperHat_eq_spectralNorm, ← paperL1Norm_paperHat_eq_spectralNorm, pow_succ']
    exact mul_le_mul
      (lem5_1_rank1 p m hm (β (Fin.last d)) (I (Fin.last d)) (hI (Fin.last d)))
      (ih β' I' fun j ↦ hI j.castSucc)
      (paperL1Norm_nonneg _)
      hlog_nn

/-! ### 3. Proposition 5.2: Equidistribution of Powers Modulo Prime Powers -/

/-- **Proposition 5.2**: for a prime `p`, integer
`m ≥ 1`, strictly increasing positive exponents `1 ≤ exps 0 < ... < exps (r - 1) < p`, rank-`d`
convex Bohr sets `B 0, ..., B (r - 1)` in `ZMod (p ^ m)`, and units `c j : (ZMod (p ^ m))ˣ`,
the number of `x ∈ ZMod (p ^ m)` with `c j * x ^ exps j ∈ B j` for all `j` equals
`(∏ j, #(B j)) / (p ^ m) ^ (r - 1)` up to error
`(exps (r - 1))! * 4 ^ (d * r) * p ^ (m - (exps (r - 1))⁻¹) * (log (p ^ m)) ^ (d * r)`. -/
theorem prop5_2_equidistribution_prime_pow (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    {r : ℕ} (hr : 1 ≤ r) {exps : Fin r → ℕ} (hexps_pos : 1 ≤ exps ⟨0, hr⟩)
    (hexps_mono : StrictMono exps) (hexps_lt : exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ < p)
    (d : ℕ) (B : Fin r → Finset (ZMod (p ^ m)))
    (hB : ∀ j, ∃ β I, (∀ k, Convex ℝ (I k)) ∧ B j = zmodBohrSet (p ^ m) (d := d) β I)
    (c : Fin r → (ZMod (p ^ m))ˣ) :
    |(∑ x : ZMod (p ^ m),
        ∏ j : Fin r, if (c j : ZMod (p ^ m)) * x ^ exps j ∈ B j then (1 : ℝ) else 0) -
        (∏ j : Fin r, (#(B j) : ℝ)) / ((p ^ m : ℕ) : ℝ) ^ (r - 1)| ≤
      ((exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩).factorial : ℝ) * 4 ^ (d * r) *
        (p : ℝ) ^ ((m : ℝ) - (exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℝ)⁻¹) *
        (Real.log ((p ^ m : ℕ) : ℝ)) ^ (d * r) := by
  let N : ℕ := p ^ m
  have hp : p.Prime := Fact.out
  have hN_pos : 0 < N := pow_pos hp.pos m
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hpm_ge2 : 2 ≤ N := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let lastIdx : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  let k : ℕ := exps lastIdx
  let f : Fin r → ZMod N → ℂ := fun j y ↦ if y ∈ B j then (1 : ℂ) else 0
  let fHat : Fin r → ZMod N → ℂ := fun j ξ ↦ paperHat (f j) (AddChar.zmodAddEquiv (n := N) ξ)
  have hinv_f : ∀ (j : Fin r) (y : ZMod N), f j y =
      ((N : ℂ)⁻¹) * ∑ ξ : ZMod N, fHat j ξ * ZMod.stdAddChar (-(ξ * y)) := fun j y ↦ by
    rw [paperInversion (f j) y, Fintype.card_eq_nat_card, Nat.card_zmod]
    congr 1
    refine (Fintype.sum_equiv (AddChar.zmodAddEquiv (n := N)).toEquiv _ _ fun ξ ↦ ?_).symm
    simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    congr 1
    rw [zmodAddEquiv_apply_eq_stdAddChar, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj,
      RCLike.star_def]
  let P : (Fin r → ZMod N) → Polynomial (ZMod N) := fun ξ ↦
    ∑ j : Fin r, Polynomial.C (-(ξ j * (c j : ZMod N))) * Polynomial.X ^ exps j
  have hprod_eval : ∀ (ξ : Fin r → ZMod N) (x : ZMod N),
      (∏ j : Fin r, (ZMod.stdAddChar (-(ξ j * ((c j : ZMod N) * x ^ exps j))) : ℂ)) =
        (ZMod.stdAddChar ((P ξ).eval x) : ℂ) := fun ξ x ↦ by
    rw [← addChar_sum]
    congr 1
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hLHS_eq : ((∑ x : ZMod N,
        ∏ j : Fin r, if (c j : ZMod N) * x ^ exps j ∈ B j then (1 : ℝ) else 0 : ℝ) : ℂ) =
      ((N : ℂ)⁻¹) ^ r * ∑ ξ : Fin r → ZMod N,
        (∏ j : Fin r, fHat j (ξ j)) * ∑ x : ZMod N, (ZMod.stdAddChar ((P ξ).eval x) : ℂ) := by
    have hcast : ((∑ x : ZMod N,
          ∏ j : Fin r, if (c j : ZMod N) * x ^ exps j ∈ B j then (1 : ℝ) else 0 : ℝ) : ℂ) =
        ∑ x : ZMod N, ∏ j : Fin r, f j ((c j : ZMod N) * x ^ exps j) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp [f]; split_ifs <;> simp
    rw [hcast]
    simp_rw [hinv_f, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.mul_sum]
    congr 1
    have hterm : ∀ x : ZMod N,
        (∏ j : Fin r, ∑ ξj : ZMod N, fHat j ξj * ZMod.stdAddChar (-(ξj * ((c j : ZMod N) *
          x ^ exps j)))) =
        ∑ ξ : Fin r → ZMod N, (∏ j : Fin r, fHat j (ξ j)) *
          (ZMod.stdAddChar ((P ξ).eval x) : ℂ) := fun x ↦ by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [Finset.prod_mul_distrib, hprod_eval]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ (Finset.mul_sum ..).symm
  have hzero_term : ((N : ℂ)⁻¹) ^ r *
      ((∏ j : Fin r, fHat j 0) * ∑ x : ZMod N, (ZMod.stdAddChar ((P 0).eval x) : ℂ)) =
      (((∏ j : Fin r, (#(B j) : ℝ)) / (N : ℝ) ^ (r - 1) : ℝ) : ℂ) := by
    have hfHat0 : ∀ j : Fin r, fHat j 0 = (#(B j) : ℂ) := fun j ↦ by
      change paperHat (f j) (AddChar.zmodAddEquiv (n := N) 0) = (#(B j) : ℂ)
      rw [map_zero, paperHat_zero_char]
      simp [f]
    have hP0 : P 0 = 0 := by simp [P]
    have hsum0 : ∑ x : ZMod N, (ZMod.stdAddChar ((P 0).eval x) : ℂ) = (N : ℂ) := by
      simp [hP0, ZMod.card]
    simp_rw [hfHat0, hsum0]
    push_cast
    have hr_sub : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
    have hN_pow : ((N : ℂ)⁻¹) ^ r * (N : ℂ) = ((N : ℂ)⁻¹) ^ (r - 1) := by
      conv_lhs => arg 1; rw [hr_sub, pow_succ]
      rw [mul_assoc, inv_mul_cancel₀ hN_ne, mul_one]
    rw [mul_comm (∏ j : Fin r, (#(B j) : ℂ)) (N : ℂ), ← mul_assoc, hN_pow,
      div_eq_mul_inv, inv_pow, mul_comm]
  have hdiff_c : (((∑ x : ZMod N, ∏ j : Fin r,
        if (c j : ZMod N) * x ^ exps j ∈ B j then (1 : ℝ) else 0) -
        (∏ j : Fin r, (#(B j) : ℝ)) / (N : ℝ) ^ (r - 1) : ℝ) : ℂ) =
      ((N : ℂ)⁻¹) ^ r * ∑ ξ ∈ Finset.univ.erase (0 : Fin r → ZMod N),
        (∏ j : Fin r, fHat j (ξ j)) * ∑ x : ZMod N, (ZMod.stdAddChar ((P ξ).eval x) : ℂ) := by
    rw [Complex.ofReal_sub, hLHS_eq, ← hzero_term,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin r → ZMod N)),
      mul_add]
    simp only [Pi.zero_apply]
    rw [add_sub_cancel_left]
  have hpoly_bound : ∀ ξ ∈ Finset.univ.erase (0 : Fin r → ZMod N),
      ‖∑ x : ZMod N, (ZMod.stdAddChar ((P ξ).eval x) : ℂ)‖ ≤
        (k.factorial : ℝ) * (p : ℝ) ^ ((m : ℝ) - (k : ℝ)⁻¹) := fun ξ hξ ↦ by
    have hξ_ne : ξ ≠ 0 := Finset.ne_of_mem_erase hξ
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hξ_ne
    have hdeg : (P ξ).natDegree ≤ k := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (hexps_mono.monotone (Nat.le_sub_one_of_lt j.2))
    have hexps_j₀_ge : 1 ≤ exps j₀ :=
      hexps_pos.trans (hexps_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j₀.1)))
    have hexps_j₀_le : exps j₀ ≤ k :=
      hexps_mono.monotone (Nat.le_sub_one_of_lt j₀.2)
    have hcoeff : (P ξ).coeff (exps j₀) ≠ 0 := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j₀]
      · simp only [↓reduceIte, neg_ne_zero]
        exact fun hmul ↦ hj₀ ((c j₀).isUnit.mul_left_eq_zero.mp hmul)
      · intro j _ hj_ne
        have hne_exp : exps j₀ ≠ exps j := fun h ↦ hj_ne (hexps_mono.injective h).symm
        simp [hne_exp]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    exact ZMod.norm_sum_stdAddChar_poly_le hm hexps_lt (P ξ) hdeg ⟨exps j₀,
      Finset.mem_Icc.mpr ⟨hexps_j₀_ge, hexps_j₀_le⟩, hcoeff⟩
  have hL1_f : ∀ j : Fin r,
      (N : ℝ)⁻¹ * ∑ ξj : ZMod N, ‖fHat j ξj‖ ≤ (4 * Real.log (N : ℝ)) ^ d := fun j ↦ by
    obtain ⟨βj, Ij, hIj, hBj⟩ := hB j
    have h1 := lem5_1_bohr_fourier_decay_prime_pow p m hm βj Ij hIj
    rw [← hBj] at h1
    have hnorm : (N : ℝ)⁻¹ * ∑ ξj : ZMod N, ‖fHat j ξj‖ =
        paperL1Norm (paperHat (fun x : ZMod N ↦ if x ∈ B j then (1 : ℂ) else 0)) := by
      rw [paperL1Norm_apply, Fintype.card_eq_nat_card, Nat.card_zmod]
      congr 1
      exact Fintype.sum_equiv (AddChar.zmodAddEquiv (n := N)).toEquiv _ _ fun _ ↦ rfl
    rw [hnorm]
    exact h1
  let E_poly : ℝ := (k.factorial : ℝ) * (p : ℝ) ^ ((m : ℝ) - (k : ℝ)⁻¹)
  have hE_nn : 0 ≤ E_poly := by positivity
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_c, norm_mul, norm_pow, norm_inv,
    Complex.norm_natCast]
  calc ((N : ℝ)⁻¹) ^ r * ‖∑ ξ ∈ Finset.univ.erase (0 : Fin r → ZMod N),
          (∏ j : Fin r, fHat j (ξ j)) * ∑ x : ZMod N, (ZMod.stdAddChar ((P ξ).eval x) : ℂ)‖
      ≤ ((N : ℝ)⁻¹) ^ r * ∑ ξ ∈ Finset.univ.erase (0 : Fin r → ZMod N),
          (∏ j : Fin r, ‖fHat j (ξ j)‖) * E_poly := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ hξ ↦ ?_))
          (by positivity)
        rw [norm_mul, norm_prod]
        exact mul_le_mul_of_nonneg_left (hpoly_bound ξ hξ)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ ≤ ((N : ℝ)⁻¹) ^ r * ∑ ξ : Fin r → ZMod N, (∏ j : Fin r, ‖fHat j (ξ j)‖) * E_poly :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity)
          (by positivity)
    _ = E_poly * ∏ j : Fin r, ((N : ℝ)⁻¹ * ∑ ξj : ZMod N, ‖fHat j ξj‖) := by
        rw [← Finset.sum_mul, ← Fintype.prod_sum (fun j ξj ↦ ‖fHat j ξj‖),
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
    _ ≤ E_poly * ∏ _j : Fin r, (4 * Real.log (N : ℝ)) ^ d := by
        refine mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ hL1_f j) hE_nn
    _ = (k.factorial : ℝ) * 4 ^ (d * r) * (p : ℝ) ^ ((m : ℝ) - (k : ℝ)⁻¹) *
          (Real.log (N : ℝ)) ^ (d * r) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_pow]
        dsimp [E_poly]; ring

/-! ### 4. CRT Slicing and Proposition 5.3: Equidistribution Modulo Composite `N` -/

private def shiftImage (t : ℝ) (S : Set ℝ) : Set ℝ := (fun s ↦ s - t) '' S

private lemma convex_shiftImage {t : ℝ} {S : Set ℝ} (hS : Convex ℝ S) :
    Convex ℝ (shiftImage t S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hS hx hy ha hb hab, ?_⟩
  simp only [smul_eq_mul]
  rw [show a * x + b * y - t = a * x + b * y - (a + b) * t by rw [hab, one_mul]]
  ring

private lemma add_coe_mem_image_iff_mem_shiftImage (u : UnitAddCircle) (t : ℝ) (S : Set ℝ) :
    u + (t : UnitAddCircle) ∈ ((↑) '' S) ↔ u ∈ ((↑) '' shiftImage t S) := by
  constructor
  · rintro ⟨s, hs, hst⟩
    refine ⟨s - t, ⟨s, hs, rfl⟩, ?_⟩
    rw [AddCircle.coe_sub, hst, add_sub_cancel_right]
  · rintro ⟨s', ⟨s, hs, rfl⟩, hsu⟩
    refine ⟨s, hs, ?_⟩
    have h : (s : UnitAddCircle) = ((s - t : ℝ) : UnitAddCircle) + (t : UnitAddCircle) := by
      rw [AddCircle.coe_sub, sub_add_cancel]
    rw [h, hsu]

private lemma toAddCircle_chineseRemainder_symm {A B : ℕ} [NeZero A] [NeZero B]
    (hcop : Nat.Coprime A B) (β : ZMod (A * B)) (y : ZMod A) (v : ZMod B) :
    let e := ZMod.chineseRemainder hcop
    let Γ : ZMod A := ((ZMod.unitOfCoprime B hcop.symm)⁻¹ : (ZMod A)ˣ)
    let γ : ZMod B := ((ZMod.unitOfCoprime A hcop)⁻¹ : (ZMod B)ˣ)
    ZMod.toAddCircle (β * e.symm (y, v)) =
      ZMod.toAddCircle ((e β).1 * Γ * y) + ZMod.toAddCircle ((e β).2 * γ * v) := by
  intro e Γ γ
  have hA_ne : ((A : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne A)
  have hB_ne : ((B : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hΓ_mul : (B : ZMod A) * Γ = 1 := by
    dsimp only [Γ]
    rw [← ZMod.coe_unitOfCoprime B hcop.symm, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hγ_mul : (A : ZMod B) * γ = 1 := by
    dsimp only [γ]
    rw [← ZMod.coe_unitOfCoprime A hcop, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have he_y0 : e.symm (y, 0) = (B : ZMod (A * B)) * ((Γ * y).val : ZMod (A * B)) := by
    apply e.injective
    rw [e.apply_symm_apply, map_mul, map_natCast, map_natCast]
    ext
    · simp only [ZMod.natCast_val, Prod.fst_mul, Prod.fst_natCast, Prod.fst_zmod_cast, dvd_refl,
        ZMod.cast_mul, ZMod.cast_id', id_eq]
      rw [← mul_assoc, hΓ_mul, one_mul]
    · simp
  have he_0v : e.symm (0, v) = (A : ZMod (A * B)) * ((γ * v).val : ZMod (A * B)) := by
    apply e.injective
    rw [e.apply_symm_apply, map_mul, map_natCast, map_natCast]
    ext
    · simp
    · simp only [ZMod.natCast_val, Prod.snd_mul, Prod.snd_natCast, Prod.snd_zmod_cast, dvd_refl,
        ZMod.cast_mul, ZMod.cast_id', id_eq]
      rw [← mul_assoc, hγ_mul, one_mul]
  have he_β1 : (e β).1 = (β.val : ZMod A) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val β, map_natCast]
    rfl
  have he_β2 : (e β).2 = (β.val : ZMod B) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val β, map_natCast]
    rfl
  have hsplit : e.symm (y, v) = e.symm (y, 0) + e.symm (0, v) := by
    rw [← map_add]; congr 1; simp
  have hleft : ZMod.toAddCircle (β * e.symm (y, 0)) = ZMod.toAddCircle ((e β).1 * Γ * y) := by
    rw [he_y0, he_β1]
    have hL : β * ((B : ZMod (A * B)) * ((Γ * y).val : ZMod (A * B))) =
        ((((B : ℤ) * ((β.val : ℤ) * ((Γ * y).val : ℤ))) : ℤ) : ZMod (A * B)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val β]
      push_cast; ring
    have hR : (β.val : ZMod A) * Γ * y =
        (((β.val : ℤ) * ((Γ * y).val : ℤ) : ℤ) : ZMod A) := by
      conv_lhs => rw [mul_assoc, ← ZMod.natCast_zmod_val (Γ * y)]
      push_cast; rfl
    rw [hL, hR, ZMod.toAddCircle_intCast, ZMod.toAddCircle_intCast]
    congr 1; push_cast; field_simp [hA_ne, hB_ne]
  have hright : ZMod.toAddCircle (β * e.symm (0, v)) = ZMod.toAddCircle ((e β).2 * γ * v) := by
    rw [he_0v, he_β2]
    have hL : β * ((A : ZMod (A * B)) * ((γ * v).val : ZMod (A * B))) =
        ((((A : ℤ) * ((β.val : ℤ) * ((γ * v).val : ℤ))) : ℤ) : ZMod (A * B)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val β]
      push_cast; ring
    have hR : (β.val : ZMod B) * γ * v =
        (((β.val : ℤ) * ((γ * v).val : ℤ) : ℤ) : ZMod B) := by
      conv_lhs => rw [mul_assoc, ← ZMod.natCast_zmod_val (γ * v)]
      push_cast; rfl
    rw [hL, hR, ZMod.toAddCircle_intCast, ZMod.toAddCircle_intCast]
    congr 1; push_cast; field_simp [hA_ne, hB_ne]
  rw [hsplit, mul_add, map_add, hleft, hright]

private lemma zmodBohrSet_chineseRemainder_vertical_slice {A B : ℕ} [NeZero A] [NeZero B]
    (hcop : Nat.Coprime A B) {d : ℕ} (β : Fin d → ZMod (A * B)) (I : Fin d → Set ℝ)
    (hI : ∀ k, Convex ℝ (I k)) (v : ZMod B) :
    let e := ZMod.chineseRemainder hcop
    ∃ (βA : Fin d → ZMod A) (IA : Fin d → Set ℝ),
      (∀ k, Convex ℝ (IA k)) ∧
      Finset.univ.filter (fun y : ZMod A ↦ e.symm (y, v) ∈ zmodBohrSet (A * B) β I) =
        zmodBohrSet A βA IA := by
  intro e
  let Γ : ZMod A := ((ZMod.unitOfCoprime B hcop.symm)⁻¹ : (ZMod A)ˣ)
  let γ : ZMod B := ((ZMod.unitOfCoprime A hcop)⁻¹ : (ZMod B)ˣ)
  let t : Fin d → ℝ := fun k ↦ (((e (β k)).2 * γ * v).val : ℝ) / B
  refine ⟨fun k ↦ (e (β k)).1 * Γ, fun k ↦ shiftImage (t k) (I k),
    fun k ↦ convex_shiftImage (hI k), ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_zmodBohrSet_iff]
  refine forall_congr' fun k ↦ ?_
  rw [toAddCircle_chineseRemainder_symm hcop (β k) y v]
  have ht : ZMod.toAddCircle ((e (β k)).2 * γ * v) = (t k : UnitAddCircle) :=
    ZMod.toAddCircle_apply _
  rw [ht, add_coe_mem_image_iff_mem_shiftImage]

private lemma zmodBohrSet_chineseRemainder_horizontal_slice {A B : ℕ} [NeZero A] [NeZero B]
    (hcop : Nat.Coprime A B) {d : ℕ} (β : Fin d → ZMod (A * B)) (I : Fin d → Set ℝ)
    (hI : ∀ k, Convex ℝ (I k)) (y : ZMod A) :
    let e := ZMod.chineseRemainder hcop
    ∃ (βB : Fin d → ZMod B) (IB : Fin d → Set ℝ),
      (∀ k, Convex ℝ (IB k)) ∧
      Finset.univ.filter (fun v : ZMod B ↦ e.symm (y, v) ∈ zmodBohrSet (A * B) β I) =
        zmodBohrSet B βB IB := by
  intro e
  let Γ : ZMod A := ((ZMod.unitOfCoprime B hcop.symm)⁻¹ : (ZMod A)ˣ)
  let γ : ZMod B := ((ZMod.unitOfCoprime A hcop)⁻¹ : (ZMod B)ˣ)
  let s : Fin d → ℝ := fun k ↦ (((e (β k)).1 * Γ * y).val : ℝ) / A
  refine ⟨fun k ↦ (e (β k)).2 * γ, fun k ↦ shiftImage (s k) (I k),
    fun k ↦ convex_shiftImage (hI k), ?_⟩
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_zmodBohrSet_iff]
  refine forall_congr' fun k ↦ ?_
  rw [toAddCircle_chineseRemainder_symm hcop (β k) y v, add_comm]
  have hs : ZMod.toAddCircle ((e (β k)).1 * Γ * y) = (s k : UnitAddCircle) :=
    ZMod.toAddCircle_apply _
  rw [hs, add_coe_mem_image_iff_mem_shiftImage]

private lemma prop5_3_aux : ∀ (t : ℕ) (p m : Fin t → ℕ),
    (∀ u, (p u).Prime) → Function.Injective p → (∀ u, 1 ≤ m u) →
    ∀ {N : ℕ} [NeZero N], N = (∏ u : Fin t, p u ^ m u) →
    ∀ {r : ℕ} (hr : 1 ≤ r) {exps : Fin r → ℕ}, 1 ≤ exps ⟨0, hr⟩ → StrictMono exps →
    (∀ u, exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ < p u) →
    ∀ (d : ℕ) (B : Fin r → Finset (ZMod N)),
    (∀ j, ∃ β I, (∀ k, Convex ℝ (I k)) ∧ B j = zmodBohrSet N (d := d) β I) →
    ∀ (c : Fin r → (ZMod N)ˣ),
    |(∑ x : ZMod N,
        ∏ j : Fin r, if (c j : ZMod N) * x ^ exps j ∈ B j then (1 : ℝ) else 0) -
        (∏ j : Fin r, (#(B j) : ℝ)) / (N : ℝ) ^ (r - 1)| ≤
      ((exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩).factorial : ℝ) * 4 ^ (d * r) * (N : ℝ) *
        ∑ u : Fin t,
          (Real.log ((p u ^ m u : ℕ) : ℝ)) ^ (d * r) /
            (p u : ℝ) ^ ((exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℝ)⁻¹)
  | 0, p, m, _, _, _, N, _, hN, r, hr, exps, _, _, _, d, B, _, c => by
    have hN1 : N = 1 := hN.trans Finset.prod_empty
    subst hN1
    have hLHS : (∑ x : ZMod 1,
          ∏ j : Fin r, if (c j : ZMod 1) * x ^ exps j ∈ B j then (1 : ℝ) else 0) =
        ∏ j : Fin r, if (0 : ZMod 1) ∈ B j then (1 : ℝ) else 0 := by
      rw [Fintype.sum_subsingleton _ 0]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Subsingleton.elim ((c j : ZMod 1) * (0 : ZMod 1) ^ exps j) 0]
    have hRHS_eq : (∏ j : Fin r, (#(B j) : ℝ)) / ((1 : ℕ) : ℝ) ^ (r - 1) =
        ∏ j : Fin r, if (0 : ZMod 1) ∈ B j then (1 : ℝ) else 0 := by
      rw [Nat.cast_one, one_pow, div_one]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : (0 : ZMod 1) ∈ B j
      · have hB_univ : B j = Finset.univ := Finset.eq_univ_of_forall fun y ↦ by
          rw [Subsingleton.elim y 0]; exact hj
        simp only [hB_univ, Finset.card_univ, ZMod.card, Nat.cast_one, Finset.mem_univ, ↓reduceIte]
      · have hB_empty : B j = ∅ := Finset.eq_empty_of_forall_notMem fun y hy ↦
          hj (Subsingleton.elim 0 y ▸ hy)
        simp [hB_empty]
    rw [hLHS, hRHS_eq, sub_self, abs_zero]
    have hsum0 : (∑ u : Fin 0,
        (Real.log ((p u ^ m u : ℕ) : ℝ)) ^ (d * r) /
          (p u : ℝ) ^ ((exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℝ)⁻¹)) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Fin.elim0 u
    rw [hsum0, mul_zero]
  | t + 1, p, m, hp_prime, hp_inj, hm, N, _, hN, r, hr, exps, hexps_pos, hexps_mono, hexps_lt,
      d, B, hB, c => by
    let A : ℕ := p 0 ^ m 0
    let p' : Fin t → ℕ := fun u ↦ p u.succ
    let m' : Fin t → ℕ := fun u ↦ m u.succ
    let N' : ℕ := ∏ u : Fin t, p' u ^ m' u
    have hN_split : N = A * N' := hN.trans (Fin.prod_univ_succ _)
    subst hN_split
    have hA_ne : A ≠ 0 := pow_ne_zero _ (hp_prime 0).ne_zero
    have hN'_ne : N' ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ ↦ pow_ne_zero _ (hp_prime u.succ).ne_zero
    have : NeZero A := ⟨hA_ne⟩
    have : NeZero N' := ⟨hN'_ne⟩
    have : Fact (p 0).Prime := ⟨hp_prime 0⟩
    have hcop : Nat.Coprime A N' := Nat.coprime_prod_right_iff.mpr fun u _ ↦ by
      refine Nat.Coprime.pow (m 0) (m' u) ((hp_prime 0).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_)
      rcases ((hp_prime u.succ).dvd_iff_eq (hp_prime 0).ne_one).mp hdvd with h_eq
      exact (Fin.succ_ne_zero u).symm (hp_inj h_eq.symm)
    let e : ZMod (A * N') ≃+* ZMod A × ZMod N' := ZMod.chineseRemainder hcop
    let cA : Fin r → (ZMod A)ˣ := fun j ↦
      Units.map ((RingHom.fst (ZMod A) (ZMod N')).comp e.toRingHom).toMonoidHom (c j)
    let cN' : Fin r → (ZMod N')ˣ := fun j ↦
      Units.map ((RingHom.snd (ZMod A) (ZMod N')).comp e.toRingHom).toMonoidHom (c j)
    let f : Fin r → ZMod A → ZMod N' → ℝ := fun j y z ↦
      if e.symm (y, z) ∈ B j then 1 else 0
    have hLHS_split : ∑ x : ZMod (A * N'),
          (∏ j : Fin r, if (c j : ZMod (A * N')) * x ^ exps j ∈ B j then (1 : ℝ) else 0) =
        ∑ z : ZMod N', ∑ y : ZMod A,
          ∏ j : Fin r, f j ((cA j : ZMod A) * y ^ exps j) ((cN' j : ZMod N') * z ^ exps j) := by
      have h1 : ∑ x : ZMod (A * N'),
            (∏ j : Fin r, if (c j : ZMod (A * N')) * x ^ exps j ∈ B j then (1 : ℝ) else 0) =
          ∑ yz : ZMod A × ZMod N', ∏ j : Fin r,
            f j ((cA j : ZMod A) * yz.1 ^ exps j) ((cN' j : ZMod N') * yz.2 ^ exps j) := by
        refine Fintype.sum_equiv e.toEquiv _ _ fun x ↦ Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp [f, cA, cN']
        have harg : (c j : ZMod (A * N')) * x ^ exps j =
            e.symm ((e (c j)).1 * (e x).1 ^ exps j, (e (c j)).2 * (e x).2 ^ exps j) := by
          apply e.injective
          rw [e.apply_symm_apply]
          ext <;> simp
        rw [harg]
      rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
    let B_A : ZMod N' → Fin r → Finset (ZMod A) := fun z j ↦
      Finset.univ.filter fun y : ZMod A ↦
        e.symm (y, (cN' j : ZMod N') * z ^ exps j) ∈ B j
    have hB_A_bohr : ∀ z j, ∃ βA IA, (∀ k, Convex ℝ (IA k)) ∧
        B_A z j = zmodBohrSet A (d := d) βA IA := fun z j ↦ by
      obtain ⟨βj, Ij, hIj, hBj⟩ := hB j
      obtain ⟨βA, IA, hIA, hslice⟩ := zmodBohrSet_chineseRemainder_vertical_slice hcop
        βj Ij hIj ((cN' j : ZMod N') * z ^ exps j)
      refine ⟨βA, IA, hIA, ?_⟩
      rw [← hslice]
      ext y
      simp [B_A, hBj, e]
    let lastIdx : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
    let ir : ℕ := exps lastIdx
    let K_cst : ℝ := (ir.factorial : ℝ) * 4 ^ (d * r)
    let E_A : ℝ := K_cst * (A : ℝ) * (Real.log (A : ℝ)) ^ (d * r) / (p 0 : ℝ) ^ ((ir : ℝ)⁻¹)
    let E_N' : ℝ := K_cst * (N' : ℝ) *
      ∑ u : Fin t, (Real.log ((p' u ^ m' u : ℕ) : ℝ)) ^ (d * r) / (p' u : ℝ) ^ ((ir : ℝ)⁻¹)
    have hp0_pos : (0 : ℝ) < p 0 := Nat.cast_pos.mpr (hp_prime 0).pos
    have hEA_eq : (ir.factorial : ℝ) * 4 ^ (d * r) *
          (p 0 : ℝ) ^ ((m 0 : ℝ) - (ir : ℝ)⁻¹) * (Real.log (A : ℝ)) ^ (d * r) = E_A := by
      dsimp [E_A, K_cst]
      rw [Real.rpow_sub hp0_pos, Real.rpow_natCast]
      have hA_real : ((p 0 : ℝ) ^ m 0) = (A : ℝ) := by exact_mod_cast rfl
      rw [hA_real]; ring
    have hinner_err : ∀ z : ZMod N',
        |(∑ y : ZMod A, ∏ j : Fin r,
            f j ((cA j : ZMod A) * y ^ exps j) ((cN' j : ZMod N') * z ^ exps j)) -
          (∏ j : Fin r, (#(B_A z j) : ℝ)) / (A : ℝ) ^ (r - 1)| ≤ E_A := fun z ↦ by
      have hsub := prop5_2_equidistribution_prime_pow (p 0) (m 0) (hm 0) hr hexps_pos
        hexps_mono (hexps_lt 0) d (B_A z) (hB_A_bohr z) cA
      rw [hEA_eq] at hsub
      convert hsub using 2
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      simp [f, B_A]
    have hstep1 : |∑ z : ZMod N', ((∑ y : ZMod A, ∏ j : Fin r,
          f j ((cA j : ZMod A) * y ^ exps j) ((cN' j : ZMod N') * z ^ exps j)) -
          (∏ j : Fin r, (#(B_A z j) : ℝ)) / (A : ℝ) ^ (r - 1))| ≤ (N' : ℝ) * E_A := by
      calc |∑ z : ZMod N', _| ≤ ∑ z : ZMod N', |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z : ZMod N', E_A := Finset.sum_le_sum fun z _ ↦ hinner_err z
        _ = (N' : ℝ) * E_A := by simp [ZMod.card]
    have hmid_eq : (∑ z : ZMod N', (∏ j : Fin r, (#(B_A z j) : ℝ)) / (A : ℝ) ^ (r - 1)) =
        ((A : ℝ) ^ (r - 1))⁻¹ * ∑ y : Fin r → ZMod A, ∑ z : ZMod N',
          ∏ j : Fin r, f j (y j) ((cN' j : ZMod N') * z ^ exps j) := by
      simp_rw [← Finset.sum_div, div_eq_inv_mul, mul_comm ((A : ℝ) ^ (r - 1))⁻¹]
      congr 1
      have hcard_BA : ∀ (z : ZMod N') (j : Fin r),
          (#(B_A z j) : ℝ) = ∑ yj : ZMod A, f j yj ((cN' j : ZMod N') * z ^ exps j) := fun z j ↦ by
        simp [B_A, f]
      simp_rw [hcard_BA, Fintype.prod_sum]
      exact Finset.sum_comm
    let B_N' : (Fin r → ZMod A) → Fin r → Finset (ZMod N') := fun y j ↦
      Finset.univ.filter fun v : ZMod N' ↦ e.symm (y j, v) ∈ B j
    have hB_N'_bohr : ∀ y j, ∃ βN' IN', (∀ k, Convex ℝ (IN' k)) ∧
        B_N' y j = zmodBohrSet N' (d := d) βN' IN' := fun y j ↦ by
      obtain ⟨βj, Ij, hIj, hBj⟩ := hB j
      obtain ⟨βN', IN', hIN', hslice⟩ :=
        zmodBohrSet_chineseRemainder_horizontal_slice hcop βj Ij hIj (y j)
      refine ⟨βN', IN', hIN', ?_⟩
      rw [← hslice]
      ext v
      simp [B_N', hBj, e]
    have houter_err : ∀ y : Fin r → ZMod A,
        |(∑ z : ZMod N', ∏ j : Fin r, f j (y j) ((cN' j : ZMod N') * z ^ exps j)) -
          (∏ j : Fin r, (#(B_N' y j) : ℝ)) / (N' : ℝ) ^ (r - 1)| ≤ E_N' := fun y ↦ by
      have ih := prop5_3_aux t p' m' (fun u ↦ hp_prime u.succ)
        (fun _ _ h ↦ Fin.succ_inj.mp (hp_inj h)) (fun u ↦ hm u.succ) rfl hr hexps_pos
        hexps_mono (fun u ↦ hexps_lt u.succ) d (B_N' y) (hB_N'_bohr y) cN'
      convert ih using 2
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      simp [f, B_N']
    have hmain_eq : ((A : ℝ) ^ (r - 1))⁻¹ * ∑ y : Fin r → ZMod A,
          (∏ j : Fin r, (#(B_N' y j) : ℝ)) / (N' : ℝ) ^ (r - 1) =
        (∏ j : Fin r, (#(B j) : ℝ)) / ((A * N' : ℕ) : ℝ) ^ (r - 1) := by
      rw [← Finset.sum_div, div_eq_inv_mul, ← mul_assoc]
      have hcard_BN' : ∀ (y : Fin r → ZMod A) (j : Fin r),
          (#(B_N' y j) : ℝ) = ∑ v : ZMod N', f j (y j) v := fun y j ↦ by
        simp [B_N', f]
      simp_rw [hcard_BN']
      rw [← Fintype.prod_sum (fun j yj ↦ ∑ v : ZMod N', f j yj v)]
      have hprod_B : ∏ j : Fin r, ∑ yj : ZMod A, ∑ v : ZMod N', f j yj v =
          ∏ j : Fin r, (#(B j) : ℝ) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Fintype.sum_prod_type']
        dsimp only [f]
        rw [Fintype.sum_equiv e.symm.toEquiv
          (fun x : ZMod A × ZMod N' ↦ if e.symm (x.1, x.2) ∈ B j then (1 : ℝ) else 0)
          (fun x : ZMod (A * N') ↦ if x ∈ B j then (1 : ℝ) else 0)
          fun _ ↦ rfl]
        simp
      rw [hprod_B, mul_comm ((A : ℝ) ^ (r - 1))⁻¹, ← mul_inv, ← mul_pow,
        show ((N' : ℝ) * (A : ℝ)) = ((A * N' : ℕ) : ℝ) by push_cast; ring, inv_mul_eq_div]
    have hstep2 : |((A : ℝ) ^ (r - 1))⁻¹ * ∑ y : Fin r → ZMod A, ((∑ z : ZMod N',
          ∏ j : Fin r, f j (y j) ((cN' j : ZMod N') * z ^ exps j)) -
          (∏ j : Fin r, (#(B_N' y j) : ℝ)) / (N' : ℝ) ^ (r - 1))| ≤ (A : ℝ) * E_N' := by
      have hA_real_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_ne
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((A : ℝ) ^ (r - 1))⁻¹ * |∑ y : Fin r → ZMod A, _|
          ≤ ((A : ℝ) ^ (r - 1))⁻¹ * ∑ y : Fin r → ZMod A, |_| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ ((A : ℝ) ^ (r - 1))⁻¹ * ∑ _y : Fin r → ZMod A, E_N' :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ houter_err y) (by positivity)
        _ = ((A : ℝ) ^ (r - 1))⁻¹ * ((A : ℝ) ^ r * E_N') := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
              nsmul_eq_mul]; push_cast; rfl
        _ = (A : ℝ) * E_N' := by
            have hr_sub : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
            have hAr : (A : ℝ) ^ r = (A : ℝ) ^ (r - 1) * (A : ℝ) := by
              conv_lhs => rw [hr_sub, pow_succ]
            rw [hAr]
            field_simp [hA_real_ne]
    have htot_eq : ((N' : ℝ) * E_A + (A : ℝ) * E_N') =
        ((exps lastIdx).factorial : ℝ) * 4 ^ (d * r) * ((A * N' : ℕ) : ℝ) *
          ∑ u : Fin (t + 1),
            (Real.log ((p u ^ m u : ℕ) : ℝ)) ^ (d * r) / (p u : ℝ) ^ ((ir : ℝ)⁻¹) := by
      rw [Fin.sum_univ_succ]
      have hN_real : ((A * N' : ℕ) : ℝ) = (A : ℝ) * (N' : ℝ) := by push_cast; ring
      dsimp [E_A, E_N', K_cst, p', m', A] at *
      rw [hN_real]
      ring
    rw [hLHS_split]
    have htri : |∑ z : ZMod N', ∑ y : ZMod A,
          ∏ j : Fin r, f j ((cA j : ZMod A) * y ^ exps j) ((cN' j : ZMod N') * z ^ exps j) -
          (∏ j : Fin r, (#(B j) : ℝ)) / ((A * N' : ℕ) : ℝ) ^ (r - 1)| ≤
        |∑ z : ZMod N', ((∑ y : ZMod A, ∏ j : Fin r,
          f j ((cA j : ZMod A) * y ^ exps j) ((cN' j : ZMod N') * z ^ exps j)) -
          (∏ j : Fin r, (#(B_A z j) : ℝ)) / (A : ℝ) ^ (r - 1))| +
        |((A : ℝ) ^ (r - 1))⁻¹ * ∑ y : Fin r → ZMod A, ((∑ z : ZMod N',
          ∏ j : Fin r, f j (y j) ((cN' j : ZMod N') * z ^ exps j)) -
          (∏ j : Fin r, (#(B_N' y j) : ℝ)) / (N' : ℝ) ^ (r - 1))| := by
      rw [Finset.sum_sub_distrib, hmid_eq, Finset.sum_sub_distrib, mul_sub, hmain_eq]
      exact abs_sub_le _ _ _
    exact htri.trans ((add_le_add hstep1 hstep2).trans_eq htot_eq)

/-- **Proposition 5.3**: for pairwise distinct primes
`p 0, ..., p (t - 1)` exceeding `exps (r - 1)`, positive exponents `1 ≤ m u`,
`N = ∏ u, p u ^ m u`, rank-`d` convex Bohr sets `B 0, ..., B (r - 1)` in `ZMod N`, and units
`c j : (ZMod N)ˣ`, the number of `x ∈ ZMod N` with `c j * x ^ exps j ∈ B j` for all `j` equals
`(∏ j, #(B j)) / N ^ (r - 1)` up to error
`(exps (r - 1))! * 4 ^ (d * r) * N * ∑ u, (log (p u ^ m u)) ^ (d * r) / p u ^ (exps (r - 1))⁻¹`. -/
theorem prop5_3_equidistribution_mod_n {t : ℕ} (p m : Fin t → ℕ)
    (hp_prime : ∀ u, (p u).Prime) (hp_inj : Function.Injective p) (hm : ∀ u, 1 ≤ m u)
    {N : ℕ} [NeZero N] (hN : N = ∏ u : Fin t, p u ^ m u)
    {r : ℕ} (hr : 1 ≤ r) {exps : Fin r → ℕ} (hexps_pos : 1 ≤ exps ⟨0, hr⟩)
    (hexps_mono : StrictMono exps)
    (hexps_lt : ∀ u, exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ < p u)
    (d : ℕ) (B : Fin r → Finset (ZMod N))
    (hB : ∀ j, ∃ β I, (∀ k, Convex ℝ (I k)) ∧ B j = zmodBohrSet N (d := d) β I)
    (c : Fin r → (ZMod N)ˣ) :
    |(∑ x : ZMod N, ∏ j : Fin r, if (c j : ZMod N) * x ^ exps j ∈ B j then (1 : ℝ) else 0) -
        (∏ j : Fin r, (#(B j) : ℝ)) / (N : ℝ) ^ (r - 1)| ≤
      ((exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩).factorial : ℝ) * 4 ^ (d * r) * (N : ℝ) *
        ∑ u : Fin t,
          (Real.log ((p u ^ m u : ℕ) : ℝ)) ^ (d * r) /
            (p u : ℝ) ^ ((exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℝ)⁻¹) :=
  prop5_3_aux t p m hp_prime hp_inj hm hN hr hexps_pos hexps_mono hexps_lt d B hB c

/-! ### 5. Corollary 5.4: Equidistribution in Wrappers Modulo Composite `N` -/

private lemma zmodBohrSet_pad {N : ℕ} [NeZero N] {d D : ℕ} (hd : d ≤ D)
    (β : Fin d → ZMod N) (I : Fin d → Set ℝ) (hI : ∀ k, Convex ℝ (I k)) :
    ∃ (β' : Fin D → ZMod N) (I' : Fin D → Set ℝ),
      (∀ k, Convex ℝ (I' k)) ∧ zmodBohrSet N β I = zmodBohrSet N β' I' := by
  let β' : Fin D → ZMod N := fun k ↦ if hk : k.1 < d then β ⟨k.1, hk⟩ else 0
  let I' : Fin D → Set ℝ := fun k ↦ if hk : k.1 < d then I ⟨k.1, hk⟩ else Set.univ
  refine ⟨β', I', fun k ↦ ?_, ?_⟩
  · dsimp [I']; split_ifs
    · exact hI _
    · exact convex_univ
  · ext x
    simp only [mem_zmodBohrSet_iff]
    constructor
    · intro hx k
      dsimp [β', I']
      split_ifs with hk
      · exact hx ⟨k.1, hk⟩
      · exact ⟨(0 : ℝ), Set.mem_univ _, by simp⟩
    · intro hx k
      have hk := hx ⟨k.1, lt_of_lt_of_le k.2 hd⟩
      dsimp [β', I'] at hk
      simpa [k.2] using hk

private lemma prod_sum_eq_sum_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Finite (α i)]
    (X : ∀ i : ι, Finset (α i)) (g : ∀ i : ι, α i → ℝ) :
    (∏ i : ι, ∑ a ∈ X i, g i a) = ∑ v ∈ Fintype.piFinset X, ∏ i : ι, g i (v i) := by
  classical
  let : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  have h1 : ∀ i : ι, ∑ a ∈ X i, g i a = ∑ a : α i, if a ∈ X i then g i a else 0 := fun i ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [h1, Fintype.prod_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : ∀ i, α i ↦ v ∈ Fintype.piFinset X)]
  have hfilt : Finset.univ.filter (fun v : ∀ i, α i ↦ v ∈ Fintype.piFinset X) =
      Fintype.piFinset X := by
    ext v; simp
  have hzero : ∑ v ∈ Finset.univ.filter (fun v : ∀ i, α i ↦ v ∉ Fintype.piFinset X),
      ∏ i : ι, (if v i ∈ X i then g i (v i) else 0) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset] at hv
    push Not at hv
    obtain ⟨i₀, hi₀⟩ := hv
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rw [hfilt, hzero, add_zero]
  refine Finset.sum_congr rfl fun v hv ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  simp [(Fintype.mem_piFinset.mp hv) i]

/-- **Corollary 5.4**: for pairwise distinct primes
`p 0, ..., p (t - 1)` exceeding `exps (r - 1)`, positive exponents `1 ≤ m u`,
`N = ∏ u, p u ^ m u`, a positive integer `D ≥ 1`, `(τ j, d j)`-wrappers `W j` in `ZMod N` with
`(D : ℝ)⁻¹ ≤ τ j` and `d j ≤ D`, and units `c j : (ZMod N)ˣ`, the number of `x ∈ ZMod N` with
`c j * x ^ exps j ∈ W j` for all `j` equals `(∏ j, #(W j)) / N ^ (r - 1)` up to error
`D ^ (D * r) * (exps (r - 1))! * 4 ^ (D * r) * N *
∑ u, (log (p u ^ m u)) ^ (D * r) / p u ^ (exps (r - 1))⁻¹`. -/
theorem cor5_4_equidistribution_wrappers {t : ℕ} (p m : Fin t → ℕ)
    (hp_prime : ∀ u, (p u).Prime) (hp_inj : Function.Injective p) (hm : ∀ u, 1 ≤ m u)
    {N : ℕ} [NeZero N] (hN : N = ∏ u : Fin t, p u ^ m u)
    {r : ℕ} (hr : 1 ≤ r) {exps : Fin r → ℕ} (hexps_pos : 1 ≤ exps ⟨0, hr⟩)
    (hexps_mono : StrictMono exps)
    (hexps_lt : ∀ u, exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ < p u)
    (D : ℕ) (hD : 1 ≤ D) {τ : Fin r → ℝ} {d : Fin r → ℕ}
    (W : Fin r → Finset (ZMod N))
    (hW : ∀ j, AddChar.IsArcWrapper (τ j) (d j) (W j))
    (hτ : ∀ j, (D : ℝ)⁻¹ ≤ τ j) (hd : ∀ j, d j ≤ D)
    (c : Fin r → (ZMod N)ˣ) :
    |(∑ x : ZMod N, ∏ j : Fin r, if (c j : ZMod N) * x ^ exps j ∈ W j then (1 : ℝ) else 0) -
        (∏ j : Fin r, (#(W j) : ℝ)) / (N : ℝ) ^ (r - 1)| ≤
      ((D : ℝ) ^ (D * r) * (exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩).factorial *
          4 ^ (D * r)) * (N : ℝ) *
        ∑ u : Fin t,
          (Real.log ((p u ^ m u : ℕ) : ℝ)) ^ (D * r) /
            (p u : ℝ) ^ ((exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℝ)⁻¹) := by
  classical
  choose γ P X _ hX_le hdisj hW_eq using fun j ↦ (hW j).exists_disjoint_decomposition
  let ι : Fin r → Type := fun j ↦ ∀ k : Fin (d j), Fin (P j k).r
  let B : ∀ j : Fin r, ι j → Finset (ZMod N) := fun j v ↦ AddChar.arcBohrCell (γ j) (P j) v
  have hcell_bohr : ∀ (j : Fin r) (v : ι j),
      ∃ β' I', (∀ k, Convex ℝ (I' k)) ∧ B j v = zmodBohrSet N (d := D) β' I' := fun j v ↦ by
    let β0 : Fin (d j) → ZMod N := fun k ↦ (AddChar.zmodAddEquiv (n := N)).symm (γ j k)
    let I0 : Fin (d j) → Set ℝ := fun k ↦
      Set.Ico ((P j k).endpoints (v k).castSucc) ((P j k).endpoints (v k).succ)
    have hI0 : ∀ k, Convex ℝ (I0 k) := fun k ↦ convex_Ico _ _
    obtain ⟨β', I', hI', hpad⟩ := zmodBohrSet_pad (hd j) β0 I0 hI0
    refine ⟨β', I', hI', ?_⟩
    rw [← hpad]
    exact arcBohrCell_eq_zmodBohrSet (γ j) (P j) v
  have hind_W : ∀ (j : Fin r) (y : ZMod N),
      (if y ∈ W j then (1 : ℝ) else 0) =
        ∑ v ∈ X j, (if y ∈ B j v then (1 : ℝ) else 0) := fun j y ↦ by
    by_cases hy : y ∈ W j
    · have hy' := hy
      rw [hW_eq j, Finset.mem_biUnion] at hy'
      obtain ⟨v₀, hv₀, hyv₀⟩ := hy'
      rw [Finset.sum_eq_single v₀]
      · have hyv₀' : y ∈ B j v₀ := hyv₀
        simp only [hy, hyv₀', ↓reduceIte]
      · intro v _ hvne
        have hdisj_v := Finset.disjoint_left.mp (hdisj j hvne)
        have hnot : y ∉ B j v := fun hyB ↦ hdisj_v hyB hyv₀
        simp only [hnot, ↓reduceIte]
      · intro hv₀_mem; exact absurd hv₀ hv₀_mem
    · simp only [hy, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hnot : y ∉ B j v := fun hyB ↦
        hy (by rw [hW_eq j]; exact Finset.mem_biUnion.mpr ⟨v, hv, hyB⟩)
      simp only [hnot, ↓reduceIte]
  have hcard_W : ∀ j : Fin r, (#(W j) : ℝ) = ∑ v ∈ X j, (#(B j v) : ℝ) := fun j ↦ by
    have hnat : #(W j) = ∑ v ∈ X j, #(B j v) := by
      rw [hW_eq j]
      exact Finset.card_biUnion fun v₁ _ v₂ _ hne ↦ hdisj j hne
    exact_mod_cast hnat
  let V : Finset (∀ j : Fin r, ι j) := Fintype.piFinset X
  have hLHS_sum : (∑ x : ZMod N, ∏ j : Fin r, if (c j : ZMod N) * x ^ exps j ∈ W j
        then (1 : ℝ) else 0) =
      ∑ v ∈ V, ∑ x : ZMod N, ∏ j : Fin r,
        if (c j : ZMod N) * x ^ exps j ∈ B j (v j) then (1 : ℝ) else 0 := by
    simp_rw [hind_W]
    calc ∑ x : ZMod N, ∏ j : Fin r, ∑ v_j ∈ X j,
            (if (c j : ZMod N) * x ^ exps j ∈ B j v_j then (1 : ℝ) else 0)
        = ∑ x : ZMod N, ∑ v ∈ V, ∏ j : Fin r,
            (if (c j : ZMod N) * x ^ exps j ∈ B j (v j) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun x _ ↦ prod_sum_eq_sum_piFinset X
            (fun j v_j ↦ if (c j : ZMod N) * x ^ exps j ∈ B j v_j then (1 : ℝ) else 0)
      _ = ∑ v ∈ V, ∑ x : ZMod N, ∏ j : Fin r,
            (if (c j : ZMod N) * x ^ exps j ∈ B j (v j) then (1 : ℝ) else 0) :=
          Finset.sum_comm
  have hmain_sum : (∏ j : Fin r, (#(W j) : ℝ)) / (N : ℝ) ^ (r - 1) =
      ∑ v ∈ V, (∏ j : Fin r, (#(B j (v j)) : ℝ)) / (N : ℝ) ^ (r - 1) := by
    simp_rw [hcard_W]
    rw [prod_sum_eq_sum_piFinset X (fun j v_j ↦ (#(B j v_j) : ℝ)), Finset.sum_div]
  let ir : ℕ := exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  let E : ℝ := (ir.factorial : ℝ) * 4 ^ (D * r) * (N : ℝ) *
    ∑ u : Fin t, (Real.log ((p u ^ m u : ℕ) : ℝ)) ^ (D * r) / (p u : ℝ) ^ ((ir : ℝ)⁻¹)
  have hE_nn : 0 ≤ E := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ ?_)
    have hpu_ge2 : 2 ≤ p u ^ m u :=
      (hp_prime u).two_le.trans (Nat.le_self_pow (by have := hm u; omega) (p u))
    have hlog_nn : 0 ≤ Real.log ((p u ^ m u : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p u ^ m u))
    exact div_nonneg (pow_nonneg hlog_nn _) (by positivity)
  have hV_card : (#V : ℝ) ≤ (D : ℝ) ^ (D * r) := by
    have hX_bound : ∀ j : Fin r, #(X j) ≤ D ^ D := fun j ↦ by
      have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
      have hceil_le : ⌈(τ j)⁻¹⌉₊ ≤ D :=
        Nat.ceil_le.mpr (inv_le_of_inv_le₀ hD_pos (hτ j))
      calc #(X j) ≤ ⌈(τ j)⁻¹⌉₊ ^ d j := hX_le j
        _ ≤ D ^ d j := Nat.pow_le_pow_left hceil_le _
        _ ≤ D ^ D := Nat.pow_le_pow_right hD (hd j)
    have hnat : #V ≤ D ^ (D * r) := by
      calc #V = ∏ j : Fin r, #(X j) := Fintype.card_piFinset X
        _ ≤ ∏ _j : Fin r, D ^ D := Finset.prod_le_prod fun j _ ↦ hX_bound j
        _ = (D ^ D) ^ r := by simp
        _ = D ^ (D * r) := by rw [← pow_mul]
    exact_mod_cast hnat
  rw [hLHS_sum, hmain_sum, ← Finset.sum_sub_distrib]
  calc |∑ v ∈ V, ((∑ x : ZMod N, ∏ j : Fin r,
          if (c j : ZMod N) * x ^ exps j ∈ B j (v j) then (1 : ℝ) else 0) -
          (∏ j : Fin r, (#(B j (v j)) : ℝ)) / (N : ℝ) ^ (r - 1))|
      ≤ ∑ v ∈ V, |(∑ x : ZMod N, ∏ j : Fin r,
          if (c j : ZMod N) * x ^ exps j ∈ B j (v j) then (1 : ℝ) else 0) -
          (∏ j : Fin r, (#(B j (v j)) : ℝ)) / (N : ℝ) ^ (r - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ V, E := Finset.sum_le_sum fun v _ ↦
        prop5_3_equidistribution_mod_n p m hp_prime hp_inj hm hN hr hexps_pos hexps_mono
          hexps_lt D (fun j ↦ B j (v j)) (fun j ↦ hcell_bohr j (v j)) c
    _ = (#V : ℝ) * E := by simp [nsmul_eq_mul]
    _ ≤ (D : ℝ) ^ (D * r) * E := mul_le_mul_of_nonneg_right hV_card hE_nn
    _ = ((D : ℝ) ^ (D * r) * (ir.factorial : ℝ) * 4 ^ (D * r)) * (N : ℝ) *
          ∑ u : Fin t, (Real.log ((p u ^ m u : ℕ) : ℝ)) ^ (D * r) /
            (p u : ℝ) ^ ((ir : ℝ)⁻¹) := by
        dsimp [E]; ring

end Papers.arxiv_2601_00135
