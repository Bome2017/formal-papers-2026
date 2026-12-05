module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhide Matsuda, "Analogue of the theta
   group $\Gamma_\theta$", arXiv:2602.22471, https://arxiv.org/abs/2602.22471v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2602_22471.Level3Form

import Mathlib.Data.ZMod.Basic

/-!
# Kernels of `\nu_{F^k}` and Coset Decompositions in `\Gamma_{\theta, 3}` (Sections 3.6–3.8)

This module formalizes Sections 3.6–3.8 of Kazuhide Matsuda, "Analogue of the theta group
$\Gamma_\theta$" (`arXiv:2602.22471v3`), proved under standard Lean axioms.

For any integer weight $k \in \mathbb{Z}$, we package the $k$-th power of the level-three
multiplier character as `nuFPowHom k : gammaThetaLevel 3 →* ℂˣ`, define its kernel subgroup
`kerNuFPow k ≤ gammaThetaLevel 3` inside $\mathrm{SL}_2(\mathbb{Z})$, show that $\Gamma(36) \le
\ker \nu_{F^k}$ so `kerNuFPow k` is a finite-index congruence subgroup, package $F^k$ as a
holomorphic weight-$k$ `SlashInvariantForm` (`etaPairLevel3ZPowSlashInvariant`), establish the
general coset-decomposition framework using `ModularGroup.T ^ (3 * (j : ℤ))`, and characterize
`kerNuFPow k` and its cosets for $k \equiv 0$, $k \equiv 6$, and $k \equiv \pm 3 \pmod{12}$.

## Main declarations

- `nuFPowHom`, `kerNuFPow`, `mem_kerNuFPow_iff`, `mem_kerNuFPow_iff_dvd`,
  `mem_kerNuFPow_iff_dvd_of_mul_eq_twelve`, `fExponent_T_pow_three_mul`: character powers,
  kernel subgroup $\ker \nu_{F^k}$, exponent evaluation on $S^{3n}$, and divisibility reduction.
- `Gamma_36_le_kerNuFPow`, `isCongruenceSubgroup_kerNuFPow`, `instFiniteIndexKerNuFPow`,
  `etaPairLevel3ZPowSlashInvariant`, `coe_etaPairLevel3ZPowSlashInvariant`,
  `etaPairLevel3ZPowSlashInvariant_mdifferentiable`: congruence-subgroup containment $\Gamma(36) \le
  \ker \nu_{F^k}$, finite index, and holomorphic weight-$k$ slash-invariant form $F^k$.
- `existsUnique_kerNuFPow_T_pow_three`, `gammaThetaLevel_three_right_coset_decomp_kerNuFPow`,
  `gammaThetaLevel_three_right_coset_pairwiseDisjoint_kerNuFPow`,
  `relIndex_kerNuFPow_gammaThetaLevel_three`: general right coset decomposition and relative
  index framework for `kerNuFPow k ≤ gammaThetaLevel 3`.
- `kerNuFPow_eq_gammaThetaLevel_of_mod_twelve_eq_zero`: kernel equality
  $\ker \nu_{F^k} = \Gamma_{\theta, 3}$ when $k \equiv 0 \pmod{12}$.
- `dvd_two_fExponent_iff`, `kerNuFPow_of_mod_twelve_eq_six`: modulo-$2$ matrix classification and
  coset decomposition for $k \equiv 6 \pmod{12}$.
- `dvd_four_fExponent_of_dvd_odd`, `dvd_four_fExponent_of_dvd_even`,
  `dvd_four_fExponent_of_not_dvd_odd`, `dvd_four_fExponent_of_not_dvd_even`,
  `kerNuFPow_of_mod_twelve_eq_pm_three`: modulo-$4$ classifications and coset decomposition for
  $k \equiv \pm 3 \pmod{12}$.

## Source correspondence

- Sections 3.5–3.6 ($k \equiv 0 \bmod 12$, congruence subgroup, and weight-$k$ form):
  `Gamma_36_le_kerNuFPow`, `isCongruenceSubgroup_kerNuFPow`, `instFiniteIndexKerNuFPow`,
  `etaPairLevel3ZPowSlashInvariant`, `coe_etaPairLevel3ZPowSlashInvariant`,
  `etaPairLevel3ZPowSlashInvariant_mdifferentiable`,
  `kerNuFPow_eq_gammaThetaLevel_of_mod_twelve_eq_zero`.
- Section 3.7 (`thmk=6-level3`, $k \equiv 6 \bmod 12$): `dvd_two_fExponent_iff`,
  `kerNuFPow_of_mod_twelve_eq_six`, `existsUnique_kerNuFPow_coset_of_mod_twelve_eq_six`,
  `gammaThetaLevel_three_coset_decomp_of_mod_twelve_eq_six`,
  `gammaThetaLevel_three_coset_pairwiseDisjoint_of_mod_twelve_eq_six`,
  `relIndex_kerNuFPow_of_mod_twelve_eq_six`.
- Section 3.8 (`lem:level3-mod4`, `thmk=3-level3`, $k \equiv \pm 3 \bmod 12$):
  `dvd_four_fExponent_of_dvd_odd`, `dvd_four_fExponent_of_dvd_even`,
  `dvd_four_fExponent_of_not_dvd_odd`, `dvd_four_fExponent_of_not_dvd_even`,
  `kerNuFPow_of_mod_twelve_eq_pm_three`,
  `existsUnique_kerNuFPow_coset_of_mod_twelve_eq_pm_three`,
  `gammaThetaLevel_three_coset_decomp_of_mod_twelve_eq_pm_three`,
  `gammaThetaLevel_three_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_three`,
  `relIndex_kerNuFPow_of_mod_twelve_eq_pm_three`.

## Formalization notes

None.
-/

public section

open Matrix Matrix.SpecialLinearGroup Complex
open UpperHalfPlane hiding I
open scoped MatrixGroups Real Manifold

namespace Papers.arxiv_2602_22471

/-! ### 1. Character Powers, `kerNuFPow`, and General Coset Framework -/

section Core

/-- The `k`-th power `nuFHom ^ k : gammaThetaLevel 3 →* ℂˣ` of the level-three multiplier
character. -/
@[expose]
noncomputable def nuFPowHom (k : ℤ) : gammaThetaLevel 3 →* ℂˣ where
  toFun M := nuFHom M ^ k
  map_one' := by simp
  map_mul' M₁ M₂ := by simp [mul_zpow]

/-- Definitional formula for `nuFPowHom`. -/
theorem nuFPowHom_def (k : ℤ) (M : gammaThetaLevel 3) :
    nuFPowHom k M = nuFHom M ^ k := rfl

/-- Evaluation of `nuFPowHom k M` in `ℂ`. -/
@[simp, grind =]
theorem nuFPowHom_apply (k : ℤ) (M : gammaThetaLevel 3) :
    (nuFPowHom k M : ℂ) = nuF M.1 ^ k := by
  simp [nuFPowHom_def]

/-- The kernel subgroup `\ker \nu_{F^k} \le \Gamma_{\theta, 3} \le \mathrm{SL}_2(\mathbb{Z})`. -/
@[expose]
noncomputable def kerNuFPow (k : ℤ) : Subgroup SL(2, ℤ) :=
  (MonoidHom.ker (nuFPowHom k)).map (gammaThetaLevel 3).subtype

/-- Definitional formula for `kerNuFPow`. -/
theorem kerNuFPow_def (k : ℤ) :
    kerNuFPow k = (MonoidHom.ker (nuFPowHom k)).map (gammaThetaLevel 3).subtype := rfl

/-- `kerNuFPow k` is a subgroup of `gammaThetaLevel 3`. -/
theorem kerNuFPow_le (k : ℤ) : kerNuFPow k ≤ gammaThetaLevel 3 := by
  intro M hM
  rw [kerNuFPow_def, Subgroup.mem_map] at hM
  rcases hM with ⟨x, _, rfl⟩
  exact x.2

/-- Membership characterization of `kerNuFPow k`: `M ∈ kerNuFPow k` iff `M ∈ gammaThetaLevel 3`
and `nuF M ^ k = 1`. -/
theorem mem_kerNuFPow_iff {k : ℤ} {M : SL(2, ℤ)} :
    M ∈ kerNuFPow k ↔ M ∈ gammaThetaLevel 3 ∧ nuF M ^ k = 1 := by
  rw [kerNuFPow_def, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    rw [MonoidHom.mem_ker] at hx
    have hval := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hx
    simpa [nuFPowHom_apply] using hval
  · rintro ⟨hM, hnu⟩
    refine ⟨⟨M, hM⟩, ?_, rfl⟩
    rw [MonoidHom.mem_ker]
    apply Units.ext
    simpa [nuFPowHom_apply] using hnu

private lemma exp_pi_I_mul_div_six_eq_one_iff (x : ℤ) :
    Complex.exp (π * I * (x : ℂ) / 6) = 1 ↔ (12 : ℤ) ∣ x := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hpi : (2 : ℂ) * π * I ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have h12 : ((x : ℂ) / 12) * (2 * π * I) = (n : ℂ) * (2 * π * I) := by
      calc ((x : ℂ) / 12) * (2 * π * I)
          = π * I * (x : ℂ) / 6 := by ring
        _ = (n : ℂ) * (2 * π * I) := hn
    have hdiv := mul_right_cancel₀ hpi h12
    have hEqC : (x : ℂ) = ((12 * n : ℤ) : ℂ) := by
      push_cast
      linear_combination 12 * hdiv
    have hEqZ : x = 12 * n := by exact_mod_cast hEqC
    exact ⟨n, hEqZ⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

/-- Divisibility characterization of `kerNuFPow k`: `M ∈ kerNuFPow k` iff `M ∈ gammaThetaLevel 3`
and `12 ∣ k * fExponent M`. -/
theorem mem_kerNuFPow_iff_dvd {k : ℤ} {M : SL(2, ℤ)} :
    M ∈ kerNuFPow k ↔ M ∈ gammaThetaLevel 3 ∧ (12 : ℤ) ∣ k * fExponent M := by
  rw [mem_kerNuFPow_iff]
  refine and_congr_right fun hM ↦ ?_
  rw [nuFPow_eq_exp_fExponent k hM]
  have harg : (π : ℂ) * I * k / 6 * (fExponent M : ℂ) =
      π * I * ((k * fExponent M : ℤ) : ℂ) / 6 := by
    push_cast
    ring
  rw [harg, exp_pi_I_mul_div_six_eq_one_iff]

/-- Restriction of `kerNuFPow k` to `gammaThetaLevel 3` equals `MonoidHom.ker (nuFPowHom k)`. -/
theorem subgroupOf_kerNuFPow (k : ℤ) :
    (kerNuFPow k).subgroupOf (gammaThetaLevel 3) = MonoidHom.ker (nuFPowHom k) := by
  ext M
  rw [Subgroup.mem_subgroupOf, mem_kerNuFPow_iff, MonoidHom.mem_ker, Units.ext_iff,
    nuFPowHom_apply]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨M.2, h⟩⟩

/-- The principal congruence subgroup `\Gamma(36)` is contained in `kerNuFPow k` for every
integer `k : ℤ`. -/
theorem Gamma_36_le_kerNuFPow (k : ℤ) :
    CongruenceSubgroup.Gamma 36 ≤ kerNuFPow k := by
  intro M hM36
  have hM3 := gammaThetaLevel_antitone (by decide : 3 ∣ 36) (Gamma_le_gammaThetaLevel 36 hM36)
  rw [mem_kerNuFPow_iff]
  refine ⟨hM3, ?_⟩
  rw [CongruenceSubgroup.Gamma_mem] at hM36
  obtain ⟨_, hb, hc, hd⟩ := hM36
  obtain ⟨b₁, hb₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (M 0 1) 36).mp hb
  obtain ⟨c₁, hc₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (M 1 0) 36).mp hc
  obtain ⟨d₁, hd₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (M 1 1 - 1) 36).mp (by simp [hd])
  norm_num at hb₁ hc₁ hd₁
  have hdiv : ((36 * b₁ - 36 * c₁) * M 1 1) / 3 = 12 * ((b₁ - c₁) * M 1 1) := by
    rw [show (36 * b₁ - 36 * c₁) * M 1 1 = 3 * (12 * ((b₁ - c₁) * M 1 1)) by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  have hq : fExponent M = 12 * (9 * d₁ + (b₁ - c₁) * M 1 1) := by
    rw [fExponent_of_dvd_even ⟨12 * c₁, by linear_combination hc₁⟩
      ⟨18 * c₁, by linear_combination hc₁⟩, hd₁, hb₁, hc₁, hdiv]
    ring
  rw [nuFPow_eq_exp_fExponent k hM3, hq]
  have harg : (π : ℂ) * I * (k : ℂ) / 6 * ((12 * (9 * d₁ + (b₁ - c₁) * M 1 1) : ℤ) : ℂ) =
      (k * (9 * d₁ + (b₁ - c₁) * M 1 1) : ℤ) * (2 * π * I) := by
    push_cast
    ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- For every integer `k : ℤ`, `kerNuFPow k` is a congruence subgroup of `SL(2, ℤ)`. -/
theorem isCongruenceSubgroup_kerNuFPow (k : ℤ) :
    CongruenceSubgroup.IsCongruenceSubgroup (kerNuFPow k) :=
  ⟨36, by decide, Gamma_36_le_kerNuFPow k⟩

/-- For every integer `k : ℤ`, `kerNuFPow k` has finite index in `SL(2, ℤ)`. -/
scoped instance instFiniteIndexKerNuFPow (k : ℤ) : (kerNuFPow k).FiniteIndex :=
  (isCongruenceSubgroup_kerNuFPow k).finiteIndex

/-- For any integer `k : ℤ`, `etaPairLevel3 ^ k` is a slash-invariant form of weight `k` for
`kerNuFPow k`. -/
noncomputable def etaPairLevel3ZPowSlashInvariant (k : ℤ) :
    SlashInvariantForm ((kerNuFPow k).map (SpecialLinearGroup.mapGL ℝ)) k where
  toFun τ := etaPairLevel3 τ ^ k
  slash_action_eq' := by
    rintro _ ⟨M, hM, rfl⟩
    obtain ⟨hM3, hnu⟩ := mem_kerNuFPow_iff.mp hM
    exact etaPairLevel3_zpow_slash_of_nuF_eq_one hM3 hnu

/-- Evaluation of `etaPairLevel3ZPowSlashInvariant` on `ℍ`. -/
@[simp] theorem coe_etaPairLevel3ZPowSlashInvariant (k : ℤ) (τ : ℍ) :
    etaPairLevel3ZPowSlashInvariant k τ = etaPairLevel3 τ ^ k := by
  simp [etaPairLevel3ZPowSlashInvariant]

/-- For any integer `k : ℤ`, `etaPairLevel3ZPowSlashInvariant k` is holomorphic (`MDiff`) on
`ℍ`. -/
theorem etaPairLevel3ZPowSlashInvariant_mdifferentiable (k : ℤ) :
    MDiff (etaPairLevel3ZPowSlashInvariant k) := by
  have hfun : (etaPairLevel3ZPowSlashInvariant k : ℍ → ℂ) = fun τ : ℍ ↦ etaPairLevel3 τ ^ k :=
    funext (coe_etaPairLevel3ZPowSlashInvariant k)
  rw [hfun, UpperHalfPlane.mdifferentiable_iff]
  have hbase : DifferentiableOn ℂ (etaPairLevel3 ∘ UpperHalfPlane.ofComplex) {z | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp etaPairLevel3_mdifferentiable
  have hne : ∀ z ∈ ({z : ℂ | 0 < z.im}), (etaPairLevel3 ∘ UpperHalfPlane.ofComplex) z ≠ 0 :=
    fun z _ ↦ etaPairLevel3_ne_zero _
  simpa [Function.comp_def] using hbase.zpow (Or.inl hne)

/-- Evaluation of `fExponent` on `ModularGroup.T ^ (3 * n)`: `fExponent (T ^ (3 * n)) = n`. -/
@[simp]
theorem fExponent_T_pow_three_mul (n : ℤ) :
    fExponent (ModularGroup.T ^ (3 * n)) = n := by
  have h01 : (ModularGroup.T ^ (3 * n)) 0 1 = 3 * n :=
    congrFun (congrFun (ModularGroup.coe_T_zpow (3 * n)) 0) 1
  have h10 : (ModularGroup.T ^ (3 * n)) 1 0 = 0 :=
    congrFun (congrFun (ModularGroup.coe_T_zpow (3 * n)) 1) 0
  have h11 : (ModularGroup.T ^ (3 * n)) 1 1 = 1 :=
    congrFun (congrFun (ModularGroup.coe_T_zpow (3 * n)) 1) 1
  rw [fExponent_of_dvd_even (by rw [h10]; simp) (by rw [h10]; simp), h01, h10, h11]
  simp only [sub_self, mul_zero, zero_add, sub_zero, mul_one]
  exact Int.mul_ediv_cancel_left n (by decide)

private lemma dvd_twelve_mul_iff_of_gcd {k x : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d) :
    (12 : ℤ) ∣ k * x ↔ (m : ℤ) ∣ x := by
  have hd_ne : d ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; omega
  have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hd_ne)
  have hd_dvd_k : (d : ℤ) ∣ k := hgcd ▸ Int.gcd_dvd_left k 12
  obtain ⟨q, hq⟩ := hd_dvd_k
  have h12 : (12 : ℤ) = (d : ℤ) * m := by exact_mod_cast hmul.symm
  have hcop : IsCoprime (m : ℤ) q := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    have hg1 : Int.gcd ((d : ℤ) * q) ((d : ℤ) * m) = d * Int.gcd q m := by
      have hg := Int.gcd_mul_left (d : ℤ) q m
      simpa [Int.natAbs_natCast] using hg
    have hg2 : Int.gcd ((d : ℤ) * q) ((d : ℤ) * m) = d := by
      rw [← hq, ← h12]
      exact hgcd
    rw [hg2] at hg1
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hd_ne) (by linarith)
  rw [hq, h12, mul_assoc, mul_dvd_mul_iff_left hd_pos.ne']
  exact ⟨fun h ↦ hcop.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h q⟩

/-- General kernel membership reduction: when `d * m = 12` and `Int.gcd k 12 = d`,
`M ∈ kerNuFPow k` iff `M ∈ gammaThetaLevel 3` and `(m : ℤ) ∣ fExponent M`. -/
theorem mem_kerNuFPow_iff_dvd_of_mul_eq_twelve {k : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d) {M : SL(2, ℤ)} :
    M ∈ kerNuFPow k ↔ M ∈ gammaThetaLevel 3 ∧ (m : ℤ) ∣ fExponent M := by
  rw [mem_kerNuFPow_iff_dvd]
  exact and_congr_right fun _ ↦ dvd_twelve_mul_iff_of_gcd hmul hgcd

/-- Invariance of `Int.gcd · 12` under modulo-`12` congruence. -/
theorem gcd_twelve_of_modEq {k r : ℤ} (h : k ≡ r [ZMOD 12]) :
    Int.gcd k 12 = Int.gcd r 12 := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h.symm
  have hk : k = r + 12 * t := by linarith
  apply Nat.dvd_antisymm
  · rw [← Int.natCast_dvd_natCast]
    refine Int.dvd_coe_gcd ?_ (Int.gcd_dvd_right k 12)
    rw [show r = k - 12 * t by linarith]
    exact dvd_sub (Int.gcd_dvd_left k 12) (dvd_mul_of_dvd_left (Int.gcd_dvd_right k 12) t)
  · rw [← Int.natCast_dvd_natCast]
    refine Int.dvd_coe_gcd ?_ (Int.gcd_dvd_right r 12)
    rw [hk]
    exact dvd_add (Int.gcd_dvd_left r 12) (dvd_mul_of_dvd_left (Int.gcd_dvd_right r 12) t)

private lemma mem_kerNuFPow_mul_T_pow_three_inv_iff {k : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d)
    {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) (n : ℤ) :
    M * (ModularGroup.T ^ (3 * n))⁻¹ ∈ kerNuFPow k ↔ (m : ℤ) ∣ fExponent M - n := by
  let R : SL(2, ℤ) := ModularGroup.T ^ (3 * n)
  have hR : R ∈ gammaThetaLevel 3 := T_zpow_mem_gammaThetaLevel_iff.mpr ⟨n, rfl⟩
  have hRinv : R⁻¹ ∈ gammaThetaLevel 3 := (gammaThetaLevel 3).inv_mem hR
  have hMRinv : M * R⁻¹ ∈ gammaThetaLevel 3 := (gammaThetaLevel 3).mul_mem hM hRinv
  rw [mem_kerNuFPow_iff, and_iff_right hMRinv]
  have hnu : nuF (M * R⁻¹) = nuF M * (nuF R)⁻¹ := by
    have hhom : nuFHom (⟨M, hM⟩ * ⟨R, hR⟩⁻¹) = nuFHom ⟨M, hM⟩ * (nuFHom ⟨R, hR⟩)⁻¹ := by
      rw [map_mul, map_inv]
    have hc := congrArg (Units.val : ℂˣ → ℂ) hhom
    rw [nuFHom_apply, Units.val_mul, Units.val_inv_eq_inv_val,
      nuFHom_apply, nuFHom_apply] at hc
    exact hc
  have hpow : nuF (M * R⁻¹) ^ k =
      Complex.exp (π * I * ((k * (fExponent M - n) : ℤ) : ℂ) / 6) := by
    rw [hnu, mul_zpow, _root_.inv_zpow, nuFPow_eq_exp_fExponent k hM,
      nuFPow_eq_exp_fExponent k hR, fExponent_T_pow_three_mul n, ← Complex.exp_neg,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hpow, exp_pi_I_mul_div_six_eq_one_iff, dvd_twelve_mul_iff_of_gcd hmul hgcd]

/-- When `d * m = 12` and `Int.gcd k 12 = d`, every `M ∈ gammaThetaLevel 3` belongs to a
unique right coset of `kerNuFPow k` represented by `ModularGroup.T ^ (3 * (j : ℤ))` for
`j : Fin m`. -/
theorem existsUnique_kerNuFPow_T_pow_three {k : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d) {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    ∃! j : Fin m, M * (ModularGroup.T ^ (3 * (j : ℤ)))⁻¹ ∈ kerNuFPow k := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
  simp_rw [mem_kerNuFPow_mul_T_pow_three_inv_iff hmul hgcd hM]
  have hnonneg : 0 ≤ fExponent M % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
  have hlt : fExponent M % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
  let j₀ : Fin m := ⟨(fExponent M % (m : ℤ)).toNat, by omega⟩
  have hj₀Z : (j₀ : ℤ) = fExponent M % (m : ℤ) := Int.toNat_of_nonneg hnonneg
  refine ⟨j₀, ?_, ?_⟩
  · dsimp only
    rw [hj₀Z]
    refine ⟨fExponent M / (m : ℤ), ?_⟩
    have hdiv := Int.mul_ediv_add_emod (fExponent M) (m : ℤ)
    linarith
  · intro j hj
    have hdvd : (m : ℤ) ∣ (j : ℤ) - fExponent M % (m : ℤ) := by
      have h2 : (m : ℤ) ∣ fExponent M - fExponent M % (m : ℤ) :=
        ⟨fExponent M / (m : ℤ), by have := Int.mul_ediv_add_emod (fExponent M) m; linarith⟩
      simpa using dvd_sub h2 hj
    have hj_nonneg : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j.1
    have hj_lt : (j : ℤ) < (m : ℤ) := by exact_mod_cast j.isLt
    have hzero : (j : ℤ) - fExponent M % (m : ℤ) = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
    exact Fin.ext (by omega)

/-- Right coset decomposition of `gammaThetaLevel 3` modulo `kerNuFPow k` using
`ModularGroup.T ^ (3 * (j : ℤ))` (`j : Fin m`). -/
theorem gammaThetaLevel_three_right_coset_decomp_kerNuFPow {k : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d) :
    (gammaThetaLevel 3 : Set SL(2, ℤ)) =
      ⋃ j : Fin m,
        (fun g ↦ g * ModularGroup.T ^ (3 * (j : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ)) := by
  ext M
  simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hM
    obtain ⟨j, hj, -⟩ := existsUnique_kerNuFPow_T_pow_three hmul hgcd hM
    exact ⟨j, M * (ModularGroup.T ^ (3 * (j : ℤ)))⁻¹, hj, by simp⟩
  · rintro ⟨j, g, hg, rfl⟩
    exact (gammaThetaLevel 3).mul_mem (kerNuFPow_le k hg)
      (T_zpow_mem_gammaThetaLevel_iff.mpr ⟨j, rfl⟩)

/-- Pairwise disjointness of the right cosets `(kerNuFPow k) * ModularGroup.T ^ (3 * j)`
(`j : Fin m`). -/
theorem gammaThetaLevel_three_right_coset_pairwiseDisjoint_kerNuFPow {k : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d) :
    Pairwise fun i j : Fin m ↦
      Disjoint
        ((fun g ↦ g * ModularGroup.T ^ (3 * (i : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ)))
        ((fun g ↦ g * ModularGroup.T ^ (3 * (j : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ))) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, heq⟩
  dsimp only at heq
  have hmem3 : g₁ * ModularGroup.T ^ (3 * (i : ℤ)) ∈ gammaThetaLevel 3 :=
    (gammaThetaLevel 3).mul_mem (kerNuFPow_le k hg₁)
      (T_zpow_mem_gammaThetaLevel_iff.mpr ⟨i, rfl⟩)
  obtain ⟨r, _, hr⟩ := existsUnique_kerNuFPow_T_pow_three hmul hgcd hmem3
  have hi : r = i := (hr i (by simpa [mul_assoc] using hg₁)).symm
  have hj : r = j := (hr j (by rw [← heq]; simpa [mul_assoc] using hg₂)).symm
  exact hij (hi.symm.trans hj)

/-- Relative index `(kerNuFPow k).relIndex (gammaThetaLevel 3) = m` when `d * m = 12` and
`Int.gcd k 12 = d`. -/
theorem relIndex_kerNuFPow_gammaThetaLevel_three {k : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d) :
    (kerNuFPow k).relIndex (gammaThetaLevel 3) = m := by
  let R : Fin m → gammaThetaLevel 3 := fun j ↦
    ⟨ModularGroup.T ^ (3 * (j : ℤ)), T_zpow_mem_gammaThetaLevel_iff.mpr ⟨j, rfl⟩⟩
  let K : Subgroup ↥(gammaThetaLevel 3) := (kerNuFPow k).subgroupOf (gammaThetaLevel 3)
  have hbij : Function.Bijective
      (fun j : Fin m ↦ QuotientGroup.mk (s := K) (R j)⁻¹) := by
    constructor
    · intro i j hij
      rw [QuotientGroup.eq] at hij
      have hij' : (R i).1 * ((R j).1)⁻¹ ∈ kerNuFPow k := by
        simpa [K, Subgroup.mem_subgroupOf] using hij
      obtain ⟨r, _, hr⟩ := existsUnique_kerNuFPow_T_pow_three hmul hgcd (R i).2
      have hi : r = i := (hr i (by
        change (R i).1 * ((R i).1)⁻¹ ∈ kerNuFPow k
        simp [(kerNuFPow k).one_mem])).symm
      have hj : r = j := (hr j hij').symm
      exact hi.symm.trans hj
    · intro q
      induction q using Quotient.inductionOn' with | h x =>
      obtain ⟨j, hj, -⟩ :=
        existsUnique_kerNuFPow_T_pow_three hmul hgcd ((gammaThetaLevel 3).inv_mem x.2)
      refine ⟨j, QuotientGroup.eq.mpr ?_⟩
      have hinv := (kerNuFPow k).inv_mem hj
      rw [Subgroup.mem_subgroupOf]
      simpa [R, mul_assoc] using hinv
  rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

end Core

/-! ### 2. Section 3.6: The Case `k ≡ 0 [ZMOD 12]` -/

section ModZero

/-- When `k ≡ 0 [ZMOD 12]`, `kerNuFPow k` equals the full group `gammaThetaLevel 3`. -/
theorem kerNuFPow_eq_gammaThetaLevel_of_mod_twelve_eq_zero {k : ℤ} (hk : k ≡ 0 [ZMOD 12]) :
    kerNuFPow k = gammaThetaLevel 3 := by
  apply le_antisymm (kerNuFPow_le k)
  intro M hM
  rw [mem_kerNuFPow_iff_dvd]
  refine ⟨hM, ?_⟩
  have hdvd : (12 : ℤ) ∣ k := Int.modEq_zero_iff_dvd.mp hk
  exact dvd_mul_of_dvd_left hdvd (fExponent M)

end ModZero

/-! ### 3. Section 3.7: The Case `k ≡ 6 [ZMOD 12]` -/

section ModSix

private lemma dvd_three_mul_zmod_iff {n : ℤ} (m : ℕ) (hcop : IsCoprime (3 : ℤ) (m : ℤ)) :
    ((m : ℤ) ∣ n) ↔ ((3 * n : ℤ) : ZMod m) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun h ↦ dvd_mul_of_dvd_right h 3, fun h ↦ hcop.symm.dvd_of_dvd_mul_left h⟩

private lemma zmod2_even_zero (c : ℤ) (hc : Even c) : (c : ZMod 2) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mpr (even_iff_two_dvd.mp hc)

private lemma zmod2_odd_one (c : ℤ) (hc : Odd c) : (c : ZMod 2) = 1 := by
  obtain ⟨t, rfl⟩ := hc
  have h2t : ((2 * t : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨t, rfl⟩
  push_cast at h2t ⊢
  rw [h2t, zero_add]

private lemma sl_det_zmod (N : ℕ) (M : SL(2, ℤ)) :
    (M 0 0 : ZMod N) * (M 1 1 : ZMod N) - (M 0 1 : ZMod N) * (M 1 0 : ZMod N) = 1 := by
  have h : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hm := M.det_coe
    rwa [Matrix.det_fin_two] at hm
  have hc := congrArg (Int.cast : ℤ → ZMod N) h
  simpa using hc

private lemma zmod2_eq_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hn (by
      intro h
      exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero _))

private lemma zmod2_two_dvd_bool (a b c d : ZMod 2) (hdet : a * d - b * c = 1) :
    (if c = 1 then a + d = 1 else b = 0) ↔
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
        (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
        (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0) := by
  rcases zmod2_eq_cases a with rfl | rfl <;>
    rcases zmod2_eq_cases b with rfl | rfl <;>
    rcases zmod2_eq_cases c with rfl | rfl <;>
    rcases zmod2_eq_cases d with rfl | rfl <;>
    first | exact absurd hdet (by decide) | decide

private lemma zmod2_mul_eq_one_right {a d : ZMod 2} (h : a * d = 1) : d = 1 := by
  rcases zmod2_eq_cases a with rfl | rfl <;>
    rcases zmod2_eq_cases d with rfl | rfl <;>
    first | exact absurd h (by decide) | rfl

private lemma zmod2_one_add_eq_zero_iff (u : ZMod 2) : 1 + u = 0 ↔ u = 1 := by
  rcases zmod2_eq_cases u with rfl | rfl <;> decide

/-- For `M ∈ gammaThetaLevel 3`, `2 ∣ fExponent M` holds iff `lambdaHom 2 M` equals
`[[1, 0], [0, 1]]`, `[[0, 1], [1, 1]]`, or `[[1, 1], [1, 0]]` modulo `2`. -/
theorem dvd_two_fExponent_iff {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    (2 : ℤ) ∣ fExponent M ↔
      lambdaHom 2 M = 1 ∨
        lambdaHom 2 M = mkSLZMod 2 0 1 1 1 (by decide) ∨
        lambdaHom 2 M = mkSLZMod 2 1 1 1 0 (by decide) := by
  have hcop : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by ring⟩
  have hdvd_eq : ((2 : ℤ) ∣ fExponent M) ↔ ((3 * fExponent M : ℤ) : ZMod 2) = 0 := by
    simpa using dvd_three_mul_zmod_iff 2 hcop
  rw [hdvd_eq]
  have hc_cond :
      ((3 * fExponent M : ℤ) : ZMod 2) = 0 ↔
        if (M 1 0 : ZMod 2) = 1 then (M 0 0 : ZMod 2) + (M 1 1 : ZMod 2) = 1
        else (M 0 1 : ZMod 2) = 0 := by
    by_cases hdvd : (3 : ℤ) ∣ M 1 0
    · rcases Int.even_or_odd (M 1 0) with hc | hc
      · have hc2 : (M 1 0 : ZMod 2) = 0 := zmod2_even_zero _ hc
        have hd2 : (M 1 1 : ZMod 2) = 1 := by
          have hdet := sl_det_zmod 2 M
          rw [hc2, mul_zero, sub_zero] at hdet
          exact zmod2_mul_eq_one_right hdet
        have h3mul : 3 * fExponent M =
            9 * (M 1 1 - 1) + (M 0 1 - M 1 0) * M 1 1 := by
          rw [fExponent_of_dvd_even hdvd hc]
          obtain ⟨q, hq⟩ := dvd_three_offdiag_sub_mul_one_one hM
          rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
          ring
        rw [h3mul, hc2]
        simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
        rw [show ((9 * (M 1 1 - 1) + (M 0 1 - M 1 0) * M 1 1 : ℤ) : ZMod 2) =
            (M 0 1 : ZMod 2) from by
          push_cast; rw [hc2, hd2]; ring]
      · have hc2 : (M 1 0 : ZMod 2) = 1 := zmod2_odd_one _ hc
        have h3mul : 3 * fExponent M =
            9 * M 1 0 + (M 0 0 + M 1 1) * M 1 0 + 4 * M 0 1 * M 1 1 := by
          rw [fExponent_of_dvd_odd hdvd hc]
          obtain ⟨q₁, hq₁⟩ := dvd_three_add_diag_mul_one_zero hM
          obtain ⟨q₂, hq₂⟩ := dvd_three_four_zero_one_mul_one_one hM hdvd
          rw [hq₁, hq₂, Int.mul_ediv_cancel_left _ (by decide),
            Int.mul_ediv_cancel_left _ (by decide)]
          ring
        rw [h3mul, hc2]
        simp only [↓reduceIte]
        have hcast : ((9 * M 1 0 + (M 0 0 + M 1 1) * M 1 0 + 4 * M 0 1 * M 1 1 : ℤ) : ZMod 2) =
            1 + ((M 0 0 : ZMod 2) + (M 1 1 : ZMod 2)) := by
          push_cast
          rw [hc2, show (9 : ZMod 2) = 1 from rfl, show (4 : ZMod 2) = 0 from rfl]
          ring
        rw [hcast]
        exact zmod2_one_add_eq_zero_iff _
    · rcases Int.even_or_odd (M 1 0) with hc | hc
      · have hc2 : (M 1 0 : ZMod 2) = 0 := zmod2_even_zero _ hc
        have hd2 : (M 1 1 : ZMod 2) = 1 := by
          have hdet := sl_det_zmod 2 M
          rw [hc2, mul_zero, sub_zero] at hdet
          exact zmod2_mul_eq_one_right hdet
        have h3mul : 3 * fExponent M =
            9 * (M 1 1 + 1) + (M 0 1 - M 1 0) * M 1 1 + 4 * M 0 0 * M 1 0 := by
          rw [fExponent_of_not_dvd_even hdvd hc]
          obtain ⟨q₁, hq₁⟩ := dvd_three_offdiag_sub_mul_one_one hM
          obtain ⟨q₂, hq₂⟩ := dvd_three_four_zero_zero_mul_one_zero hM hdvd
          rw [hq₁, hq₂, Int.mul_ediv_cancel_left _ (by decide),
            Int.mul_ediv_cancel_left _ (by decide)]
          ring
        rw [h3mul, hc2]
        simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
        rw [show ((9 * (M 1 1 + 1) + (M 0 1 - M 1 0) * M 1 1 +
            4 * M 0 0 * M 1 0 : ℤ) : ZMod 2) = (M 0 1 : ZMod 2) from by
          push_cast; rw [hc2, hd2, show (1 : ZMod 2) + 1 = 0 from rfl]; ring]
      · have hc2 : (M 1 0 : ZMod 2) = 1 := zmod2_odd_one _ hc
        have h3mul : 3 * fExponent M = 9 * (M 1 0 + 2) + (M 0 0 + M 1 1) * M 1 0 := by
          rw [fExponent_of_not_dvd_odd hdvd hc]
          obtain ⟨q, hq⟩ := dvd_three_add_diag_mul_one_zero hM
          rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
          ring
        rw [h3mul, hc2]
        simp only [↓reduceIte]
        have hcast : ((9 * (M 1 0 + 2) + (M 0 0 + M 1 1) * M 1 0 : ℤ) : ZMod 2) =
            1 + ((M 0 0 : ZMod 2) + (M 1 1 : ZMod 2)) := by
          push_cast
          rw [hc2, show (9 : ZMod 2) = 1 from rfl, show (2 : ZMod 2) = 0 from rfl]
          ring
        rw [hcast]
        exact zmod2_one_add_eq_zero_iff _
  rw [hc_cond, zmod2_two_dvd_bool _ _ _ _ (sl_det_zmod 2 M), lambdaHom_eq_one_iff,
    lambdaHom_eq_mkSLZMod_iff, lambdaHom_eq_mkSLZMod_iff]

private lemma gcd_twelve_six {k : ℤ} (hk : k ≡ 6 [ZMOD 12]) : Int.gcd k 12 = 6 :=
  (gcd_twelve_of_modEq hk).trans (by decide)

/-- Kernel characterization when `k ≡ 6 [ZMOD 12]`. -/
theorem kerNuFPow_of_mod_twelve_eq_six {k : ℤ} (hk : k ≡ 6 [ZMOD 12]) {M : SL(2, ℤ)} :
    M ∈ kerNuFPow k ↔
      M ∈ gammaThetaLevel 3 ∧
        (lambdaHom 2 M = 1 ∨
          lambdaHom 2 M = mkSLZMod 2 0 1 1 1 (by decide) ∨
          lambdaHom 2 M = mkSLZMod 2 1 1 1 0 (by decide)) := by
  rw [mem_kerNuFPow_iff_dvd_of_mul_eq_twelve (d := 6) (m := 2) (by decide) (gcd_twelve_six hk)]
  exact and_congr_right fun hM ↦ dvd_two_fExponent_iff hM

/-- Unique coset representative `ModularGroup.T ^ (3 * (j : ℤ))` (`j : Fin 2`, `n = 0, 3`) of
`gammaThetaLevel 3` modulo `kerNuFPow k` when `k ≡ 6 [ZMOD 12]`. -/
theorem existsUnique_kerNuFPow_coset_of_mod_twelve_eq_six {k : ℤ} (hk : k ≡ 6 [ZMOD 12])
    {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    ∃! j : Fin 2, M * (ModularGroup.T ^ (3 * (j : ℤ)))⁻¹ ∈ kerNuFPow k :=
  existsUnique_kerNuFPow_T_pow_three (d := 6) (m := 2) (by decide) (gcd_twelve_six hk) hM

/-- Coset decomposition of `gammaThetaLevel 3` modulo `kerNuFPow k` using
`ModularGroup.T ^ (3 * (j : ℤ))` (`j : Fin 2`) when `k ≡ 6 [ZMOD 12]`. -/
theorem gammaThetaLevel_three_coset_decomp_of_mod_twelve_eq_six {k : ℤ} (hk : k ≡ 6 [ZMOD 12]) :
    (gammaThetaLevel 3 : Set SL(2, ℤ)) =
      ⋃ j : Fin 2,
        (fun g ↦ g * ModularGroup.T ^ (3 * (j : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ)) :=
  gammaThetaLevel_three_right_coset_decomp_kerNuFPow (d := 6) (m := 2) (by decide)
    (gcd_twelve_six hk)

/-- Pairwise disjointness of the `2` cosets when `k ≡ 6 [ZMOD 12]`. -/
theorem gammaThetaLevel_three_coset_pairwiseDisjoint_of_mod_twelve_eq_six {k : ℤ}
    (hk : k ≡ 6 [ZMOD 12]) :
    Pairwise fun i j : Fin 2 ↦
      Disjoint
        ((fun g ↦ g * ModularGroup.T ^ (3 * (i : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ)))
        ((fun g ↦ g * ModularGroup.T ^ (3 * (j : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ))) :=
  gammaThetaLevel_three_right_coset_pairwiseDisjoint_kerNuFPow (d := 6) (m := 2) (by decide)
    (gcd_twelve_six hk)

/-- The relative index of `kerNuFPow k` in `gammaThetaLevel 3` is `2` when `k ≡ 6 [ZMOD 12]`. -/
theorem relIndex_kerNuFPow_of_mod_twelve_eq_six {k : ℤ} (hk : k ≡ 6 [ZMOD 12]) :
    (kerNuFPow k).relIndex (gammaThetaLevel 3) = 2 :=
  relIndex_kerNuFPow_gammaThetaLevel_three (d := 6) (m := 2) (by decide) (gcd_twelve_six hk)

end ModSix

/-! ### 4. Section 3.8: The Case `k ≡ ±3 [ZMOD 12]` -/

section ModThreeFour

private lemma zmod4_eq_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = -1 := by
  rcases x with ⟨_ | _ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd hn (by
      intro h
      exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))) (Nat.not_lt_zero _))

private lemma zmod4_sq_eq_one_of_odd {x : ℤ} (hx : Odd x) :
    (x : ZMod 4) * (x : ZMod 4) = 1 := by
  obtain ⟨t, rfl⟩ := hx
  have h : (2 * t + 1) * (2 * t + 1) = 4 * (t * (t + 1)) + 1 := by ring
  have hcast := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at hcast
  rw [show (4 : ZMod 4) = 0 from rfl, zero_mul, zero_add] at hcast
  simpa using hcast

private lemma zmod4_two_mul_eq_two_of_odd {x : ℤ} (hx : Odd x) :
    (2 : ZMod 4) * (x : ZMod 4) = 2 := by
  obtain ⟨t, rfl⟩ := hx
  have h : 2 * (2 * t + 1) = 4 * t + 2 := by ring
  have hcast := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at hcast
  rw [show (4 : ZMod 4) = 0 from rfl, zero_mul, zero_add] at hcast
  simpa using hcast

private lemma zmod4_odd_cases {x : ℤ} (hx : Odd x) :
    (x : ZMod 4) = 1 ∨ (x : ZMod 4) = -1 := by
  have hsq := zmod4_sq_eq_one_of_odd hx
  have h : ∀ u : ZMod 4, u * u = 1 → u = 1 ∨ u = -1 := fun u hu ↦ by
    rcases zmod4_eq_cases u with rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hu (by decide)
  exact h _ hsq

private lemma zmod4_even_cases {x : ℤ} (hx : Even x) :
    (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 2 := by
  obtain ⟨t, rfl⟩ := hx
  have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · left
    have h4 : (4 : ℤ) ∣ t + t := by omega
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4
  · right
    have h4 : (4 : ℤ) ∣ t + t - 2 := by omega
    have hz : ((t + t - 2 : ℤ) : ZMod 4) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4
    push_cast at hz ⊢
    exact sub_eq_zero.mp hz

private lemma zmod4_odd_one_one_of_even_one_zero {M : SL(2, ℤ)} (hc : Even (M 1 0)) :
    Odd (M 1 1) := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hm := M.det_coe
    rwa [Matrix.det_fin_two] at hm
  obtain ⟨t, ht⟩ := hc
  rcases Int.even_or_odd (M 1 1) with ⟨s, hs⟩ | hd
  · exfalso
    have h2 : (2 : ℤ) ∣ 1 := ⟨M 0 0 * s - M 0 1 * t, by
      linear_combination -hdet + M 0 0 * hs - M 0 1 * ht⟩
    omega
  · exact hd

private lemma zmod4_mul_eq_zero_iff_of_sq_one {c u : ZMod 4} (hc : c * c = 1) :
    c * u = 0 ↔ u = 0 := by
  constructor
  · intro h
    calc u = (c * c) * u := by rw [hc, one_mul]
      _ = c * (c * u) := by ring
      _ = 0 := by rw [h, mul_zero]
  · intro h
    rw [h, mul_zero]

private lemma zmod4_odd_add_diag_cases (a b c d : ZMod 4) (hdet : a * d - b * c = 1)
    (hc : c = 1 ∨ c = -1) (t : ZMod 4) (ht : t = -1 ∨ t = 1) :
    a + d = t ↔
      ((t = -1 ∧ ((a = 0 ∧ b = -1 ∧ c = 1 ∧ d = -1) ∨
          (a = 0 ∧ b = 1 ∧ c = -1 ∧ d = -1) ∨
          (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 2) ∨
          (a = 1 ∧ b = -1 ∧ c = -1 ∧ d = 2) ∨
          (a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
          (a = 2 ∧ b = -1 ∧ c = -1 ∧ d = 1) ∨
          (a = -1 ∧ b = -1 ∧ c = 1 ∧ d = 0) ∨
          (a = -1 ∧ b = 1 ∧ c = -1 ∧ d = 0))) ∨
       (t = 1 ∧ ((a = 0 ∧ b = -1 ∧ c = 1 ∧ d = 1) ∨
          (a = 0 ∧ b = 1 ∧ c = -1 ∧ d = 1) ∨
          (a = 1 ∧ b = -1 ∧ c = 1 ∧ d = 0) ∨
          (a = 1 ∧ b = 1 ∧ c = -1 ∧ d = 0) ∨
          (a = 2 ∧ b = 1 ∧ c = 1 ∧ d = -1) ∨
          (a = 2 ∧ b = -1 ∧ c = -1 ∧ d = -1) ∨
          (a = -1 ∧ b = 1 ∧ c = 1 ∧ d = 2) ∨
          (a = -1 ∧ b = -1 ∧ c = -1 ∧ d = 2)))) := by
  have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> decide
  constructor
  · intro hsum
    have hd : d = t - a := eq_sub_of_add_eq' hsum
    have hb : b = c * (a * d - 1) := by
      calc b = (c * c) * b := by rw [hc2, one_mul]
        _ = c * (b * c) := by ring
        _ = c * (a * d - 1) := by linear_combination c * (-hdet)
    subst hd hb
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = -1 := zmod4_eq_cases a
    rcases ht with rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      rcases hc with rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl <;> decide
    · right
      refine ⟨rfl, ?_⟩
      rcases hc with rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl <;> decide
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide

private lemma zmod4_even_offdiag_cases (a b c d : ZMod 4) (hdet : a * d - b * c = 1)
    (hc : c = 0 ∨ c = 2) (hd : d = 1 ∨ d = -1) (s : ZMod 4) (hs : s = 1 ∨ s = -1) :
    b - c = s * d - 1 ↔
      ((s = 1 ∧ ((a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
          (a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 1) ∨
          (a = -1 ∧ b = 0 ∧ c = 2 ∧ d = -1) ∨
          (a = -1 ∧ b = 2 ∧ c = 0 ∧ d = -1))) ∨
       (s = -1 ∧ ((a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) ∨
          (a = -1 ∧ b = 2 ∧ c = 2 ∧ d = -1) ∨
          (a = 1 ∧ b = 0 ∧ c = 2 ∧ d = 1) ∨
          (a = 1 ∧ b = 2 ∧ c = 0 ∧ d = 1)))) := by
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> decide
  constructor
  · intro hdiff
    have hb : b = c + (s * d - 1) := eq_add_of_sub_eq' hdiff
    have ha : a = d * (1 + b * c) := by
      calc a = a * (d * d) := by rw [hd2, mul_one]
        _ = d * (a * d) := by ring
        _ = d * (1 + b * c) := by linear_combination d * hdet
    subst hb ha
    rcases hs with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide

/-- Modulo-`4` characterization of `4 ∣ fExponent M` when `M ∈ gammaThetaLevel 3`, `3 ∣ M 1 0`,
and `Odd (M 1 0)`. -/
theorem dvd_four_fExponent_of_dvd_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hdvd : (3 : ℤ) ∣ M 1 0) (hc : Odd (M 1 0)) :
    ((4 : ℤ) ∣ fExponent M ↔ (M 0 0 + M 1 1 : ZMod 4) = -1) ∧
      ((M 0 0 + M 1 1 : ZMod 4) = -1 ↔
        lambdaHom 4 M = mkSLZMod 4 0 (-1) 1 (-1) (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 0 1 (-1) (-1) (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 1 1 1 2 (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 1 (-1) (-1) 2 (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 2 1 1 1 (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 2 (-1) (-1) 1 (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 (-1) (-1) 1 0 (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 (-1) 1 (-1) 0 (by decide)) := by
  have hcop : IsCoprime (3 : ℤ) (4 : ℤ) := ⟨-1, 1, by ring⟩
  have h3mul : 3 * fExponent M = 9 * M 1 0 + (M 0 0 + M 1 1) * M 1 0 + 4 * M 0 1 * M 1 1 := by
    rw [fExponent_of_dvd_odd hdvd hc]
    obtain ⟨q₁, hq₁⟩ := dvd_three_add_diag_mul_one_zero hM
    obtain ⟨q₂, hq₂⟩ := dvd_three_four_zero_one_mul_one_one hM hdvd
    rw [hq₁, hq₂, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    ring
  have hdvd_eq : ((4 : ℤ) ∣ fExponent M) ↔ ((3 * fExponent M : ℤ) : ZMod 4) = 0 := by
    simpa using dvd_three_mul_zmod_iff 4 hcop
  have h1 : (4 : ℤ) ∣ fExponent M ↔ (M 0 0 + M 1 1 : ZMod 4) = -1 := by
    rw [hdvd_eq, h3mul]
    have hcast : ((9 * M 1 0 + (M 0 0 + M 1 1) * M 1 0 + 4 * M 0 1 * M 1 1 : ℤ) : ZMod 4) =
        (M 1 0 : ZMod 4) * ((M 0 0 + M 1 1 : ZMod 4) + 1) := by
      push_cast
      rw [show (9 : ZMod 4) = 1 from rfl, show (4 : ZMod 4) = 0 from rfl]
      ring
    rw [hcast, zmod4_mul_eq_zero_iff_of_sq_one (zmod4_sq_eq_one_of_odd hc), add_eq_zero_iff_eq_neg]
  refine ⟨h1, ?_⟩
  have hcases := zmod4_odd_add_diag_cases (M 0 0) (M 0 1) (M 1 0) (M 1 1) (sl_det_zmod 4 M)
    (zmod4_odd_cases hc) (-1) (Or.inl rfl)
  simp only [true_and, eq_neg_iff_add_eq_zero, show (-1 : ZMod 4) = 1 ↔ False by decide,
    false_and, or_false] at hcases
  have hcases' : (M 0 0 + M 1 1 : ZMod 4) = -1 ↔
      ((M 0 0 : ZMod 4) = 0 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = -1) ∨
      ((M 0 0 : ZMod 4) = 0 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = -1) ∨
      ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = 2) ∨
      ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = 2) ∨
      ((M 0 0 : ZMod 4) = 2 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = 2 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = 0) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = 0) := by
    simpa [Int.cast_add, add_eq_zero_iff_eq_neg] using hcases
  rw [hcases']
  simp only [lambdaHom_eq_mkSLZMod_iff]

/-- Modulo-`4` characterization of `4 ∣ fExponent M` when `M ∈ gammaThetaLevel 3`, `3 ∣ M 1 0`,
and `Even (M 1 0)`. -/
theorem dvd_four_fExponent_of_dvd_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hdvd : (3 : ℤ) ∣ M 1 0) (hc : Even (M 1 0)) :
    ((4 : ℤ) ∣ fExponent M ↔ (M 0 1 - M 1 0 : ZMod 4) = (M 1 1 - 1 : ZMod 4)) ∧
      ((M 0 1 - M 1 0 : ZMod 4) = (M 1 1 - 1 : ZMod 4) ↔
        lambdaHom 4 M = 1 ∨
        lambdaHom 4 M = mkSLZMod 4 1 2 2 1 (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 (-1) 0 2 (-1) (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 (-1) 2 0 (-1) (by decide)) := by
  have hcop : IsCoprime (3 : ℤ) (4 : ℤ) := ⟨-1, 1, by ring⟩
  have hd : Odd (M 1 1) := zmod4_odd_one_one_of_even_one_zero hc
  have hd2 : (M 1 1 : ZMod 4) * (M 1 1 : ZMod 4) = 1 := zmod4_sq_eq_one_of_odd hd
  have h3mul : 3 * fExponent M = 9 * (M 1 1 - 1) + (M 0 1 - M 1 0) * M 1 1 := by
    rw [fExponent_of_dvd_even hdvd hc]
    obtain ⟨q, hq⟩ := dvd_three_offdiag_sub_mul_one_one hM
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
    ring
  have hdvd_eq : ((4 : ℤ) ∣ fExponent M) ↔ ((3 * fExponent M : ℤ) : ZMod 4) = 0 := by
    simpa using dvd_three_mul_zmod_iff 4 hcop
  have h1 : (4 : ℤ) ∣ fExponent M ↔ (M 0 1 - M 1 0 : ZMod 4) = (M 1 1 - 1 : ZMod 4) := by
    rw [hdvd_eq, h3mul]
    have hcast : ((9 * (M 1 1 - 1) + (M 0 1 - M 1 0) * M 1 1 : ℤ) : ZMod 4) =
        (M 1 1 : ZMod 4) * (((M 0 1 - M 1 0 : ZMod 4) + 1) - (M 1 1 : ZMod 4)) := by
      push_cast
      rw [show (9 : ZMod 4) = 1 from rfl]
      calc (1 : ZMod 4) * ((M 1 1 : ZMod 4) - 1) +
            ((M 0 1 : ZMod 4) - (M 1 0 : ZMod 4)) * (M 1 1 : ZMod 4)
          = (M 1 1 : ZMod 4) * ((M 0 1 : ZMod 4) - (M 1 0 : ZMod 4) + 1) - 1 := by ring
        _ = (M 1 1 : ZMod 4) * ((M 0 1 : ZMod 4) - (M 1 0 : ZMod 4) + 1) -
              (M 1 1 : ZMod 4) * (M 1 1 : ZMod 4) := by rw [hd2]
        _ = (M 1 1 : ZMod 4) * (((M 0 1 : ZMod 4) - (M 1 0 : ZMod 4) + 1) -
              (M 1 1 : ZMod 4)) := by ring
    rw [hcast, zmod4_mul_eq_zero_iff_of_sq_one hd2, sub_eq_zero]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  refine ⟨h1, ?_⟩
  have hcases := zmod4_even_offdiag_cases (M 0 0) (M 0 1) (M 1 0) (M 1 1) (sl_det_zmod 4 M)
    (zmod4_even_cases hc) (zmod4_odd_cases hd) 1 (Or.inl rfl)
  simp only [true_and, one_mul, show (1 : ZMod 4) = -1 ↔ False by decide, false_and,
    or_false] at hcases
  have hcases' : (M 0 1 - M 1 0 : ZMod 4) = (M 1 1 - 1 : ZMod 4) ↔
      ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 0 ∧
        (M 1 0 : ZMod 4) = 0 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 2 ∧
        (M 1 0 : ZMod 4) = 2 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = 0 ∧
        (M 1 0 : ZMod 4) = 2 ∧ (M 1 1 : ZMod 4) = -1) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = 2 ∧
        (M 1 0 : ZMod 4) = 0 ∧ (M 1 1 : ZMod 4) = -1) := by
    simpa [Int.cast_sub, Int.cast_one] using hcases
  rw [hcases', lambdaHom_eq_one_iff]
  simp only [lambdaHom_eq_mkSLZMod_iff]

/-- Modulo-`4` characterization of `4 ∣ fExponent M` when `M ∈ gammaThetaLevel 3`,
`¬(3 ∣ M 1 0)`, and `Odd (M 1 0)`. -/
theorem dvd_four_fExponent_of_not_dvd_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hndvd : ¬(3 : ℤ) ∣ M 1 0) (hc : Odd (M 1 0)) :
    ((4 : ℤ) ∣ fExponent M ↔ (M 0 0 + M 1 1 : ZMod 4) = 1) ∧
      ((M 0 0 + M 1 1 : ZMod 4) = 1 ↔
        lambdaHom 4 M = mkSLZMod 4 0 (-1) 1 1 (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 0 1 (-1) 1 (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 1 (-1) 1 0 (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 1 1 (-1) 0 (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 2 1 1 (-1) (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 2 (-1) (-1) (-1) (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 (-1) 1 1 2 (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 (-1) (-1) (-1) 2 (by decide)) := by
  have hcop : IsCoprime (3 : ℤ) (4 : ℤ) := ⟨-1, 1, by ring⟩
  have h3mul : 3 * fExponent M = 9 * (M 1 0 + 2) + (M 0 0 + M 1 1) * M 1 0 := by
    rw [fExponent_of_not_dvd_odd hndvd hc]
    obtain ⟨q, hq⟩ := dvd_three_add_diag_mul_one_zero hM
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
    ring
  have hdvd_eq : ((4 : ℤ) ∣ fExponent M) ↔ ((3 * fExponent M : ℤ) : ZMod 4) = 0 := by
    simpa using dvd_three_mul_zmod_iff 4 hcop
  have h1 : (4 : ℤ) ∣ fExponent M ↔ (M 0 0 + M 1 1 : ZMod 4) = 1 := by
    rw [hdvd_eq, h3mul]
    have hcast : ((9 * (M 1 0 + 2) + (M 0 0 + M 1 1) * M 1 0 : ℤ) : ZMod 4) =
        (M 1 0 : ZMod 4) * ((M 0 0 + M 1 1 : ZMod 4) - 1) := by
      push_cast
      have h2c : (2 : ZMod 4) * (M 1 0 : ZMod 4) = 2 := zmod4_two_mul_eq_two_of_odd hc
      rw [show (9 : ZMod 4) = 1 from rfl]
      calc (1 : ZMod 4) * ((M 1 0 : ZMod 4) + 2) +
            ((M 0 0 : ZMod 4) + (M 1 1 : ZMod 4)) * (M 1 0 : ZMod 4)
          = (M 1 0 : ZMod 4) + 2 + ((M 0 0 : ZMod 4) + (M 1 1 : ZMod 4)) * (M 1 0 : ZMod 4) := by
            ring
        _ = (M 1 0 : ZMod 4) + 2 * (M 1 0 : ZMod 4) +
              ((M 0 0 : ZMod 4) + (M 1 1 : ZMod 4)) * (M 1 0 : ZMod 4) := by rw [h2c]
        _ = (M 1 0 : ZMod 4) * ((M 0 0 : ZMod 4) + (M 1 1 : ZMod 4) + 3) := by ring
        _ = (M 1 0 : ZMod 4) * ((M 0 0 : ZMod 4) + (M 1 1 : ZMod 4) - 1) := by
            rw [show (3 : ZMod 4) = -1 from rfl, ← sub_eq_add_neg]
    rw [hcast, zmod4_mul_eq_zero_iff_of_sq_one (zmod4_sq_eq_one_of_odd hc), sub_eq_zero]
  refine ⟨h1, ?_⟩
  have hcases := zmod4_odd_add_diag_cases (M 0 0) (M 0 1) (M 1 0) (M 1 1) (sl_det_zmod 4 M)
    (zmod4_odd_cases hc) 1 (Or.inr rfl)
  simp only [true_and, show (1 : ZMod 4) = -1 ↔ False by decide, false_and, false_or] at hcases
  have hcases' : (M 0 0 + M 1 1 : ZMod 4) = 1 ↔
      ((M 0 0 : ZMod 4) = 0 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = 0 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = 0) ∨
      ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = 0) ∨
      ((M 0 0 : ZMod 4) = 2 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = -1) ∨
      ((M 0 0 : ZMod 4) = 2 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = -1) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = 2) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = 2) := by
    simpa [Int.cast_add] using hcases
  rw [hcases']
  simp only [lambdaHom_eq_mkSLZMod_iff]

/-- Modulo-`4` characterization of `4 ∣ fExponent M` when `M ∈ gammaThetaLevel 3`,
`¬(3 ∣ M 1 0)`, and `Even (M 1 0)`. -/
theorem dvd_four_fExponent_of_not_dvd_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3)
    (hndvd : ¬(3 : ℤ) ∣ M 1 0) (hc : Even (M 1 0)) :
    ((4 : ℤ) ∣ fExponent M ↔ (M 0 1 - M 1 0 : ZMod 4) = (-(M 1 1) - 1 : ZMod 4)) ∧
      ((M 0 1 - M 1 0 : ZMod 4) = (-(M 1 1) - 1 : ZMod 4) ↔
        lambdaHom 4 M = -1 ∨
        lambdaHom 4 M = mkSLZMod 4 (-1) 2 2 (-1) (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 1 0 2 1 (by decide) ∨
        lambdaHom 4 M = mkSLZMod 4 1 2 0 1 (by decide)) := by
  have hcop : IsCoprime (3 : ℤ) (4 : ℤ) := ⟨-1, 1, by ring⟩
  have hd : Odd (M 1 1) := zmod4_odd_one_one_of_even_one_zero hc
  have hd2 : (M 1 1 : ZMod 4) * (M 1 1 : ZMod 4) = 1 := zmod4_sq_eq_one_of_odd hd
  have h3mul : 3 * fExponent M =
      9 * (M 1 1 + 1) + (M 0 1 - M 1 0) * M 1 1 + 4 * M 0 0 * M 1 0 := by
    rw [fExponent_of_not_dvd_even hndvd hc]
    obtain ⟨q₁, hq₁⟩ := dvd_three_offdiag_sub_mul_one_one hM
    obtain ⟨q₂, hq₂⟩ := dvd_three_four_zero_zero_mul_one_zero hM hndvd
    rw [hq₁, hq₂, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    ring
  have hdvd_eq : ((4 : ℤ) ∣ fExponent M) ↔ ((3 * fExponent M : ℤ) : ZMod 4) = 0 := by
    simpa using dvd_three_mul_zmod_iff 4 hcop
  have h1 : (4 : ℤ) ∣ fExponent M ↔ (M 0 1 - M 1 0 : ZMod 4) = (-(M 1 1) - 1 : ZMod 4) := by
    rw [hdvd_eq, h3mul]
    have hcast : ((9 * (M 1 1 + 1) + (M 0 1 - M 1 0) * M 1 1 +
        4 * M 0 0 * M 1 0 : ℤ) : ZMod 4) =
        (M 1 1 : ZMod 4) * (((M 0 1 - M 1 0 : ZMod 4) + 1) + (M 1 1 : ZMod 4)) := by
      push_cast
      rw [show (9 : ZMod 4) = 1 from rfl, show (4 : ZMod 4) = 0 from rfl]
      calc (1 : ZMod 4) * ((M 1 1 : ZMod 4) + 1) +
            ((M 0 1 : ZMod 4) - (M 1 0 : ZMod 4)) * (M 1 1 : ZMod 4) +
            0 * (M 0 0 : ZMod 4) * (M 1 0 : ZMod 4)
          = (M 1 1 : ZMod 4) * ((M 0 1 : ZMod 4) - (M 1 0 : ZMod 4) + 1) + 1 := by ring
        _ = (M 1 1 : ZMod 4) * ((M 0 1 : ZMod 4) - (M 1 0 : ZMod 4) + 1) +
              (M 1 1 : ZMod 4) * (M 1 1 : ZMod 4) := by rw [hd2]
        _ = (M 1 1 : ZMod 4) * (((M 0 1 : ZMod 4) - (M 1 0 : ZMod 4) + 1) +
              (M 1 1 : ZMod 4)) := by ring
    rw [hcast, zmod4_mul_eq_zero_iff_of_sq_one hd2]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  refine ⟨h1, ?_⟩
  have hcases := zmod4_even_offdiag_cases (M 0 0) (M 0 1) (M 1 0) (M 1 1) (sl_det_zmod 4 M)
    (zmod4_even_cases hc) (zmod4_odd_cases hd) (-1) (Or.inr rfl)
  simp only [true_and, show (-1 : ZMod 4) = 1 ↔ False by decide, false_and, false_or] at hcases
  have hcases' : (M 0 1 - M 1 0 : ZMod 4) = (-(M 1 1) - 1 : ZMod 4) ↔
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = 0 ∧
        (M 1 0 : ZMod 4) = 0 ∧ (M 1 1 : ZMod 4) = -1) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = 2 ∧
        (M 1 0 : ZMod 4) = 2 ∧ (M 1 1 : ZMod 4) = -1) ∨
      ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 0 ∧
        (M 1 0 : ZMod 4) = 2 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 2 ∧
        (M 1 0 : ZMod 4) = 0 ∧ (M 1 1 : ZMod 4) = 1) := by
    simpa [Int.cast_sub, Int.cast_neg, Int.cast_one, neg_one_mul] using hcases
  rw [hcases', lambdaHom_eq_neg_one_iff]
  simp only [lambdaHom_eq_mkSLZMod_iff]

private lemma gcd_twelve_pm_three {k : ℤ} (hk : k ≡ 3 [ZMOD 12] ∨ k ≡ -3 [ZMOD 12]) :
    Int.gcd k 12 = 3 := by
  rcases hk with hk | hk <;> exact (gcd_twelve_of_modEq hk).trans (by decide)

/-- Kernel characterization when `k ≡ ±3 [ZMOD 12]`. -/
theorem kerNuFPow_of_mod_twelve_eq_pm_three {k : ℤ}
    (hk : k ≡ 3 [ZMOD 12] ∨ k ≡ -3 [ZMOD 12]) {M : SL(2, ℤ)} :
    M ∈ kerNuFPow k ↔
      M ∈ gammaThetaLevel 3 ∧
        (((3 : ℤ) ∣ M 1 0 ∧ Odd (M 1 0) ∧ (M 0 0 + M 1 1 : ZMod 4) = -1) ∨
          ((3 : ℤ) ∣ M 1 0 ∧ Even (M 1 0) ∧
            (M 0 1 - M 1 0 : ZMod 4) = (M 1 1 - 1 : ZMod 4)) ∨
          (¬(3 : ℤ) ∣ M 1 0 ∧ Odd (M 1 0) ∧ (M 0 0 + M 1 1 : ZMod 4) = 1) ∨
          (¬(3 : ℤ) ∣ M 1 0 ∧ Even (M 1 0) ∧
            (M 0 1 - M 1 0 : ZMod 4) = (-(M 1 1) - 1 : ZMod 4))) := by
  rw [mem_kerNuFPow_iff_dvd_of_mul_eq_twelve (d := 3) (m := 4) (by decide) (gcd_twelve_pm_three hk)]
  refine and_congr_right fun hM ↦ ?_
  by_cases hdvd : (3 : ℤ) ∣ M 1 0 <;> rcases Int.even_or_odd (M 1 0) with hc | hc
  · have hn : ¬Odd (M 1 0) := Int.not_odd_iff_even.mpr hc
    simp [hdvd, hc, hn, (dvd_four_fExponent_of_dvd_even hM hdvd hc).1]
  · have hn : ¬Even (M 1 0) := Int.not_even_iff_odd.mpr hc
    simp [hdvd, hc, hn, (dvd_four_fExponent_of_dvd_odd hM hdvd hc).1]
  · have hn : ¬Odd (M 1 0) := Int.not_odd_iff_even.mpr hc
    simp [hdvd, hc, hn, (dvd_four_fExponent_of_not_dvd_even hM hdvd hc).1]
  · have hn : ¬Even (M 1 0) := Int.not_even_iff_odd.mpr hc
    simp [hdvd, hc, hn, (dvd_four_fExponent_of_not_dvd_odd hM hdvd hc).1]

/-- Unique coset representative `ModularGroup.T ^ (3 * (j : ℤ))` (`j : Fin 4`, `n = 0, 3, 6, 9`)
of `gammaThetaLevel 3` modulo `kerNuFPow k` when `k ≡ ±3 [ZMOD 12]`. -/
theorem existsUnique_kerNuFPow_coset_of_mod_twelve_eq_pm_three {k : ℤ}
    (hk : k ≡ 3 [ZMOD 12] ∨ k ≡ -3 [ZMOD 12]) {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 3) :
    ∃! j : Fin 4, M * (ModularGroup.T ^ (3 * (j : ℤ)))⁻¹ ∈ kerNuFPow k :=
  existsUnique_kerNuFPow_T_pow_three (d := 3) (m := 4) (by decide) (gcd_twelve_pm_three hk) hM

/-- Coset decomposition of `gammaThetaLevel 3` modulo `kerNuFPow k` using
`ModularGroup.T ^ (3 * (j : ℤ))` (`j : Fin 4`) when `k ≡ ±3 [ZMOD 12]`. -/
theorem gammaThetaLevel_three_coset_decomp_of_mod_twelve_eq_pm_three {k : ℤ}
    (hk : k ≡ 3 [ZMOD 12] ∨ k ≡ -3 [ZMOD 12]) :
    (gammaThetaLevel 3 : Set SL(2, ℤ)) =
      ⋃ j : Fin 4,
        (fun g ↦ g * ModularGroup.T ^ (3 * (j : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ)) :=
  gammaThetaLevel_three_right_coset_decomp_kerNuFPow (d := 3) (m := 4) (by decide)
    (gcd_twelve_pm_three hk)

/-- Pairwise disjointness of the `4` cosets when `k ≡ ±3 [ZMOD 12]`. -/
theorem gammaThetaLevel_three_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_three {k : ℤ}
    (hk : k ≡ 3 [ZMOD 12] ∨ k ≡ -3 [ZMOD 12]) :
    Pairwise fun i j : Fin 4 ↦
      Disjoint
        ((fun g ↦ g * ModularGroup.T ^ (3 * (i : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ)))
        ((fun g ↦ g * ModularGroup.T ^ (3 * (j : ℤ))) '' (kerNuFPow k : Set SL(2, ℤ))) :=
  gammaThetaLevel_three_right_coset_pairwiseDisjoint_kerNuFPow (d := 3) (m := 4) (by decide)
    (gcd_twelve_pm_three hk)

/-- The relative index of `kerNuFPow k` in `gammaThetaLevel 3` is `4` when `k ≡ ±3 [ZMOD 12]`. -/
theorem relIndex_kerNuFPow_of_mod_twelve_eq_pm_three {k : ℤ}
    (hk : k ≡ 3 [ZMOD 12] ∨ k ≡ -3 [ZMOD 12]) :
    (kerNuFPow k).relIndex (gammaThetaLevel 3) = 4 :=
  relIndex_kerNuFPow_gammaThetaLevel_three (d := 3) (m := 4) (by decide) (gcd_twelve_pm_three hk)

end ModThreeFour

end Papers.arxiv_2602_22471
