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

public import Papers.arxiv_2602_22471.Level4Form

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Defs

/-!
# Kernels of `\nu_{G^k}` and Cosets in `\Gamma_{\theta, 4}` (Sections 4.4, 4.5, 4.7, 4.8)

This module formalizes Sections 4.4, 4.5, 4.7, and 4.8 of Kazuhide Matsuda, "Analogue of the theta
group $\Gamma_\theta$" (`arXiv:2602.22471v3`), proved under standard Lean axioms.

For any integer weight $k \in \mathbb{Z}$, we package the $k$-th power of the level-four multiplier
character as `nuGPowHom k : gammaThetaLevel 4 →* ℂˣ`, define its kernel subgroup
`kerNuGPow k ≤ gammaThetaLevel 4`, prove that `kerNuGPow k` is a finite-index congruence subgroup
containing $\Gamma(48)$, construct the holomorphic weight-$k$ slash-invariant form
`etaPairLevel4ZPowSlashInvariant k`, develop the general coset-decomposition framework using
`ModularGroup.T ^ (4 * (j : ℤ))`, and characterize `kerNuGPow k` and its cosets for
$k \equiv 0$, $k \equiv 6$, $k \equiv \pm 4$, and $k \equiv \pm 2 \pmod{12}$.

## Main declarations

- `nuGPowHom`, `kerNuGPow`, `mem_kerNuGPow_iff`, `mem_kerNuGPow_iff_dvd`,
  `Gamma_48_le_kerNuGPow`, `isCongruenceSubgroup_kerNuGPow`, `instFiniteIndexKerNuGPow`,
  `etaPairLevel4ZPowSlashInvariant`, `coe_etaPairLevel4ZPowSlashInvariant`,
  `etaPairLevel4ZPowSlashInvariant_mdifferentiable`,
  `mem_kerNuGPow_iff_dvd_of_mul_eq_twelve`, `gcd_twelve_of_modEq_level4`: character powers,
  kernel subgroup $\ker \nu_{G^k}$, congruence-subgroup and `SlashInvariantForm` properties, and
  divisibility reduction.
- `existsUnique_kerNuGPow_T_zpow_four`, `gammaThetaLevel_four_right_coset_decomp_kerNuGPow`,
  `gammaThetaLevel_four_right_coset_pairwiseDisjoint_kerNuGPow`,
  `relIndex_kerNuGPow_gammaThetaLevel_four`: general right coset decomposition and relative index
  framework for `kerNuGPow k ≤ gammaThetaLevel 4`.
- `kerNuGPow_eq_gammaThetaLevel_of_mod_twelve_eq_zero`: kernel equality
  $\ker \nu_{G^k} = \Gamma_{\theta, 4}$ when $k \equiv 0 \pmod{12}$.
- `mod8KerRep`, `dvd_two_gExponent_case1`, `dvd_two_gExponent_case2`, `dvd_two_gExponent_case3`,
  `dvd_two_gExponent_case4`, `kerNuGPow_of_mod_twelve_eq_six`,
  `kerNuGPow_of_mod_twelve_eq_six_lambdaHom`: modulo-$8$ classifications (`lem:level4-mod2`,
  `thmk=6-level4`) and coset decomposition for $k \equiv 6 \pmod{12}$.
- `mod3KerRep`, `dvd_three_gExponent_of_even`, `dvd_three_gExponent_of_odd`,
  `kerNuGPow_of_mod_twelve_eq_pm_four`: modulo-$3$ classifications (`lem:level4-mod3`,
  `thmk=4-level4`) and coset decomposition for $k \equiv \pm 4 \pmod{12}$.
- `kerNuGPow_of_mod_twelve_eq_pm_two`: intersection characterization (`thmk=2-level4`) and coset
  decomposition for $k \equiv \pm 2 \pmod{12}$.

## Source correspondence

- General kernel congruence and modular-form properties: `kerNuGPow`,
  `Gamma_48_le_kerNuGPow`, `isCongruenceSubgroup_kerNuGPow`, `instFiniteIndexKerNuGPow`,
  `etaPairLevel4ZPowSlashInvariant`, `etaPairLevel4ZPowSlashInvariant_mdifferentiable`.
- Section 4.4 ($k \equiv 0 \bmod 12$): `kerNuGPow_eq_gammaThetaLevel_of_mod_twelve_eq_zero`.
- Section 4.5 (`lem:level4-mod2`, `thmk=6-level4`, $k \equiv 6 \bmod 12$): `mod8KerRep`,
  `dvd_two_gExponent_case1`, `dvd_two_gExponent_case2`, `dvd_two_gExponent_case3`,
  `dvd_two_gExponent_case4`, `kerNuGPow_of_mod_twelve_eq_six`,
  `kerNuGPow_of_mod_twelve_eq_six_lambdaHom`, `existsUnique_kerNuGPow_coset_of_mod_twelve_eq_six`,
  `gammaThetaLevel_four_coset_decomp_of_mod_twelve_eq_six`,
  `gammaThetaLevel_four_coset_pairwiseDisjoint_of_mod_twelve_eq_six`,
  `relIndex_kerNuGPow_of_mod_twelve_eq_six`.
- Section 4.7 (`lem:level4-mod3`, `thmk=4-level4`, $k \equiv \pm 4 \bmod 12$): `mod3KerRep`,
  `dvd_three_gExponent_of_even`, `dvd_three_gExponent_of_odd`,
  `kerNuGPow_of_mod_twelve_eq_pm_four`,
  `existsUnique_kerNuGPow_coset_of_mod_twelve_eq_pm_four`,
  `gammaThetaLevel_four_coset_decomp_of_mod_twelve_eq_pm_four`,
  `gammaThetaLevel_four_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_four`,
  `relIndex_kerNuGPow_of_mod_twelve_eq_pm_four`.
- Section 4.8 (`thmk=2-level4`, $k \equiv \pm 2 \bmod 12$): `kerNuGPow_of_mod_twelve_eq_pm_two`,
  `existsUnique_kerNuGPow_coset_of_mod_twelve_eq_pm_two`,
  `gammaThetaLevel_four_coset_decomp_of_mod_twelve_eq_pm_two`,
  `gammaThetaLevel_four_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_two`,
  `relIndex_kerNuGPow_of_mod_twelve_eq_pm_two`.

## Formalization notes

None for the theorem statements of Sections 4.4, 4.5, 4.7, and 4.8.
-/

public section

open Matrix Matrix.SpecialLinearGroup Complex
open scoped MatrixGroups Real Manifold UpperHalfPlane

namespace Papers.arxiv_2602_22471

/-! ### 1. Power Character `nuGPowHom`, `kerNuGPow`, and General Cosets -/

section CoreAndCosets

/-- The `k`-th power character `M ↦ nuGHom M ^ k` on `gammaThetaLevel 4`. -/
@[expose]
noncomputable def nuGPowHom (k : ℤ) : gammaThetaLevel 4 →* ℂˣ where
  toFun M := nuGHom M ^ k
  map_one' := by simp
  map_mul' A B := by simp [mul_zpow]

/-- Evaluation of `nuGPowHom k` on `M : gammaThetaLevel 4`. -/
@[simp]
theorem nuGPowHom_apply (k : ℤ) (M : gammaThetaLevel 4) :
    nuGPowHom k M = nuGHom M ^ k := rfl

/-- Complex coercion of `nuGPowHom k M` equals `nuG M.1 ^ k`. -/
theorem coe_nuGPowHom_apply (k : ℤ) (M : gammaThetaLevel 4) :
    ((nuGPowHom k M : ℂˣ) : ℂ) = nuG M.1 ^ k := by
  simp [Units.val_zpow_eq_zpow_val]

/-- The kernel subgroup `\ker \nu_{G^k}` inside `SL(2, ℤ)`. -/
@[expose]
noncomputable def kerNuGPow (k : ℤ) : Subgroup SL(2, ℤ) :=
  (MonoidHom.ker (nuGPowHom k)).map (gammaThetaLevel 4).subtype

/-- Definitional equation for `kerNuGPow`. -/
theorem kerNuGPow_def (k : ℤ) :
    kerNuGPow k = (MonoidHom.ker (nuGPowHom k)).map (gammaThetaLevel 4).subtype := rfl

/-- `kerNuGPow k` is a subgroup of `gammaThetaLevel 4`. -/
theorem kerNuGPow_le (k : ℤ) : kerNuGPow k ≤ gammaThetaLevel 4 := by
  rintro M ⟨g, _, rfl⟩
  exact g.2

/-- Membership in `kerNuGPow k` in terms of `gammaThetaLevel 4` and `nuG M ^ k = 1`. -/
theorem mem_kerNuGPow_iff {k : ℤ} {M : SL(2, ℤ)} :
    M ∈ kerNuGPow k ↔ M ∈ gammaThetaLevel 4 ∧ nuG M ^ k = 1 := by
  constructor
  · rintro ⟨⟨g, hg⟩, hker, rfl⟩
    refine ⟨hg, ?_⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hker
    have h1 : ((nuGPowHom k ⟨g, hg⟩ : ℂˣ) : ℂ) = 1 := by
      rw [hker, Units.val_one]
    simpa [coe_nuGPowHom_apply] using h1
  · rintro ⟨hM, hpow⟩
    refine ⟨⟨M, hM⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, coe_nuGPowHom_apply, Units.val_one]
    exact hpow

/-- Characterization of `kerNuGPow k` via divisibility of `k * gExponent M` by `12`. -/
theorem mem_kerNuGPow_iff_dvd {k : ℤ} {M : SL(2, ℤ)} :
    M ∈ kerNuGPow k ↔ M ∈ gammaThetaLevel 4 ∧ (12 : ℤ) ∣ k * gExponent M := by
  rw [mem_kerNuGPow_iff]
  refine and_congr_right fun hM ↦ ?_
  rw [nuGPow_eq_exp_gExponent k hM, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hnz : (π : ℂ) * I / 6 ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : ((k * gExponent M : ℤ) : ℂ) * (π * I / 6) =
        ((12 * n : ℤ) : ℂ) * (π * I / 6) := by
      push_cast
      linear_combination hn
    exact_mod_cast mul_right_cancel₀ hnz hmul
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hmul : ((k * gExponent M : ℤ) : ℂ) = ((12 * n : ℤ) : ℂ) := by exact_mod_cast hn
    push_cast at hmul ⊢
    linear_combination (π * I / 6) * hmul

/-- The principal congruence subgroup `\Gamma(48)` is contained in `kerNuGPow k`. -/
theorem Gamma_48_le_kerNuGPow (k : ℤ) :
    CongruenceSubgroup.Gamma 48 ≤ kerNuGPow k := by
  intro M hM48
  have hM4 := gammaThetaLevel_antitone (by decide : 4 ∣ 48) (Gamma_le_gammaThetaLevel 48 hM48)
  rw [CongruenceSubgroup.Gamma_mem] at hM48
  set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
  obtain ⟨b₁, hb₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 48).mp (by simpa [b] using hM48.2.1)
  obtain ⟨c₁, hc₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c 48).mp (by simpa [c] using hM48.2.2.1)
  obtain ⟨d₁, hd₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 1) 48).mp
    (by simpa [d, sub_eq_zero] using hM48.2.2.2)
  obtain ⟨q, hq⟩ : (12 : ℤ) ∣ gExponent M := by
    rw [gExponent_of_even ⟨24 * c₁, by linear_combination hc₁⟩]
    change (12 : ℤ) ∣
      3 * (d - c - 1) + ((b - c) * d) / 4 + ((a - d) * c) / 4 + c * d * (1 - a * d)
    have h1 : ((b - c) * d) / 4 = 12 * ((b₁ - c₁) * d) :=
      Int.ediv_eq_of_eq_mul_left (by decide) (by rw [hb₁, hc₁]; ring)
    have h2 : ((a - d) * c) / 4 = 12 * ((a - d) * c₁) :=
      Int.ediv_eq_of_eq_mul_left (by decide) (by rw [hc₁]; ring)
    rw [show d - c - 1 = (d - 1) - c by ring, h1, h2, hd₁, hc₁]
    exact ⟨12 * (d₁ - c₁) + (b₁ - c₁) * d + (a - d) * c₁ + 4 * c₁ * d * (1 - a * d), by ring⟩
  exact mem_kerNuGPow_iff_dvd.mpr ⟨hM4, dvd_mul_of_dvd_right ⟨q, hq⟩ k⟩

/-- `kerNuGPow k` is a congruence subgroup of `SL(2, ℤ)`. -/
theorem isCongruenceSubgroup_kerNuGPow (k : ℤ) :
    CongruenceSubgroup.IsCongruenceSubgroup (kerNuGPow k) :=
  ⟨48, by decide, Gamma_48_le_kerNuGPow k⟩

/-- `kerNuGPow k` has finite index in `SL(2, ℤ)`. -/
scoped instance instFiniteIndexKerNuGPow (k : ℤ) : (kerNuGPow k).FiniteIndex :=
  (isCongruenceSubgroup_kerNuGPow k).finiteIndex

/-- Weight-`k` slash-invariant form `etaPairLevel4 ^ k` for `kerNuGPow k`. -/
noncomputable def etaPairLevel4ZPowSlashInvariant (k : ℤ) :
    SlashInvariantForm ((kerNuGPow k).map (SpecialLinearGroup.mapGL ℝ)) k where
  toFun τ := etaPairLevel4 τ ^ k
  slash_action_eq' := fun _ ⟨_, hM, h⟩ ↦
    (mem_kerNuGPow_iff.mp hM).elim fun hM4 hnu ↦
      h ▸ etaPairLevel4_zpow_slash_of_nuG_eq_one hM4 hnu

/-- Evaluation of `etaPairLevel4ZPowSlashInvariant` on `ℍ`. -/
@[simp] theorem coe_etaPairLevel4ZPowSlashInvariant (k : ℤ) (τ : ℍ) :
    etaPairLevel4ZPowSlashInvariant k τ = etaPairLevel4 τ ^ k := by
  simp [etaPairLevel4ZPowSlashInvariant]

/-- `etaPairLevel4ZPowSlashInvariant k` is complex-differentiable on `ℍ`. -/
theorem etaPairLevel4ZPowSlashInvariant_mdifferentiable (k : ℤ) :
    MDiff (etaPairLevel4ZPowSlashInvariant k) := by
  have hfun : (etaPairLevel4ZPowSlashInvariant k : ℍ → ℂ) = fun τ ↦ etaPairLevel4 τ ^ k :=
    funext (coe_etaPairLevel4ZPowSlashInvariant k)
  rw [hfun]
  intro τ
  have hana : AnalyticAt ℂ (· ^ k) (etaPairLevel4 τ) :=
    (differentiableOn_zpow k _ (by tauto)).analyticOnNhd
      isOpen_compl_singleton _ (etaPairLevel4_ne_zero τ)
  exact hana.differentiableAt.mdifferentiableAt.comp τ (etaPairLevel4_mdifferentiable τ)

/-- Invariance of `Int.gcd · 12` under modulo-`12` congruence. -/
theorem gcd_twelve_of_modEq_level4 {k r : ℤ} (h : k ≡ r [ZMOD 12]) :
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

private lemma dvd_twelve_mul_iff_of_gcd {k g : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d) :
    (12 : ℤ) ∣ k * g ↔ (m : ℤ) ∣ g := by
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
`M ∈ kerNuGPow k` iff `M ∈ gammaThetaLevel 4` and `(m : ℤ) ∣ gExponent M`. -/
theorem mem_kerNuGPow_iff_dvd_of_mul_eq_twelve {k : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d) {M : SL(2, ℤ)} :
    M ∈ kerNuGPow k ↔ M ∈ gammaThetaLevel 4 ∧ (m : ℤ) ∣ gExponent M := by
  rw [mem_kerNuGPow_iff_dvd]
  exact and_congr_right fun _ ↦ dvd_twelve_mul_iff_of_gcd hmul hgcd

private lemma mul_inv_T_zpow_four_mem_kerNuGPow_iff {k : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d) {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (j : ℤ) :
    M * (ModularGroup.T ^ (4 * j))⁻¹ ∈ kerNuGPow k ↔ (m : ℤ) ∣ gExponent M - j := by
  have hR : ModularGroup.T ^ (4 * j) ∈ gammaThetaLevel 4 :=
    T_zpow_mem_gammaThetaLevel_iff.mpr (dvd_mul_right 4 j)
  have hMR : M * (ModularGroup.T ^ (4 * j))⁻¹ ∈ gammaThetaLevel 4 :=
    (gammaThetaLevel 4).mul_mem hM ((gammaThetaLevel 4).inv_mem hR)
  rw [mem_kerNuGPow_iff, and_iff_right hMR]
  have hpow : nuG (M * (ModularGroup.T ^ (4 * j))⁻¹) ^ k =
      Complex.exp ((k : ℂ) * (π * I / 6) * ((gExponent M - j : ℤ) : ℂ)) := by
    have hhom : nuGHom (⟨M, hM⟩ * ⟨ModularGroup.T ^ (4 * j), hR⟩⁻¹) =
        nuGHom ⟨M, hM⟩ * (nuGHom ⟨ModularGroup.T ^ (4 * j), hR⟩)⁻¹ := by
      rw [map_mul, map_inv]
    have hnu : nuG (M * (ModularGroup.T ^ (4 * j))⁻¹) =
        nuG M * (nuG (ModularGroup.T ^ (4 * j)))⁻¹ := by
      have hc := congrArg (Units.val : ℂˣ → ℂ) hhom
      rw [coe_nuGHom_apply, Units.val_mul, Units.val_inv_eq_inv_val,
        coe_nuGHom_apply, coe_nuGHom_apply] at hc
      exact hc
    rw [hnu, mul_zpow, _root_.inv_zpow, nuGPow_eq_exp_gExponent k hM,
      nuGPow_eq_exp_gExponent k hR, gExponent_T_zpow_four j, ← Complex.exp_neg,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hpow, ← dvd_twelve_mul_iff_of_gcd hmul hgcd, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hnz : (π : ℂ) * I / 6 ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul' : ((k * (gExponent M - j) : ℤ) : ℂ) * (π * I / 6) =
        ((12 * n : ℤ) : ℂ) * (π * I / 6) := by
      push_cast at hn ⊢
      linear_combination hn
    exact_mod_cast mul_right_cancel₀ hnz hmul'
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hmul' : ((k * (gExponent M - j) : ℤ) : ℂ) = ((12 * n : ℤ) : ℂ) := by exact_mod_cast hn
    push_cast at hmul' ⊢
    linear_combination (π * I / 6) * hmul'

/-- When `d * m = 12` and `Int.gcd k 12 = d`, every `M ∈ gammaThetaLevel 4` belongs to a
unique right coset of `kerNuGPow k` represented by `ModularGroup.T ^ (4 * (j : ℤ))` for
`j : Fin m`. -/
theorem existsUnique_kerNuGPow_T_zpow_four {k : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d) {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    ∃! j : Fin m, M * (ModularGroup.T ^ (4 * (j : ℤ)))⁻¹ ∈ kerNuGPow k := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hm_z : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
  simp_rw [mul_inv_T_zpow_four_mem_kerNuGPow_iff hmul hgcd hM]
  have hmod_nonneg : 0 ≤ gExponent M % (m : ℤ) := Int.emod_nonneg _ hm_z.ne'
  have hmod_lt : gExponent M % (m : ℤ) < m := Int.emod_lt_of_pos _ hm_z
  refine ⟨⟨(gExponent M % (m : ℤ)).toNat, by omega⟩, ?_, ?_⟩
  · dsimp only
    have hj : (((gExponent M % (m : ℤ)).toNat : ℕ) : ℤ) = gExponent M % (m : ℤ) :=
      Int.toNat_of_nonneg hmod_nonneg
    rw [hj]
    exact ⟨gExponent M / (m : ℤ), by have := Int.mul_ediv_add_emod (gExponent M) m; linarith⟩
  · intro j hj
    have hdvd : (m : ℤ) ∣ (j : ℤ) - gExponent M % (m : ℤ) := by
      have h1 : (m : ℤ) ∣ gExponent M - (j : ℤ) := hj
      have h2 : (m : ℤ) ∣ gExponent M - gExponent M % (m : ℤ) :=
        ⟨gExponent M / (m : ℤ), by have := Int.mul_ediv_add_emod (gExponent M) m; linarith⟩
      simpa using dvd_sub h2 h1
    have hj_nonneg : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j.1
    have hj_lt : (j : ℤ) < m := by exact_mod_cast j.isLt
    have hzero : (j : ℤ) - gExponent M % (m : ℤ) = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
    have hjeq : (j : ℤ) = gExponent M % (m : ℤ) := sub_eq_zero.mp hzero
    exact Fin.ext (by
      have hcast : ((j.1 : ℕ) : ℤ) = ((gExponent M % (m : ℤ)).toNat : ℤ) := by
        rw [hjeq, Int.toNat_of_nonneg hmod_nonneg]
      exact_mod_cast hcast)

/-- Right coset decomposition of `gammaThetaLevel 4` modulo `kerNuGPow k` using
`ModularGroup.T ^ (4 * (j : ℤ))` (`j : Fin m`). -/
theorem gammaThetaLevel_four_right_coset_decomp_kerNuGPow {k : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d) :
    (gammaThetaLevel 4 : Set SL(2, ℤ)) =
      ⋃ j : Fin m, (fun g ↦ g * ModularGroup.T ^ (4 * (j : ℤ))) ''
        (kerNuGPow k : Set SL(2, ℤ)) := by
  ext M
  simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hM
    obtain ⟨j, hj, -⟩ := existsUnique_kerNuGPow_T_zpow_four hmul hgcd hM
    exact ⟨j, M * (ModularGroup.T ^ (4 * (j : ℤ)))⁻¹, hj, by simp⟩
  · rintro ⟨j, g, hg, rfl⟩
    exact (gammaThetaLevel 4).mul_mem (kerNuGPow_le k hg)
      (T_zpow_mem_gammaThetaLevel_iff.mpr (dvd_mul_right 4 _))

/-- Pairwise disjointness of the right cosets `(kerNuGPow k) * ModularGroup.T ^ (4 * j)`
(`j : Fin m`). -/
theorem gammaThetaLevel_four_right_coset_pairwiseDisjoint_kerNuGPow {k : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d) :
    Pairwise fun i j : Fin m ↦
      Disjoint
        ((fun g ↦ g * ModularGroup.T ^ (4 * (i : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ)))
        ((fun g ↦ g * ModularGroup.T ^ (4 * (j : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ))) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, heq⟩
  dsimp only at heq
  have hM : g₁ * ModularGroup.T ^ (4 * (i : ℤ)) ∈ gammaThetaLevel 4 :=
    (gammaThetaLevel 4).mul_mem (kerNuGPow_le k hg₁)
      (T_zpow_mem_gammaThetaLevel_iff.mpr (dvd_mul_right 4 _))
  obtain ⟨r, _, hr⟩ := existsUnique_kerNuGPow_T_zpow_four hmul hgcd hM
  have hi : r = i := (hr i (by simpa [mul_assoc] using hg₁)).symm
  have hj : r = j := (hr j (by rw [← heq]; simpa [mul_assoc] using hg₂)).symm
  exact hij (hi.symm.trans hj)

/-- Relative index `[gammaThetaLevel 4 : kerNuGPow k] = m` when `d * m = 12` and
`Int.gcd k 12 = d`. -/
theorem relIndex_kerNuGPow_gammaThetaLevel_four {k : ℤ} {d m : ℕ}
    (hmul : d * m = 12) (hgcd : Int.gcd k 12 = d) :
    (kerNuGPow k).relIndex (gammaThetaLevel 4) = m := by
  let rep : Fin m → ↥(gammaThetaLevel 4) := fun j ↦
    ⟨ModularGroup.T ^ (4 * (j : ℤ)), T_zpow_mem_gammaThetaLevel_iff.mpr (dvd_mul_right 4 _)⟩
  let K : Subgroup ↥(gammaThetaLevel 4) := (kerNuGPow k).subgroupOf (gammaThetaLevel 4)
  have hbij : Function.Bijective (fun j : Fin m ↦ QuotientGroup.mk (s := K) (rep j)⁻¹) := by
    constructor
    · intro i j hij
      rw [QuotientGroup.eq] at hij
      have hmem : (rep i : SL(2, ℤ)) * ((rep j : SL(2, ℤ)))⁻¹ ∈ kerNuGPow k := by
        simpa [K, Subgroup.mem_subgroupOf, rep] using hij
      obtain ⟨r, _, hr⟩ := existsUnique_kerNuGPow_T_zpow_four hmul hgcd (rep i).2
      have hi : r = i := (hr i (by simp [rep])).symm
      have hj : r = j := (hr j hmem).symm
      exact hi.symm.trans hj
    · intro q
      induction q using Quotient.inductionOn' with | h M =>
      obtain ⟨j, hj, -⟩ :=
        existsUnique_kerNuGPow_T_zpow_four hmul hgcd ((gammaThetaLevel 4).inv_mem M.2)
      refine ⟨j, QuotientGroup.eq.mpr ?_⟩
      have hinv := (kerNuGPow k).inv_mem hj
      rw [Subgroup.mem_subgroupOf, inv_inv, Subgroup.coe_mul]
      simpa [mul_assoc] using hinv
  rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

end CoreAndCosets

/-! ### 2. Section 4.4: The Case `k ≡ 0 [ZMOD 12]` -/

section ModZero

/-- When `k ≡ 0 [ZMOD 12]`, `kerNuGPow k` equals the full group `gammaThetaLevel 4`. -/
theorem kerNuGPow_eq_gammaThetaLevel_of_mod_twelve_eq_zero {k : ℤ} (hk : k ≡ 0 [ZMOD 12]) :
    kerNuGPow k = gammaThetaLevel 4 := by
  apply le_antisymm (kerNuGPow_le k)
  intro M hM
  rw [mem_kerNuGPow_iff_dvd]
  refine ⟨hM, ?_⟩
  have hdvd : (12 : ℤ) ∣ k := Int.modEq_zero_iff_dvd.mp hk
  exact dvd_mul_of_dvd_left hdvd (gExponent M)

end ModZero

/-! ### 3. Section 4.5: The Case `k ≡ 6 [ZMOD 12]` (`lem:level4-mod2`, `thmk=6-level4`) -/

section ModSix

private lemma sl_det_zmod (N : ℕ) (M : SL(2, ℤ)) :
    (M 0 0 : ZMod N) * (M 1 1 : ZMod N) - (M 0 1 : ZMod N) * (M 1 0 : ZMod N) = 1 := by
  have h : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hm := M.det_coe
    rwa [Matrix.det_fin_two] at hm
  have hc := congrArg (Int.cast : ℤ → ZMod N) h
  simpa using hc

private lemma zmod8_lift_fin2 {x c : ℤ} (hx : (x : ZMod 4) = (c : ZMod 4)) :
    ∃ e : Fin 2, (x : ZMod 8) = (c : ZMod 8) + 4 * (e.1 : ZMod 8) := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub c x 4).mp hx.symm
  have hx' : x = c + 4 * t := by norm_num at ht; linarith
  rcases Int.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨0, ?_⟩
    have h8 : (8 : ℤ) ∣ x - c := ⟨m, by linarith⟩
    simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub c x 8).mpr h8).symm
  · refine ⟨1, ?_⟩
    have h8 : (8 : ℤ) ∣ x - (c + 4) := ⟨m, by linarith⟩
    have hz := ((ZMod.intCast_eq_intCast_iff_dvd_sub (c + 4) x 8).mpr h8).symm
    simpa [Int.cast_add] using hz

private lemma zmod8_pm_lift_bool {M : SL(2, ℤ)} {r00 r01 r10 r11 : ℤ}
    {P : ZMod 8 → ZMod 8 → ZMod 8 → ZMod 8 → Bool}
    (hpm : ((M 0 0 : ZMod 4) = (r00 : ZMod 4) ∧ (M 0 1 : ZMod 4) = (r01 : ZMod 4) ∧
        (M 1 0 : ZMod 4) = (r10 : ZMod 4) ∧ (M 1 1 : ZMod 4) = (r11 : ZMod 4)) ∨
      ((M 0 0 : ZMod 4) = ((-r00 : ℤ) : ZMod 4) ∧
        (M 0 1 : ZMod 4) = ((-r01 : ℤ) : ZMod 4) ∧
        (M 1 0 : ZMod 4) = ((-r10 : ℤ) : ZMod 4) ∧
        (M 1 1 : ZMod 4) = ((-r11 : ℤ) : ZMod 4)))
    (hPos : ∀ x y z w : Fin 2,
      !(((r00 : ZMod 8) + 4 * (x.1 : ZMod 8)) * ((r11 : ZMod 8) + 4 * (w.1 : ZMod 8)) -
          ((r01 : ZMod 8) + 4 * (y.1 : ZMod 8)) *
            ((r10 : ZMod 8) + 4 * (z.1 : ZMod 8)) == 1) ||
        P ((r00 : ZMod 8) + 4 * (x.1 : ZMod 8)) ((r01 : ZMod 8) + 4 * (y.1 : ZMod 8))
          ((r10 : ZMod 8) + 4 * (z.1 : ZMod 8)) ((r11 : ZMod 8) + 4 * (w.1 : ZMod 8)) = true)
    (hNeg : ∀ x y z w : Fin 2,
      !(((((-r00 : ℤ) : ZMod 8) + 4 * (x.1 : ZMod 8)) *
            (((-r11 : ℤ) : ZMod 8) + 4 * (w.1 : ZMod 8)) -
          (((-r01 : ℤ) : ZMod 8) + 4 * (y.1 : ZMod 8)) *
            (((-r10 : ℤ) : ZMod 8) + 4 * (z.1 : ZMod 8))) == 1) ||
        P (((-r00 : ℤ) : ZMod 8) + 4 * (x.1 : ZMod 8))
          (((-r01 : ℤ) : ZMod 8) + 4 * (y.1 : ZMod 8))
          (((-r10 : ℤ) : ZMod 8) + 4 * (z.1 : ZMod 8))
          (((-r11 : ℤ) : ZMod 8) + 4 * (w.1 : ZMod 8)) = true) :
    P (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true := by
  have hdet := sl_det_zmod 8 M
  rcases hpm with ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩
  · obtain ⟨x, hx⟩ := zmod8_lift_fin2 h00
    obtain ⟨y, hy⟩ := zmod8_lift_fin2 h01
    obtain ⟨z, hz⟩ := zmod8_lift_fin2 h10
    obtain ⟨w, hw⟩ := zmod8_lift_fin2 h11
    rw [hx, hy, hz, hw] at hdet ⊢
    have h := hPos x y z w
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
    exact h.resolve_left (not_not.mpr hdet)
  · obtain ⟨x, hx⟩ := zmod8_lift_fin2 h00
    obtain ⟨y, hy⟩ := zmod8_lift_fin2 h01
    obtain ⟨z, hz⟩ := zmod8_lift_fin2 h10
    obtain ⟨w, hw⟩ := zmod8_lift_fin2 h11
    rw [hx, hy, hz, hw] at hdet ⊢
    have h := hNeg x y z w
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
    exact h.resolve_left (not_not.mpr hdet)

private lemma dvd_two_iff_four_mul_zmod8 (x : ℤ) :
    (2 : ℤ) ∣ x ↔ ((4 * x : ℤ) : ZMod 8) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, by ring⟩
  · rintro ⟨t, ht⟩; exact ⟨t, by omega⟩

private lemma four_mul_gExponent_even_zmod8 {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Even (M 1 0)) :
    ((4 * gExponent M : ℤ) : ZMod 8) =
      ((M 0 1 : ZMod 8) - (M 1 0 : ZMod 8)) * (M 1 1 : ZMod 8) := by
  have h4eq : 4 * gExponent M =
      12 * (M 1 1 - M 1 0 - 1) + (M 0 1 - M 1 0) * M 1 1 +
        (M 0 0 - M 1 1) * M 1 0 + 4 * M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1) := by
    rw [gExponent_of_even hc]
    obtain ⟨q₁, hq₁⟩ := four_dvd_gExponent_even_num₁ hM hc
    obtain ⟨q₂, hq₂⟩ := four_dvd_gExponent_even_num₂ hM
    rw [hq₁, hq₂, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    ring
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have hd_odd : Odd (M 1 1) := by
    obtain ⟨kc, hkc⟩ := hc
    rcases Int.even_or_odd (M 1 1) with ⟨kd, hkd⟩ | hd
    · exfalso
      have h2 : (2 : ℤ) ∣ 1 := ⟨M 0 0 * kd - M 0 1 * kc, by
        linear_combination -hdet + M 0 0 * hkd - M 0 1 * hkc⟩
      omega
    · exact hd
  have h12 : (8 : ℤ) ∣ 12 * (M 1 1 - M 1 0 - 1) := by
    obtain ⟨kc, hkc⟩ := hc
    obtain ⟨kd, hkd⟩ := hd_odd
    exact ⟨3 * (kd - kc), by rw [hkc, hkd]; ring⟩
  have hdiag : (8 : ℤ) ∣ (M 0 0 - M 1 1) * M 1 0 := by
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (M 1 1) (M 0 0) 4).mp
      (mem_gammaThetaLevel_iff.mp hM).1.symm
    obtain ⟨kc, hkc⟩ := hc
    exact ⟨q * kc, by rw [hq, hkc]; ring⟩
  have h4c : (8 : ℤ) ∣ 4 * M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1) := by
    obtain ⟨kc, hkc⟩ := hc
    exact ⟨kc * M 1 1 * (1 - M 0 0 * M 1 1), by rw [hkc]; ring⟩
  have h12z : ((12 * (M 1 1 - M 1 0 - 1) : ℤ) : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h12
  have hdiagz : (((M 0 0 - M 1 1) * M 1 0 : ℤ) : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hdiag
  have h4cz : ((4 * M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1) : ℤ) : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h4c
  rw [h4eq]
  push_cast
  rw [show ((12 : ZMod 8) * ((M 1 1 : ZMod 8) - M 1 0 - 1)) =
      ((12 * (M 1 1 - M 1 0 - 1) : ℤ) : ZMod 8) by push_cast; ring, h12z, zero_add]
  rw [show (((M 0 0 : ZMod 8) - M 1 1) * M 1 0) =
      (((M 0 0 - M 1 1) * M 1 0 : ℤ) : ZMod 8) by push_cast; ring, hdiagz, add_zero]
  rw [show ((4 : ZMod 8) * M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1)) =
      ((4 * M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1) : ℤ) : ZMod 8) by push_cast; ring, h4cz, add_zero]

private lemma odd_one_one_sq_zmod8 {M : SL(2, ℤ)} (hc : Even (M 1 0)) :
    (M 1 1 : ZMod 8) * (M 1 1 : ZMod 8) = 1 := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have hd_odd : Odd (M 1 1) := by
    obtain ⟨kc, hkc⟩ := hc
    rcases Int.even_or_odd (M 1 1) with ⟨kd, hkd⟩ | hd
    · exfalso
      have h2 : (2 : ℤ) ∣ 1 := ⟨M 0 0 * kd - M 0 1 * kc, by
        linear_combination -hdet + M 0 0 * hkd - M 0 1 * hkc⟩
      omega
    · exact hd
  obtain ⟨k, hkd⟩ := hd_odd
  have h8 : (8 : ℤ) ∣ M 1 1 * M 1 1 - 1 := by
    have hfact : M 1 1 * M 1 1 - 1 = 4 * (k * (k + 1)) := by rw [hkd]; ring
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (2 * m + 1), by linarith [hfact]⟩
    · exact ⟨(2 * m + 1) * (m + 1), by rw [hfact]; ring⟩
  have hz : ((M 1 1 * M 1 1 - 1 : ℤ) : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8
  push_cast at hz
  exact sub_eq_zero.mp hz

private lemma four_mul_gExponent_odd_zmod8 {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) :
    ((4 * gExponent M : ℤ) : ZMod 8) = 4 + ((M 0 0 : ZMod 8) + (M 1 1 : ZMod 8)) := by
  have h4eq : 4 * gExponent M =
      12 * (M 1 0 + M 1 1 - 2) + (M 0 0 + M 1 1) * M 1 0 +
        (M 0 1 + M 1 0) * M 1 1 - 4 * M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0) := by
    rw [gExponent_of_odd hc]
    obtain ⟨q₁, hq₁⟩ := four_dvd_gExponent_odd_num₁ hM hc
    obtain ⟨q₂, hq₂⟩ := four_dvd_gExponent_odd_num₂ hM
    rw [hq₁, hq₂, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    ring
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have hM' := mem_gammaThetaLevel_iff.mp hM
  have ha_sub_d : (4 : ℤ) ∣ M 0 0 - M 1 1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (M 1 1) (M 0 0) 4).mp hM'.1.symm
  have hb_add_c : (4 : ℤ) ∣ M 0 1 + M 1 0 := by
    have h0 : ((M 0 1 + M 1 0 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hM'.2, neg_add_cancel]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h0
  have hd_even : Even (M 1 1) := by
    rcases Int.even_or_odd (M 1 1) with hd | hd
    · exact hd
    · exfalso
      obtain ⟨qa, hqa⟩ := ha_sub_d
      obtain ⟨qb, hqb⟩ := hb_add_c
      have ha_odd : Odd (M 0 0) := by
        obtain ⟨kd, hkd⟩ := hd
        exact ⟨kd + 2 * qa, by linarith⟩
      have hb_odd : Odd (M 0 1) := by
        obtain ⟨kc, hkc⟩ := hc
        exact ⟨2 * qb - kc - 1, by linarith⟩
      have hev : Even (M 0 0 * M 1 1 - M 0 1 * M 1 0) := (ha_odd.mul hd).sub_odd (hb_odd.mul hc)
      rw [hdet] at hev
      exact (by decide : ¬Even (1 : ℤ)) hev
  have ha_add_d : (4 : ℤ) ∣ M 0 0 + M 1 1 := by
    obtain ⟨kd, hkd⟩ := hd_even
    have heq : M 0 0 + M 1 1 = (M 0 0 - M 1 1) + 4 * kd := by linarith
    rw [heq]
    exact dvd_add ha_sub_d (dvd_mul_right 4 kd)
  have h12 : (8 : ℤ) ∣ 12 * (M 1 0 + M 1 1 - 2) - 4 := by
    obtain ⟨kc, hkc⟩ := hc
    obtain ⟨kd, hkd⟩ := hd_even
    exact ⟨3 * (kc + kd - 1) + 1, by rw [hkc, hkd]; ring⟩
  have hbc : (8 : ℤ) ∣ (M 0 1 + M 1 0) * M 1 1 := by
    obtain ⟨qb, hqb⟩ := hb_add_c
    obtain ⟨kd, hkd⟩ := hd_even
    exact ⟨qb * kd, by rw [hqb, hkd]; ring⟩
  have h4d : (8 : ℤ) ∣ 4 * M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0) := by
    obtain ⟨kd, hkd⟩ := hd_even
    exact ⟨M 1 0 * kd * (1 + M 0 1 * M 1 0), by rw [hkd]; ring⟩
  have had_c : (8 : ℤ) ∣ (M 0 0 + M 1 1) * M 1 0 - (M 0 0 + M 1 1) := by
    obtain ⟨qa, hqa⟩ := ha_add_d
    obtain ⟨kc, hkc⟩ := hc
    exact ⟨qa * kc, by rw [hqa, hkc]; ring⟩
  have hdiff : (8 : ℤ) ∣ 4 * gExponent M - (4 + (M 0 0 + M 1 1)) := by
    rw [h4eq, show 12 * (M 1 0 + M 1 1 - 2) + (M 0 0 + M 1 1) * M 1 0 +
        (M 0 1 + M 1 0) * M 1 1 - 4 * M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0) -
        (4 + (M 0 0 + M 1 1)) =
      (12 * (M 1 0 + M 1 1 - 2) - 4) + ((M 0 0 + M 1 1) * M 1 0 - (M 0 0 + M 1 1)) +
        (M 0 1 + M 1 0) * M 1 1 - 4 * M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0) by ring]
    exact dvd_sub (dvd_add (dvd_add h12 had_c) hbc) h4d
  have hz := (ZMod.intCast_eq_intCast_iff_dvd_sub (4 + (M 0 0 + M 1 1)) (4 * gExponent M) 8).mpr
    (by simpa using hdiff)
  simpa using hz.symm

private lemma zmod8_mul_eq_zero_iff_of_sq_one {x d : ZMod 8} (hd : d * d = 1) :
    x * d = 0 ↔ x = 0 := by
  constructor
  · intro h
    calc x = x * (d * d) := by rw [hd, mul_one]
      _ = (x * d) * d := by ring
      _ = 0 := by rw [h, zero_mul]
  · intro h
    rw [h, zero_mul]

private lemma zmod8_four_add_eq_zero_iff (x : ZMod 8) :
    (4 : ZMod 8) + x = 0 ↔ x = 4 := by
  constructor
  · intro h
    calc x = (4 : ZMod 8) + x - 4 := by ring
      _ = 0 - 4 := by rw [h]
      _ = 4 := by decide
  · intro h
    rw [h]
    decide

/-- The `16` modulo-`8` representatives (up to sign `±`) forming `kerNuGPow k` for
`k ≡ 6 [ZMOD 12]`. -/
@[expose]
def mod8KerRep (i : Fin 16) : SL(2, ZMod 8) :=
  match i.1 with
  | 0 => mkSLZMod 8 1 0 0 1 (by decide)
  | 1 => mkSLZMod 8 1 4 4 1 (by decide)
  | 2 => mkSLZMod 8 (-3) 0 0 (-3) (by decide)
  | 3 => mkSLZMod 8 (-3) 4 4 (-3) (by decide)
  | 4 => mkSLZMod 8 1 2 2 (-3) (by decide)
  | 5 => mkSLZMod 8 1 (-2) (-2) (-3) (by decide)
  | 6 => mkSLZMod 8 (-3) 2 2 1 (by decide)
  | 7 => mkSLZMod 8 (-3) (-2) (-2) 1 (by decide)
  | 8 => mkSLZMod 8 0 (-1) 1 4 (by decide)
  | 9 => mkSLZMod 8 0 3 (-3) 4 (by decide)
  | 10 => mkSLZMod 8 4 (-1) 1 0 (by decide)
  | 11 => mkSLZMod 8 4 3 (-3) 0 (by decide)
  | 12 => mkSLZMod 8 2 (-1) (-3) 2 (by decide)
  | 13 => mkSLZMod 8 2 3 1 2 (by decide)
  | 14 => mkSLZMod 8 (-2) (-1) (-3) (-2) (by decide)
  | _ => mkSLZMod 8 (-2) 3 1 (-2) (by decide)

/-- Definitional formula for `mod8KerRep`. -/
theorem mod8KerRep_def (i : Fin 16) :
    mod8KerRep i = match i.1 with
      | 0 => mkSLZMod 8 1 0 0 1 (by decide)
      | 1 => mkSLZMod 8 1 4 4 1 (by decide)
      | 2 => mkSLZMod 8 (-3) 0 0 (-3) (by decide)
      | 3 => mkSLZMod 8 (-3) 4 4 (-3) (by decide)
      | 4 => mkSLZMod 8 1 2 2 (-3) (by decide)
      | 5 => mkSLZMod 8 1 (-2) (-2) (-3) (by decide)
      | 6 => mkSLZMod 8 (-3) 2 2 1 (by decide)
      | 7 => mkSLZMod 8 (-3) (-2) (-2) 1 (by decide)
      | 8 => mkSLZMod 8 0 (-1) 1 4 (by decide)
      | 9 => mkSLZMod 8 0 3 (-3) 4 (by decide)
      | 10 => mkSLZMod 8 4 (-1) 1 0 (by decide)
      | 11 => mkSLZMod 8 4 3 (-3) 0 (by decide)
      | 12 => mkSLZMod 8 2 (-1) (-3) 2 (by decide)
      | 13 => mkSLZMod 8 2 3 1 2 (by decide)
      | 14 => mkSLZMod 8 (-2) (-1) (-3) (-2) (by decide)
      | _ => mkSLZMod 8 (-2) 3 1 (-2) (by decide) := rfl

private lemma dvd_two_gExponent_even_iff {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Even (M 1 0)) :
    (2 : ℤ) ∣ gExponent M ↔ (M 0 1 - M 1 0 : ZMod 8) = 0 := by
  rw [dvd_two_iff_four_mul_zmod8, four_mul_gExponent_even_zmod8 hM hc,
    zmod8_mul_eq_zero_iff_of_sq_one (odd_one_one_sq_zmod8 hc)]

private lemma dvd_two_gExponent_odd_iff {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) :
    (2 : ℤ) ∣ gExponent M ↔ (M 0 0 + M 1 1 : ZMod 8) = 4 := by
  rw [dvd_two_iff_four_mul_zmod8, four_mul_gExponent_odd_zmod8 hM hc, zmod8_four_add_eq_zero_iff]

private def pmMatch8 (r00 r01 r10 r11 a b c d : ZMod 8) : Bool :=
  ((a == r00) && (b == r01) && (c == r10) && (d == r11)) ||
    ((a == -r00) && (b == -r01) && (c == -r10) && (d == -r11))

private lemma pmMatch8_eq_true_iff {r00 r01 r10 r11 : ZMod 8} {hr : r00 * r11 - r01 * r10 = 1}
    (M : SL(2, ℤ)) :
    pmMatch8 r00 r01 r10 r11 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ↔
      lambdaHom 8 M = mkSLZMod 8 r00 r01 r10 r11 hr ∨
        lambdaHom 8 M = -(mkSLZMod 8 r00 r01 r10 r11 hr) := by
  rw [lambdaHom_eq_pm_mkSLZMod_iff]
  simp [pmMatch8, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc]

private lemma case1_zmod8_bool (M : SL(2, ℤ))
    (hpm : ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 0 ∧
        (M 1 0 : ZMod 4) = 0 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = 0 ∧
        (M 1 0 : ZMod 4) = 0 ∧ (M 1 1 : ZMod 4) = -1)) :
    (M 0 1 - M 1 0 : ZMod 8) = 0 ↔
      (pmMatch8 1 0 0 1 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ∨
        pmMatch8 1 4 4 1 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ∨
        pmMatch8 (-3) 0 0 (-3) (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ∨
        pmMatch8 (-3) 4 4 (-3) (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true) := by
  have hb := zmod8_pm_lift_bool (M := M) (r00 := 1) (r01 := 0) (r10 := 0) (r11 := 1)
    (P := fun a b c d : ZMod 8 ↦
      (b - c == 0) == (pmMatch8 1 0 0 1 a b c d || pmMatch8 1 4 4 1 a b c d ||
        pmMatch8 (-3) 0 0 (-3) a b c d || pmMatch8 (-3) 4 4 (-3) a b c d))
    (by simpa using hpm) (by decide) (by decide)
  have hiff : ((M 0 1 : ZMod 8) - M 1 0 == 0) = true ↔
      (pmMatch8 1 0 0 1 (M 0 0) (M 0 1) (M 1 0) (M 1 1) ||
        pmMatch8 1 4 4 1 (M 0 0) (M 0 1) (M 1 0) (M 1 1) ||
        pmMatch8 (-3) 0 0 (-3) (M 0 0) (M 0 1) (M 1 0) (M 1 1) ||
        pmMatch8 (-3) 4 4 (-3) (M 0 0) (M 0 1) (M 1 0) (M 1 1)) = true := by
    rw [beq_iff_eq.mp hb]
  simpa only [beq_iff_eq, Bool.or_eq_true, or_assoc] using hiff

private lemma case2_zmod8_bool (M : SL(2, ℤ))
    (hpm : ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 2 ∧
        (M 1 0 : ZMod 4) = 2 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = -2 ∧
        (M 1 0 : ZMod 4) = -2 ∧ (M 1 1 : ZMod 4) = -1)) :
    (M 0 1 - M 1 0 : ZMod 8) = 0 ↔
      (pmMatch8 1 2 2 (-3) (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ∨
        pmMatch8 1 (-2) (-2) (-3) (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ∨
        pmMatch8 (-3) 2 2 1 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ∨
        pmMatch8 (-3) (-2) (-2) 1 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true) := by
  have hb := zmod8_pm_lift_bool (M := M) (r00 := 1) (r01 := 2) (r10 := 2) (r11 := 1)
    (P := fun a b c d : ZMod 8 ↦
      (b - c == 0) == (pmMatch8 1 2 2 (-3) a b c d || pmMatch8 1 (-2) (-2) (-3) a b c d ||
        pmMatch8 (-3) 2 2 1 a b c d || pmMatch8 (-3) (-2) (-2) 1 a b c d))
    (by simpa using hpm) (by decide) (by decide)
  have hiff : ((M 0 1 : ZMod 8) - M 1 0 == 0) = true ↔
      (pmMatch8 1 2 2 (-3) (M 0 0) (M 0 1) (M 1 0) (M 1 1) ||
        pmMatch8 1 (-2) (-2) (-3) (M 0 0) (M 0 1) (M 1 0) (M 1 1) ||
        pmMatch8 (-3) 2 2 1 (M 0 0) (M 0 1) (M 1 0) (M 1 1) ||
        pmMatch8 (-3) (-2) (-2) 1 (M 0 0) (M 0 1) (M 1 0) (M 1 1)) = true := by
    rw [beq_iff_eq.mp hb]
  simpa only [beq_iff_eq, Bool.or_eq_true, or_assoc] using hiff

private lemma case3_zmod8_bool (M : SL(2, ℤ))
    (hpm : ((M 0 0 : ZMod 4) = 0 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = 0) ∨
      ((M 0 0 : ZMod 4) = 0 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = 0)) :
    (M 0 0 + M 1 1 : ZMod 8) = 4 ↔
      (pmMatch8 0 (-1) 1 4 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ∨
        pmMatch8 0 3 (-3) 4 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ∨
        pmMatch8 4 (-1) 1 0 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ∨
        pmMatch8 4 3 (-3) 0 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true) := by
  have hb := zmod8_pm_lift_bool (M := M) (r00 := 0) (r01 := -1) (r10 := 1) (r11 := 0)
    (P := fun a b c d : ZMod 8 ↦
      (a + d == 4) == (pmMatch8 0 (-1) 1 4 a b c d || pmMatch8 0 3 (-3) 4 a b c d ||
        pmMatch8 4 (-1) 1 0 a b c d || pmMatch8 4 3 (-3) 0 a b c d))
    (by simpa using hpm) (by decide) (by decide)
  have hiff : ((M 0 0 : ZMod 8) + M 1 1 == 4) = true ↔
      (pmMatch8 0 (-1) 1 4 (M 0 0) (M 0 1) (M 1 0) (M 1 1) ||
        pmMatch8 0 3 (-3) 4 (M 0 0) (M 0 1) (M 1 0) (M 1 1) ||
        pmMatch8 4 (-1) 1 0 (M 0 0) (M 0 1) (M 1 0) (M 1 1) ||
        pmMatch8 4 3 (-3) 0 (M 0 0) (M 0 1) (M 1 0) (M 1 1)) = true := by
    rw [beq_iff_eq.mp hb]
  simpa only [beq_iff_eq, Bool.or_eq_true, or_assoc] using hiff

private lemma case4_zmod8_bool (M : SL(2, ℤ))
    (hpm : ((M 0 0 : ZMod 4) = 2 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = 2) ∨
      ((M 0 0 : ZMod 4) = -2 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = -2)) :
    (M 0 0 + M 1 1 : ZMod 8) = 4 ↔
      (pmMatch8 2 (-1) (-3) 2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ∨
        pmMatch8 2 3 1 2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ∨
        pmMatch8 (-2) (-1) (-3) (-2) (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true ∨
        pmMatch8 (-2) 3 1 (-2) (M 0 0) (M 0 1) (M 1 0) (M 1 1) = true) := by
  have hb := zmod8_pm_lift_bool (M := M) (r00 := 2) (r01 := -1) (r10 := 1) (r11 := 2)
    (P := fun a b c d : ZMod 8 ↦
      (a + d == 4) == (pmMatch8 2 (-1) (-3) 2 a b c d || pmMatch8 2 3 1 2 a b c d ||
        pmMatch8 (-2) (-1) (-3) (-2) a b c d || pmMatch8 (-2) 3 1 (-2) a b c d))
    (by simpa using hpm) (by decide) (by decide)
  have hiff : ((M 0 0 : ZMod 8) + M 1 1 == 4) = true ↔
      (pmMatch8 2 (-1) (-3) 2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) ||
        pmMatch8 2 3 1 2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) ||
        pmMatch8 (-2) (-1) (-3) (-2) (M 0 0) (M 0 1) (M 1 0) (M 1 1) ||
        pmMatch8 (-2) 3 1 (-2) (M 0 0) (M 0 1) (M 1 0) (M 1 1)) = true := by
    rw [beq_iff_eq.mp hb]
  simpa only [beq_iff_eq, Bool.or_eq_true, or_assoc] using hiff

/-- `lem:level4-mod2` (1): when `M ∈ gammaThetaLevel 4` and `lambdaHom 4 M = ±1`,
`2 ∣ gExponent M` iff `b - c ≡ 0 (mod 8)` iff `lambdaHom 8 M` lies in the 8 modulo-`8`
matrices `±[[1,0],[0,1]], ±[[1,4],[4,1]], ±[[-3,0],[0,-3]], ±[[-3,4],[4,-3]]`. -/
theorem dvd_two_gExponent_case1 {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (h1 : lambdaHom 4 M = 1 ∨ lambdaHom 4 M = -1) :
    ((2 : ℤ) ∣ gExponent M ↔ (M 0 1 - M 1 0 : ZMod 8) = 0) ∧
      ((M 0 1 - M 1 0 : ZMod 8) = 0 ↔
        (lambdaHom 8 M = mod8KerRep 0 ∨ lambdaHom 8 M = -(mod8KerRep 0)) ∨
        (lambdaHom 8 M = mod8KerRep 1 ∨ lambdaHom 8 M = -(mod8KerRep 1)) ∨
        (lambdaHom 8 M = mod8KerRep 2 ∨ lambdaHom 8 M = -(mod8KerRep 2)) ∨
        (lambdaHom 8 M = mod8KerRep 3 ∨ lambdaHom 8 M = -(mod8KerRep 3))) := by
  have hev : Even (M 1 0) := (even_one_zero_iff_lambdaHom hM).mpr (by
    rcases h1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h))
  refine ⟨dvd_two_gExponent_even_iff hM hev, ?_⟩
  have hpm : ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 0 ∧
        (M 1 0 : ZMod 4) = 0 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = 0 ∧
        (M 1 0 : ZMod 4) = 0 ∧ (M 1 1 : ZMod 4) = -1) := by
    rw [← lambdaHom_eq_one_iff, ← lambdaHom_eq_neg_one_iff]
    exact h1
  rw [show mod8KerRep 0 = mkSLZMod 8 1 0 0 1 (by decide) from rfl,
    show mod8KerRep 1 = mkSLZMod 8 1 4 4 1 (by decide) from rfl,
    show mod8KerRep 2 = mkSLZMod 8 (-3) 0 0 (-3) (by decide) from rfl,
    show mod8KerRep 3 = mkSLZMod 8 (-3) 4 4 (-3) (by decide) from rfl]
  simp only [← pmMatch8_eq_true_iff]
  exact case1_zmod8_bool M hpm

/-- `lem:level4-mod2` (2): when `M ∈ gammaThetaLevel 4` and `lambdaHom 4 M = ±A4_1221`,
`2 ∣ gExponent M` iff `b - c ≡ 0 (mod 8)` iff `lambdaHom 8 M` lies in the 8 modulo-`8`
matrices `±[[1,2],[2,-3]], ±[[1,-2],[-2,-3]], ±[[-3,2],[2,1]], ±[[-3,-2],[-2,1]]`. -/
theorem dvd_two_gExponent_case2 {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (h2 : lambdaHom 4 M = A4_1221 ∨ lambdaHom 4 M = -A4_1221) :
    ((2 : ℤ) ∣ gExponent M ↔ (M 0 1 - M 1 0 : ZMod 8) = 0) ∧
      ((M 0 1 - M 1 0 : ZMod 8) = 0 ↔
        (lambdaHom 8 M = mod8KerRep 4 ∨ lambdaHom 8 M = -(mod8KerRep 4)) ∨
        (lambdaHom 8 M = mod8KerRep 5 ∨ lambdaHom 8 M = -(mod8KerRep 5)) ∨
        (lambdaHom 8 M = mod8KerRep 6 ∨ lambdaHom 8 M = -(mod8KerRep 6)) ∨
        (lambdaHom 8 M = mod8KerRep 7 ∨ lambdaHom 8 M = -(mod8KerRep 7))) := by
  have hev : Even (M 1 0) := (even_one_zero_iff_lambdaHom hM).mpr (by
    rcases h2 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h)))
  refine ⟨dvd_two_gExponent_even_iff hM hev, ?_⟩
  have hA : A4_1221 = mkSLZMod 4 1 2 2 1 (by decide) := by
    rw [A4_1221_eq_mk]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hpm : ((M 0 0 : ZMod 4) = 1 ∧ (M 0 1 : ZMod 4) = 2 ∧
        (M 1 0 : ZMod 4) = 2 ∧ (M 1 1 : ZMod 4) = 1) ∨
      ((M 0 0 : ZMod 4) = -1 ∧ (M 0 1 : ZMod 4) = -2 ∧
        (M 1 0 : ZMod 4) = -2 ∧ (M 1 1 : ZMod 4) = -1) := by
    rw [← lambdaHom_eq_pm_mkSLZMod_iff (h := by decide), ← hA]
    exact h2
  rw [show mod8KerRep 4 = mkSLZMod 8 1 2 2 (-3) (by decide) from rfl,
    show mod8KerRep 5 = mkSLZMod 8 1 (-2) (-2) (-3) (by decide) from rfl,
    show mod8KerRep 6 = mkSLZMod 8 (-3) 2 2 1 (by decide) from rfl,
    show mod8KerRep 7 = mkSLZMod 8 (-3) (-2) (-2) 1 (by decide) from rfl]
  simp only [← pmMatch8_eq_true_iff]
  exact case2_zmod8_bool M hpm

/-- `lem:level4-mod2` (3): when `M ∈ gammaThetaLevel 4` and `lambdaHom 4 M = ±S`,
`2 ∣ gExponent M` iff `a + d ≡ 4 (mod 8)` iff `lambdaHom 8 M` lies in the 8 modulo-`8`
matrices `±[[0,-1],[1,4]], ±[[0,3],[-3,4]], ±[[4,-1],[1,0]], ±[[4,3],[-3,0]]`. -/
theorem dvd_two_gExponent_case3 {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (h3 : lambdaHom 4 M = lambdaHom 4 ModularGroup.S ∨
      lambdaHom 4 M = -(lambdaHom 4 ModularGroup.S)) :
    ((2 : ℤ) ∣ gExponent M ↔ (M 0 0 + M 1 1 : ZMod 8) = 4) ∧
      ((M 0 0 + M 1 1 : ZMod 8) = 4 ↔
        (lambdaHom 8 M = mod8KerRep 8 ∨ lambdaHom 8 M = -(mod8KerRep 8)) ∨
        (lambdaHom 8 M = mod8KerRep 9 ∨ lambdaHom 8 M = -(mod8KerRep 9)) ∨
        (lambdaHom 8 M = mod8KerRep 10 ∨ lambdaHom 8 M = -(mod8KerRep 10)) ∨
        (lambdaHom 8 M = mod8KerRep 11 ∨ lambdaHom 8 M = -(mod8KerRep 11))) := by
  have hodd : Odd (M 1 0) := (odd_one_zero_iff_lambdaHom hM).mpr (by
    rcases h3 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h))
  refine ⟨dvd_two_gExponent_odd_iff hM hodd, ?_⟩
  have hS : lambdaHom 4 ModularGroup.S = mkSLZMod 4 0 (-1) 1 0 (by decide) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_lambdaHom, ModularGroup.coe_S]
  have hpm : ((M 0 0 : ZMod 4) = 0 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = 0) ∨
      ((M 0 0 : ZMod 4) = 0 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = 0) := by
    have h := (lambdaHom_eq_pm_mkSLZMod_iff (h := by decide)).mp (hS ▸ h3)
    simpa only [neg_zero, neg_neg] using h
  rw [show mod8KerRep 8 = mkSLZMod 8 0 (-1) 1 4 (by decide) from rfl,
    show mod8KerRep 9 = mkSLZMod 8 0 3 (-3) 4 (by decide) from rfl,
    show mod8KerRep 10 = mkSLZMod 8 4 (-1) 1 0 (by decide) from rfl,
    show mod8KerRep 11 = mkSLZMod 8 4 3 (-3) 0 (by decide) from rfl]
  simp only [← pmMatch8_eq_true_iff]
  exact case3_zmod8_bool M hpm

/-- `lem:level4-mod2` (4): when `M ∈ gammaThetaLevel 4` and `lambdaHom 4 M = ±A4_2n112`,
`2 ∣ gExponent M` iff `a + d ≡ 4 (mod 8)` iff `lambdaHom 8 M` lies in the 8 modulo-`8`
matrices `±[[2,-1],[-3,2]], ±[[2,3],[1,2]], ±[[-2,-1],[-3,-2]], ±[[-2,3],[1,-2]]`. -/
theorem dvd_two_gExponent_case4 {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (h4 : lambdaHom 4 M = A4_2n112 ∨ lambdaHom 4 M = -A4_2n112) :
    ((2 : ℤ) ∣ gExponent M ↔ (M 0 0 + M 1 1 : ZMod 8) = 4) ∧
      ((M 0 0 + M 1 1 : ZMod 8) = 4 ↔
        (lambdaHom 8 M = mod8KerRep 12 ∨ lambdaHom 8 M = -(mod8KerRep 12)) ∨
        (lambdaHom 8 M = mod8KerRep 13 ∨ lambdaHom 8 M = -(mod8KerRep 13)) ∨
        (lambdaHom 8 M = mod8KerRep 14 ∨ lambdaHom 8 M = -(mod8KerRep 14)) ∨
        (lambdaHom 8 M = mod8KerRep 15 ∨ lambdaHom 8 M = -(mod8KerRep 15))) := by
  have hodd : Odd (M 1 0) := (odd_one_zero_iff_lambdaHom hM).mpr (by
    rcases h4 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h)))
  refine ⟨dvd_two_gExponent_odd_iff hM hodd, ?_⟩
  have hA : A4_2n112 = mkSLZMod 4 2 (-1) 1 2 (by decide) := by
    rw [A4_2n112_eq_mk]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hpm : ((M 0 0 : ZMod 4) = 2 ∧ (M 0 1 : ZMod 4) = -1 ∧
        (M 1 0 : ZMod 4) = 1 ∧ (M 1 1 : ZMod 4) = 2) ∨
      ((M 0 0 : ZMod 4) = -2 ∧ (M 0 1 : ZMod 4) = 1 ∧
        (M 1 0 : ZMod 4) = -1 ∧ (M 1 1 : ZMod 4) = -2) := by
    have h := (lambdaHom_eq_pm_mkSLZMod_iff (h := by decide)).mp (hA ▸ h4)
    simpa only [neg_neg] using h
  rw [show mod8KerRep 12 = mkSLZMod 8 2 (-1) (-3) 2 (by decide) from rfl,
    show mod8KerRep 13 = mkSLZMod 8 2 3 1 2 (by decide) from rfl,
    show mod8KerRep 14 = mkSLZMod 8 (-2) (-1) (-3) (-2) (by decide) from rfl,
    show mod8KerRep 15 = mkSLZMod 8 (-2) 3 1 (-2) (by decide) from rfl]
  simp only [← pmMatch8_eq_true_iff]
  exact case4_zmod8_bool M hpm

private lemma gcd_twelve_six {k : ℤ} (hk : k ≡ 6 [ZMOD 12]) : Int.gcd k 12 = 6 :=
  (gcd_twelve_of_modEq_level4 hk).trans (by decide)

private lemma even_zero_one_of_even_one_zero {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Even (M 1 0)) : Even (M 0 1) := by
  have hb_add_c : (4 : ℤ) ∣ M 0 1 + M 1 0 := by
    have h0 : ((M 0 1 + M 1 0 : ℤ) : ZMod 4) = 0 := by
      push_cast; rw [(mem_gammaThetaLevel_iff.mp hM).2, neg_add_cancel]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h0
  obtain ⟨q, hq⟩ := hb_add_c
  obtain ⟨kc, hkc⟩ := hc
  exact ⟨2 * q - kc, by linarith⟩

private lemma even_diag_of_odd_one_zero {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) : Even (M 0 0) ∧ Even (M 1 1) := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have hM' := mem_gammaThetaLevel_iff.mp hM
  have ha_sub_d : (4 : ℤ) ∣ M 0 0 - M 1 1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (M 1 1) (M 0 0) 4).mp hM'.1.symm
  have hb_add_c : (4 : ℤ) ∣ M 0 1 + M 1 0 := by
    have h0 : ((M 0 1 + M 1 0 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hM'.2, neg_add_cancel]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h0
  have hd_even : Even (M 1 1) := by
    rcases Int.even_or_odd (M 1 1) with hd | hd
    · exact hd
    · exfalso
      obtain ⟨qa, hqa⟩ := ha_sub_d
      obtain ⟨qb, hqb⟩ := hb_add_c
      have ha_odd : Odd (M 0 0) := by obtain ⟨kd, hkd⟩ := hd; exact ⟨kd + 2 * qa, by linarith⟩
      have hb_odd : Odd (M 0 1) := by obtain ⟨kc, hkc⟩ := hc; exact ⟨2 * qb - kc - 1, by linarith⟩
      have hev : Even (M 0 0 * M 1 1 - M 0 1 * M 1 0) := (ha_odd.mul hd).sub_odd (hb_odd.mul hc)
      rw [hdet] at hev
      exact (by decide : ¬Even (1 : ℤ)) hev
  obtain ⟨qa, hqa⟩ := ha_sub_d
  obtain ⟨kd, hkd⟩ := hd_even
  exact ⟨⟨kd + 2 * qa, by linarith⟩, ⟨kd, hkd⟩⟩

/-- Kernel characterization when `k ≡ 6 [ZMOD 12]` (`thmk=6-level4`, congruence form). -/
theorem kerNuGPow_of_mod_twelve_eq_six {k : ℤ} (hk : k ≡ 6 [ZMOD 12]) {M : SL(2, ℤ)} :
    M ∈ kerNuGPow k ↔
      M ∈ gammaThetaLevel 4 ∧
        ((Even (M 0 1) ∧ Even (M 1 0) ∧ (M 0 1 - M 1 0 : ZMod 8) = 0) ∨
          (Even (M 0 0) ∧ Even (M 1 1) ∧ (M 0 0 + M 1 1 : ZMod 8) = 4)) := by
  rw [mem_kerNuGPow_iff_dvd_of_mul_eq_twelve (d := 6) (m := 2) (by decide) (gcd_twelve_six hk)]
  refine and_congr_right fun hM ↦ ?_
  rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) from rfl]
  by_cases hc : Even (M 1 0)
  · have hb := even_zero_one_of_even_one_zero hM hc
    have hna : ¬Even (M 0 0) := by
      have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
        have h := M.det_coe; rwa [Matrix.det_fin_two] at h
      intro ha
      obtain ⟨ka, hka⟩ := ha
      obtain ⟨kc, hkc⟩ := hc
      have h2 : (2 : ℤ) ∣ 1 := ⟨ka * M 1 1 - M 0 1 * kc, by
        linear_combination -hdet + M 1 1 * hka - M 0 1 * hkc⟩
      omega
    rw [dvd_two_gExponent_even_iff hM hc]
    exact ⟨fun heq ↦ Or.inl ⟨hb, hc, heq⟩,
      fun h ↦ match h with
        | Or.inl ⟨_, _, heq⟩ => heq
        | Or.inr ⟨ha, _⟩ => absurd ha hna⟩
  · have hodd : Odd (M 1 0) := Int.not_even_iff_odd.mp hc
    obtain ⟨ha, hd⟩ := even_diag_of_odd_one_zero hM hodd
    rw [dvd_two_gExponent_odd_iff hM hodd]
    exact ⟨fun heq ↦ Or.inr ⟨ha, hd, heq⟩,
      fun h ↦ match h with
        | Or.inl ⟨_, hc', _⟩ => absurd hc' hc
        | Or.inr ⟨_, _, heq⟩ => heq⟩

private lemma mod8KerRep_neg_val_mod_two (i : Fin 16) (r s : Fin 2) :
    (-(mod8KerRep i r s)).val % 2 = (mod8KerRep i r s).val % 2 := by
  revert i r s
  decide

/-- Modulo-`8` matrix list characterization of `kerNuGPow k` when `k ≡ 6 [ZMOD 12]`
(`thmk=6-level4`, matrix form). -/
theorem kerNuGPow_of_mod_twelve_eq_six_lambdaHom {k : ℤ} (hk : k ≡ 6 [ZMOD 12]) {M : SL(2, ℤ)} :
    M ∈ kerNuGPow k ↔
      M ∈ gammaThetaLevel 4 ∧
        ∃ i : Fin 16, lambdaHom 8 M = mod8KerRep i ∨ lambdaHom 8 M = -(mod8KerRep i) := by
  rw [mem_kerNuGPow_iff_dvd_of_mul_eq_twelve (d := 6) (m := 2) (by decide) (gcd_twelve_six hk)]
  refine and_congr_right fun hM ↦ ?_
  rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) from rfl]
  constructor
  · intro hdvd
    rcases mem_gammaThetaLevel_four_iff_lambdaHom.mp hM with
      h | h | h | h | h | h | h | h
    · have hc := (dvd_two_gExponent_case1 hM (Or.inl h)).2.mp
        ((dvd_two_gExponent_case1 hM (Or.inl h)).1.mp hdvd)
      rcases hc with h0 | h1 | h2 | h3
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
    · have hc := (dvd_two_gExponent_case1 hM (Or.inr h)).2.mp
        ((dvd_two_gExponent_case1 hM (Or.inr h)).1.mp hdvd)
      rcases hc with h0 | h1 | h2 | h3
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
    · have hc := (dvd_two_gExponent_case2 hM (Or.inl h)).2.mp
        ((dvd_two_gExponent_case2 hM (Or.inl h)).1.mp hdvd)
      rcases hc with h4 | h5 | h6 | h7
      · exact ⟨4, h4⟩
      · exact ⟨5, h5⟩
      · exact ⟨6, h6⟩
      · exact ⟨7, h7⟩
    · have hc := (dvd_two_gExponent_case2 hM (Or.inr h)).2.mp
        ((dvd_two_gExponent_case2 hM (Or.inr h)).1.mp hdvd)
      rcases hc with h4 | h5 | h6 | h7
      · exact ⟨4, h4⟩
      · exact ⟨5, h5⟩
      · exact ⟨6, h6⟩
      · exact ⟨7, h7⟩
    · have hc := (dvd_two_gExponent_case3 hM (Or.inl h)).2.mp
        ((dvd_two_gExponent_case3 hM (Or.inl h)).1.mp hdvd)
      rcases hc with h8 | h9 | h10 | h11
      · exact ⟨8, h8⟩
      · exact ⟨9, h9⟩
      · exact ⟨10, h10⟩
      · exact ⟨11, h11⟩
    · have hc := (dvd_two_gExponent_case3 hM (Or.inr h)).2.mp
        ((dvd_two_gExponent_case3 hM (Or.inr h)).1.mp hdvd)
      rcases hc with h8 | h9 | h10 | h11
      · exact ⟨8, h8⟩
      · exact ⟨9, h9⟩
      · exact ⟨10, h10⟩
      · exact ⟨11, h11⟩
    · have hc := (dvd_two_gExponent_case4 hM (Or.inl h)).2.mp
        ((dvd_two_gExponent_case4 hM (Or.inl h)).1.mp hdvd)
      rcases hc with h12 | h13 | h14 | h15
      · exact ⟨12, h12⟩
      · exact ⟨13, h13⟩
      · exact ⟨14, h14⟩
      · exact ⟨15, h15⟩
    · have hc := (dvd_two_gExponent_case4 hM (Or.inr h)).2.mp
        ((dvd_two_gExponent_case4 hM (Or.inr h)).1.mp hdvd)
      rcases hc with h12 | h13 | h14 | h15
      · exact ⟨12, h12⟩
      · exact ⟨13, h13⟩
      · exact ⟨14, h14⟩
      · exact ⟨15, h15⟩
  · rintro ⟨i, hi⟩
    have hcond : ((Even (M 0 1) ∧ Even (M 1 0) ∧ (M 0 1 - M 1 0 : ZMod 8) = 0) ∨
        (Even (M 0 0) ∧ Even (M 1 1) ∧ (M 0 0 + M 1 1 : ZMod 8) = 4)) := by
      have hcheck : ∀ i : Fin 16,
          (mod8KerRep i 0 1 - mod8KerRep i 1 0 = 0 ∧ (mod8KerRep i 1 0).val % 2 = 0 ∧
            (mod8KerRep i 0 1).val % 2 = 0) ∨
          (mod8KerRep i 0 0 + mod8KerRep i 1 1 = 4 ∧ (mod8KerRep i 0 0).val % 2 = 0 ∧
            (mod8KerRep i 1 1).val % 2 = 0) := by
        decide
      have hi' : (M 0 0 : ZMod 8) = mod8KerRep i 0 0 ∧ (M 0 1 : ZMod 8) = mod8KerRep i 0 1 ∧
          (M 1 0 : ZMod 8) = mod8KerRep i 1 0 ∧ (M 1 1 : ZMod 8) = mod8KerRep i 1 1 ∨
          (M 0 0 : ZMod 8) = -(mod8KerRep i 0 0) ∧ (M 0 1 : ZMod 8) = -(mod8KerRep i 0 1) ∧
          (M 1 0 : ZMod 8) = -(mod8KerRep i 1 0) ∧ (M 1 1 : ZMod 8) = -(mod8KerRep i 1 1) := by
        rcases hi with heq | heq
        · left
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            simpa [coe_lambdaHom] using congrArg (fun X : SL(2, ZMod 8) ↦ X _ _) heq
        · right
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            simpa [coe_lambdaHom, coe_neg, Matrix.neg_apply] using
              congrArg (fun X : SL(2, ZMod 8) ↦ X _ _) heq
      have even_of_zmod8 : ∀ x : ℤ, ((x : ZMod 8).val % 2 = 0) → Even x := by
        intro x hx
        have hmod : ((x : ZMod 8).val : ℤ) = x % 8 := by
          rw [ZMod.val_intCast]
          rfl
        have hx2 : x % 2 = 0 := by omega
        exact Int.even_iff.mpr hx2
      rcases hcheck i with ⟨hdiff, hc0, hb0⟩ | ⟨hsum, ha0, hd0⟩
      · left
        rcases hi' with ⟨_, h01, h10, _⟩ | ⟨_, h01, h10, _⟩
        · have hb : Even (M 0 1) := even_of_zmod8 _ (by rw [h01]; exact hb0)
          have hc : Even (M 1 0) := even_of_zmod8 _ (by rw [h10]; exact hc0)
          exact ⟨hb, hc, by rw [h01, h10, hdiff]⟩
        · have hb : Even (M 0 1) := even_of_zmod8 _
            (by rw [h01, mod8KerRep_neg_val_mod_two]; exact hb0)
          have hc : Even (M 1 0) := even_of_zmod8 _
            (by rw [h10, mod8KerRep_neg_val_mod_two]; exact hc0)
          exact ⟨hb, hc, by rw [h01, h10]; linear_combination -hdiff⟩
      · right
        rcases hi' with ⟨h00, _, _, h11⟩ | ⟨h00, _, _, h11⟩
        · have ha : Even (M 0 0) := even_of_zmod8 _ (by rw [h00]; exact ha0)
          have hd : Even (M 1 1) := even_of_zmod8 _ (by rw [h11]; exact hd0)
          exact ⟨ha, hd, by rw [h00, h11, hsum]⟩
        · have ha : Even (M 0 0) := even_of_zmod8 _
            (by rw [h00, mod8KerRep_neg_val_mod_two]; exact ha0)
          have hd : Even (M 1 1) := even_of_zmod8 _
            (by rw [h11, mod8KerRep_neg_val_mod_two]; exact hd0)
          have h4n : -(4 : ZMod 8) = 4 := by decide
          exact ⟨ha, hd, by rw [h00, h11]; linear_combination -hsum + h4n⟩
    rcases hcond with ⟨_, hc, hdiff⟩ | ⟨ha, _, hsum⟩
    · exact (dvd_two_gExponent_even_iff hM hc).mpr hdiff
    · have hodd : Odd (M 1 0) := by
        have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
          have h := M.det_coe; rwa [Matrix.det_fin_two] at h
        rcases Int.even_or_odd (M 1 0) with ⟨kc, hkc⟩ | hodd
        · exfalso
          obtain ⟨ka, hka⟩ := ha
          have h2 : (2 : ℤ) ∣ 1 := ⟨ka * M 1 1 - M 0 1 * kc, by
            linear_combination -hdet + M 1 1 * hka - M 0 1 * hkc⟩
          omega
        · exact hodd
      exact (dvd_two_gExponent_odd_iff hM hodd).mpr hsum

/-- Unique coset representative `ModularGroup.T ^ (4 * (j : ℤ))` (`j : Fin 2`, `n = 0, 4`)
of `gammaThetaLevel 4` modulo `kerNuGPow k` when `k ≡ 6 [ZMOD 12]`. -/
theorem existsUnique_kerNuGPow_coset_of_mod_twelve_eq_six {k : ℤ} (hk : k ≡ 6 [ZMOD 12])
    {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    ∃! j : Fin 2, M * (ModularGroup.T ^ (4 * (j : ℤ)))⁻¹ ∈ kerNuGPow k :=
  existsUnique_kerNuGPow_T_zpow_four (d := 6) (m := 2) (by decide) (gcd_twelve_six hk) hM

/-- Coset decomposition of `gammaThetaLevel 4` modulo `kerNuGPow k` using
`ModularGroup.T ^ (4 * (j : ℤ))` (`j : Fin 2`) when `k ≡ 6 [ZMOD 12]`. -/
theorem gammaThetaLevel_four_coset_decomp_of_mod_twelve_eq_six {k : ℤ} (hk : k ≡ 6 [ZMOD 12]) :
    (gammaThetaLevel 4 : Set SL(2, ℤ)) =
      ⋃ j : Fin 2,
        (fun g ↦ g * ModularGroup.T ^ (4 * (j : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ)) :=
  gammaThetaLevel_four_right_coset_decomp_kerNuGPow (d := 6) (m := 2) (by decide)
    (gcd_twelve_six hk)

/-- Pairwise disjointness of the `2` cosets when `k ≡ 6 [ZMOD 12]`. -/
theorem gammaThetaLevel_four_coset_pairwiseDisjoint_of_mod_twelve_eq_six {k : ℤ}
    (hk : k ≡ 6 [ZMOD 12]) :
    Pairwise fun i j : Fin 2 ↦
      Disjoint
        ((fun g ↦ g * ModularGroup.T ^ (4 * (i : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ)))
        ((fun g ↦ g * ModularGroup.T ^ (4 * (j : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ))) :=
  gammaThetaLevel_four_right_coset_pairwiseDisjoint_kerNuGPow (d := 6) (m := 2) (by decide)
    (gcd_twelve_six hk)

/-- The relative index of `kerNuGPow k` in `gammaThetaLevel 4` is `2` when `k ≡ 6 [ZMOD 12]`. -/
theorem relIndex_kerNuGPow_of_mod_twelve_eq_six {k : ℤ} (hk : k ≡ 6 [ZMOD 12]) :
    (kerNuGPow k).relIndex (gammaThetaLevel 4) = 2 :=
  relIndex_kerNuGPow_gammaThetaLevel_four (d := 6) (m := 2) (by decide) (gcd_twelve_six hk)

end ModSix

/-! ### 4. Section 4.7: The Case `k ≡ ±4 [ZMOD 12]` (`lem:level4-mod3`, `thmk=4-level4`) -/

section ModFourThree

/-- The `4` modulo-`3` representatives (up to sign `±`) forming `kerNuGPow k` when
`k ≡ ±4 [ZMOD 12]`. -/
@[expose]
def mod3KerRep (i : Fin 4) : SL(2, ZMod 3) :=
  match i.1 with
  | 0 => 1
  | 1 => mkSLZMod 3 0 (-1) 1 0 (by decide)
  | 2 => mkSLZMod 3 1 1 1 (-1) (by decide)
  | _ => mkSLZMod 3 1 (-1) (-1) (-1) (by decide)

/-- Definitional formula for `mod3KerRep`. -/
theorem mod3KerRep_def (i : Fin 4) :
    mod3KerRep i = match i.1 with
      | 0 => 1
      | 1 => mkSLZMod 3 0 (-1) 1 0 (by decide)
      | 2 => mkSLZMod 3 1 1 1 (-1) (by decide)
      | _ => mkSLZMod 3 1 (-1) (-1) (-1) (by decide) := rfl

private lemma dvd_three_iff_four_mul_zmod3 (x : ℤ) :
    (3 : ℤ) ∣ x ↔ ((4 * x : ℤ) : ZMod 3) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcop : IsCoprime (4 : ℤ) (3 : ℤ) := ⟨1, -1, by ring⟩
  exact ⟨fun h ↦ dvd_mul_of_dvd_right h 4, fun h ↦ hcop.symm.dvd_of_dvd_mul_left h⟩

private lemma four_mul_gExponent_even_zmod3 {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Even (M 1 0)) :
    ((4 * gExponent M : ℤ) : ZMod 3) =
      ((M 0 1 : ZMod 3) - M 1 0) * M 1 1 + (M 0 0 - M 1 1) * M 1 0 +
        M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1) := by
  have h4eq : 4 * gExponent M =
      12 * (M 1 1 - M 1 0 - 1) + (M 0 1 - M 1 0) * M 1 1 +
        (M 0 0 - M 1 1) * M 1 0 + 4 * M 1 0 * M 1 1 * (1 - M 0 0 * M 1 1) := by
    rw [gExponent_of_even hc]
    obtain ⟨q₁, hq₁⟩ := four_dvd_gExponent_even_num₁ hM hc
    obtain ⟨q₂, hq₂⟩ := four_dvd_gExponent_even_num₂ hM
    rw [hq₁, hq₂, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    ring
  rw [h4eq]
  push_cast
  rw [show (12 : ZMod 3) = 0 from rfl, show (4 : ZMod 3) = 1 from rfl]
  ring

private lemma four_mul_gExponent_odd_zmod3 {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) :
    ((4 * gExponent M : ℤ) : ZMod 3) =
      ((M 0 0 : ZMod 3) + M 1 1) * M 1 0 + (M 0 1 + M 1 0) * M 1 1 -
        M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0) := by
  have h4eq : 4 * gExponent M =
      12 * (M 1 0 + M 1 1 - 2) + (M 0 0 + M 1 1) * M 1 0 +
        (M 0 1 + M 1 0) * M 1 1 - 4 * M 1 0 * M 1 1 * (1 + M 0 1 * M 1 0) := by
    rw [gExponent_of_odd hc]
    obtain ⟨q₁, hq₁⟩ := four_dvd_gExponent_odd_num₁ hM hc
    obtain ⟨q₂, hq₂⟩ := four_dvd_gExponent_odd_num₂ hM
    rw [hq₁, hq₂, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    ring
  rw [h4eq]
  push_cast
  rw [show (12 : ZMod 3) = 0 from rfl, show (4 : ZMod 3) = 1 from rfl]
  ring

private abbrev zmod3KerPred (a b c d : ZMod 3) : Prop :=
  ((a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1)) ∨
  ((a = 0 ∧ b = -1 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 1 ∧ c = -1 ∧ d = 0)) ∨
  ((a = 1 ∧ b = 1 ∧ c = 1 ∧ d = -1) ∨ (a = -1 ∧ b = -1 ∧ c = -1 ∧ d = 1)) ∨
  ((a = 1 ∧ b = -1 ∧ c = -1 ∧ d = -1) ∨ (a = -1 ∧ b = 1 ∧ c = 1 ∧ d = 1))

private lemma zmod3_eq_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = -1 := by
  rcases x with ⟨_ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact absurd hn (by
      intro h
      exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
        (Nat.lt_of_succ_lt_succ h))) (Nat.not_lt_zero _))

private lemma zmod3_even_g_bool (a b c d : ZMod 3) (hdet : a * d - b * c = 1) :
    (b - c) * d + (a - d) * c + c * d * (1 - a * d) = 0 ↔ zmod3KerPred a b c d := by
  rcases zmod3_eq_cases a with rfl | rfl | rfl <;>
    rcases zmod3_eq_cases b with rfl | rfl | rfl <;>
    rcases zmod3_eq_cases c with rfl | rfl | rfl <;>
    rcases zmod3_eq_cases d with rfl | rfl | rfl <;>
    revert hdet <;> decide

private lemma zmod3_odd_g_bool (a b c d : ZMod 3) (hdet : a * d - b * c = 1) :
    (a + d) * c + (b + c) * d - c * d * (1 + b * c) = 0 ↔ zmod3KerPred a b c d := by
  rcases zmod3_eq_cases a with rfl | rfl | rfl <;>
    rcases zmod3_eq_cases b with rfl | rfl | rfl <;>
    rcases zmod3_eq_cases c with rfl | rfl | rfl <;>
    rcases zmod3_eq_cases d with rfl | rfl | rfl <;>
    revert hdet <;> decide

private lemma mod3KerRep_zero : mod3KerRep 0 = 1 := rfl
private lemma mod3KerRep_one : mod3KerRep 1 = mkSLZMod 3 0 (-1) 1 0 (by decide) := rfl
private lemma mod3KerRep_two : mod3KerRep 2 = mkSLZMod 3 1 1 1 (-1) (by decide) := rfl
private lemma mod3KerRep_three : mod3KerRep 3 = mkSLZMod 3 1 (-1) (-1) (-1) (by decide) := rfl

private lemma zmod3KerPred_iff_lambdaHom (M : SL(2, ℤ)) :
    zmod3KerPred (M 0 0) (M 0 1) (M 1 0) (M 1 1) ↔
      ∃ i : Fin 4, lambdaHom 3 M = mod3KerRep i ∨ lambdaHom 3 M = -(mod3KerRep i) := by
  have h0 : (lambdaHom 3 M = mod3KerRep 0 ∨ lambdaHom 3 M = -(mod3KerRep 0)) ↔
      ((M 0 0 : ZMod 3) = 1 ∧ (M 0 1 : ZMod 3) = 0 ∧
        (M 1 0 : ZMod 3) = 0 ∧ (M 1 1 : ZMod 3) = 1) ∨
      ((M 0 0 : ZMod 3) = -1 ∧ (M 0 1 : ZMod 3) = 0 ∧
        (M 1 0 : ZMod 3) = 0 ∧ (M 1 1 : ZMod 3) = -1) := by
    rw [mod3KerRep_zero, lambdaHom_eq_one_iff, lambdaHom_eq_neg_one_iff]
  have h1 : (lambdaHom 3 M = mod3KerRep 1 ∨ lambdaHom 3 M = -(mod3KerRep 1)) ↔
      ((M 0 0 : ZMod 3) = 0 ∧ (M 0 1 : ZMod 3) = -1 ∧
        (M 1 0 : ZMod 3) = 1 ∧ (M 1 1 : ZMod 3) = 0) ∨
      ((M 0 0 : ZMod 3) = 0 ∧ (M 0 1 : ZMod 3) = 1 ∧
        (M 1 0 : ZMod 3) = -1 ∧ (M 1 1 : ZMod 3) = 0) := by
    rw [mod3KerRep_one, lambdaHom_eq_pm_mkSLZMod_iff (h := by decide)]
    simp only [neg_zero, neg_neg]
  have h2 : (lambdaHom 3 M = mod3KerRep 2 ∨ lambdaHom 3 M = -(mod3KerRep 2)) ↔
      ((M 0 0 : ZMod 3) = 1 ∧ (M 0 1 : ZMod 3) = 1 ∧
        (M 1 0 : ZMod 3) = 1 ∧ (M 1 1 : ZMod 3) = -1) ∨
      ((M 0 0 : ZMod 3) = -1 ∧ (M 0 1 : ZMod 3) = -1 ∧
        (M 1 0 : ZMod 3) = -1 ∧ (M 1 1 : ZMod 3) = 1) := by
    rw [mod3KerRep_two, lambdaHom_eq_pm_mkSLZMod_iff (h := by decide)]
    simp only [neg_neg]
  have h3 : (lambdaHom 3 M = mod3KerRep 3 ∨ lambdaHom 3 M = -(mod3KerRep 3)) ↔
      ((M 0 0 : ZMod 3) = 1 ∧ (M 0 1 : ZMod 3) = -1 ∧
        (M 1 0 : ZMod 3) = -1 ∧ (M 1 1 : ZMod 3) = -1) ∨
      ((M 0 0 : ZMod 3) = -1 ∧ (M 0 1 : ZMod 3) = 1 ∧
        (M 1 0 : ZMod 3) = 1 ∧ (M 1 1 : ZMod 3) = 1) := by
    rw [mod3KerRep_three, lambdaHom_eq_pm_mkSLZMod_iff (h := by decide)]
    simp only [neg_neg]
  constructor
  · rintro (c0 | c1 | c2 | c3)
    · exact ⟨0, h0.mpr c0⟩
    · exact ⟨1, h1.mpr c1⟩
    · exact ⟨2, h2.mpr c2⟩
    · exact ⟨3, h3.mpr c3⟩
  · rintro ⟨i, hi⟩
    rcases i with ⟨_ | _ | _ | _ | _, hi_lt⟩
    · exact Or.inl (h0.mp hi)
    · exact Or.inr (Or.inl (h1.mp hi))
    · exact Or.inr (Or.inr (Or.inl (h2.mp hi)))
    · exact Or.inr (Or.inr (Or.inr (h3.mp hi)))
    · exact absurd hi_lt (by omega)

/-- `lem:level4-mod3` (1): when `M ∈ gammaThetaLevel 4` and `Even (M 1 0)` (i.e.
`lambdaHom 4 M = ±1` or `±A4_1221`), `3 ∣ gExponent M` iff `lambdaHom 3 M` is one of the 8
modulo-`3` matrices `±mod3KerRep i` (`i : Fin 4`). -/
theorem dvd_three_gExponent_of_even {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Even (M 1 0)) :
    (3 : ℤ) ∣ gExponent M ↔
      ∃ i : Fin 4, lambdaHom 3 M = mod3KerRep i ∨ lambdaHom 3 M = -(mod3KerRep i) := by
  rw [dvd_three_iff_four_mul_zmod3, four_mul_gExponent_even_zmod3 hM hc,
    zmod3_even_g_bool _ _ _ _ (sl_det_zmod 3 M), zmod3KerPred_iff_lambdaHom]

/-- `lem:level4-mod3` (2): when `M ∈ gammaThetaLevel 4` and `Odd (M 1 0)` (i.e.
`lambdaHom 4 M = ±S` or `±A4_2n112`), `3 ∣ gExponent M` iff `lambdaHom 3 M` is one of the 8
modulo-`3` matrices `±mod3KerRep i` (`i : Fin 4`). -/
theorem dvd_three_gExponent_of_odd {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4)
    (hc : Odd (M 1 0)) :
    (3 : ℤ) ∣ gExponent M ↔
      ∃ i : Fin 4, lambdaHom 3 M = mod3KerRep i ∨ lambdaHom 3 M = -(mod3KerRep i) := by
  rw [dvd_three_iff_four_mul_zmod3, four_mul_gExponent_odd_zmod3 hM hc,
    zmod3_odd_g_bool _ _ _ _ (sl_det_zmod 3 M), zmod3KerPred_iff_lambdaHom]

private lemma gcd_twelve_pm_four {k : ℤ} (hk : k ≡ 4 [ZMOD 12] ∨ k ≡ -4 [ZMOD 12]) :
    Int.gcd k 12 = 4 := by
  rcases hk with hk | hk <;> exact (gcd_twelve_of_modEq_level4 hk).trans (by decide)

/-- Kernel characterization when `k ≡ ±4 [ZMOD 12]` (`thmk=4-level4`). -/
theorem kerNuGPow_of_mod_twelve_eq_pm_four {k : ℤ}
    (hk : k ≡ 4 [ZMOD 12] ∨ k ≡ -4 [ZMOD 12]) {M : SL(2, ℤ)} :
    M ∈ kerNuGPow k ↔
      M ∈ gammaThetaLevel 4 ∧
        ∃ i : Fin 4, lambdaHom 3 M = mod3KerRep i ∨ lambdaHom 3 M = -(mod3KerRep i) := by
  rw [mem_kerNuGPow_iff_dvd_of_mul_eq_twelve (d := 4) (m := 3) (by decide) (gcd_twelve_pm_four hk)]
  refine and_congr_right fun hM ↦ ?_
  rcases Int.even_or_odd (M 1 0) with hev | hodd
  · exact dvd_three_gExponent_of_even hM hev
  · exact dvd_three_gExponent_of_odd hM hodd

/-- Unique coset representative `ModularGroup.T ^ (4 * (j : ℤ))` (`j : Fin 3`, `n = 0, 4, 8`)
of `gammaThetaLevel 4` modulo `kerNuGPow k` when `k ≡ ±4 [ZMOD 12]`. -/
theorem existsUnique_kerNuGPow_coset_of_mod_twelve_eq_pm_four {k : ℤ}
    (hk : k ≡ 4 [ZMOD 12] ∨ k ≡ -4 [ZMOD 12]) {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    ∃! j : Fin 3, M * (ModularGroup.T ^ (4 * (j : ℤ)))⁻¹ ∈ kerNuGPow k :=
  existsUnique_kerNuGPow_T_zpow_four (d := 4) (m := 3) (by decide) (gcd_twelve_pm_four hk) hM

/-- Coset decomposition of `gammaThetaLevel 4` modulo `kerNuGPow k` using
`ModularGroup.T ^ (4 * (j : ℤ))` (`j : Fin 3`) when `k ≡ ±4 [ZMOD 12]`. -/
theorem gammaThetaLevel_four_coset_decomp_of_mod_twelve_eq_pm_four {k : ℤ}
    (hk : k ≡ 4 [ZMOD 12] ∨ k ≡ -4 [ZMOD 12]) :
    (gammaThetaLevel 4 : Set SL(2, ℤ)) =
      ⋃ j : Fin 3,
        (fun g ↦ g * ModularGroup.T ^ (4 * (j : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ)) :=
  gammaThetaLevel_four_right_coset_decomp_kerNuGPow (d := 4) (m := 3) (by decide)
    (gcd_twelve_pm_four hk)

/-- Pairwise disjointness of the `3` cosets when `k ≡ ±4 [ZMOD 12]`. -/
theorem gammaThetaLevel_four_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_four {k : ℤ}
    (hk : k ≡ 4 [ZMOD 12] ∨ k ≡ -4 [ZMOD 12]) :
    Pairwise fun i j : Fin 3 ↦
      Disjoint
        ((fun g ↦ g * ModularGroup.T ^ (4 * (i : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ)))
        ((fun g ↦ g * ModularGroup.T ^ (4 * (j : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ))) :=
  gammaThetaLevel_four_right_coset_pairwiseDisjoint_kerNuGPow (d := 4) (m := 3) (by decide)
    (gcd_twelve_pm_four hk)

/-- The relative index of `kerNuGPow k` in `gammaThetaLevel 4` is `3` when `k ≡ ±4 [ZMOD 12]`. -/
theorem relIndex_kerNuGPow_of_mod_twelve_eq_pm_four {k : ℤ}
    (hk : k ≡ 4 [ZMOD 12] ∨ k ≡ -4 [ZMOD 12]) :
    (kerNuGPow k).relIndex (gammaThetaLevel 4) = 3 :=
  relIndex_kerNuGPow_gammaThetaLevel_four (d := 4) (m := 3) (by decide) (gcd_twelve_pm_four hk)

end ModFourThree

/-! ### 5. Section 4.8: The Case `k ≡ ±2 [ZMOD 12]` (`thmk=2-level4`) -/

section ModTwo

private lemma gcd_twelve_pm_two {k : ℤ} (hk : k ≡ 2 [ZMOD 12] ∨ k ≡ -2 [ZMOD 12]) :
    Int.gcd k 12 = 2 := by
  rcases hk with hk | hk <;> exact (gcd_twelve_of_modEq_level4 hk).trans (by decide)

/-- Kernel equality `kerNuGPow k = kerNuGPow 6 ⊓ kerNuGPow 4` when `k ≡ ±2 [ZMOD 12]`
(`thmk=2-level4`). -/
theorem kerNuGPow_of_mod_twelve_eq_pm_two {k : ℤ}
    (hk : k ≡ 2 [ZMOD 12] ∨ k ≡ -2 [ZMOD 12]) :
    kerNuGPow k = kerNuGPow 6 ⊓ kerNuGPow 4 := by
  ext M
  simp only [Subgroup.mem_inf]
  rw [mem_kerNuGPow_iff_dvd_of_mul_eq_twelve (d := 2) (m := 6) (by decide) (gcd_twelve_pm_two hk),
    mem_kerNuGPow_iff_dvd_of_mul_eq_twelve (d := 6) (m := 2) (by decide) (by decide),
    mem_kerNuGPow_iff_dvd_of_mul_eq_twelve (d := 4) (m := 3) (by decide) (by decide)]
  have hcop23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by ring⟩
  constructor
  · rintro ⟨hM, h6⟩
    exact ⟨⟨hM, dvd_trans (by decide : (2 : ℤ) ∣ 6) h6⟩,
      ⟨hM, dvd_trans (by decide : (3 : ℤ) ∣ 6) h6⟩⟩
  · rintro ⟨⟨hM, h2⟩, ⟨_, h3⟩⟩
    exact ⟨hM, hcop23.mul_dvd h2 h3⟩

/-- Unique coset representative `ModularGroup.T ^ (4 * (j : ℤ))` (`j : Fin 6`,
`n = 0, 4, ..., 20`) of `gammaThetaLevel 4` modulo `kerNuGPow k` when `k ≡ ±2 [ZMOD 12]`. -/
theorem existsUnique_kerNuGPow_coset_of_mod_twelve_eq_pm_two {k : ℤ}
    (hk : k ≡ 2 [ZMOD 12] ∨ k ≡ -2 [ZMOD 12]) {M : SL(2, ℤ)} (hM : M ∈ gammaThetaLevel 4) :
    ∃! j : Fin 6, M * (ModularGroup.T ^ (4 * (j : ℤ)))⁻¹ ∈ kerNuGPow k :=
  existsUnique_kerNuGPow_T_zpow_four (d := 2) (m := 6) (by decide) (gcd_twelve_pm_two hk) hM

/-- Coset decomposition of `gammaThetaLevel 4` modulo `kerNuGPow k` using
`ModularGroup.T ^ (4 * (j : ℤ))` (`j : Fin 6`) when `k ≡ ±2 [ZMOD 12]`. -/
theorem gammaThetaLevel_four_coset_decomp_of_mod_twelve_eq_pm_two {k : ℤ}
    (hk : k ≡ 2 [ZMOD 12] ∨ k ≡ -2 [ZMOD 12]) :
    (gammaThetaLevel 4 : Set SL(2, ℤ)) =
      ⋃ j : Fin 6,
        (fun g ↦ g * ModularGroup.T ^ (4 * (j : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ)) :=
  gammaThetaLevel_four_right_coset_decomp_kerNuGPow (d := 2) (m := 6) (by decide)
    (gcd_twelve_pm_two hk)

/-- Pairwise disjointness of the `6` cosets when `k ≡ ±2 [ZMOD 12]`. -/
theorem gammaThetaLevel_four_coset_pairwiseDisjoint_of_mod_twelve_eq_pm_two {k : ℤ}
    (hk : k ≡ 2 [ZMOD 12] ∨ k ≡ -2 [ZMOD 12]) :
    Pairwise fun i j : Fin 6 ↦
      Disjoint
        ((fun g ↦ g * ModularGroup.T ^ (4 * (i : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ)))
        ((fun g ↦ g * ModularGroup.T ^ (4 * (j : ℤ))) '' (kerNuGPow k : Set SL(2, ℤ))) :=
  gammaThetaLevel_four_right_coset_pairwiseDisjoint_kerNuGPow (d := 2) (m := 6) (by decide)
    (gcd_twelve_pm_two hk)

/-- The relative index of `kerNuGPow k` in `gammaThetaLevel 4` is `6` when `k ≡ ±2 [ZMOD 12]`. -/
theorem relIndex_kerNuGPow_of_mod_twelve_eq_pm_two {k : ℤ}
    (hk : k ≡ 2 [ZMOD 12] ∨ k ≡ -2 [ZMOD 12]) :
    (kerNuGPow k).relIndex (gammaThetaLevel 4) = 6 :=
  relIndex_kerNuGPow_gammaThetaLevel_four (d := 2) (m := 6) (by decide) (gcd_twelve_pm_two hk)

end ModTwo

end Papers.arxiv_2602_22471
