module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shayne Waldron, "The quaternionic systems
   of imprimitivity for the reflection groups of rank two", arXiv:2601.17075,
   https://arxiv.org/abs/2601.17075. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17075.GeneralCriteria

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quaternionic Polyhedral Reflection Groups and Inclusion Lattice

Constructs the golden-ratio constants $\tau, \sigma$, the unit-quaternion generators for the
binary polyhedral groups $\mathcal{T}, \mathcal{O}, \mathcal{I}$ and their reflection systems,
bridges $\mathcal{T}, \mathcal{O}, \mathcal{I}$ (orders $24, 48, 120$) to
`PaperLib.Algebra.Quaternion.BinaryPolyhedral`, defines all 15 exceptional quaternionic
imprimitive reflection groups $G_K(L, H)$ of Table `TOIDngroups-table`, proves `IsUnitarySubgroup`
and `IsIrreducible` for every group, and establishes all 12 subgroup inclusions of Figure
`TOIinclusionsfigure` together with cross-inclusions.

## Main declarations

* `tauReal`, `sigmaReal`, `tauReal_add_sigmaReal`, `tauReal_sub_sigmaReal`,
  `tauReal_mul_sigmaReal`, `tauReal_sq`, `sigmaReal_sq`, `tauReal_pos`, `sigmaReal_neg`:
  golden-ratio constants $\tau = (1 + \sqrt{5})/2$ and $\sigma = 1 - \tau$.
* `hurwitzGen`, `octGen1`, `octGen2`, `jkDiag`, `icosGen1`, `icosGen2`, `icosGen3`,
  `hurwitzGen_mem_binaryTetrahedralSubgroup`: unit-quaternion polyhedral generators.
* `waldronT`, `waldronO`, `waldronI`, `waldronT_eq_binaryTetrahedralSubgroup`,
  `natCard_waldronT`, `waldronO_eq_binaryOctahedralSubgroup`, `natCard_waldronO`,
  `waldronI_eq_conj_binaryIcosahedralSubgroup`, `natCard_waldronI`: binary polyhedral groups
  $\mathcal{T}, \mathcal{O}, \mathcal{I}$ of orders $24, 48, 120$.
* `grpT_TT`, `grpT_TQ8`, `grpT_L12_C2`, `grpT_L12_1`, `grpO_OO`, `grpO_OT`, `grpO_L32_Q8`,
  `grpO_L20_C2`, `grpO_L18_1`, `grpO_L14_1`, `grpI_II`, `grpI_L32_C2`, `grpI_L30_1`,
  `grpI_L20_C2`, `grpI_L20_1`, `grpT_TT_def`, `grpT_TQ8_def`, `grpT_L12_C2_def`,
  `grpT_L12_1_def`, `grpO_OO_def`, `grpO_OT_def`, `grpO_L32_Q8_def`, `grpO_L20_C2_def`,
  `grpO_L18_1_def`, `grpO_L14_1_def`, `grpI_II_def`, `grpI_L32_C2_def`, `grpI_L30_1_def`,
  `grpI_L20_C2_def`, `grpI_L20_1_def`: the 15 polyhedral reflection groups of Table
  `TOIDngroups-table`, with `IsUnitarySubgroup` and `IsIrreducible` for every group.
* `grpT_L12_1_le_grpT_L12_C2`, `grpT_L12_C2_le_grpT_TQ8`, `grpT_TQ8_le_grpT_TT`,
  `grpO_L14_1_le_grpO_L20_C2`, `grpO_L18_1_le_grpO_L20_C2`, `grpO_L20_C2_le_grpO_L32_Q8`,
  `grpO_L32_Q8_le_grpO_OT`, `grpO_OT_le_grpO_OO`, `grpI_L30_1_le_grpI_L32_C2`,
  `grpI_L32_C2_le_grpI_II`, `grpI_L20_1_le_grpI_L20_C2`, `grpI_L20_C2_le_grpI_II`,
  `grpT_L12_1_le_grpO_L14_1`, `grpT_L12_1_le_grpO_L18_1`, `grpT_L12_1_le_grpI_L20_1`:
  the inclusion lattice of Figure `TOIinclusionsfigure` and cross-inclusions.

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`):
  - Section 3: all 15 $\mathcal{T}, \mathcal{O}, \mathcal{I}$
    reflection groups.
  - Section 5: polyhedral subgroup inclusion lattice.

## Formalization Notes

* In `systems-imprimitivity.tex` (`arXiv:2601.17075`), Section 5
  contains two generator typos relative to Table `TOIDngroups-table` (Section 3):
  1. Line 1932 displays $(1+i)/\sqrt{2}$ in place of $i$ as the first generator of $\mathcal{I}$
     (however $(1+i)/\sqrt{2} \notin \mathcal{I}$); Table `TOIDngroups-table` (line 897) gives the
     accurate generating set $\{i, (1+i+j+k)/2, (\tau + \sigma i - j)/2\}$ of order $120$.
  2. Line 2109 writes $(1 + \sigma j + \tau k)/2$ (which has unit norm but does not belong to
     $\mathcal{I}$) in place of $(i + \sigma j + \tau k)/2$ for the extra generator of
     $L_{20}^{\mathcal{I}}$; Table `TOIDngroups-table` (lines 901–902) gives the accurate generator
     $(i + \sigma j + \tau k)/2 \in \mathcal{I}$.
  Both definitions here follow Table `TOIDngroups-table`.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2601_17075

/-! ### 1. Golden Ratio Constants and Polyhedral Unit Quaternions -/

section Generators

/-- Golden ratio $\tau = (1 + \sqrt{5}) / 2$. -/
noncomputable def tauReal : ℝ := (1 + Real.sqrt 5) / 2

theorem tauReal_def : tauReal = (1 + Real.sqrt 5) / 2 := rfl

/-- Conjugate golden ratio $\sigma = 1 - \tau = (1 - \sqrt{5}) / 2$. -/
noncomputable def sigmaReal : ℝ := 1 - tauReal

theorem sigmaReal_def : sigmaReal = 1 - tauReal := rfl

private lemma sq_sqrt2_real : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt5_real : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma pow3_sqrt5_real : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
  calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
    _ = 5 * Real.sqrt 5 := by rw [sq_sqrt5_real]
private lemma pow4_sqrt5_real : Real.sqrt 5 ^ 4 = 25 := by
  calc Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
    _ = 25 := by rw [sq_sqrt5_real]; norm_num

@[simp] theorem tauReal_add_sigmaReal : tauReal + sigmaReal = 1 := by
  simp only [sigmaReal]; ring

theorem tauReal_sub_sigmaReal : tauReal - sigmaReal = Real.sqrt 5 := by
  simp only [tauReal, sigmaReal]; ring

theorem tauReal_mul_sigmaReal : tauReal * sigmaReal = -1 := by
  simp only [tauReal, sigmaReal]
  nlinarith [sq_sqrt5_real]

theorem tauReal_sq : tauReal ^ 2 = tauReal + 1 := by
  simp only [tauReal]
  nlinarith [sq_sqrt5_real]

theorem sigmaReal_sq : sigmaReal ^ 2 = sigmaReal + 1 := by
  simp only [tauReal, sigmaReal]
  nlinarith [sq_sqrt5_real]

theorem tauReal_pos : 0 < tauReal := by
  have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  simp only [tauReal]; linarith

theorem sigmaReal_neg : sigmaReal < 0 := by
  have : 2 < Real.sqrt 5 := by nlinarith [sq_sqrt5_real, Real.sqrt_nonneg 5]
  simp only [tauReal, sigmaReal]; linarith

/-- The Hurwitz unit quaternion $(1 + i + j + k) / 2 \in \mathrm{unitary}(\mathbb{H})$. -/
noncomputable def hurwitzGen : unitary ℍ[ℝ] :=
  ⟨⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by simp [Quaternion.normSq_def']; norm_num)⟩

/-- First octahedral generator $(1 + i) / \sqrt{2} \in \mathrm{unitary}(\mathbb{H})$. -/
noncomputable def octGen1 : unitary ℍ[ℝ] := Quaternion.octahedralGen

/-- Second octahedral generator $(1 + j) / \sqrt{2} \in \mathrm{unitary}(\mathbb{H})$. -/
noncomputable def octGen2 : unitary ℍ[ℝ] :=
  ⟨⟨Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2, 0⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      simp only [Quaternion.normSq_def']; nlinarith [sq_sqrt2_real])⟩

/-- Diagonal pure-imaginary unit quaternion $(j - k) / \sqrt{2} \in \mathrm{unitary}(\mathbb{H})$.
-/
noncomputable def jkDiag : unitary ℍ[ℝ] :=
  ⟨⟨0, 0, Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      simp only [Quaternion.normSq_def']; nlinarith [sq_sqrt2_real])⟩

/-- First icosahedral generator $(\tau + \sigma i - j) / 2 \in \mathrm{unitary}(\mathbb{H})$. -/
noncomputable def icosGen1 : unitary ℍ[ℝ] :=
  ⟨⟨tauReal / 2, sigmaReal / 2, -1 / 2, 0⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      simp only [Quaternion.normSq_def', tauReal, sigmaReal]
      nlinarith [sq_sqrt5_real])⟩

/-- Second icosahedral generator $(i + \sigma j + \tau k) / 2 \in \mathrm{unitary}(\mathbb{H})$. -/
noncomputable def icosGen2 : unitary ℍ[ℝ] :=
  ⟨⟨0, 1 / 2, sigmaReal / 2, tauReal / 2⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      simp only [Quaternion.normSq_def', tauReal, sigmaReal]
      nlinarith [sq_sqrt5_real])⟩

/-- Third icosahedral generator $(j - \tau i - \sigma k) / 2 \in \mathrm{unitary}(\mathbb{H})$. -/
noncomputable def icosGen3 : unitary ℍ[ℝ] :=
  ⟨⟨0, -tauReal / 2, 1 / 2, -sigmaReal / 2⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      simp only [Quaternion.normSq_def', tauReal, sigmaReal]
      nlinarith [sq_sqrt5_real])⟩

@[simp] theorem coe_hurwitzGen :
    (hurwitzGen : ℍ[ℝ]) = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by rfl

@[simp] theorem coe_octGen1 :
    (octGen1 : ℍ[ℝ]) = ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0, 0⟩ :=
  Quaternion.coe_octahedralGen

@[simp] theorem coe_octGen2 :
    (octGen2 : ℍ[ℝ]) = ⟨Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2, 0⟩ := by rfl

@[simp] theorem coe_jkDiag :
    (jkDiag : ℍ[ℝ]) = ⟨0, 0, Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩ := by rfl

@[simp] theorem coe_icosGen1 :
    (icosGen1 : ℍ[ℝ]) = ⟨tauReal / 2, sigmaReal / 2, -1 / 2, 0⟩ := by rfl

@[simp] theorem coe_icosGen2 :
    (icosGen2 : ℍ[ℝ]) = ⟨0, 1 / 2, sigmaReal / 2, tauReal / 2⟩ := by rfl

@[simp] theorem coe_icosGen3 :
    (icosGen3 : ℍ[ℝ]) = ⟨0, -tauReal / 2, 1 / 2, -sigmaReal / 2⟩ := by rfl

private lemma unitI_mem_binaryTet :
    Quaternion.unitI ∈ Quaternion.binaryTetrahedralSubgroup := by
  have h := Quaternion.binaryDihedralUnitaryRotation_mem 2
  have heq : Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI := by
    ext <;> simp
  exact Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup (heq ▸ h)

private lemma unitJ_mem_binaryTet :
    Quaternion.unitJ ∈ Quaternion.binaryTetrahedralSubgroup :=
  Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
    (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2)

private lemma unitK_mem_binaryTet :
    Quaternion.unitK ∈ Quaternion.binaryTetrahedralSubgroup := by
  have hk : Quaternion.unitI * Quaternion.unitJ = Quaternion.unitK := by ext <;> simp
  exact hk ▸ mul_mem unitI_mem_binaryTet unitJ_mem_binaryTet

private lemma binaryTet_re_vals (x : unitary ℍ[ℝ])
    (hx_mem : x ∈ Quaternion.binaryTetrahedralSubgroup) :
    (x : ℍ[ℝ]).re = 1 ∨ (x : ℍ[ℝ]).re = -1 ∨ (x : ℍ[ℝ]).re = 0 ∨
      (x : ℍ[ℝ]).re = 1 / 2 ∨ (x : ℍ[ℝ]).re = -1 / 2 := by
  by_contra hx
  let P : ℝ → Prop := fun r ↦ r = 1 ∨ r = -1 ∨ r = 0 ∨ r = 1 / 2 ∨ r = -1 / 2
  have hsum := Quaternion.sum_binaryTetrahedralSubgroup_re (fun r ↦ if P r then (0 : ℕ) else 1)
  have hge : 1 ≤ ∑ y : Quaternion.binaryTetrahedralSubgroup,
      (if P (y.1 : ℍ[ℝ]).re then (0 : ℕ) else 1) := by
    have hpos : 0 < (if P (x : ℍ[ℝ]).re then (0 : ℕ) else 1) := by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]; norm_num
    exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun y : Quaternion.binaryTetrahedralSubgroup ↦
        if P (y.1 : ℍ[ℝ]).re then (0 : ℕ) else 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨x, hx_mem⟩))))
  rw [hsum] at hge; simp only [P] at hge; norm_num at hge

private lemma sq_of_neg_re_vals {x : ℝ}
    (hx : -x = 1 ∨ -x = -1 ∨ -x = 0 ∨ -x = 1 / 2 ∨ -x = -1 / 2) :
    x ^ 2 = 1 ∨ x ^ 2 = 0 ∨ x ^ 2 = 1 / 4 := by
  rcases hx with h | h | h | h | h
  · exact Or.inl (by nlinarith)
  · exact Or.inl (by nlinarith)
  · exact Or.inr (Or.inl (by nlinarith))
  · exact Or.inr (Or.inr (by nlinarith))
  · exact Or.inr (Or.inr (by nlinarith))

private lemma pm_half_of_three_quarters {b c d : ℝ}
    (hb : b ^ 2 = 1 ∨ b ^ 2 = 0 ∨ b ^ 2 = 1 / 4)
    (hc : c ^ 2 = 1 ∨ c ^ 2 = 0 ∨ c ^ 2 = 1 / 4)
    (hd : d ^ 2 = 1 ∨ d ^ 2 = 0 ∨ d ^ 2 = 1 / 4)
    (hsum : b ^ 2 + c ^ 2 + d ^ 2 = 3 / 4) :
    (b = 1 / 2 ∨ b = -1 / 2) ∧ (c = 1 / 2 ∨ c = -1 / 2) ∧ (d = 1 / 2 ∨ d = -1 / 2) := by
  have hquarter : b ^ 2 = 1 / 4 ∧ c ^ 2 = 1 / 4 ∧ d ^ 2 = 1 / 4 := by
    rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;>
      rcases hd with hd | hd | hd
    all_goals first | exact ⟨hb, hc, hd⟩ | (exfalso; linarith)
  have hpm {x : ℝ} (hx : x ^ 2 = 1 / 4) : x = 1 / 2 ∨ x = -1 / 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x ^ 2 = (1 / 2 : ℝ) ^ 2 by linarith) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  exact ⟨hpm hquarter.1, hpm hquarter.2.1, hpm hquarter.2.2⟩

/-- `hurwitzGen` belongs to `Quaternion.binaryTetrahedralSubgroup`. -/
theorem hurwitzGen_mem_binaryTetrahedralSubgroup :
    hurwitzGen ∈ Quaternion.binaryTetrahedralSubgroup := by
  have hex : ∃ g : Quaternion.binaryTetrahedralSubgroup, (g.1 : ℍ[ℝ]).re = 1 / 2 := by
    by_contra hall
    push Not at hall
    have hsum := Quaternion.sum_binaryTetrahedralSubgroup_re
      (fun r ↦ if r = 1 / 2 then (1 : ℕ) else 0)
    have h0 : ∑ g : Quaternion.binaryTetrahedralSubgroup,
        (if (g.1 : ℍ[ℝ]).re = 1 / 2 then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hall g)
    rw [h0] at hsum; norm_num at hsum
  obtain ⟨g, hgre⟩ := hex
  have hbi := binaryTet_re_vals (Quaternion.unitI * g.1) (mul_mem unitI_mem_binaryTet g.2)
  have hcj := binaryTet_re_vals (Quaternion.unitJ * g.1) (mul_mem unitJ_mem_binaryTet g.2)
  have hdk := binaryTet_re_vals (Quaternion.unitK * g.1) (mul_mem unitK_mem_binaryTet g.2)
  simp only [Submonoid.coe_mul, Quaternion.coe_unitI, Quaternion.coe_unitJ, Quaternion.coe_unitK,
    Quaternion.re_mul, zero_mul, one_mul, zero_sub, sub_zero] at hbi hcj hdk
  have hns : Quaternion.normSq (g.1 : ℍ[ℝ]) = 1 :=
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mp g.1.2
  simp only [Quaternion.normSq_def', hgre] at hns
  obtain ⟨hb_pm, hc_pm, hd_pm⟩ := pm_half_of_three_quarters
    (sq_of_neg_re_vals hbi) (sq_of_neg_re_vals hcj) (sq_of_neg_re_vals hdk) (by linarith)
  have hi_conj := mul_mem (mul_mem unitI_mem_binaryTet g.2) (inv_mem unitI_mem_binaryTet)
  have hj_conj := mul_mem (mul_mem unitJ_mem_binaryTet g.2) (inv_mem unitJ_mem_binaryTet)
  have hk_conj := mul_mem (mul_mem unitK_mem_binaryTet g.2) (inv_mem unitK_mem_binaryTet)
  rcases hb_pm with hb | hb <;> rcases hc_pm with hc | hc <;> rcases hd_pm with hd | hd
  · have : g.1 = hurwitzGen := by ext <;> simp [hgre, hb, hc, hd]
    exact this ▸ g.2
  · have : (Quaternion.unitK * g.1 * Quaternion.unitK⁻¹)⁻¹ = hurwitzGen := by
      apply Subtype.ext; rw [← Unitary.star_eq_inv, Unitary.coe_star, Submonoid.coe_mul,
        Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [hgre, hb, hc, hd]; norm_num
    exact this ▸ inv_mem hk_conj
  · have : (Quaternion.unitJ * g.1 * Quaternion.unitJ⁻¹)⁻¹ = hurwitzGen := by
      apply Subtype.ext; rw [← Unitary.star_eq_inv, Unitary.coe_star, Submonoid.coe_mul,
        Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [hgre, hb, hc, hd]; norm_num
    exact this ▸ inv_mem hj_conj
  · have : Quaternion.unitI * g.1 * Quaternion.unitI⁻¹ = hurwitzGen := by
      apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
        Unitary.coe_star]
      ext <;> simp [hgre, hb, hc, hd] <;> norm_num
    exact this ▸ hi_conj
  · have : (Quaternion.unitI * g.1 * Quaternion.unitI⁻¹)⁻¹ = hurwitzGen := by
      apply Subtype.ext; rw [← Unitary.star_eq_inv, Unitary.coe_star, Submonoid.coe_mul,
        Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [hgre, hb, hc, hd]; norm_num
    exact this ▸ inv_mem hi_conj
  · have : Quaternion.unitJ * g.1 * Quaternion.unitJ⁻¹ = hurwitzGen := by
      apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
        Unitary.coe_star]
      ext <;> simp [hgre, hb, hc, hd] <;> norm_num
    exact this ▸ hj_conj
  · have : Quaternion.unitK * g.1 * Quaternion.unitK⁻¹ = hurwitzGen := by
      apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
        Unitary.coe_star]
      ext <;> simp [hgre, hb, hc, hd] <;> norm_num
    exact this ▸ hk_conj
  · have : g.1⁻¹ = hurwitzGen := by
      apply Subtype.ext; rw [← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [hgre, hb, hc, hd] <;> norm_num
    exact this ▸ inv_mem g.2

end Generators

/-! ### 2. Binary Polyhedral Subgroups $\mathcal{T}, \mathcal{O}, \mathcal{I}$ -/

section BinarySubgroups

/-- The binary tetrahedral group $\mathcal{T} = \langle i, j, (1+i+j+k)/2 \rangle$ (order 24). -/
noncomputable def waldronT : Subgroup (unitary ℍ[ℝ]) :=
  Subgroup.closure {Quaternion.unitI, Quaternion.unitJ, hurwitzGen}

/-- The binary octahedral group
$\mathcal{O} = \langle (1+i)/\sqrt{2}, (1+j)/\sqrt{2}, (1+i+j+k)/2 \rangle$ (order 48). -/
noncomputable def waldronO : Subgroup (unitary ℍ[ℝ]) :=
  Subgroup.closure {octGen1, octGen2, hurwitzGen}

/-- The binary icosahedral group
$\mathcal{I} = \langle i, (1+i+j+k)/2, (\tau + \sigma i - j)/2 \rangle$ (order 120). -/
noncomputable def waldronI : Subgroup (unitary ℍ[ℝ]) :=
  Subgroup.closure {Quaternion.unitI, hurwitzGen, icosGen1}

private lemma unitI_mem_waldronT : Quaternion.unitI ∈ waldronT :=
  Subgroup.subset_closure (Set.mem_insert _ _)

private lemma unitJ_mem_waldronT : Quaternion.unitJ ∈ waldronT :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

private lemma hurwitzGen_mem_waldronT : hurwitzGen ∈ waldronT :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma unitK_mem_waldronT : Quaternion.unitK ∈ waldronT := by
  have hk : Quaternion.unitI * Quaternion.unitJ = Quaternion.unitK := by ext <;> simp
  exact hk ▸ mul_mem unitI_mem_waldronT unitJ_mem_waldronT

private lemma neg_one_mem_waldronT : (-1 : unitary ℍ[ℝ]) ∈ waldronT := by
  have h1 : Quaternion.unitI ^ 2 = (-1 : unitary ℍ[ℝ]) := by ext <;> simp [sq, Unitary.coe_neg]
  exact h1 ▸ pow_mem unitI_mem_waldronT 2

private lemma half_mem_waldronT {x : unitary ℍ[ℝ]} (ha : (x : ℍ[ℝ]).re = 1 / 2)
    (hb : (x : ℍ[ℝ]).imI = 1 / 2 ∨ (x : ℍ[ℝ]).imI = -1 / 2)
    (hc : (x : ℍ[ℝ]).imJ = 1 / 2 ∨ (x : ℍ[ℝ]).imJ = -1 / 2)
    (hd : (x : ℍ[ℝ]).imK = 1 / 2 ∨ (x : ℍ[ℝ]).imK = -1 / 2) : x ∈ waldronT := by
  have hi := unitI_mem_waldronT
  have hj := unitJ_mem_waldronT
  have hk := unitK_mem_waldronT
  have hh := hurwitzGen_mem_waldronT
  rcases hb with hb | hb <;> rcases hc with hc | hc <;> rcases hd with hd | hd
  · have : hurwitzGen = x := by ext <;> simp [ha, hb, hc, hd]
    exact this ▸ hh
  · have : Quaternion.unitK * hurwitzGen⁻¹ * Quaternion.unitK⁻¹ = x := by
      apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
        ← Unitary.star_eq_inv, Unitary.coe_star, Unitary.coe_star]
      ext <;> simp [ha, hb, hc, hd]; norm_num
    exact this ▸ mul_mem (mul_mem hk (inv_mem hh)) (inv_mem hk)
  · have : Quaternion.unitJ * hurwitzGen⁻¹ * Quaternion.unitJ⁻¹ = x := by
      apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
        ← Unitary.star_eq_inv, Unitary.coe_star, Unitary.coe_star]
      ext <;> simp [ha, hb, hc, hd]; norm_num
    exact this ▸ mul_mem (mul_mem hj (inv_mem hh)) (inv_mem hj)
  · have : Quaternion.unitI * hurwitzGen * Quaternion.unitI⁻¹ = x := by
      apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
        Unitary.coe_star]
      ext <;> simp [ha, hb, hc, hd] <;> norm_num
    exact this ▸ mul_mem (mul_mem hi hh) (inv_mem hi)
  · have : Quaternion.unitI * hurwitzGen⁻¹ * Quaternion.unitI⁻¹ = x := by
      apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
        ← Unitary.star_eq_inv, Unitary.coe_star, Unitary.coe_star]
      ext <;> simp [ha, hb, hc, hd]; norm_num
    exact this ▸ mul_mem (mul_mem hi (inv_mem hh)) (inv_mem hi)
  · have : Quaternion.unitJ * hurwitzGen * Quaternion.unitJ⁻¹ = x := by
      apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
        Unitary.coe_star]
      ext <;> simp [ha, hb, hc, hd] <;> norm_num
    exact this ▸ mul_mem (mul_mem hj hh) (inv_mem hj)
  · have : Quaternion.unitK * hurwitzGen * Quaternion.unitK⁻¹ = x := by
      apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
        Unitary.coe_star]
      ext <;> simp [ha, hb, hc, hd] <;> norm_num
    exact this ▸ mul_mem (mul_mem hk hh) (inv_mem hk)
  · have : hurwitzGen⁻¹ = x := by
      apply Subtype.ext; rw [← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [ha, hb, hc, hd] <;> norm_num
    exact this ▸ inv_mem hh

private lemma eq_zero_of_sq_sum_eq_zero (b c d : ℝ) (h : b ^ 2 + c ^ 2 + d ^ 2 = 0) :
    b = 0 ∧ c = 0 ∧ d = 0 := by
  have hb0 : b ^ 2 = 0 := by linarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hc0 : c ^ 2 = 0 := by linarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hd0 : d ^ 2 = 0 := by linarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  exact ⟨sq_eq_zero_iff.mp hb0, sq_eq_zero_iff.mp hc0, sq_eq_zero_iff.mp hd0⟩

/-- Waldron's binary tetrahedral group $\mathcal{T}$ coincides with
`Quaternion.binaryTetrahedralSubgroup`. -/
theorem waldronT_eq_binaryTetrahedralSubgroup :
    waldronT = Quaternion.binaryTetrahedralSubgroup := by
  refine le_antisymm ?_ ?_
  · rw [waldronT, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact unitI_mem_binaryTet
    · exact unitJ_mem_binaryTet
    · exact hurwitzGen_mem_binaryTetrahedralSubgroup
  · have hneg {x : unitary ℍ[ℝ]} (hx : x ∈ waldronT) : -x ∈ waldronT := by
      have : (-1 : unitary ℍ[ℝ]) * x = -x := by ext <;> simp [Unitary.coe_neg]
      exact this ▸ mul_mem neg_one_mem_waldronT hx
    intro q hq
    have ha := binaryTet_re_vals q hq
    have hbi := binaryTet_re_vals (Quaternion.unitI * q) (mul_mem unitI_mem_binaryTet hq)
    have hcj := binaryTet_re_vals (Quaternion.unitJ * q) (mul_mem unitJ_mem_binaryTet hq)
    have hdk := binaryTet_re_vals (Quaternion.unitK * q) (mul_mem unitK_mem_binaryTet hq)
    simp only [Submonoid.coe_mul, Quaternion.coe_unitI, Quaternion.coe_unitJ, Quaternion.coe_unitK,
      Quaternion.re_mul, zero_mul, one_mul, zero_sub, sub_zero] at hbi hcj hdk
    have hns : Quaternion.normSq (q : ℍ[ℝ]) = 1 :=
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mp q.2
    rw [Quaternion.normSq_def'] at hns
    have hb2 := sq_of_neg_re_vals hbi
    have hc2 := sq_of_neg_re_vals hcj
    have hd2 := sq_of_neg_re_vals hdk
    rcases ha with ha | ha | ha | ha | ha
    · obtain ⟨hb0, hc0, hd0⟩ := eq_zero_of_sq_sum_eq_zero (q : ℍ[ℝ]).imI (q : ℍ[ℝ]).imJ
        (q : ℍ[ℝ]).imK (by rw [ha] at hns; linarith)
      have : q = 1 := by ext <;> simp [ha, hb0, hc0, hd0]
      exact this ▸ one_mem _
    · obtain ⟨hb0, hc0, hd0⟩ := eq_zero_of_sq_sum_eq_zero (q : ℍ[ℝ]).imI (q : ℍ[ℝ]).imJ
        (q : ℍ[ℝ]).imK (by rw [ha] at hns; linarith)
      have : q = -1 := by ext <;> simp [ha, hb0, hc0, hd0, Unitary.coe_neg]
      exact this ▸ neg_one_mem_waldronT
    · rcases hbi with hb | hb | hb | hb | hb
      · have hbi_eq : (q : ℍ[ℝ]).imI = -1 := by linarith
        obtain ⟨_, hc0, hd0⟩ := eq_zero_of_sq_sum_eq_zero 0 (q : ℍ[ℝ]).imJ (q : ℍ[ℝ]).imK
          (by rw [ha, hbi_eq] at hns; linarith)
        have : q = -Quaternion.unitI := by ext <;> simp [ha, hbi_eq, hc0, hd0, Unitary.coe_neg]
        exact this ▸ hneg unitI_mem_waldronT
      · have hbi_eq : (q : ℍ[ℝ]).imI = 1 := by linarith
        obtain ⟨_, hc0, hd0⟩ := eq_zero_of_sq_sum_eq_zero 0 (q : ℍ[ℝ]).imJ (q : ℍ[ℝ]).imK
          (by rw [ha, hbi_eq] at hns; linarith)
        have : q = Quaternion.unitI := by ext <;> simp [ha, hbi_eq, hc0, hd0]
        exact this ▸ unitI_mem_waldronT
      · have hbi_eq : (q : ℍ[ℝ]).imI = 0 := by linarith
        rcases hcj with hc | hc | hc | hc | hc
        · have hcj_eq : (q : ℍ[ℝ]).imJ = -1 := by linarith
          obtain ⟨_, _, hd0⟩ := eq_zero_of_sq_sum_eq_zero 0 0 (q : ℍ[ℝ]).imK
            (by rw [ha, hbi_eq, hcj_eq] at hns; linarith)
          have : q = -Quaternion.unitJ := by ext <;> simp [ha, hbi_eq, hcj_eq, hd0, Unitary.coe_neg]
          exact this ▸ hneg unitJ_mem_waldronT
        · have hcj_eq : (q : ℍ[ℝ]).imJ = 1 := by linarith
          obtain ⟨_, _, hd0⟩ := eq_zero_of_sq_sum_eq_zero 0 0 (q : ℍ[ℝ]).imK
            (by rw [ha, hbi_eq, hcj_eq] at hns; linarith)
          have : q = Quaternion.unitJ := by ext <;> simp [ha, hbi_eq, hcj_eq, hd0]
          exact this ▸ unitJ_mem_waldronT
        · have hcj_eq : (q : ℍ[ℝ]).imJ = 0 := by linarith
          rcases hdk with hd | hd | hd | hd | hd
          · have hdk_eq : (q : ℍ[ℝ]).imK = -1 := by linarith
            have : q = -Quaternion.unitK := by
              ext <;> simp [ha, hbi_eq, hcj_eq, hdk_eq, Unitary.coe_neg]
            exact this ▸ hneg unitK_mem_waldronT
          · have hdk_eq : (q : ℍ[ℝ]).imK = 1 := by linarith
            have : q = Quaternion.unitK := by ext <;> simp [ha, hbi_eq, hcj_eq, hdk_eq]
            exact this ▸ unitK_mem_waldronT
          · exfalso; have hdk_eq : (q : ℍ[ℝ]).imK = 0 := by linarith
            rw [ha, hbi_eq, hcj_eq, hdk_eq] at hns; norm_num at hns
          · exfalso; have hdk_eq : (q : ℍ[ℝ]).imK = -1 / 2 := by linarith
            rw [ha, hbi_eq, hcj_eq, hdk_eq] at hns; norm_num at hns
          · exfalso; have hdk_eq : (q : ℍ[ℝ]).imK = 1 / 2 := by linarith
            rw [ha, hbi_eq, hcj_eq, hdk_eq] at hns; norm_num at hns
        · exfalso; have hcj_eq : (q : ℍ[ℝ]).imJ = -1 / 2 := by linarith
          rw [ha, hbi_eq, hcj_eq] at hns; rcases hd2 with hd2 | hd2 | hd2 <;> linarith
        · exfalso; have hcj_eq : (q : ℍ[ℝ]).imJ = 1 / 2 := by linarith
          rw [ha, hbi_eq, hcj_eq] at hns; rcases hd2 with hd2 | hd2 | hd2 <;> linarith
      · exfalso; have hbi_eq : (q : ℍ[ℝ]).imI = -1 / 2 := by linarith
        rw [ha, hbi_eq] at hns
        rcases hc2 with hc2 | hc2 | hc2 <;> rcases hd2 with hd2 | hd2 | hd2 <;> linarith
      · exfalso; have hbi_eq : (q : ℍ[ℝ]).imI = 1 / 2 := by linarith
        rw [ha, hbi_eq] at hns
        rcases hc2 with hc2 | hc2 | hc2 <;> rcases hd2 with hd2 | hd2 | hd2 <;> linarith
    · obtain ⟨hb', hc', hd'⟩ := pm_half_of_three_quarters hb2 hc2 hd2 (by rw [ha] at hns; linarith)
      exact half_mem_waldronT ha hb' hc' hd'
    · obtain ⟨hb', hc', hd'⟩ := pm_half_of_three_quarters hb2 hc2 hd2 (by rw [ha] at hns; linarith)
      have hmq : -q ∈ waldronT := half_mem_waldronT (by simp [Unitary.coe_neg, ha]; norm_num)
        (by rcases hb' with h | h <;> [right; left] <;> (simp [Unitary.coe_neg, h]; norm_num))
        (by rcases hc' with h | h <;> [right; left] <;> (simp [Unitary.coe_neg, h]; norm_num))
        (by rcases hd' with h | h <;> [right; left] <;> (simp [Unitary.coe_neg, h]; norm_num))
      simpa using hneg hmq

/-- The binary tetrahedral group $\mathcal{T}$ has order $24$. -/
theorem natCard_waldronT : Nat.card waldronT = 24 := by
  rw [waldronT_eq_binaryTetrahedralSubgroup, Quaternion.natCard_binaryTetrahedralSubgroup]

private lemma octGen1_inv_mul_hurwitzGen : octGen1⁻¹ * hurwitzGen = octGen2 := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  ext <;> simp [octGen1, octGen2, hurwitzGen] <;> ring

/-- Waldron's binary octahedral group $\mathcal{O}$ coincides with
`Quaternion.binaryOctahedralSubgroup`. -/
theorem waldronO_eq_binaryOctahedralSubgroup :
    waldronO = Quaternion.binaryOctahedralSubgroup := by
  refine le_antisymm ?_ ?_
  · rw [waldronO, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact Quaternion.octahedralGen_mem_binaryOctahedralSubgroup
    · rw [← octGen1_inv_mul_hurwitzGen]
      exact mul_mem (inv_mem Quaternion.octahedralGen_mem_binaryOctahedralSubgroup)
        (Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup
          hurwitzGen_mem_binaryTetrahedralSubgroup)
    · exact Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup
        hurwitzGen_mem_binaryTetrahedralSubgroup
  · have ho1 : octGen1 ∈ waldronO := Subgroup.subset_closure (Set.mem_insert _ _)
    have ho2 : octGen2 ∈ waldronO :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hh : hurwitzGen ∈ waldronO :=
      Subgroup.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hT : Quaternion.binaryTetrahedralSubgroup ≤ waldronO := by
      rw [← waldronT_eq_binaryTetrahedralSubgroup, waldronT, Subgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      · have hi : octGen1 ^ 2 = Quaternion.unitI := by
          ext <;> simp [sq, octGen1]; nlinarith [sq_sqrt2_real]
        exact hi ▸ pow_mem ho1 2
      · have hj : octGen2 ^ 2 = Quaternion.unitJ := by
          ext <;> simp [sq, octGen2]; nlinarith [sq_sqrt2_real]
        exact hj ▸ pow_mem ho2 2
      · exact hh
    intro q hq
    rw [Quaternion.mem_binaryOctahedralSubgroup_iff] at hq
    rcases hq with hqT | hqCos
    · exact hT hqT
    · have : q = (q * Quaternion.octahedralGen⁻¹) * octGen1 := by
        change q = (q * octGen1⁻¹) * octGen1; group
      rw [this]; exact mul_mem (hT hqCos) ho1

/-- The binary octahedral group $\mathcal{O}$ has order $48$. -/
theorem natCard_waldronO : Nat.card waldronO = 48 := by
  rw [waldronO_eq_binaryOctahedralSubgroup, Quaternion.natCard_binaryOctahedralSubgroup]

private lemma octGen1_conj_binaryTet {t : unitary ℍ[ℝ]}
    (ht : t ∈ Quaternion.binaryTetrahedralSubgroup) :
    octGen1 * t * octGen1⁻¹ ∈ Quaternion.binaryTetrahedralSubgroup := by
  rw [← waldronT_eq_binaryTetrahedralSubgroup] at ht ⊢
  have ho_i : octGen1 * Quaternion.unitI * octGen1⁻¹ = Quaternion.unitI := by
    apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
      Unitary.coe_star]
    ext <;> simp [octGen1]; nlinarith [sq_sqrt2_real]
  have ho_j : octGen1 * Quaternion.unitJ * octGen1⁻¹ = Quaternion.unitK := by
    apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
      Unitary.coe_star]
    ext <;> simp [octGen1]; nlinarith [sq_sqrt2_real]
  have ho_h : octGen1 * hurwitzGen * octGen1⁻¹ =
      (Quaternion.unitJ * hurwitzGen * Quaternion.unitJ⁻¹)⁻¹ := by
    apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
      Unitary.coe_star, ← Unitary.star_eq_inv, Unitary.coe_star, Submonoid.coe_mul,
      Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    ext <;> simp [octGen1, hurwitzGen] <;> ring_nf <;> simp only [sq_sqrt2_real] <;> ring
  induction ht using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · rw [ho_i]; exact unitI_mem_waldronT
    · rw [ho_j]; exact unitK_mem_waldronT
    · rw [ho_h]
      exact inv_mem (mul_mem (mul_mem unitJ_mem_waldronT hurwitzGen_mem_waldronT)
        (inv_mem unitJ_mem_waldronT))
  | one => simp
  | mul x y _ _ ihx ihy =>
    have hsplit : octGen1 * (x * y) * octGen1⁻¹ =
        (octGen1 * x * octGen1⁻¹) * (octGen1 * y * octGen1⁻¹) := by group
    rw [hsplit]; exact mul_mem ihx ihy
  | inv x _ ihx =>
    have hinv : octGen1 * x⁻¹ * octGen1⁻¹ = (octGen1 * x * octGen1⁻¹)⁻¹ := by group
    rw [hinv]; exact inv_mem ihx

private lemma octGen1_conj_icosahedralGen :
    octGen1 * Quaternion.icosahedralGen * octGen1⁻¹ = icosGen1 * Quaternion.unitI := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
    Unitary.coe_star]
  ext <;> simp only [coe_octGen1, Quaternion.coe_icosahedralGen, coe_icosGen1,
    Quaternion.coe_unitI, tauReal, sigmaReal, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star] <;> ring_nf <;> rw [sq_sqrt2_real] <;> ring

private lemma icosGen1_mem_conj_binaryIcosahedral :
    icosGen1 ∈ Quaternion.binaryIcosahedralSubgroup.map
      (MulAut.conj Quaternion.octahedralGen).toMonoidHom := by
  refine ⟨octGen1⁻¹ * icosGen1 * octGen1, ?_, by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    change octGen1 * (octGen1⁻¹ * icosGen1 * octGen1) * octGen1⁻¹ = icosGen1
    group⟩
  let t0 : unitary ℍ[ℝ] := ⟨⟨-1 / 2, 1 / 2, 1 / 2, -1 / 2⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by simp [Quaternion.normSq_def']; norm_num)⟩
  have ht0 : t0 ∈ Quaternion.binaryTetrahedralSubgroup := by
    rw [← waldronT_eq_binaryTetrahedralSubgroup]
    have heq : Quaternion.unitI * (hurwitzGen * Quaternion.unitK) *
        Quaternion.unitI⁻¹ = t0 := by
      apply Subtype.ext
      rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
        Unitary.coe_star]
      ext <;> simp [t0, hurwitzGen] <;> norm_num
    exact heq ▸ mul_mem (mul_mem unitI_mem_waldronT
      (mul_mem hurwitzGen_mem_waldronT unitK_mem_waldronT)) (inv_mem unitI_mem_waldronT)
  rw [SetLike.mem_coe, Quaternion.mem_binaryIcosahedralSubgroup_iff]
  refine ⟨t0, ht0, ⟨3, by decide⟩, ?_⟩
  have h5 : Quaternion.icosahedralGen ^ 3 =
      (Quaternion.icosahedralGen ^ 2)⁻¹ := by
    have hpow : Quaternion.icosahedralGen ^ 3 * Quaternion.icosahedralGen ^ 2 = 1 := by
      rw [← pow_add]; exact Quaternion.icosahedralGen_pow_five
    exact eq_inv_of_mul_eq_one_left hpow
  change octGen1⁻¹ * icosGen1 * octGen1 = t0 * Quaternion.icosahedralGen ^ 3
  rw [h5]
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
    ← Unitary.star_eq_inv, Unitary.coe_star, Unitary.coe_star, sq, Submonoid.coe_mul]
  ext <;> simp only [coe_octGen1, coe_icosGen1, Quaternion.coe_icosahedralGen, t0,
    tauReal, sigmaReal, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star] <;> ring_nf <;>
    simp only [sq_sqrt2_real, sq_sqrt5_real] <;> ring

/-- Waldron's binary icosahedral group $\mathcal{I}$ equals the conjugate of
`Quaternion.binaryIcosahedralSubgroup` by `Quaternion.octahedralGen`. -/
theorem waldronI_eq_conj_binaryIcosahedralSubgroup :
    waldronI = Quaternion.binaryIcosahedralSubgroup.map
      (MulAut.conj Quaternion.octahedralGen).toMonoidHom := by
  refine le_antisymm ?_ ?_
  · rw [waldronI, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, Subgroup.mem_map]
      refine ⟨Quaternion.unitI,
        Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup unitI_mem_binaryTet, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      change octGen1 * Quaternion.unitI * octGen1⁻¹ = Quaternion.unitI
      apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
        Unitary.coe_star]
      ext <;> simp [octGen1]; ring_nf; rw [sq_sqrt2_real]; ring
    · rw [SetLike.mem_coe, Subgroup.mem_map]
      refine ⟨Quaternion.unitI * hurwitzGen⁻¹,
        Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup
          (mul_mem unitI_mem_binaryTet (inv_mem hurwitzGen_mem_binaryTetrahedralSubgroup)), ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      change octGen1 * (Quaternion.unitI * hurwitzGen⁻¹) * octGen1⁻¹ = hurwitzGen
      apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
        ← Unitary.star_eq_inv, ← Unitary.star_eq_inv, Unitary.coe_star, Unitary.coe_star]
      ext <;> simp [octGen1, hurwitzGen] <;> ring_nf <;> rw [sq_sqrt2_real] <;> ring
    · exact icosGen1_mem_conj_binaryIcosahedral
  · have hi : Quaternion.unitI ∈ waldronI := Subgroup.subset_closure (Set.mem_insert _ _)
    have hh : hurwitzGen ∈ waldronI :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hi1 : icosGen1 ∈ waldronI :=
      Subgroup.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hj : Quaternion.unitJ ∈ waldronI := by
      have heq : hurwitzGen * Quaternion.unitI * hurwitzGen⁻¹ = Quaternion.unitJ := by
        apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
          Unitary.coe_star]
        ext <;> simp [hurwitzGen]; norm_num
      exact heq ▸ mul_mem (mul_mem hh hi) (inv_mem hh)
    have hT : Quaternion.binaryTetrahedralSubgroup ≤ waldronI := by
      rw [← waldronT_eq_binaryTetrahedralSubgroup, waldronT, Subgroup.closure_le]
      rintro x (rfl | rfl | rfl) <;> assumption
    rintro _ ⟨q, hq, rfl⟩
    change q ∈ Quaternion.binaryIcosahedralSubgroup at hq
    rw [Quaternion.mem_binaryIcosahedralSubgroup_iff] at hq
    rcases hq with ⟨t, ht, k, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    change octGen1 * (t * Quaternion.icosahedralGen ^ (k : ℕ)) * octGen1⁻¹ ∈ waldronI
    have hsplit : octGen1 * (t * Quaternion.icosahedralGen ^ (k : ℕ)) * octGen1⁻¹ =
        (octGen1 * t * octGen1⁻¹) *
          (octGen1 * Quaternion.icosahedralGen * octGen1⁻¹) ^ (k : ℕ) := by
      induction (k : ℕ) with
      | zero => simp
      | succ n ih =>
        calc octGen1 * (t * Quaternion.icosahedralGen ^ (n + 1)) * octGen1⁻¹
            = (octGen1 * (t * Quaternion.icosahedralGen ^ n) * octGen1⁻¹) *
                (octGen1 * Quaternion.icosahedralGen * octGen1⁻¹) := by
              rw [pow_succ]; group
          _ = (octGen1 * t * octGen1⁻¹) *
                (octGen1 * Quaternion.icosahedralGen * octGen1⁻¹) ^ (n + 1) := by
              rw [ih, pow_succ, mul_assoc]
    rw [hsplit, octGen1_conj_icosahedralGen]
    exact mul_mem (hT (octGen1_conj_binaryTet ht)) (pow_mem (mul_mem hi1 hi) _)

/-- The binary icosahedral group $\mathcal{I}$ has order $120$. -/
theorem natCard_waldronI : Nat.card waldronI = 120 := by
  rw [waldronI_eq_conj_binaryIcosahedralSubgroup,
    Nat.card_congr
      (Subgroup.equivMapOfInjective Quaternion.binaryIcosahedralSubgroup
        (MulAut.conj Quaternion.octahedralGen).toMonoidHom
        (MulAut.conj Quaternion.octahedralGen).injective).toEquiv.symm,
    Quaternion.natCard_binaryIcosahedralSubgroup]

end BinarySubgroups

/-! ### 3. The 15 Quaternionic Polyhedral Reflection Groups -/

section PolyhedralGroups

/-- $G_{\mathcal{T}}(\mathcal{T}, \mathcal{T})$ (order 1152). -/
noncomputable def grpT_TT : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, Quaternion.unitI} {hurwitzGen}

/-- $G_{\mathcal{T}}(\mathcal{T}, Q_8)$ (order 384). -/
noncomputable def grpT_TQ8 : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, Quaternion.unitI, Quaternion.unitJ, hurwitzGen} ∅

/-- $G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, C_2)$ (order 96). -/
noncomputable def grpT_L12_C2 : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, Quaternion.unitI, hurwitzGen} {-1}

/-- $G_{\mathcal{T}}(L_{12}^{\mathcal{T}}, 1)$ (order 48). -/
noncomputable def grpT_L12_1 : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, Quaternion.unitI, hurwitzGen} ∅

/-- $G_{\mathcal{O}}(\mathcal{O}, \mathcal{O})$ (order 4608). -/
noncomputable def grpO_OO : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, hurwitzGen} {octGen1}

/-- $G_{\mathcal{O}}(\mathcal{O}, \mathcal{T})$ (order 2304). -/
noncomputable def grpO_OT : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, octGen1, octGen2, hurwitzGen} ∅

/-- $G_{\mathcal{O}}(L_{32}^{\mathcal{O}}, Q_8)$ (order 768). -/
noncomputable def grpO_L32_Q8 : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, octGen1, Quaternion.unitJ, hurwitzGen} ∅

/-- $G_{\mathcal{O}}(L_{20}^{\mathcal{O}}, C_2)$ (order 192). -/
noncomputable def grpO_L20_C2 : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, octGen1, hurwitzGen, jkDiag} ∅

/-- $G_{\mathcal{O}}(L_{18}^{\mathcal{O}}, 1)$ (order 96). -/
noncomputable def grpO_L18_1 : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, octGen1, hurwitzGen} ∅

/-- $G_{\mathcal{O}}(L_{14}^{\mathcal{O}}, 1)$ (order 96). -/
noncomputable def grpO_L14_1 : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, Quaternion.unitI, hurwitzGen, jkDiag} ∅

/-- $G_{\mathcal{I}}(\mathcal{I}, \mathcal{I})$ (order 28800). -/
noncomputable def grpI_II : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, Quaternion.unitI, hurwitzGen, icosGen1} ∅

/-- $G_{\mathcal{I}}(L_{32}^{\mathcal{I}}, C_2)$ (order 480). -/
noncomputable def grpI_L32_C2 : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, hurwitzGen, icosGen1, icosGen3} ∅

/-- $G_{\mathcal{I}}(L_{30}^{\mathcal{I}}, 1)$ (order 240). -/
noncomputable def grpI_L30_1 : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, hurwitzGen, icosGen1} ∅

/-- $G_{\mathcal{I}}(L_{20}^{\mathcal{I}}, C_2)$ (order 480). -/
noncomputable def grpI_L20_C2 : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, Quaternion.unitI, hurwitzGen, icosGen2} {-1}

/-- $G_{\mathcal{I}}(L_{20}^{\mathcal{I}}, 1)$ (order 240). -/
noncomputable def grpI_L20_1 : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup {1, Quaternion.unitI, hurwitzGen, icosGen2} ∅

theorem grpT_TT_def : grpT_TT = imprimitiveReflGroup {1, Quaternion.unitI} {hurwitzGen} := by rfl
theorem grpT_TQ8_def :
    grpT_TQ8 = imprimitiveReflGroup {1, Quaternion.unitI, Quaternion.unitJ, hurwitzGen} ∅ := by rfl
theorem grpT_L12_C2_def :
    grpT_L12_C2 = imprimitiveReflGroup {1, Quaternion.unitI, hurwitzGen} {-1} := by rfl
theorem grpT_L12_1_def :
    grpT_L12_1 = imprimitiveReflGroup {1, Quaternion.unitI, hurwitzGen} ∅ := by rfl
theorem grpO_OO_def : grpO_OO = imprimitiveReflGroup {1, hurwitzGen} {octGen1} := by rfl
theorem grpO_OT_def :
    grpO_OT = imprimitiveReflGroup {1, octGen1, octGen2, hurwitzGen} ∅ := by rfl
theorem grpO_L32_Q8_def :
    grpO_L32_Q8 = imprimitiveReflGroup {1, octGen1, Quaternion.unitJ, hurwitzGen} ∅ := by rfl
theorem grpO_L20_C2_def :
    grpO_L20_C2 = imprimitiveReflGroup {1, octGen1, hurwitzGen, jkDiag} ∅ := by rfl
theorem grpO_L18_1_def :
    grpO_L18_1 = imprimitiveReflGroup {1, octGen1, hurwitzGen} ∅ := by rfl
theorem grpO_L14_1_def :
    grpO_L14_1 = imprimitiveReflGroup {1, Quaternion.unitI, hurwitzGen, jkDiag} ∅ := by rfl
theorem grpI_II_def :
    grpI_II = imprimitiveReflGroup {1, Quaternion.unitI, hurwitzGen, icosGen1} ∅ := by rfl
theorem grpI_L32_C2_def :
    grpI_L32_C2 = imprimitiveReflGroup {1, hurwitzGen, icosGen1, icosGen3} ∅ := by rfl
theorem grpI_L30_1_def :
    grpI_L30_1 = imprimitiveReflGroup {1, hurwitzGen, icosGen1} ∅ := by rfl
theorem grpI_L20_C2_def :
    grpI_L20_C2 = imprimitiveReflGroup {1, Quaternion.unitI, hurwitzGen, icosGen2} {-1} := by rfl
theorem grpI_L20_1_def :
    grpI_L20_1 = imprimitiveReflGroup {1, Quaternion.unitI, hurwitzGen, icosGen2} ∅ := by rfl

theorem isUnitarySubgroup_grpT_TT : IsUnitarySubgroup grpT_TT :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpT_TQ8 : IsUnitarySubgroup grpT_TQ8 :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpT_L12_C2 : IsUnitarySubgroup grpT_L12_C2 :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpT_L12_1 : IsUnitarySubgroup grpT_L12_1 :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpO_OO : IsUnitarySubgroup grpO_OO :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpO_OT : IsUnitarySubgroup grpO_OT :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpO_L32_Q8 : IsUnitarySubgroup grpO_L32_Q8 :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpO_L20_C2 : IsUnitarySubgroup grpO_L20_C2 :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpO_L18_1 : IsUnitarySubgroup grpO_L18_1 :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpO_L14_1 : IsUnitarySubgroup grpO_L14_1 :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpI_II : IsUnitarySubgroup grpI_II :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpI_L32_C2 : IsUnitarySubgroup grpI_L32_C2 :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpI_L30_1 : IsUnitarySubgroup grpI_L30_1 :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpI_L20_C2 : IsUnitarySubgroup grpI_L20_C2 :=
  isUnitarySubgroup_imprimitiveReflGroup _ _
theorem isUnitarySubgroup_grpI_L20_1 : IsUnitarySubgroup grpI_L20_1 :=
  isUnitarySubgroup_imprimitiveReflGroup _ _

private lemma hurwitzGen_ne_one : (hurwitzGen : ℍ[ℝ]) ≠ 1 := fun h ↦ by
  have := congrArg QuaternionAlgebra.re h; simp at this

private lemma hurwitzGen_ne_neg_one : (hurwitzGen : ℍ[ℝ]) ≠ -1 := fun h ↦ by
  have := congrArg QuaternionAlgebra.re h; simp at this; norm_num at this

theorem isIrreducible_grpT_TT : IsIrreducible grpT_TT :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp)
    (by simp : Quaternion.unitI ∈ _)
    (fun h ↦ by have := congrArg QuaternionAlgebra.re h; simp at this)
    (fun h ↦ by have := congrArg QuaternionAlgebra.re h; simp at this)
theorem isIrreducible_grpT_TQ8 : IsIrreducible grpT_TQ8 :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one
theorem isIrreducible_grpT_L12_C2 : IsIrreducible grpT_L12_C2 :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one
theorem isIrreducible_grpT_L12_1 : IsIrreducible grpT_L12_1 :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one
theorem isIrreducible_grpO_OO : IsIrreducible grpO_OO :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one
theorem isIrreducible_grpO_OT : IsIrreducible grpO_OT :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one
theorem isIrreducible_grpO_L32_Q8 : IsIrreducible grpO_L32_Q8 :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one
theorem isIrreducible_grpO_L20_C2 : IsIrreducible grpO_L20_C2 :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one
theorem isIrreducible_grpO_L18_1 : IsIrreducible grpO_L18_1 :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one
theorem isIrreducible_grpO_L14_1 : IsIrreducible grpO_L14_1 :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one
theorem isIrreducible_grpI_II : IsIrreducible grpI_II :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one
theorem isIrreducible_grpI_L32_C2 : IsIrreducible grpI_L32_C2 :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one
theorem isIrreducible_grpI_L30_1 : IsIrreducible grpI_L30_1 :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one
theorem isIrreducible_grpI_L20_C2 : IsIrreducible grpI_L20_C2 :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one
theorem isIrreducible_grpI_L20_1 : IsIrreducible grpI_L20_1 :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp)
    hurwitzGen_ne_one hurwitzGen_ne_neg_one

end PolyhedralGroups

/-! ### 4. Inclusion Lattice (Figure `TOIinclusionsfigure` and Cross-Inclusions) -/

section Inclusions

private lemma swapRefl_mem_imprimitiveReflGroup {L H : Set (unitary ℍ[ℝ])} {b : unitary ℍ[ℝ]}
    (hb : b ∈ L) : swapRefl b ∈ imprimitiveReflGroup L H :=
  Subgroup.subset_closure (Or.inl ⟨b, hb, rfl⟩)

private lemma diagRefl_mem_imprimitiveReflGroup {L H : Set (unitary ℍ[ℝ])} {h : unitary ℍ[ℝ]}
    (hh : h ∈ H) : diagRefl h ∈ imprimitiveReflGroup L H :=
  Subgroup.subset_closure (Or.inr ⟨h, hh, rfl⟩)

private noncomputable def diag2 (u v : unitary ℍ[ℝ]) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  unitOfUnitary (mat2 (u : ℍ[ℝ]) 0 0 (v : ℍ[ℝ])) (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, mat2_conjTranspose, mat2_mul, mat2_one]
    simp [u.2.1, u.2.2, v.2.1, v.2.2])

private lemma val_diag2 (u v : unitary ℍ[ℝ]) :
    (diag2 u v : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = mat2 (u : ℍ[ℝ]) 0 0 (v : ℍ[ℝ]) := rfl

private lemma diag2_eq_diagRefl (h : unitary ℍ[ℝ]) : diag2 h 1 = diagRefl h :=
  Units.ext rfl

private lemma swapRefl_mul_swapRefl (a b : unitary ℍ[ℝ]) :
    swapRefl a * swapRefl b = diag2 (a * star b) (star a * b) :=
  Units.ext (by simp [val_swapRefl, val_diag2, Submonoid.coe_mul, Unitary.coe_star])

private lemma diag2_mul_diag2 (u₁ v₁ u₂ v₂ : unitary ℍ[ℝ]) :
    diag2 u₁ v₁ * diag2 u₂ v₂ = diag2 (u₁ * u₂) (v₁ * v₂) :=
  Units.ext (by simp [val_diag2, Submonoid.coe_mul])

private lemma diag2_mul_swapRefl (u v c : unitary ℍ[ℝ])
    (huv : (v : ℍ[ℝ]) * star (c : ℍ[ℝ]) = star ((u : ℍ[ℝ]) * (c : ℍ[ℝ]))) :
    diag2 u v * swapRefl c = swapRefl (u * c) := by
  apply Units.ext
  simp only [Units.val_mul, val_diag2, val_swapRefl, mat2_mul, zero_mul, mul_zero,
    zero_add, add_zero, Submonoid.coe_mul]
  exact mat2_ext rfl rfl huv rfl

private lemma swapRefl_conj_swapRefl_self (a b : unitary ℍ[ℝ]) :
    swapRefl a * swapRefl b * swapRefl a = swapRefl (a * b⁻¹ * a) := by
  have h := swapRefl_conj_swapRefl a b
  rwa [swapRefl_inv] at h

private lemma diagRefl_inv (h : unitary ℍ[ℝ]) : (diagRefl h)⁻¹ = diagRefl h⁻¹ := by
  apply Units.ext
  rw [unitary_inv_val (diagRefl_mem_unitary h), val_diagRefl, val_diagRefl, mat2_conjTranspose,
    ← Unitary.star_eq_inv, Unitary.coe_star, star_one, star_zero]

private lemma diagRefl_conj_swapRefl (h b : unitary ℍ[ℝ]) :
    diagRefl h * swapRefl b * (diagRefl h)⁻¹ = swapRefl (h * b) := by
  apply Units.ext
  rw [diagRefl_inv]
  simp only [Units.val_mul, val_swapRefl, val_diagRefl, Submonoid.coe_mul,
    ← Unitary.star_eq_inv, Unitary.coe_star, star_mul, mat2_mul]
  refine mat2_ext (by simp) (by simp) ?_ (by simp)
  simp

private lemma diagRefl_inv_conj_swapRefl (h b : unitary ℍ[ℝ]) :
    (diagRefl h)⁻¹ * swapRefl b * diagRefl h = swapRefl (h⁻¹ * b) := by
  have h1 := diagRefl_conj_swapRefl h⁻¹ b
  rwa [← diagRefl_inv, inv_inv] at h1

theorem grpT_L12_1_le_grpT_L12_C2 : grpT_L12_1 ≤ grpT_L12_C2 :=
  imprimitiveReflGroup_mono (Set.Subset.refl _) (Set.empty_subset _)

theorem grpT_L12_C2_le_grpT_TQ8 : grpT_L12_C2 ≤ grpT_TQ8 := by
  rw [grpT_L12_C2, imprimitiveReflGroup_def, Subgroup.closure_le]
  rintro g (⟨b, hb, rfl⟩ | ⟨h, hh, rfl⟩)
  · exact swapRefl_mem_imprimitiveReflGroup (by
      rcases hb with rfl | rfl | rfl <;> simp)
  · simp only [Set.mem_singleton_iff] at hh; subst hh
    have hm1 : swapRefl (1 : unitary ℍ[ℝ]) ∈ grpT_TQ8 :=
      swapRefl_mem_imprimitiveReflGroup (by simp)
    have hmi : swapRefl Quaternion.unitI ∈ grpT_TQ8 :=
      swapRefl_mem_imprimitiveReflGroup (by simp)
    have hmj : swapRefl Quaternion.unitJ ∈ grpT_TQ8 :=
      swapRefl_mem_imprimitiveReflGroup (by simp)
    have hmh : swapRefl hurwitzGen ∈ grpT_TQ8 :=
      swapRefl_mem_imprimitiveReflGroup (by simp)
    have hw1 := mul_mem (mul_mem hm1 hmi) (mul_mem hmj hmh)
    have hw2 := mul_mem (mul_mem hm1 hmj) (mul_mem hmi hmh)
    have heq : (swapRefl 1 * swapRefl Quaternion.unitI *
        (swapRefl Quaternion.unitJ * swapRefl hurwitzGen)) ^ 2 *
        (swapRefl 1 * swapRefl Quaternion.unitJ *
          (swapRefl Quaternion.unitI * swapRefl hurwitzGen)) = diagRefl (-1) := by
      apply Units.ext
      simp only [sq, Units.val_mul, val_swapRefl, val_diagRefl, Unitary.coe_neg,
        OneMemClass.coe_one, mat2_mul, zero_mul, mul_zero, zero_add, add_zero]
      refine mat2_ext ?_ (by simp) (by simp) ?_ <;>
        (ext <;> simp [hurwitzGen] <;> norm_num)
    exact heq ▸ mul_mem (pow_mem hw1 2) hw2

theorem grpT_TQ8_le_grpT_TT : grpT_TQ8 ≤ grpT_TT := by
  rw [grpT_TQ8, imprimitiveReflGroup_def, Subgroup.closure_le]
  have hm1 : swapRefl (1 : unitary ℍ[ℝ]) ∈ grpT_TT :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hmi : swapRefl Quaternion.unitI ∈ grpT_TT :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hdh : diagRefl hurwitzGen ∈ grpT_TT :=
    diagRefl_mem_imprimitiveReflGroup (by simp)
  rintro g (⟨b, hb, rfl⟩ | ⟨_, hh, _⟩)
  · rcases hb with rfl | rfl | rfl | rfl
    · exact hm1
    · exact hmi
    · have h1 : diagRefl hurwitzGen * swapRefl (1 : unitary ℍ[ℝ]) * (diagRefl hurwitzGen)⁻¹ =
          swapRefl hurwitzGen := by
        simpa using diagRefl_conj_swapRefl hurwitzGen 1
      have h2 : (diagRefl hurwitzGen)⁻¹ * swapRefl Quaternion.unitI * diagRefl hurwitzGen =
          swapRefl (hurwitzGen⁻¹ * Quaternion.unitI) :=
        diagRefl_inv_conj_swapRefl hurwitzGen Quaternion.unitI
      have hc1 := mul_mem (mul_mem hdh hm1) (inv_mem hdh)
      have hc2 := mul_mem (mul_mem (inv_mem hdh) hmi) hdh
      have hprod := mul_mem (mul_mem hc1 hc2) hc1
      rw [h1, h2, swapRefl_conj_swapRefl_self] at hprod
      have heq : hurwitzGen * (hurwitzGen⁻¹ * Quaternion.unitI)⁻¹ * hurwitzGen =
          Quaternion.unitJ := by
        apply Subtype.ext
        rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
          Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
        ext <;> simp [hurwitzGen] <;> norm_num
      rwa [heq] at hprod
    · have hconj := mul_mem (mul_mem hdh hm1) (inv_mem hdh)
      rw [diagRefl_conj_swapRefl, mul_one] at hconj
      exact hconj
  · exact False.elim hh

theorem grpO_L14_1_le_grpO_L20_C2 : grpO_L14_1 ≤ grpO_L20_C2 := by
  rw [grpO_L14_1, imprimitiveReflGroup_def, Subgroup.closure_le]
  have hm1 : swapRefl (1 : unitary ℍ[ℝ]) ∈ grpO_L20_C2 :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hmo1 : swapRefl octGen1 ∈ grpO_L20_C2 :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  rintro g (⟨b, hb, rfl⟩ | ⟨_, hh, _⟩)
  · rcases hb with rfl | rfl | rfl | rfl
    · exact hm1
    · have hprod := mul_mem (mul_mem hmo1 hm1) hmo1
      rw [swapRefl_conj_swapRefl_self] at hprod
      have heq : octGen1 * (1 : unitary ℍ[ℝ])⁻¹ * octGen1 = Quaternion.unitI := by
        apply Subtype.ext; rw [inv_one, mul_one, Submonoid.coe_mul]
        ext <;> simp [octGen1]; nlinarith [sq_sqrt2_real]
      rwa [heq] at hprod
    · exact swapRefl_mem_imprimitiveReflGroup (by simp)
    · exact swapRefl_mem_imprimitiveReflGroup (by simp)
  · exact False.elim hh

theorem grpO_L18_1_le_grpO_L20_C2 : grpO_L18_1 ≤ grpO_L20_C2 :=
  imprimitiveReflGroup_mono (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp)
    (Set.Subset.refl _)

theorem grpO_L20_C2_le_grpO_L32_Q8 : grpO_L20_C2 ≤ grpO_L32_Q8 := by
  rw [grpO_L20_C2, imprimitiveReflGroup_def, Subgroup.closure_le]
  have hmo1 : swapRefl octGen1 ∈ grpO_L32_Q8 :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hmj : swapRefl Quaternion.unitJ ∈ grpO_L32_Q8 :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hmh : swapRefl hurwitzGen ∈ grpO_L32_Q8 :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  rintro g (⟨b, hb, rfl⟩ | ⟨_, hh, _⟩)
  · rcases hb with rfl | rfl | rfl | rfl
    · exact swapRefl_mem_imprimitiveReflGroup (by simp)
    · exact hmo1
    · exact hmh
    · have h1 := mul_mem (mul_mem hmh hmo1) hmh
      have h2 := mul_mem (mul_mem hmj h1) hmj
      rw [swapRefl_conj_swapRefl_self, swapRefl_conj_swapRefl_self] at h2
      have heq : Quaternion.unitJ * (hurwitzGen * octGen1⁻¹ * hurwitzGen)⁻¹ *
          Quaternion.unitJ = jkDiag := by
        apply Subtype.ext
        rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
          Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
        ext <;> simp [hurwitzGen, octGen1, jkDiag] <;> ring
      rwa [heq] at h2
  · exact False.elim hh

theorem grpO_L32_Q8_le_grpO_OT : grpO_L32_Q8 ≤ grpO_OT := by
  rw [grpO_L32_Q8, imprimitiveReflGroup_def, Subgroup.closure_le]
  have hm1 : swapRefl (1 : unitary ℍ[ℝ]) ∈ grpO_OT :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hmo2 : swapRefl octGen2 ∈ grpO_OT :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  rintro g (⟨b, hb, rfl⟩ | ⟨_, hh, _⟩)
  · rcases hb with rfl | rfl | rfl | rfl
    · exact hm1
    · exact swapRefl_mem_imprimitiveReflGroup (by simp)
    · have hprod := mul_mem (mul_mem hmo2 hm1) hmo2
      rw [swapRefl_conj_swapRefl_self] at hprod
      have heq : octGen2 * (1 : unitary ℍ[ℝ])⁻¹ * octGen2 = Quaternion.unitJ := by
        apply Subtype.ext; rw [inv_one, mul_one, Submonoid.coe_mul]
        ext <;> simp [octGen2]; nlinarith [sq_sqrt2_real]
      rwa [heq] at hprod
    · exact swapRefl_mem_imprimitiveReflGroup (by simp)
  · exact False.elim hh

theorem grpO_OT_le_grpO_OO : grpO_OT ≤ grpO_OO := by
  rw [grpO_OT, imprimitiveReflGroup_def, Subgroup.closure_le]
  have hm1 : swapRefl (1 : unitary ℍ[ℝ]) ∈ grpO_OO :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hmh : swapRefl hurwitzGen ∈ grpO_OO :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hdo1 : diagRefl octGen1 ∈ grpO_OO :=
    diagRefl_mem_imprimitiveReflGroup (by simp)
  rintro g (⟨b, hb, rfl⟩ | ⟨_, hh, _⟩)
  · rcases hb with rfl | rfl | rfl | rfl
    · exact hm1
    · have hconj := mul_mem (mul_mem hdo1 hm1) (inv_mem hdo1)
      rw [diagRefl_conj_swapRefl, mul_one] at hconj
      exact hconj
    · have hconj := mul_mem (mul_mem (inv_mem hdo1) hmh) hdo1
      rw [diagRefl_inv_conj_swapRefl, octGen1_inv_mul_hurwitzGen] at hconj
      exact hconj
    · exact hmh
  · exact False.elim hh

theorem grpI_L30_1_le_grpI_L32_C2 : grpI_L30_1 ≤ grpI_L32_C2 :=
  imprimitiveReflGroup_mono (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp)
    (Set.Subset.refl _)

theorem grpI_L32_C2_le_grpI_II : grpI_L32_C2 ≤ grpI_II := by
  rw [grpI_L32_C2, imprimitiveReflGroup_def, Subgroup.closure_le]
  have hmi : swapRefl Quaternion.unitI ∈ grpI_II :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hmh : swapRefl hurwitzGen ∈ grpI_II :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hmi1 : swapRefl icosGen1 ∈ grpI_II :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  rintro g (⟨b, hb, rfl⟩ | ⟨_, hh, _⟩)
  · rcases hb with rfl | rfl | rfl | rfl
    · exact swapRefl_mem_imprimitiveReflGroup (by simp)
    · exact hmh
    · exact hmi1
    · have hw := mul_mem (mul_mem hmi hmh) hmi1
      have hword := mul_mem (pow_mem hw 4) hmi
      let u : unitary ℍ[ℝ] :=
        (Quaternion.unitI * star hurwitzGen) * (icosGen1 * star Quaternion.unitI) *
          (hurwitzGen * star icosGen1)
      let v : unitary ℍ[ℝ] :=
        (star Quaternion.unitI * hurwitzGen) * (star icosGen1 * Quaternion.unitI) *
          (star hurwitzGen * icosGen1)
      have hdecomp : (swapRefl Quaternion.unitI * swapRefl hurwitzGen * swapRefl icosGen1) ^ 4 *
          swapRefl Quaternion.unitI = diag2 (u * u) (v * v) * swapRefl Quaternion.unitI := by
        have hp4 : ∀ x : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ,
            x ^ 4 * swapRefl Quaternion.unitI = (x * x) * (x * x) * swapRefl Quaternion.unitI := by
          intro x; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        rw [hp4]
        have h3 : (swapRefl Quaternion.unitI * swapRefl hurwitzGen * swapRefl icosGen1) *
            (swapRefl Quaternion.unitI * swapRefl hurwitzGen * swapRefl icosGen1) =
            diag2 u v := by
          calc (swapRefl Quaternion.unitI * swapRefl hurwitzGen * swapRefl icosGen1) *
                (swapRefl Quaternion.unitI * swapRefl hurwitzGen * swapRefl icosGen1)
              = (swapRefl Quaternion.unitI * swapRefl hurwitzGen) *
                  (swapRefl icosGen1 * swapRefl Quaternion.unitI) *
                  (swapRefl hurwitzGen * swapRefl icosGen1) := by simp only [mul_assoc]
            _ = diag2 u v := by
                simp only [swapRefl_mul_swapRefl, diag2_mul_diag2, u, v]
        rw [h3, diag2_mul_diag2]
      have hu_val : (u : ℍ[ℝ]) = ⟨sigmaReal / 2, 0, 1 / 2, -tauReal / 2⟩ := by
        dsimp only [u]
        rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
          Submonoid.coe_mul, Unitary.coe_star, Unitary.coe_star, Unitary.coe_star]
        ext <;> simp only [coe_icosGen1, coe_hurwitzGen, Quaternion.coe_unitI,
          tauReal, sigmaReal, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star] <;> ring_nf <;> simp only [sq_sqrt5_real] <;> ring
      have hv_eq_u : v = u := by
        apply Subtype.ext; rw [hu_val]
        dsimp only [v]
        rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
          Submonoid.coe_mul, Unitary.coe_star, Unitary.coe_star, Unitary.coe_star]
        ext <;> (simp only [coe_icosGen1, coe_hurwitzGen, Quaternion.coe_unitI,
          tauReal, sigmaReal, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star]; ring_nf; simp only [sq_sqrt5_real]; ring)
      have hu2 : ((u * u : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          ⟨-tauReal / 2, 0, sigmaReal / 2, 1 / 2⟩ := by
        rw [Submonoid.coe_mul, hu_val]
        ext <;> simp only [tauReal, sigmaReal, Quaternion.re_mul, Quaternion.imI_mul,
          Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring_nf; simp only [sq_sqrt5_real]; ring
      have hfin : u * u * Quaternion.unitI = icosGen3 := by
        apply Subtype.ext
        rw [Submonoid.coe_mul, hu2, coe_icosGen3]
        ext <;> simp only [Quaternion.coe_unitI, tauReal, sigmaReal, Quaternion.re_mul,
          Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
      have hfin_star : ((u * u : unitary ℍ[ℝ]) : ℍ[ℝ]) * star (Quaternion.unitI : ℍ[ℝ]) =
          star (icosGen3 : ℍ[ℝ]) := by
        rw [hu2, coe_icosGen3]
        ext <;> simp only [Quaternion.coe_unitI, tauReal, sigmaReal, Quaternion.re_mul,
          Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
          Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> ring
      rw [hdecomp, hv_eq_u, diag2_mul_swapRefl _ _ _ (by
        rw [← Submonoid.coe_mul, hfin]; exact hfin_star), hfin] at hword
      exact hword
  · exact False.elim hh

theorem grpI_L20_1_le_grpI_L20_C2 : grpI_L20_1 ≤ grpI_L20_C2 :=
  imprimitiveReflGroup_mono (Set.Subset.refl _) (Set.empty_subset _)

theorem grpI_L20_C2_le_grpI_II : grpI_L20_C2 ≤ grpI_II := by
  rw [grpI_L20_C2, imprimitiveReflGroup_def, Subgroup.closure_le]
  have hm1 : swapRefl (1 : unitary ℍ[ℝ]) ∈ grpI_II :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hmi : swapRefl Quaternion.unitI ∈ grpI_II :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hmh : swapRefl hurwitzGen ∈ grpI_II :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hmi1 : swapRefl icosGen1 ∈ grpI_II :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  rintro g (⟨b, hb, rfl⟩ | ⟨h, hh, rfl⟩)
  · rcases hb with rfl | rfl | rfl | rfl
    · exact hm1
    · exact hmi
    · exact hmh
    · have hc1 := mul_mem (mul_mem hmi1 hm1) hmi1
      have hc2 := mul_mem (mul_mem hm1 hc1) hm1
      have hc3 := mul_mem (mul_mem hmh hc2) hmh
      have hc4 := mul_mem (mul_mem hmi hc3) hmi
      have hc5 := mul_mem (mul_mem hm1 hc4) hm1
      have hc6 := mul_mem (mul_mem hmi1 hc5) hmi1
      have hc7 := mul_mem (mul_mem hmi hc6) hmi
      simp only [swapRefl_conj_swapRefl_self] at hc7
      have hq1 : ((icosGen1 * (1 : unitary ℍ[ℝ])⁻¹ * icosGen1 : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          ⟨-sigmaReal / 2, -1 / 2, -tauReal / 2, 0⟩ := by
        rw [inv_one, mul_one, Submonoid.coe_mul]
        ext <;> simp only [coe_icosGen1, tauReal, sigmaReal, Quaternion.re_mul,
          Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring_nf
        simp only [sq_sqrt5_real]; ring
      have hq2 : (((1 : unitary ℍ[ℝ]) *
          (icosGen1 * 1⁻¹ * icosGen1)⁻¹ * 1 : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          ⟨-sigmaReal / 2, 1 / 2, tauReal / 2, 0⟩ := by
        rw [one_mul, mul_one, ← Unitary.star_eq_inv, Unitary.coe_star, hq1]
        ext <;> simp <;> ring
      have hq3 : ((hurwitzGen * ((1 : unitary ℍ[ℝ]) *
          (icosGen1 * 1⁻¹ * icosGen1)⁻¹ * 1)⁻¹ * hurwitzGen : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          ⟨1 / 2, -sigmaReal / 2, 0, tauReal / 2⟩ := by
        rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, hq2]
        ext <;> simp only [coe_hurwitzGen, tauReal, sigmaReal, Quaternion.re_mul,
          Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
          Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> ring
      have hq4 : ((Quaternion.unitI * (hurwitzGen * ((1 : unitary ℍ[ℝ]) *
          (icosGen1 * 1⁻¹ * icosGen1)⁻¹ * 1)⁻¹ * hurwitzGen)⁻¹ *
          Quaternion.unitI : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          ⟨-1 / 2, -sigmaReal / 2, 0, -tauReal / 2⟩ := by
        rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, hq3]
        ext <;> simp only [Quaternion.coe_unitI, tauReal, sigmaReal, Quaternion.re_mul,
          Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
          Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;> ring
      have hq5 : (((1 : unitary ℍ[ℝ]) * (Quaternion.unitI * (hurwitzGen * ((1 : unitary ℍ[ℝ]) *
          (icosGen1 * 1⁻¹ * icosGen1)⁻¹ * 1)⁻¹ * hurwitzGen)⁻¹ *
          Quaternion.unitI)⁻¹ * 1 : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          ⟨-1 / 2, sigmaReal / 2, 0, tauReal / 2⟩ := by
        rw [one_mul, mul_one, ← Unitary.star_eq_inv, Unitary.coe_star, hq4]
        ext <;> simp <;> ring
      have hq6 : ((icosGen1 * ((1 : unitary ℍ[ℝ]) * (Quaternion.unitI * (hurwitzGen *
          ((1 : unitary ℍ[ℝ]) * (icosGen1 * 1⁻¹ * icosGen1)⁻¹ * 1)⁻¹ * hurwitzGen)⁻¹ *
          Quaternion.unitI)⁻¹ * 1)⁻¹ * icosGen1 : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          ⟨0, 1 / 2, -sigmaReal / 2, -tauReal / 2⟩ := by
        rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, hq5]
        ext <;> simp only [coe_icosGen1, tauReal, sigmaReal, Quaternion.re_mul,
          Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
          Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
          ring_nf <;> simp only [sq_sqrt5_real, pow3_sqrt5_real] <;> ring
      have hq7 : Quaternion.unitI * (icosGen1 * ((1 : unitary ℍ[ℝ]) * (Quaternion.unitI *
          (hurwitzGen * ((1 : unitary ℍ[ℝ]) * (icosGen1 * 1⁻¹ * icosGen1)⁻¹ * 1)⁻¹ *
          hurwitzGen)⁻¹ * Quaternion.unitI)⁻¹ * 1)⁻¹ * icosGen1)⁻¹ *
          Quaternion.unitI = icosGen2 := by
        apply Subtype.ext
        rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, hq6]
        ext <;> simp only [coe_icosGen2, Quaternion.coe_unitI, tauReal, sigmaReal,
          Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
          Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star] <;> ring
      rwa [hq7] at hc7
  · simp only [Set.mem_singleton_iff] at hh; subst hh
    have hp := mul_mem (mul_mem hm1 hmi) (mul_mem hmh hmi1)
    have hq := mul_mem (mul_mem hm1 hmi) (mul_mem hmi1 hmh)
    have hword := mul_mem (pow_mem hp 4) hq
    let u₁ : unitary ℍ[ℝ] :=
      ((1 : unitary ℍ[ℝ]) * star Quaternion.unitI) * (hurwitzGen * star icosGen1)
    let v₁ : unitary ℍ[ℝ] :=
      (star (1 : unitary ℍ[ℝ]) * Quaternion.unitI) * (star hurwitzGen * icosGen1)
    let u₂ : unitary ℍ[ℝ] :=
      ((1 : unitary ℍ[ℝ]) * star Quaternion.unitI) * (icosGen1 * star hurwitzGen)
    let v₂ : unitary ℍ[ℝ] :=
      (star (1 : unitary ℍ[ℝ]) * Quaternion.unitI) * (star icosGen1 * hurwitzGen)
    have hdecomp : (swapRefl 1 * swapRefl Quaternion.unitI *
        (swapRefl hurwitzGen * swapRefl icosGen1)) ^ 4 *
        (swapRefl 1 * swapRefl Quaternion.unitI *
          (swapRefl icosGen1 * swapRefl hurwitzGen)) =
        diag2 ((u₁ * u₁) * (u₁ * u₁) * u₂) ((v₁ * v₁) * (v₁ * v₁) * v₂) := by
      have hp4 : ∀ x : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ,
          x ^ 4 = (x * x) * (x * x) := by
        intro x; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [hp4]
      simp only [swapRefl_mul_swapRefl, diag2_mul_diag2, u₁, v₁, u₂, v₂]
    have hu1 : (u₁ : ℍ[ℝ]) = ⟨-sigmaReal / 2, 0, 1 / 2, -tauReal / 2⟩ := by
      dsimp only [u₁]
      rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, OneMemClass.coe_one,
        Unitary.coe_star, Unitary.coe_star]
      ext <;> simp only [coe_icosGen1, coe_hurwitzGen, Quaternion.coe_unitI, tauReal, sigmaReal,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        one_mul] <;> ring
    have hv1 : (v₁ : ℍ[ℝ]) = ⟨tauReal / 2, 0, -sigmaReal / 2, -1 / 2⟩ := by
      dsimp only [v₁]
      rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star,
        Unitary.coe_star, OneMemClass.coe_one]
      ext <;> simp only [coe_icosGen1, coe_hurwitzGen, Quaternion.coe_unitI, tauReal, sigmaReal,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        star_one, one_mul] <;> ring
    have hu1_sq : ((u₁ * u₁ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        ⟨-tauReal / 2, 0, -sigmaReal / 2, -1 / 2⟩ := by
      rw [Submonoid.coe_mul, hu1]
      ext <;> simp only [tauReal, sigmaReal, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring_nf; simp only [sq_sqrt5_real]; ring
    have hv1_sq : ((v₁ * v₁ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        ⟨-sigmaReal / 2, 0, 1 / 2, -tauReal / 2⟩ := by
      rw [Submonoid.coe_mul, hv1]
      ext <;> simp only [tauReal, sigmaReal, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring_nf; simp only [sq_sqrt5_real]; ring
    have hu2 : (u₂ : ℍ[ℝ]) = ⟨sigmaReal / 2, 0, -1 / 2, tauReal / 2⟩ := by
      dsimp only [u₂]
      rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, OneMemClass.coe_one,
        Unitary.coe_star, Unitary.coe_star]
      ext <;> simp only [coe_icosGen1, coe_hurwitzGen, Quaternion.coe_unitI, tauReal, sigmaReal,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        one_mul] <;> ring
    have hv2 : (v₂ : ℍ[ℝ]) = ⟨-tauReal / 2, 0, sigmaReal / 2, 1 / 2⟩ := by
      dsimp only [v₂]
      rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star,
        Unitary.coe_star, OneMemClass.coe_one]
      ext <;> simp only [coe_icosGen1, coe_hurwitzGen, Quaternion.coe_unitI, tauReal, sigmaReal,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        star_one, one_mul] <;> ring
    have hu_fin : (u₁ * u₁) * (u₁ * u₁) * u₂ = -1 := by
      apply Subtype.ext
      rw [Submonoid.coe_mul, Submonoid.coe_mul, hu1_sq, hu2]
      ext <;> simp only [Unitary.coe_neg, OneMemClass.coe_one, tauReal, sigmaReal,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
        Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] <;>
        ring_nf <;> simp only [sq_sqrt5_real, pow3_sqrt5_real] <;> ring
    have hv_fin : (v₁ * v₁) * (v₁ * v₁) * v₂ = 1 := by
      apply Subtype.ext
      rw [Submonoid.coe_mul, Submonoid.coe_mul, hv1_sq, hv2]
      ext <;> simp only [OneMemClass.coe_one, tauReal, sigmaReal,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] <;>
        ring_nf <;> simp only [sq_sqrt5_real, pow3_sqrt5_real] <;> ring
    rw [hdecomp, hu_fin, hv_fin, diag2_eq_diagRefl] at hword
    exact hword

theorem grpT_L12_1_le_grpO_L14_1 : grpT_L12_1 ≤ grpO_L14_1 :=
  imprimitiveReflGroup_mono (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp)
    (Set.Subset.refl _)

theorem grpT_L12_1_le_grpO_L18_1 : grpT_L12_1 ≤ grpO_L18_1 := by
  rw [grpT_L12_1, imprimitiveReflGroup_def, Subgroup.closure_le]
  have hm1 : swapRefl (1 : unitary ℍ[ℝ]) ∈ grpO_L18_1 :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  have hmo1 : swapRefl octGen1 ∈ grpO_L18_1 :=
    swapRefl_mem_imprimitiveReflGroup (by simp)
  rintro g (⟨b, hb, rfl⟩ | ⟨_, hh, _⟩)
  · rcases hb with rfl | rfl | rfl
    · exact hm1
    · have hprod := mul_mem (mul_mem hmo1 hm1) hmo1
      rw [swapRefl_conj_swapRefl_self] at hprod
      have heq : octGen1 * (1 : unitary ℍ[ℝ])⁻¹ * octGen1 = Quaternion.unitI := by
        apply Subtype.ext; rw [inv_one, mul_one, Submonoid.coe_mul]
        ext <;> simp [octGen1]; nlinarith [sq_sqrt2_real]
      rwa [heq] at hprod
    · exact swapRefl_mem_imprimitiveReflGroup (by simp)
  · exact False.elim hh

theorem grpT_L12_1_le_grpI_L20_1 : grpT_L12_1 ≤ grpI_L20_1 :=
  imprimitiveReflGroup_mono (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp)
    (Set.Subset.refl _)

end Inclusions

end Papers.arxiv_2601_17075
end
