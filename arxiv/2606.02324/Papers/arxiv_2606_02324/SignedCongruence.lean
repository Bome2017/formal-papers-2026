module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Cao Minh, Nguyen Vu Hoang Minh, Dung
   Nguyen, Tung T. Nguyen, Nguyen Duy Tan, Duong Tran, "Cyclotomic factors of rational necklace
   functions", arXiv:2606.02324 (v1), https://arxiv.org/abs/2606.02324. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2606_02324.SignedMahler

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Signed Modular Reductions, Congruence Criteria, and Symmetry Theorems

This module formalizes the second part of Section 3 of `arXiv:2606.02324v1` (lines 961–1167):

1. **Signed modular reduction homomorphism (Proposition 3.4)**: `signedModMonoidHom` and
   `signedModHom` ($\theta_d : R^\pm \to \mathbb{Z}[(\mathbb{Z}/d\mathbb{Z})^\circ]$) for
   $d = 2 d_0$ with $d_0$ even.
2. **Signed cyclotomic criteria (Proposition 3.5 & Theorem 3.6)**:
   `isCyclotomicFactor_of_signedModHom_eq_zero` and
   `isCyclotomicFactor_of_exists_signedMahlerAnnihilator`.
3. **Example 3.7**: explicit signed-Mahler detection of $\Phi_{24} \mid M_{35}(x / (1 + x^2))$ and
   proof that $\phi_{24}(\psi_{35}) \notin \langle \phi_{24}([1] - [-1]) \rangle$ in the ordinary
   Mahler algebra.
4. **Odd and even symmetry criteria (Lemmas 3.8–3.9 + minus counterparts, Theorems 3.10–3.11)**:
   coefficient characterization, support-controlled lifting, and cyclotomic factor theorems for
   $[(1, 1)] \pm [(-1, 1)]$.

## Main declarations

- `Papers.«arxiv-2606.02324».signedModMonoidHom`, `Papers.«arxiv-2606.02324».signedModHom`,
  `Papers.«arxiv-2606.02324».coeff_signedModHom`
- `Papers.«arxiv-2606.02324».zetaComplex_pow_half`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_of_signedModHom_eq_zero`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_of_exists_signedMahlerAnnihilator`
- `Papers.«arxiv-2606.02324».example37_symmetries`,
  `Papers.«arxiv-2606.02324».example37_signedModHom_eq`,
  `Papers.«arxiv-2606.02324».example37_isCyclotomicFactor_24`,
  `Papers.«arxiv-2606.02324».example37_mahlerModHom_notMem_invSymmetryMinus`
- `Papers.«arxiv-2606.02324».signedModHom_mem_signedSymmetryPlus_iff`,
  `Papers.«arxiv-2606.02324».signedModHom_mem_signedSymmetryMinus_iff`,
  `Papers.«arxiv-2606.02324».exists_signedSymmetryPlus_lift`,
  `Papers.«arxiv-2606.02324».exists_signedSymmetryMinus_lift`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_of_signedSymmetryPlus`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_of_signedSymmetryMinus`

## Source correspondence

- `REU2025_arxiv.tex` (`arXiv:2606.02324v1`):
  - Proposition 3.4 (lines 962–986): `signedModMonoidHom`, `signedModHom`.
  - Proposition 3.5 (`\label{prop:0mod-rational_signed}`, lines 988–1028): `zetaComplex_pow_half`,
    `signedPow_zetaComplex_eq_pow_signedModMonoidHom`,
    `isCyclotomicFactor_of_signedModHom_eq_zero`.
  - Theorem 3.6 (`\label{thm:mahler-congruence_signed}`, lines 1033–1040):
    `isCyclotomicFactor_of_exists_signedMahlerAnnihilator`.
  - Example 3.7 (lines 1046–1080): `example37_symmetries`, `example37_signedModHom_eq`,
    `example37_isCyclotomicFactor_24`, `example37_mahlerModHom_notMem_invSymmetryMinus`.
  - Lemmas 3.8 & 3.9 + minus counterparts (lines 1083–1144):
    `signedModHom_mem_signedSymmetryPlus_iff`, `signedModHom_mem_signedSymmetryMinus_iff`,
    `exists_signedSymmetryPlus_lift`, `exists_signedSymmetryMinus_lift`.
  - Theorems 3.10 & 3.11 (`\label{thm:mahler-congruence_signed_01}`, `_02`, lines 1146–1166):
    `isCyclotomicFactor_of_signedSymmetryPlus`, `isCyclotomicFactor_of_signedSymmetryMinus`.
-/

public section

namespace Papers.arxiv_2606_02324

open Polynomial
open scoped ArithmeticFunction.Moebius nonZeroDivisors

private lemma coeff_single_ite {G : Type*} [DecidableEq G] (a b : G) (c : ℤ) :
    (MonoidAlgebra.single a c).coeff b = if a = b then c else 0 := by
  change (Finsupp.single a c) b = _
  by_cases h : a = b
  · rw [ite_eq_left h, h, Finsupp.single_eq_same]
  · rw [ite_eq_right h, Finsupp.single_eq_of_ne (Ne.symm h)]

/-! ### Proposition 3.4, Proposition 3.5, and Theorem 3.6 -/

/-- For even $d_0$ and $d = 2 d_0$, the map
$\theta_d : \{\pm 1\} \times \mathbb{Z}^{\mathrm{odd}} \to (\mathbb{Z}/d\mathbb{Z})^\circ$
sending $(1, m) \mapsto \overline{m}$ and $(-1, m) \mapsto \overline{d_0 + m}$ as a monoid
homomorphism. -/
def signedModMonoidHom (d₀ d : ℕ) (hd₀ : Even d₀) (hd : d = 2 * d₀) :
    ℤˣ × oddIntSubmonoid →* ZMod d where
  toFun g :=
    if g.1 = 1 then ((g.2 : ℤ) : ZMod d) else (d₀ : ZMod d) + ((g.2 : ℤ) : ZMod d)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have hd_zero : (2 : ZMod d) * (d₀ : ZMod d) = 0 := by
      have h : ((2 * d₀ : ℕ) : ZMod d) = 0 := by rw [← hd]; simp
      simpa [Nat.cast_mul] using h
    have hd₀_sq : (d₀ : ZMod d) * (d₀ : ZMod d) = 0 := by
      obtain ⟨k, hk⟩ := hd₀
      have h : (d₀ : ZMod d) * (d₀ : ZMod d) = (k : ZMod d) * ((2 : ZMod d) * (d₀ : ZMod d)) := by
        rw [hk]; push_cast; ring
      rw [h, hd_zero, mul_zero]
    have hd₀_odd : ∀ m : oddIntSubmonoid, (d₀ : ZMod d) * ((m : ℤ) : ZMod d) = (d₀ : ZMod d) := by
      intro m
      obtain ⟨k, hk⟩ := oddIntSubmonoid_coe_odd m
      have h : (d₀ : ZMod d) * ((m : ℤ) : ZMod d) =
          (k : ZMod d) * ((2 : ZMod d) * (d₀ : ZMod d)) + (d₀ : ZMod d) := by
        rw [hk]; push_cast; ring
      rw [h, hd_zero, mul_zero, zero_add]
    rcases Int.units_eq_one_or g₁.1 with h₁ | h₁ <;>
      rcases Int.units_eq_one_or g₂.1 with h₂ | h₂
    · simp [h₁, h₂]
    · simp only [Prod.fst_mul, Prod.snd_mul, Submonoid.coe_mul, Int.cast_mul, h₁, h₂, one_mul,
        show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte]
      rw [mul_add, mul_comm ((g₁.2 : ℤ) : ZMod d) (d₀ : ZMod d), hd₀_odd g₁.2]
    · simp only [Prod.fst_mul, Prod.snd_mul, Submonoid.coe_mul, Int.cast_mul, h₁, h₂, mul_one,
        show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte]
      rw [add_mul, hd₀_odd g₂.2]
    · simp only [Prod.fst_mul, Prod.snd_mul, Submonoid.coe_mul, Int.cast_mul, h₁, h₂, neg_mul_neg,
        one_mul, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte]
      have hsum : (d₀ : ZMod d) * ((g₁.2 : ℤ) : ZMod d) + (d₀ : ZMod d) * ((g₂.2 : ℤ) : ZMod d) =
          0 := by
        rw [hd₀_odd g₁.2, hd₀_odd g₂.2]; simpa [two_mul] using hd_zero
      linear_combination -hd₀_sq - hsum

theorem signedModMonoidHom_apply (d₀ d : ℕ) (hd₀ : Even d₀) (hd : d = 2 * d₀)
    (g : ℤˣ × oddIntSubmonoid) :
    signedModMonoidHom d₀ d hd₀ hd g =
      if g.1 = 1 then ((g.2 : ℤ) : ZMod d) else (d₀ : ZMod d) + ((g.2 : ℤ) : ZMod d) := by
  rfl

@[simp, grind =]
theorem signedModMonoidHom_one_fst (d₀ d : ℕ) (hd₀ : Even d₀) (hd : d = 2 * d₀)
    (m : oddIntSubmonoid) :
    signedModMonoidHom d₀ d hd₀ hd (1, m) = ((m : ℤ) : ZMod d) := by
  simp [signedModMonoidHom]

@[simp, grind =]
theorem signedModMonoidHom_negOne_fst (d₀ d : ℕ) (hd₀ : Even d₀) (hd : d = 2 * d₀)
    (m : oddIntSubmonoid) :
    signedModMonoidHom d₀ d hd₀ hd (-1, m) = (d₀ : ZMod d) + ((m : ℤ) : ZMod d) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp [signedModMonoidHom, hne]

theorem signedModMonoidHom_flipSign (d₀ d : ℕ) (hd₀ : Even d₀) (hd : d = 2 * d₀)
    (g : ℤˣ × oddIntSubmonoid) :
    signedModMonoidHom d₀ d hd₀ hd (flipSign g) =
      signedModMonoidHom d₀ d hd₀ hd g + (d₀ : ZMod d) := by
  have h2d₀ : (d₀ : ZMod d) + (d₀ : ZMod d) = 0 := by
    have h : ((2 * d₀ : ℕ) : ZMod d) = 0 := by rw [← hd]; simp
    simpa [two_mul] using h
  rcases g with ⟨ε, m⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [flipSign_def, add_comm]
  · simp only [flipSign_def, neg_neg, signedModMonoidHom_one_fst, signedModMonoidHom_negOne_fst]
    linear_combination -h2d₀

/-- Ring-level signed modular reduction $\theta_d : R^\pm \to
\mathbb{Z}[(\mathbb{Z}/d\mathbb{Z})^\circ]$ induced by `signedModMonoidHom`. -/
noncomputable def signedModHom (d₀ d : ℕ) (hd₀ : Even d₀) (hd : d = 2 * d₀) :
    MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid) →+* MonoidAlgebra ℤ (ZMod d) :=
  MonoidAlgebra.mapDomainRingHom ℤ (signedModMonoidHom d₀ d hd₀ hd)

theorem signedModHom_def (d₀ d : ℕ) (hd₀ : Even d₀) (hd : d = 2 * d₀) :
    signedModHom d₀ d hd₀ hd =
      MonoidAlgebra.mapDomainRingHom ℤ (signedModMonoidHom d₀ d hd₀ hd) := by
  rfl

@[simp, grind =]
theorem signedModHom_single (d₀ d : ℕ) (hd₀ : Even d₀) (hd : d = 2 * d₀)
    (g : ℤˣ × oddIntSubmonoid) (c : ℤ) :
    signedModHom d₀ d hd₀ hd (MonoidAlgebra.single g c) =
      MonoidAlgebra.single (signedModMonoidHom d₀ d hd₀ hd g) c := by
  simp [signedModHom]

/-- Coefficient of a residue class $r \in \mathbb{Z}/d\mathbb{Z}$ in $\theta_d(\alpha)$ as the
fiber sum over $g \in \mathrm{Supp}(\alpha)$ with $\theta_d(g) = r$. -/
theorem coeff_signedModHom (d₀ d : ℕ) (hd₀ : Even d₀) (hd : d = 2 * d₀)
    (α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)) (r : ZMod d) :
    (signedModHom d₀ d hd₀ hd α).coeff r =
      ∑ g ∈ α.coeff.support.filter (fun g ↦ signedModMonoidHom d₀ d hd₀ hd g = r), α.coeff g := by
  classical
  conv_lhs => rw [monoidAlgebra_eq_sum_support α]
  rw [map_sum, coeff_finset_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [signedModHom_single, coeff_single_ite]

/-- For $d = 2 d_0$ with $d_0 > 0$, $\zeta_d^{d_0} = -1$. -/
theorem zetaComplex_pow_half {d₀ d : ℕ} (hd₀ : 0 < d₀) (hd : d = 2 * d₀) :
    (zetaComplex d) ^ d₀ = -1 := by
  have hd_pos : 0 < d := by omega
  have hζ : IsPrimitiveRoot (zetaComplex d) d := isPrimitiveRoot_zetaComplex hd_pos
  have hsq : ((zetaComplex d) ^ d₀) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hd, hζ.pow_eq_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    have hle : d ≤ d₀ := Nat.le_of_dvd hd₀ (hζ.dvd_of_pow_eq_one d₀ h1)
    omega
  · exact hm1

private lemma zetaComplex_zpow_eq_pow_zmodVal {d : ℕ} (hd : 0 < d) (k : ℤ) :
    (zetaComplex d) ^ k = (zetaComplex d) ^ ((k : ZMod d).val) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hζ : IsPrimitiveRoot (zetaComplex d) d := isPrimitiveRoot_zetaComplex hd
  have hmod : (((k : ZMod d).val : ℕ) : ZMod d) = (k : ZMod d) := ZMod.natCast_zmod_val (k : ZMod d)
  obtain ⟨q, hq⟩ : (d : ℤ) ∣ k - ((k : ZMod d).val : ℤ) := by
    have hsub : ((k - ((k : ZMod d).val : ℤ) : ℤ) : ZMod d) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, hmod, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
  have hk : k = ((k : ZMod d).val : ℤ) + (d : ℤ) * q := by linarith
  conv_lhs => rw [hk]
  rw [zpow_add₀ (zetaComplex_ne_zero d), zpow_mul, zpow_natCast, zpow_natCast,
    hζ.pow_eq_one, one_zpow, mul_one]

/-- Identity $\zeta_d^{(\varepsilon, m)} = \zeta_d^{\theta_d(\varepsilon, m)}$ for
$d = 2 d_0$ with $d_0 > 0$ even. -/
theorem signedPow_zetaComplex_eq_pow_signedModMonoidHom {d₀ d : ℕ}
    (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀) (hd : d = 2 * d₀) (g : ℤˣ × oddIntSubmonoid) :
    signedPow (zetaComplex d) g =
      (zetaComplex d) ^ (signedModMonoidHom d₀ d hd₀_even hd g).val := by
  have hd_pos : 0 < d := by omega
  rcases g with ⟨ε, m⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [signedPow_def, Units.val_one, one_zsmul, signedModMonoidHom_one_fst]
    exact zetaComplex_zpow_eq_pow_zmodVal hd_pos (m : ℤ)
  · simp only [signedPow_def, Units.val_neg, Units.val_one, neg_smul, one_zsmul,
      signedModMonoidHom_negOne_fst]
    have hcast : (d₀ : ZMod d) + ((m : ℤ) : ZMod d) =
        (Int.cast ((d₀ : ℤ) + (m : ℤ)) : ZMod d) := by
      rw [Int.cast_add, Int.cast_natCast]
    rw [hcast, ← zetaComplex_zpow_eq_pow_zmodVal hd_pos ((d₀ : ℤ) + (m : ℤ)),
      zpow_add₀ (zetaComplex_ne_zero d), zpow_natCast, zetaComplex_pow_half hd₀_pos hd, neg_one_mul]

/-- For $d = 2 d_0$ with $d_0 > 0$ even, if $\theta_d(\alpha) = 0$ and $f$ is defined at
$\zeta_d^{(\varepsilon, m)}$ for every $(\varepsilon, m) \in \mathrm{Supp}(\alpha)$, then $\Phi_d$
is a factor of $\alpha f$. -/
theorem isCyclotomicFactor_of_signedModHom_eq_zero {d₀ d : ℕ}
    (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀) (hd : d = 2 * d₀)
    {f : RatFunc ℚ} {α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)}
    (hθ : signedModHom d₀ d hd₀_even hd α = 0)
    (hf : ∀ g ∈ α.coeff.support, isDefinedAt f (signedPow (zetaComplex d) g)) :
    isCyclotomicFactor d (signedMahlerAction α f) := by
  have hd_pos : 0 < d := by omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  rw [isCyclotomicFactor_iff_eval_zetaComplex hd_pos]
  refine ⟨isDefinedAt_signedMahlerAction_of_ne_zero (zetaComplex_ne_zero d) hf, ?_⟩
  rw [evalComplex_signedMahlerAction_of_ne_zero (zetaComplex_ne_zero d) hf]
  have hcongr : ∑ g ∈ α.coeff.support, α.coeff g • evalComplex f (signedPow (zetaComplex d) g) =
      ∑ g ∈ α.coeff.support,
        α.coeff g • evalComplex f ((zetaComplex d) ^ (signedModMonoidHom d₀ d hd₀_even hd g).val) :=
    Finset.sum_congr rfl fun g _ ↦ by
      rw [signedPow_zetaComplex_eq_pow_signedModMonoidHom hd₀_pos hd₀_even hd g]
  rw [hcongr, ← Finset.sum_fiberwise_of_maps_to
    (g := signedModMonoidHom d₀ d hd₀_even hd) (t := (Finset.univ : Finset (ZMod d)))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hfib : ∑ g ∈ α.coeff.support.filter (fun g ↦ signedModMonoidHom d₀ d hd₀_even hd g = r),
      α.coeff g • evalComplex f ((zetaComplex d) ^ (signedModMonoidHom d₀ d hd₀_even hd g).val) =
      (∑ g ∈ α.coeff.support.filter (fun g ↦ signedModMonoidHom d₀ d hd₀_even hd g = r),
        α.coeff g) • evalComplex f ((zetaComplex d) ^ r.val) := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
  rw [hfib, ← coeff_signedModHom d₀ d hd₀_even hd α r, hθ]
  simp

/-- For $d = 2 d_0$ with $d_0 > 0$ even, if there exists $\beta \in \mathrm{Ann}_{R^\pm}(f)$ with
$\theta_d(\alpha) = \theta_d(\beta)$ such that $f$ is defined at $\zeta_d^{(\varepsilon, m)}$ for
every $(\varepsilon, m) \in \mathrm{Supp}(\alpha) \cup \mathrm{Supp}(\beta)$, then $\Phi_d$ is a
factor of $\alpha f$. -/
theorem isCyclotomicFactor_of_exists_signedMahlerAnnihilator {d₀ d : ℕ}
    (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀) (hd : d = 2 * d₀)
    {f : RatFunc ℚ} {α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)}
    (hβ : ∃ β ∈ signedMahlerAnnihilator f,
      signedModHom d₀ d hd₀_even hd α = signedModHom d₀ d hd₀_even hd β ∧
        ∀ g ∈ α.coeff.support ∪ β.coeff.support, isDefinedAt f (signedPow (zetaComplex d) g)) :
    isCyclotomicFactor d (signedMahlerAction α f) := by
  classical
  obtain ⟨β, hβ_ann, hθ, hdef⟩ := hβ
  have hact : signedMahlerAction α f = signedMahlerAction (α - β) f := by
    rw [map_sub, LinearMap.sub_apply, mem_signedMahlerAnnihilator_iff.mp hβ_ann, sub_zero]
  rw [hact]
  apply isCyclotomicFactor_of_signedModHom_eq_zero hd₀_pos hd₀_even hd
  · rw [map_sub, hθ, sub_self]
  · intro g hg
    apply hdef g
    rw [Finset.mem_union]
    rw [Finsupp.mem_support_iff] at hg
    by_contra hnot
    push Not at hnot
    have hα0 : α.coeff g = 0 := Finsupp.notMem_support_iff.mp hnot.1
    have hβ0 : β.coeff g = 0 := Finsupp.notMem_support_iff.mp hnot.2
    exact hg (by change α.coeff g - β.coeff g = 0; rw [hα0, hβ0, sub_self])

/-! ### Example 3.7 -/

private def odd5 : oddIntSubmonoid := mkOddInt 5 (by decide)
private def odd7 : oddIntSubmonoid := mkOddInt 7 (by decide)
private def odd35 : oddIntSubmonoid := mkOddInt 35 (by decide)

private lemma example37_inv_symmetry :
    MonoidAlgebra.single (1, 1) 1 - MonoidAlgebra.single (1, negOneOddInt) 1 ∈
      signedMahlerAnnihilator ((RatFunc.X : RatFunc ℚ) / (1 + RatFunc.X ^ 2)) := by
  rw [mem_signedMahlerAnnihilator_iff, map_sub, LinearMap.sub_apply, signedMahlerAction_single,
    signedMahlerAction_single, one_zsmul, one_zsmul]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hX2 : (RatFunc.X : RatFunc ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have h1 : signedSubst (1, 1) ((RatFunc.X : RatFunc ℚ) / (1 + RatFunc.X ^ 2)) =
      RatFunc.X / (1 + RatFunc.X ^ 2) := by
    change signedSubst 1 _ = _; simp
  have h2 : signedSubst (1, negOneOddInt) ((RatFunc.X : RatFunc ℚ) / (1 + RatFunc.X ^ 2)) =
      RatFunc.X / (1 + RatFunc.X ^ 2) := by
    rw [map_div₀, map_add, map_one, map_pow, signedSubst_X, coe_negOneOddInt]
    simp only [Units.val_one, one_zsmul, zpow_neg_one]
    rw [← mul_div_mul_right _ _ hX2]
    have hnum : (RatFunc.X : RatFunc ℚ)⁻¹ * RatFunc.X ^ 2 = RatFunc.X := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hX, one_mul]
    have hden : (1 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 2) * RatFunc.X ^ 2 = 1 + RatFunc.X ^ 2 := by
      rw [add_mul, one_mul, inv_pow, inv_mul_cancel₀ hX2, add_comm]
    rw [hnum, hden]
  rw [h1, h2, sub_self]

/-- For $f(x) = x / (1 + x^2)$, the elements $[(1, 1)] - [(1, -1)]$, $[(1, 1)] + [(-1, 1)]$, and
$\beta = [(1, 1)] + [(-1, -1)] - [(1, 5)] - [(-1, -5)]$ all belong to
$\mathrm{Ann}_{R^\pm}(f)$. -/
theorem example37_symmetries :
    let f : RatFunc ℚ := RatFunc.X / (1 + RatFunc.X ^ 2)
    let β : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid) :=
      MonoidAlgebra.single (1, 1) 1 + MonoidAlgebra.single (-1, negOneOddInt) 1 -
        MonoidAlgebra.single (1, mkOddInt 5 (by decide)) 1 -
        MonoidAlgebra.single (-1, mkOddInt (-5) (by decide)) 1
    MonoidAlgebra.single (1, 1) 1 - MonoidAlgebra.single (1, negOneOddInt) 1 ∈
        signedMahlerAnnihilator f ∧
      signedSymmetryPlus ∈ signedMahlerAnnihilator f ∧
      β ∈ signedMahlerAnnihilator f := by
  dsimp only
  refine ⟨example37_inv_symmetry, ?_, ?_⟩
  · rw [signedSymmetryPlus_mem_annihilator_iff, map_div₀, map_add, map_one, map_pow, signSubst_X]
    simp [neg_div]
  · have hfac :
        (MonoidAlgebra.single (1, 1) 1 + MonoidAlgebra.single (-1, negOneOddInt) 1 -
          MonoidAlgebra.single (1, mkOddInt 5 (by decide)) 1 -
          MonoidAlgebra.single (-1, mkOddInt (-5) (by decide)) 1 :
            MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)) =
        (MonoidAlgebra.single (1, 1) 1 -
          MonoidAlgebra.single (1, mkOddInt 5 (by decide)) 1) *
        (MonoidAlgebra.single (1, 1) 1 + MonoidAlgebra.single (-1, negOneOddInt) 1) := by
      have hm1 : ((1 : ℤˣ), (1 : oddIntSubmonoid)) * (1, 1) = (1, 1) := rfl
      have hm2 : ((1 : ℤˣ), (1 : oddIntSubmonoid)) * (-1, negOneOddInt) = (-1, negOneOddInt) := by
        ext <;> simp
      have hm3 : ((1 : ℤˣ), mkOddInt 5 (by decide)) * (1, 1) = (1, mkOddInt 5 (by decide)) := by
        ext <;> simp
      have hm4 : ((1 : ℤˣ), mkOddInt 5 (by decide)) * (-1, negOneOddInt) =
          (-1, mkOddInt (-5) (by decide)) := by
        ext <;> simp [coe_mkOddInt, coe_negOneOddInt]
      rw [sub_mul, mul_add, mul_add, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, hm1, hm2, hm3, hm4, mul_one]
      abel
    rw [hfac]
    exact Ideal.mul_mem_left _ _ example33_ratFunc_symmetry

private lemma signedPsi_35_eq :
    signedPsi 35 =
      MonoidAlgebra.single (1, 1) 1 - MonoidAlgebra.single (1, odd5) 1 -
        MonoidAlgebra.single (1, odd7) 1 + MonoidAlgebra.single (1, odd35) 1 := by
  have hdiv : Nat.divisors 35 = {1, 5, 7, 35} := by decide
  have hmu1 : μ 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hmu5 : μ 5 = -1 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)
  have hmu7 : μ 7 = -1 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 7)
  have hmu35 : μ 35 = 1 := by
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 5 7)
    rw [hmu5, hmu7] at h
    simpa using h
  rw [signedPsi_eq_sum_divisors, hdiv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  have ho1 : Odd ((1 : ℕ) : ℤ) := by decide
  have ho5 : Odd ((5 : ℕ) : ℤ) := by decide
  have ho7 : Odd ((7 : ℕ) : ℤ) := by decide
  have ho35 : Odd ((35 : ℕ) : ℤ) := by decide
  rw [dite_eq_left ho1, dite_eq_left ho5, dite_eq_left ho7, dite_eq_left ho35,
    hmu1, hmu5, hmu7, hmu35]
  have h1 : ((1 : ℤˣ), mkOddInt ((1 : ℕ) : ℤ) ho1) = (1, 1) := by ext <;> simp [coe_mkOddInt]
  have h5 : ((1 : ℤˣ), mkOddInt ((5 : ℕ) : ℤ) ho5) = (1, odd5) := by ext <;> rfl
  have h7 : ((1 : ℤˣ), mkOddInt ((7 : ℕ) : ℤ) ho7) = (1, odd7) := by ext <;> rfl
  have h35 : ((1 : ℤˣ), mkOddInt ((35 : ℕ) : ℤ) ho35) = (1, odd35) := by ext <;> rfl
  rw [h1, h5, h7, h35]
  simp only [show ∀ g : ℤˣ × oddIntSubmonoid, MonoidAlgebra.single g (-1 : ℤ) =
    -MonoidAlgebra.single g 1 from fun g ↦ by simp]
  abel

/-- Modulo-$24$ signed congruence $\theta_{24}(\psi_{35}) = \theta_{24}(\beta)$ for
$\beta = [(1, 1)] + [(-1, -1)] - [(1, 5)] - [(-1, -5)]$. -/
theorem example37_signedModHom_eq :
    let β : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid) :=
      MonoidAlgebra.single (1, 1) 1 + MonoidAlgebra.single (-1, negOneOddInt) 1 -
        MonoidAlgebra.single (1, mkOddInt 5 (by decide)) 1 -
        MonoidAlgebra.single (-1, mkOddInt (-5) (by decide)) 1
    signedModHom 12 24 (by decide) rfl (signedPsi 35) =
      signedModHom 12 24 (by decide) rfl β := by
  dsimp only
  rw [signedPsi_35_eq]
  simp only [map_add, map_sub, signedModHom_single, signedModMonoidHom_one_fst,
    signedModMonoidHom_negOne_fst, coe_negOneOddInt, odd5, odd7, odd35, coe_mkOddInt,
    OneMemClass.coe_one]
  have h1 : ((1 : ℤ) : ZMod 24) = 1 := by decide
  have h5 : ((5 : ℤ) : ZMod 24) = 5 := by decide
  have h7 : ((7 : ℤ) : ZMod 24) = 7 := by decide
  have h35 : ((35 : ℤ) : ZMod 24) = 11 := by decide
  have hm1 : ((12 : ℕ) : ZMod 24) + ((-1 : ℤ) : ZMod 24) = 11 := by decide
  have hm5 : ((12 : ℕ) : ZMod 24) + ((-5 : ℤ) : ZMod 24) = 7 := by decide
  rw [h1, h5, h7, h35, hm1, hm5]
  abel

/-- The $24$-th cyclotomic polynomial $\Phi_{24}$ is a factor of $M_{35}(x / (1 + x^2))$. -/
theorem example37_isCyclotomicFactor_24 :
    isCyclotomicFactor 24 (necklaceRatFunc 35 ((RatFunc.X : RatFunc ℚ) / (1 + RatFunc.X ^ 2))) := by
  rw [← signedMahlerAction_signedPsi (by decide : Odd 35)]
  let β : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid) :=
    MonoidAlgebra.single (1, 1) 1 + MonoidAlgebra.single (-1, negOneOddInt) 1 -
      MonoidAlgebra.single (1, mkOddInt 5 (by decide)) 1 -
      MonoidAlgebra.single (-1, mkOddInt (-5) (by decide)) 1
  apply isCyclotomicFactor_of_exists_signedMahlerAnnihilator (d₀ := 12) (by decide) (by decide) rfl
  refine ⟨β, example37_symmetries.2.2, example37_signedModHom_eq, fun g _ ↦ ?_⟩
  rw [isDefinedAt_iff_exists_div]
  refine ⟨X, 1 + X ^ 2, by simp [map_add, map_pow, RatFunc.algebraMap_X], ?_⟩
  intro h0
  simp only [map_add, map_one, map_pow, Polynomial.aeval_X] at h0
  have hsq : (signedPow (zetaComplex 24) g) ^ 2 = -1 := eq_neg_of_add_eq_zero_right h0
  have hunit2 : ((g.1 : ℤ) : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or g.1 with h | h <;> simp [h]
  have hpow2 : (signedPow (zetaComplex 24) g) ^ 2 = (zetaComplex 24) ^ (2 * (g.2 : ℤ)) := by
    rw [signedPow_def, zsmul_eq_mul, mul_pow, hunit2, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
    norm_cast
  have hpow4 : (zetaComplex 24) ^ (4 * (g.2 : ℤ)) = 1 := by
    calc (zetaComplex 24) ^ (4 * (g.2 : ℤ))
        = ((zetaComplex 24) ^ (2 * (g.2 : ℤ))) ^ (2 : ℤ) := by rw [← zpow_mul]; ring_nf
      _ = ((signedPow (zetaComplex 24) g) ^ 2) ^ (2 : ℤ) := by rw [hpow2]
      _ = (-1 : ℂ) ^ (2 : ℤ) := by rw [hsq]
      _ = 1 := by norm_num
  have hζ : IsPrimitiveRoot (zetaComplex 24) 24 := isPrimitiveRoot_zetaComplex (by decide)
  obtain ⟨k, hk⟩ : (24 : ℤ) ∣ 4 * (g.2 : ℤ) := (hζ.zpow_eq_one_iff_dvd (4 * (g.2 : ℤ))).mp hpow4
  obtain ⟨t, ht⟩ := oddIntSubmonoid_coe_odd g.2
  omega

/-- The rational function $x / (1 + x^2)$ satisfies $[1] - [-1] \in \mathrm{Ann}_R(x / (1 + x^2))$
in the ordinary Mahler algebra. -/
theorem example37_ordinary_invSymmetryMinus :
    invSymmetryMinus ∈ mahlerAnnihilator ((RatFunc.X : RatFunc ℚ) / (1 + RatFunc.X ^ 2)) := by
  have h := mem_signedMahlerAnnihilator_iff.mp example37_inv_symmetry
  rw [map_sub, LinearMap.sub_apply, signedMahlerAction_single, signedMahlerAction_single,
    one_zsmul, one_zsmul, signedSubst_def, signedSubst_def, AlgHom.comp_apply, AlgHom.comp_apply,
    signSubst_one, AlgHom.id_apply, AlgHom.id_apply, map_one, substZPow_one, AlgHom.id_apply,
    oddToNonZeroInt_negOneOddInt] at h
  rw [mem_mahlerAnnihilator_iff, mahlerAction_invSymmetryMinus]
  exact h

/-- In the ordinary Mahler algebra, $\phi_{24}(\psi_{35}) \notin \langle \phi_{24}([1] - [-1])
\rangle$, and hence $\phi_{24}(\psi_{35}) \notin \phi_{24}(\langle [1] - [-1] \rangle)$. -/
theorem example37_mahlerModHom_notMem_invSymmetryMinus :
    mahlerModHom 24 (mahlerPsi 35) ∉ Ideal.span {mahlerModHom 24 invSymmetryMinus} ∧
      mahlerModHom 24 (mahlerPsi 35) ∉
        mahlerModHom 24 '' (Ideal.span {invSymmetryMinus} : Set (MonoidAlgebra ℤ ℤ⁰)) := by
  have hnot : mahlerModHom 24 (mahlerPsi 35) ∉ Ideal.span {mahlerModHom 24 invSymmetryMinus} := by
    intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨γ, hγ⟩ := hmem
    have hinv : mahlerModHom 24 invSymmetryMinus =
        MonoidAlgebra.single (1 : ZMod 24) 1 - MonoidAlgebra.single (-1 : ZMod 24) 1 := by
      rw [invSymmetryMinus_def, map_sub, mahlerModHom_single, mahlerModHom_single,
        OneMemClass.coe_one, coe_negOneNonZeroInt, Int.cast_one, Int.cast_neg, Int.cast_one]
    have hsum_zero :
        (γ * (MonoidAlgebra.single (1 : ZMod 24) 1 - MonoidAlgebra.single (-1 : ZMod 24) 1)).coeff 1
          + (γ * (MonoidAlgebra.single (1 : ZMod 24) 1 -
            MonoidAlgebra.single (-1 : ZMod 24) 1)).coeff (-1) = 0 := by
      conv_lhs => rw [monoidAlgebra_eq_sum_support γ]
      rw [Finset.sum_mul, coeff_finset_sum, coeff_finset_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp only [mul_sub, MonoidAlgebra.single_mul_single, mul_one, mul_neg_one]
      have hsub : ∀ x y : MonoidAlgebra ℤ (ZMod 24), ∀ b, (x - y).coeff b = x.coeff b - y.coeff b :=
        fun _ _ _ ↦ rfl
      rw [hsub, hsub, coeff_single_ite, coeff_single_ite, coeff_single_ite, coeff_single_ite]
      have hiff1 : (-s = (1 : ZMod 24)) ↔ (s = -1) :=
        ⟨fun h ↦ by linear_combination -h, fun h ↦ by rw [h, neg_neg]⟩
      have hiff2 : (-s = (-1 : ZMod 24)) ↔ (s = 1) :=
        ⟨fun h ↦ by linear_combination -h, fun h ↦ by rw [h]⟩
      simp only [hiff1, hiff2]
      ring
    have hpsi : mahlerModHom 24 (mahlerPsi 35) =
        MonoidAlgebra.single (1 : ZMod 24) 1 - MonoidAlgebra.single (5 : ZMod 24) 1 -
          MonoidAlgebra.single (7 : ZMod 24) 1 + MonoidAlgebra.single (11 : ZMod 24) 1 := by
      have h35 : mahlerPsi 35 = mahlerPsi 5 * mahlerPsi 7 := by
        simpa using mahlerPsi_mul_of_coprime (by decide : Nat.Coprime 5 7)
      rw [h35, map_mul, mahlerPsi_prime (by decide : Nat.Prime 5),
        mahlerPsi_prime (by decide : Nat.Prime 7), map_sub, map_sub, map_one,
        mahlerModHom_single, mahlerModHom_single, MonoidAlgebra.one_def, sub_mul, mul_sub, mul_sub,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
      have h5 : ((5 : ℕ) : ZMod 24) = 5 := by decide
      have h7 : ((7 : ℕ) : ZMod 24) = 7 := by decide
      have h57 : (5 : ZMod 24) * (7 : ZMod 24) = 11 := by decide
      simp only [one_mul, mul_one, Int.cast_natCast, h5, h7, h57]
      abel
    have hsum_one :
        (mahlerModHom 24 (mahlerPsi 35)).coeff 1 +
          (mahlerModHom 24 (mahlerPsi 35)).coeff (-1) = 1 := by
      rw [hpsi]
      have hadd : ∀ x y : MonoidAlgebra ℤ (ZMod 24), ∀ b, (x + y).coeff b = x.coeff b + y.coeff b :=
        fun _ _ _ ↦ rfl
      have hsub : ∀ x y : MonoidAlgebra ℤ (ZMod 24), ∀ b, (x - y).coeff b = x.coeff b - y.coeff b :=
        fun _ _ _ ↦ rfl
      simp only [hadd, hsub, coeff_single_ite]
      decide
    rw [hγ, hinv, mul_comm] at hsum_one
    linarith
  refine ⟨hnot, fun hmem ↦ hnot ?_⟩
  rcases hmem with ⟨x, hx, hxEq⟩
  rw [← hxEq]
  change x ∈ Ideal.span {invSymmetryMinus} at hx
  rw [Ideal.mem_span_singleton] at hx ⊢
  obtain ⟨r, rfl⟩ := hx
  exact ⟨mahlerModHom 24 r, map_mul _ _ _⟩

/-! ### Odd and Even Symmetry Criteria (Lemmas 3.8–3.9, Theorems 3.10–3.11) -/

private lemma odd_val_intCast_zmod {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) {m : ℤ}
    (hm : Odd m) : Odd ((m : ZMod d).val) := by
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hmod : (((m : ZMod d).val : ℕ) : ZMod d) = (m : ZMod d) := ZMod.natCast_zmod_val (m : ZMod d)
  obtain ⟨q, hq⟩ : (d : ℤ) ∣ m - ((m : ZMod d).val : ℤ) := by
    have hsub : ((m - ((m : ZMod d).val : ℤ) : ℤ) : ZMod d) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, hmod, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
  obtain ⟨t, ht⟩ := hd_even
  obtain ⟨k, hk⟩ := hm
  have hd_cast : (d : ℤ) = 2 * (t : ℤ) := by omega
  rw [hd_cast] at hq
  have hval_odd : Odd (((m : ZMod d).val : ℕ) : ℤ) := ⟨k - (t : ℤ) * q, by linarith⟩
  obtain ⟨j, hj⟩ := hval_odd
  exact ⟨j.toNat, by omega⟩

/-- Every residue class in the image of $\theta_d$ is odd. -/
theorem odd_val_signedModMonoidHom {d₀ d : ℕ} (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀)
    (hd : d = 2 * d₀) (g : ℤˣ × oddIntSubmonoid) :
    Odd (signedModMonoidHom d₀ d hd₀_even hd g).val := by
  have hd_pos : 0 < d := by omega
  have hd_even : Even d := ⟨d₀, by omega⟩
  rcases g with ⟨ε, m⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [signedModMonoidHom_one_fst]
    exact odd_val_intCast_zmod hd_pos hd_even (oddIntSubmonoid_coe_odd m)
  · rw [signedModMonoidHom_negOne_fst]
    have hcast : (d₀ : ZMod d) + ((m : ℤ) : ZMod d) =
        (Int.cast ((d₀ : ℤ) + (m : ℤ)) : ZMod d) := by
      rw [Int.cast_add, Int.cast_natCast]
    rw [hcast]
    have hodd : Odd ((d₀ : ℤ) + (m : ℤ)) := by
      obtain ⟨a, ha⟩ := hd₀_even
      obtain ⟨b, hb⟩ := oddIntSubmonoid_coe_odd m
      exact ⟨(a : ℤ) + b, by omega⟩
    exact odd_val_intCast_zmod hd_pos hd_even hodd

/-- For any $\alpha \in R^\pm$, $\theta_d(\alpha)$ vanishes on even residue classes in
$\mathbb{Z}/d\mathbb{Z}$. -/
theorem coeff_signedModHom_eq_zero_of_even {d₀ d : ℕ} (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀)
    (hd : d = 2 * d₀) (α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)) {r : ZMod d} (hr : Even r.val) :
    (signedModHom d₀ d hd₀_even hd α).coeff r = 0 := by
  rw [coeff_signedModHom]
  refine Finset.sum_eq_zero fun g hg ↦ ?_
  exfalso
  have hodd := odd_val_signedModMonoidHom hd₀_pos hd₀_even hd g
  rw [(Finset.mem_filter.mp hg).2] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) hr

private lemma zmod_add_half_add_half {d₀ d : ℕ} (hd : d = 2 * d₀) (r : ZMod d) :
    r + (d₀ : ZMod d) + (d₀ : ZMod d) = r := by
  have h2d₀ : (d₀ : ZMod d) + (d₀ : ZMod d) = 0 := by
    have h : ((2 * d₀ : ℕ) : ZMod d) = 0 := by rw [← hd]; simp
    simpa [two_mul] using h
  rw [add_assoc, h2d₀, add_zero]

private lemma zmod_add_half_ne_self {d₀ d : ℕ} (hd₀_pos : 0 < d₀) (hd : d = 2 * d₀) (r : ZMod d) :
    r + (d₀ : ZMod d) ≠ r := by
  have : NeZero d := ⟨by omega⟩
  intro h
  have hd₀0 : (d₀ : ZMod d) = 0 := by linear_combination h
  have hval := congrArg ZMod.val hd₀0
  rw [ZMod.val_natCast_of_lt (by omega : d₀ < d), ZMod.val_zero] at hval
  omega

private lemma zmod_val_add_half_lt_iff {d₀ d : ℕ} (hd₀_pos : 0 < d₀) (hd : d = 2 * d₀)
    (r : ZMod d) :
    (r + (d₀ : ZMod d)).val < d₀ ↔ ¬ r.val < d₀ := by
  have : NeZero d := ⟨by omega⟩
  have hlt : r.val < d := ZMod.val_lt r
  have hval : (r + (d₀ : ZMod d)).val = (r.val + d₀) % d := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : d₀ < d)]
  rw [hval]
  by_cases hr : r.val < d₀
  · have hmod : (r.val + d₀) % d = r.val + d₀ := Nat.mod_eq_of_lt (by omega)
    omega
  · have hmod : (r.val + d₀) % d = r.val - d₀ := by
      have heq : r.val + d₀ = (r.val - d₀) + d := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma odd_mul_one_add_half {d₀ d : ℕ} (hd₀_pos : 0 < d₀) (hd : d = 2 * d₀) {s : ZMod d}
    (hs : Odd s.val) :
    s * (1 + (d₀ : ZMod d)) = s + (d₀ : ZMod d) := by
  have : NeZero d := ⟨by omega⟩
  have hd_zero : (2 : ZMod d) * (d₀ : ZMod d) = 0 := by
    have h : ((2 * d₀ : ℕ) : ZMod d) = 0 := by rw [← hd]; simp
    simpa [Nat.cast_mul] using h
  obtain ⟨k, hk⟩ := hs
  have hsd₀ : s * (d₀ : ZMod d) = (d₀ : ZMod d) := by
    rw [← ZMod.natCast_zmod_val s, hk]
    have h : (((2 * k + 1 : ℕ) : ZMod d)) * (d₀ : ZMod d) =
        (k : ZMod d) * ((2 : ZMod d) * (d₀ : ZMod d)) + (d₀ : ZMod d) := by
      push_cast; ring
    rw [h, hd_zero, mul_zero, zero_add]
  rw [mul_add, mul_one, hsd₀]

private noncomputable def signedSymmetryGen (σ : ℤˣ) :
    MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid) :=
  MonoidAlgebra.single (1, 1) 1 + MonoidAlgebra.single (-1, 1) (σ : ℤ)

private lemma signedModHom_mem_gen_fwd {d₀ d : ℕ} (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀)
    (hd : d = 2 * d₀) (σ : ℤˣ) (α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid))
    (hmem : signedModHom d₀ d hd₀_even hd α ∈
      signedModHom d₀ d hd₀_even hd ''
        (Ideal.span {signedSymmetryGen σ} : Set (MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)))) :
    ∀ r : ZMod d,
      (signedModHom d₀ d hd₀_even hd α).coeff (r + (d₀ : ZMod d)) =
        (σ : ℤ) * (signedModHom d₀ d hd₀_even hd α).coeff r := by
  rcases hmem with ⟨x, hx, hxEq⟩
  change x ∈ Ideal.span {signedSymmetryGen σ} at hx
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨γ, rfl⟩ := hx
  intro r
  rw [← hxEq, map_mul, mul_comm, monoidAlgebra_eq_sum_support γ, map_sum, Finset.sum_mul,
    coeff_finset_sum, coeff_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hgen : signedModHom d₀ d hd₀_even hd (signedSymmetryGen σ) =
      MonoidAlgebra.single (1 : ZMod d) 1 + MonoidAlgebra.single (1 + (d₀ : ZMod d)) (σ : ℤ) := by
    simp [signedSymmetryGen, add_comm]
  rw [signedModHom_single, hgen, mul_add, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, mul_one, mul_one,
    odd_mul_one_add_half hd₀_pos hd (odd_val_signedModMonoidHom hd₀_pos hd₀_even hd g)]
  set s := signedModMonoidHom d₀ d hd₀_even hd g
  set c := γ.coeff g
  have hadd : ∀ a b : MonoidAlgebra ℤ (ZMod d), ∀ k, (a + b).coeff k = a.coeff k + b.coeff k :=
    fun _ _ _ ↦ rfl
  rw [hadd, hadd, coeff_single_ite, coeff_single_ite, coeff_single_ite, coeff_single_ite]
  have hiff1 : (s = r + (d₀ : ZMod d)) ↔ (s + (d₀ : ZMod d) = r) :=
    ⟨fun h ↦ by rw [h, zmod_add_half_add_half hd], fun h ↦ by rw [← h, zmod_add_half_add_half hd]⟩
  have hiff2 : (s + (d₀ : ZMod d) = r + (d₀ : ZMod d)) ↔ (s = r) :=
    ⟨add_right_cancel, fun h ↦ by rw [h]⟩
  have hσ2 : (σ : ℤ) * (σ : ℤ) = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> decide
  simp only [hiff1, hiff2]
  by_cases h1 : s = r <;> by_cases h2 : s + (d₀ : ZMod d) = r
  · exact ((zmod_add_half_ne_self hd₀_pos hd r) (h1 ▸ h2)).elim
  · simp only [ite_eq_right h2, ite_eq_left h1, zero_add, add_zero]; ring
  · simp only [ite_eq_left h2, ite_eq_right h1, zero_add, add_zero]
    calc c = ((σ : ℤ) * (σ : ℤ)) * c := by rw [hσ2, one_mul]
      _ = (σ : ℤ) * (c * (σ : ℤ)) := by ring
  · simp only [ite_eq_right h1, ite_eq_right h2, add_zero, mul_zero]

private lemma exists_signedSymmetryGen_lift_of_coeff {d₀ d : ℕ}
    (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀) (hd : d = 2 * d₀) (σ : ℤˣ)
    (α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid))
    (hcoeff : ∀ r : ZMod d,
      (signedModHom d₀ d hd₀_even hd α).coeff (r + (d₀ : ZMod d)) =
        (σ : ℤ) * (signedModHom d₀ d hd₀_even hd α).coeff r) :
    ∃ β ∈ Ideal.span {signedSymmetryGen σ},
      signedModHom d₀ d hd₀_even hd α = signedModHom d₀ d hd₀_even hd β ∧
        β.coeff.support ⊆ α.coeff.support ∪ α.coeff.support.image flipSign := by
  classical
  have : NeZero d := ⟨by omega⟩
  let θ := signedModMonoidHom d₀ d hd₀_even hd
  let Θ := signedModHom d₀ d hd₀_even hd
  let half : Finset (ZMod d) := Finset.univ.filter fun r : ZMod d ↦ r.val < d₀
  have hrep : ∀ r : ZMod d, (Θ α).coeff r ≠ 0 → ∃ g ∈ α.coeff.support, θ g = r := by
    intro r hr
    rw [coeff_signedModHom] at hr
    obtain ⟨g, hg, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    exact ⟨g, (Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2⟩
  let term : ZMod d → MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid) := fun r ↦
    if hr : (Θ α).coeff r ≠ 0 then
      MonoidAlgebra.single (hrep r hr).choose ((Θ α).coeff r) * signedSymmetryGen σ
    else 0
  let β : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid) := ∑ r ∈ half, term r
  have hmul_gen : ∀ (g₀ : ℤˣ × oddIntSubmonoid) (c : ℤ),
      MonoidAlgebra.single g₀ c * signedSymmetryGen σ =
        MonoidAlgebra.single g₀ c + MonoidAlgebra.single (flipSign g₀) (c * (σ : ℤ)) := by
    intro g₀ c
    have h1 : g₀ * ((1 : ℤˣ), (1 : oddIntSubmonoid)) = g₀ := mul_one g₀
    have h2 : g₀ * (-1, 1) = flipSign g₀ := by ext <;> simp [flipSign_def]
    rw [signedSymmetryGen, mul_add, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, h1, h2, mul_one]
  have hterm_mem : ∀ r, term r ∈ Ideal.span {signedSymmetryGen σ} := by
    intro r; dsimp only [term]
    by_cases hr : (Θ α).coeff r ≠ 0
    · rw [dite_eq_left hr]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rw [dite_eq_right hr]; exact Submodule.zero_mem _
  have hterm_supp : ∀ r, (term r).coeff.support ⊆
      α.coeff.support ∪ α.coeff.support.image flipSign := by
    intro r g hg; dsimp only [term] at hg
    by_cases hr : (Θ α).coeff r ≠ 0
    · rw [dite_eq_left hr, hmul_gen, Finsupp.mem_support_iff] at hg
      set g₀ := (hrep r hr).choose
      have hg₀_mem : g₀ ∈ α.coeff.support := (hrep r hr).choose_spec.1
      rw [Finset.mem_union, mem_image_flipSign_iff]
      by_cases h1 : g₀ = g
      · left; exact h1 ▸ hg₀_mem
      · right
        have h2 : flipSign g₀ = g := by
          by_contra hne
          apply hg
          have hadd : ∀ a b : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid),
              (a + b).coeff g = a.coeff g + b.coeff g := fun _ _ ↦ rfl
          rw [hadd, coeff_single_ite, coeff_single_ite, ite_eq_right h1, ite_eq_right hne, add_zero]
        simpa [← h2] using hg₀_mem
    · rw [dite_eq_right hr] at hg; simp at hg
  have hterm_map : ∀ r, Θ (term r) =
      MonoidAlgebra.single r ((Θ α).coeff r) +
        MonoidAlgebra.single (r + (d₀ : ZMod d)) ((σ : ℤ) * (Θ α).coeff r) := by
    intro r; dsimp only [term]
    by_cases hr : (Θ α).coeff r ≠ 0
    · rw [dite_eq_left hr, hmul_gen, map_add, signedModHom_single, signedModHom_single,
        signedModMonoidHom_flipSign, (hrep r hr).choose_spec.2, mul_comm ((Θ α).coeff r) (σ : ℤ)]
    · have hr0 : (Θ α).coeff r = 0 := not_not.mp hr
      rw [dite_eq_right hr, map_zero, hr0, mul_zero]; simp
  have hadd : ∀ a b : MonoidAlgebra ℤ (ZMod d), ∀ k, (a + b).coeff k = a.coeff k + b.coeff k :=
    fun _ _ _ ↦ rfl
  refine ⟨β, Submodule.sum_mem _ fun r _ ↦ hterm_mem r, ?_, ?_⟩
  · ext s
    change (Θ α).coeff s = (Θ (∑ r ∈ half, term r)).coeff s
    rw [map_sum, coeff_finset_sum]
    simp_rw [hterm_map, hadd, coeff_single_ite]
    by_cases hs : s.val < d₀
    · have hs_mem : s ∈ half := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
      rw [Finset.sum_eq_single s]
      · rw [ite_eq_left rfl, ite_eq_right (zmod_add_half_ne_self hd₀_pos hd s), add_zero]
      · intro r hr hne
        have hne2 : r + (d₀ : ZMod d) ≠ s := fun hEq ↦
          (zmod_val_add_half_lt_iff hd₀_pos hd r).mp (hEq ▸ hs) (Finset.mem_filter.mp hr).2
        rw [ite_eq_right hne, ite_eq_right hne2, add_zero]
      · intro hnot; exact (hnot hs_mem).elim
    · have hs'_mem : s + (d₀ : ZMod d) ∈ half :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (zmod_val_add_half_lt_iff hd₀_pos hd s).mpr hs⟩
      rw [Finset.sum_eq_single (s + (d₀ : ZMod d))]
      · rw [zmod_add_half_add_half hd, ite_eq_right (zmod_add_half_ne_self hd₀_pos hd s),
          ite_eq_left rfl, zero_add, ← hcoeff (s + (d₀ : ZMod d)), zmod_add_half_add_half hd]
      · intro r hr hne
        have hne1 : r ≠ s := fun hEq ↦ hs (hEq ▸ (Finset.mem_filter.mp hr).2)
        have hne2 : r + (d₀ : ZMod d) ≠ s := fun hEq ↦
          hne (by rw [← hEq, zmod_add_half_add_half hd])
        rw [ite_eq_right hne1, ite_eq_right hne2, add_zero]
      · intro hnot; exact (hnot hs'_mem).elim
  · intro g hg
    rw [Finsupp.mem_support_iff] at hg
    change (∑ r ∈ half, term r).coeff g ≠ 0 at hg
    rw [coeff_finset_sum] at hg
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    exact hterm_supp r (Finsupp.mem_support_iff.mpr hr)

/-- For $d = 2 d_0$ with $d_0 > 0$ even,
$\theta_d(\alpha) \in \theta_d(\langle [(1, 1)] + [(-1, 1)] \rangle)$ if and only if
$c_r = c_{r + d_0}$ for every residue class $r \in \mathbb{Z}/d\mathbb{Z}$. -/
theorem signedModHom_mem_signedSymmetryPlus_iff {d₀ d : ℕ}
    (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀) (hd : d = 2 * d₀)
    (α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)) :
    signedModHom d₀ d hd₀_even hd α ∈
        signedModHom d₀ d hd₀_even hd ''
          (Ideal.span {signedSymmetryPlus} : Set (MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid))) ↔
      ∀ r : ZMod d,
        (signedModHom d₀ d hd₀_even hd α).coeff r =
          (signedModHom d₀ d hd₀_even hd α).coeff (r + (d₀ : ZMod d)) := by
  have hgen : signedSymmetryPlus = signedSymmetryGen 1 := by
    rw [signedSymmetryPlus_def, signedSymmetryGen, Units.val_one]
  rw [hgen]
  constructor
  · intro hmem r
    simpa using (signedModHom_mem_gen_fwd hd₀_pos hd₀_even hd 1 α hmem r).symm
  · intro hcoeff
    obtain ⟨β, hβ_mem, hβ_eq, _⟩ := exists_signedSymmetryGen_lift_of_coeff hd₀_pos hd₀_even hd 1 α
      (fun r ↦ by simpa using (hcoeff r).symm)
    exact ⟨β, hβ_mem, hβ_eq.symm⟩

/-- For $d = 2 d_0$ with $d_0 > 0$ even,
$\theta_d(\alpha) \in \theta_d(\langle [(1, 1)] - [(-1, 1)] \rangle)$ if and only if
$c_r = -c_{r + d_0}$ for every residue class $r \in \mathbb{Z}/d\mathbb{Z}$. -/
theorem signedModHom_mem_signedSymmetryMinus_iff {d₀ d : ℕ}
    (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀) (hd : d = 2 * d₀)
    (α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)) :
    signedModHom d₀ d hd₀_even hd α ∈
        signedModHom d₀ d hd₀_even hd ''
          (Ideal.span {signedSymmetryMinus} : Set (MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid))) ↔
      ∀ r : ZMod d,
        (signedModHom d₀ d hd₀_even hd α).coeff r =
          -((signedModHom d₀ d hd₀_even hd α).coeff (r + (d₀ : ZMod d))) := by
  have hgen : signedSymmetryMinus = signedSymmetryGen (-1) := by
    rw [signedSymmetryMinus_def, signedSymmetryGen, Units.val_neg, Units.val_one, sub_eq_add_neg]
    simp
  rw [hgen]
  constructor
  · intro hmem r
    have h := signedModHom_mem_gen_fwd hd₀_pos hd₀_even hd (-1) α hmem r
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at h
    linarith
  · intro hcoeff
    obtain ⟨β, hβ_mem, hβ_eq, _⟩ := exists_signedSymmetryGen_lift_of_coeff hd₀_pos hd₀_even hd
      (-1) α (fun r ↦ by
        simp only [Units.val_neg, Units.val_one, neg_mul, one_mul]
        linarith [hcoeff r])
    exact ⟨β, hβ_mem, hβ_eq.symm⟩

/-- For $d = 2 d_0$ with $d_0 > 0$ even, if
$\theta_d(\alpha) \in \theta_d(\langle [(1, 1)] + [(-1, 1)] \rangle)$, then there exists
$\beta \in \langle [(1, 1)] + [(-1, 1)] \rangle$ with $\theta_d(\alpha) = \theta_d(\beta)$ and
$\mathrm{Supp}(\beta) \subseteq \mathrm{Supp}(\alpha) \cup (-\mathrm{Supp}(\alpha))$. -/
theorem exists_signedSymmetryPlus_lift {d₀ d : ℕ}
    (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀) (hd : d = 2 * d₀)
    {α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)}
    (hα : signedModHom d₀ d hd₀_even hd α ∈
      signedModHom d₀ d hd₀_even hd ''
        (Ideal.span {signedSymmetryPlus} : Set (MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)))) :
    ∃ β ∈ Ideal.span {signedSymmetryPlus},
      signedModHom d₀ d hd₀_even hd α = signedModHom d₀ d hd₀_even hd β ∧
        β.coeff.support ⊆ α.coeff.support ∪ α.coeff.support.image flipSign := by
  have hgen : signedSymmetryPlus = signedSymmetryGen 1 := by
    rw [signedSymmetryPlus_def, signedSymmetryGen, Units.val_one]
  rw [hgen] at hα ⊢
  exact exists_signedSymmetryGen_lift_of_coeff hd₀_pos hd₀_even hd 1 α
    (signedModHom_mem_gen_fwd hd₀_pos hd₀_even hd 1 α hα)

/-- For $d = 2 d_0$ with $d_0 > 0$ even, if
$\theta_d(\alpha) \in \theta_d(\langle [(1, 1)] - [(-1, 1)] \rangle)$, then there exists
$\beta \in \langle [(1, 1)] - [(-1, 1)] \rangle$ with $\theta_d(\alpha) = \theta_d(\beta)$ and
$\mathrm{Supp}(\beta) \subseteq \mathrm{Supp}(\alpha) \cup (-\mathrm{Supp}(\alpha))$. -/
theorem exists_signedSymmetryMinus_lift {d₀ d : ℕ}
    (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀) (hd : d = 2 * d₀)
    {α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)}
    (hα : signedModHom d₀ d hd₀_even hd α ∈
      signedModHom d₀ d hd₀_even hd ''
        (Ideal.span {signedSymmetryMinus} : Set (MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)))) :
    ∃ β ∈ Ideal.span {signedSymmetryMinus},
      signedModHom d₀ d hd₀_even hd α = signedModHom d₀ d hd₀_even hd β ∧
        β.coeff.support ⊆ α.coeff.support ∪ α.coeff.support.image flipSign := by
  have hgen : signedSymmetryMinus = signedSymmetryGen (-1) := by
    rw [signedSymmetryMinus_def, signedSymmetryGen, Units.val_neg, Units.val_one, sub_eq_add_neg]
    simp
  rw [hgen] at hα ⊢
  exact exists_signedSymmetryGen_lift_of_coeff hd₀_pos hd₀_even hd (-1) α
    (signedModHom_mem_gen_fwd hd₀_pos hd₀_even hd (-1) α hα)

private lemma isCyclotomicFactor_of_lift_and_neg_def {d₀ d : ℕ}
    (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀) (hd : d = 2 * d₀)
    {f : RatFunc ℚ} {α β : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)}
    (hβ_ann : β ∈ signedMahlerAnnihilator f)
    (hβ_eq : signedModHom d₀ d hd₀_even hd α = signedModHom d₀ d hd₀_even hd β)
    (hβ_supp : β.coeff.support ⊆ α.coeff.support ∪ α.coeff.support.image flipSign)
    (hdef_neg : ∀ ξ : ℂ, isDefinedAt f (-ξ) ↔ isDefinedAt f ξ)
    (hf_def : ∀ g ∈ α.coeff.support, isDefinedAt f (signedPow (zetaComplex d) g)) :
    isCyclotomicFactor d (signedMahlerAction α f) := by
  apply isCyclotomicFactor_of_exists_signedMahlerAnnihilator hd₀_pos hd₀_even hd
  refine ⟨β, hβ_ann, hβ_eq, fun g hg ↦ ?_⟩
  have hg' : g ∈ α.coeff.support ∪ α.coeff.support.image flipSign := by
    rcases Finset.mem_union.mp hg with h | h
    · exact Finset.mem_union_left _ h
    · exact hβ_supp h
  rcases Finset.mem_union.mp hg' with h | h
  · exact hf_def g h
  · have hf_flip := hf_def (flipSign g) (mem_image_flipSign_iff.mp h)
    rwa [signedPow_flipSign, hdef_neg] at hf_flip

/-- For $d = 2 d_0$ with $d_0 > 0$ even, if
$\theta_d(\alpha) \in \theta_d(\langle [(1, 1)] + [(-1, 1)] \rangle)$,
$[(1, 1)] + [(-1, 1)] \in \mathrm{Ann}_{R^\pm}(f)$, and $f$ is defined at $\zeta_d^{(\varepsilon,
a)}$ for every $(\varepsilon, a) \in \mathrm{Supp}(\alpha)$, then $\Phi_d$ is a factor of
$\alpha f$. -/
theorem isCyclotomicFactor_of_signedSymmetryPlus {d₀ d : ℕ}
    (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀) (hd : d = 2 * d₀)
    {f : RatFunc ℚ} {α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)}
    (hα : signedModHom d₀ d hd₀_even hd α ∈
      signedModHom d₀ d hd₀_even hd ''
        (Ideal.span {signedSymmetryPlus} : Set (MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid))))
    (hf_symm : signedSymmetryPlus ∈ signedMahlerAnnihilator f)
    (hf_def : ∀ g ∈ α.coeff.support, isDefinedAt f (signedPow (zetaComplex d) g)) :
    isCyclotomicFactor d (signedMahlerAction α f) := by
  have hodd : signSubst (-1) f = -f := (signedSymmetryPlus_mem_annihilator_iff f).mp hf_symm
  obtain ⟨β, hβ_span, hβ_eq, hβ_supp⟩ := exists_signedSymmetryPlus_lift hd₀_pos hd₀_even hd hα
  exact isCyclotomicFactor_of_lift_and_neg_def hd₀_pos hd₀_even hd
    ((Ideal.span_singleton_le_iff_mem _).mpr hf_symm hβ_span) hβ_eq hβ_supp
    (fun ξ ↦ by
      have h1 := isDefinedAt_signSubst_iff f (-1) ξ
      rw [hodd, isDefinedAt_neg_iff] at h1
      simpa using h1.symm)
    hf_def

/-- For $d = 2 d_0$ with $d_0 > 0$ even, if
$\theta_d(\alpha) \in \theta_d(\langle [(1, 1)] - [(-1, 1)] \rangle)$,
$[(1, 1)] - [(-1, 1)] \in \mathrm{Ann}_{R^\pm}(f)$, and $f$ is defined at $\zeta_d^{(\varepsilon,
a)}$ for every $(\varepsilon, a) \in \mathrm{Supp}(\alpha)$, then $\Phi_d$ is a factor of
$\alpha f$. -/
theorem isCyclotomicFactor_of_signedSymmetryMinus {d₀ d : ℕ}
    (hd₀_pos : 0 < d₀) (hd₀_even : Even d₀) (hd : d = 2 * d₀)
    {f : RatFunc ℚ} {α : MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid)}
    (hα : signedModHom d₀ d hd₀_even hd α ∈
      signedModHom d₀ d hd₀_even hd ''
        (Ideal.span {signedSymmetryMinus} : Set (MonoidAlgebra ℤ (ℤˣ × oddIntSubmonoid))))
    (hf_symm : signedSymmetryMinus ∈ signedMahlerAnnihilator f)
    (hf_def : ∀ g ∈ α.coeff.support, isDefinedAt f (signedPow (zetaComplex d) g)) :
    isCyclotomicFactor d (signedMahlerAction α f) := by
  have heven : signSubst (-1) f = f := (signedSymmetryMinus_mem_annihilator_iff f).mp hf_symm
  obtain ⟨β, hβ_span, hβ_eq, hβ_supp⟩ := exists_signedSymmetryMinus_lift hd₀_pos hd₀_even hd hα
  exact isCyclotomicFactor_of_lift_and_neg_def hd₀_pos hd₀_even hd
    ((Ideal.span_singleton_le_iff_mem _).mpr hf_symm hβ_span) hβ_eq hβ_supp
    (fun ξ ↦ by
      have h1 := isDefinedAt_signSubst_iff f (-1) ξ
      rw [heven] at h1
      simpa using h1.symm)
    hf_def

end Papers.arxiv_2606_02324
